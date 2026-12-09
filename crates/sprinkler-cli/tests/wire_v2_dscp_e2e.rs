use std::fs;
use std::net::SocketAddr;
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::Duration;

use tempfile::TempDir;

use sprinkler::config::{ConfigOverrides, Dscp, PayloadMode, RawConfig, resolve_and_validate};
use sprinkler::net::create_tx_socket;
use sprinkler::pacer::run_pacer;
use sprinkler::sink::{SinkOptions, bind_sink_socket, run_sink_on_socket};
use sprinkler::ui::format_sink_summary_pretty;
use sprinkler::wire::{encode_stamped, encode_stamped_v2};

#[test]
fn pacer_and_sink_loopback_v2_metadata_and_dscp_match() {
    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let overrides = ConfigOverrides {
        target: Some(sink_addr.to_string()),
        bind: Some("127.0.0.1:0".to_string()),
        interval: Some("2.5ms".to_string()),
        payload_bytes: Some(41),
        payload_mode: Some(PayloadMode::Stamped),
        duration: Some("400ms".to_string()),
        dscp: Some("cs1".to_string()),
        report_interval: Some("0s".to_string()),
        ..Default::default()
    };
    let cfg = resolve_and_validate(RawConfig::default(), None, &overrides).expect("validate");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_bg = Arc::clone(&sink_stop);
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_sock,
            SinkOptions {
                bind: sink_addr,
                expect_interval: Some(cfg.interval),
                expect_bytes: Some(41),
                expect_stamped: true,
                max_long_gap_pct: 100.0,
                max_loss_pct: 0.0,
                ..Default::default()
            },
            sink_stop_bg,
        )
    });

    let sender = run_pacer(cfg, Arc::new(AtomicBool::new(false)), false).expect("pacer");
    thread::sleep(Duration::from_millis(40));
    sink_stop.store(true, Ordering::Relaxed);
    let receiver = sink_handle.join().expect("join").expect("sink");

    assert!(receiver.received >= 50);
    assert_eq!(receiver.invalid_magic, 0);
    assert_eq!(receiver.v2_packets, receiver.received);
    assert_eq!(receiver.wire_session_id, Some(sender.session_id));
    assert_eq!(receiver.wire_interval_us, Some(2_500));
    assert_eq!(receiver.intended_dscp, Some(8));
    assert_eq!(receiver.dscp_mismatches, 0);

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        assert!(receiver.recv_tos_enabled);
        assert_eq!(receiver.received_tos_packets, receiver.received);
        assert_eq!(receiver.received_dscp, Some(8));
        assert_eq!(
            receiver.received_dscp_counts.get(&8),
            Some(&receiver.received)
        );
    }
}

#[test]
fn pacer_short_20b_stamped_falls_back_cleanly_to_v1() {
    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let overrides = ConfigOverrides {
        target: Some(sink_addr.to_string()),
        bind: Some("127.0.0.1:0".to_string()),
        interval: Some("2.5ms".to_string()),
        payload_bytes: Some(20),
        payload_mode: Some(PayloadMode::Stamped),
        duration: Some("250ms".to_string()),
        dscp: Some("cs1".to_string()),
        report_interval: Some("0s".to_string()),
        ..Default::default()
    };
    let cfg = resolve_and_validate(RawConfig::default(), None, &overrides).expect("validate");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_bg = Arc::clone(&sink_stop);
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_sock,
            SinkOptions {
                bind: sink_addr,
                expect_bytes: Some(20),
                expect_stamped: true,
                max_long_gap_pct: 100.0,
                max_loss_pct: 0.0,
                ..Default::default()
            },
            sink_stop_bg,
        )
    });

    let _sender = run_pacer(cfg, Arc::new(AtomicBool::new(false)), false).expect("pacer");
    thread::sleep(Duration::from_millis(40));
    sink_stop.store(true, Ordering::Relaxed);
    let receiver = sink_handle.join().expect("join").expect("sink");

    assert!(receiver.received >= 20);
    assert_eq!(receiver.invalid_magic, 0);
    assert_eq!(receiver.missing, 0);
    assert_eq!(receiver.size_mismatches, 0);
    assert_eq!(receiver.v2_packets, 0);
    assert_eq!(receiver.wire_session_id, None);
    assert_eq!(receiver.wire_interval_us, None);
    assert_eq!(receiver.intended_dscp, None);
    assert_eq!(receiver.dscp_mismatches, 0);

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        assert!(receiver.recv_tos_enabled);
        assert_eq!(receiver.received_tos_packets, receiver.received);
        assert_eq!(receiver.received_dscp, Some(8));
        assert_eq!(
            receiver.received_dscp_counts.get(&8),
            Some(&receiver.received)
        );
    }
}

#[test]
fn sink_detects_dscp_bleaching_and_records_v2_fields_in_events_and_summary() {
    let dir = TempDir::new().expect("tempdir");
    let event_log_path = dir.path().join("v2-bleached-events.jsonl");
    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_bg = Arc::clone(&sink_stop);
    let log_clone = event_log_path.clone();
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_sock,
            SinkOptions {
                bind: sink_addr,
                duration: None,
                expect_interval: Some(Duration::from_millis(5)),
                expect_bytes: Some(41),
                expect_stamped: true,
                long_gap_multiplier: 2.0,
                max_long_gap_pct: 100.0,
                max_loss_pct: 100.0,
                event_log_path: Some(log_clone),
                multi_session: false,
            },
            sink_stop_bg,
        )
    });

    // Send v2 packets claiming intended_dscp = 8 (CS1) over a CS0 (0x00) socket
    // to simulate in-path ISP DSCP bleaching (CS1 -> CS0).
    let (tx, applied_tos) =
        create_tx_socket("127.0.0.1:0".parse().unwrap(), Dscp::CS0, None).expect("tx");
    assert_eq!(applied_tos, 0x00);

    let sid: u64 = 1_796_700_000_000_000_001;
    let interval_us: u32 = 5_000;
    let intended_dscp: u8 = Dscp::CS1.codepoint();
    let mut pkt = [0u8; 41];

    // seq 0, seq 1
    assert!(encode_stamped_v2(
        &mut pkt,
        0,
        0,
        sid,
        interval_us,
        intended_dscp
    ));
    tx.send_to(&pkt, sink_addr).unwrap();
    thread::sleep(Duration::from_millis(2));

    assert!(encode_stamped_v2(
        &mut pkt,
        1,
        5_000_000,
        sid,
        interval_us,
        intended_dscp
    ));
    tx.send_to(&pkt, sink_addr).unwrap();
    thread::sleep(Duration::from_millis(2));

    // Skip seq 2, 3 -> send seq 4 (MissingSeq)
    assert!(encode_stamped_v2(
        &mut pkt,
        4,
        20_000_000,
        sid,
        interval_us,
        intended_dscp
    ));
    tx.send_to(&pkt, sink_addr).unwrap();
    thread::sleep(Duration::from_millis(2));

    // Late seq 2 (LateRecovery)
    assert!(encode_stamped_v2(
        &mut pkt,
        2,
        10_000_000,
        sid,
        interval_us,
        intended_dscp
    ));
    tx.send_to(&pkt, sink_addr).unwrap();

    // Pause 30ms -> burst seq 5..=8 (RxLongGap + RxBurst)
    thread::sleep(Duration::from_millis(30));
    for s in 5..=8u64 {
        assert!(encode_stamped_v2(
            &mut pkt,
            s,
            s * 5_000_000,
            sid,
            interval_us,
            intended_dscp
        ));
        tx.send_to(&pkt, sink_addr).unwrap();
    }

    thread::sleep(Duration::from_millis(40));
    sink_stop.store(true, Ordering::Relaxed);
    let summary = sink_handle.join().expect("join").expect("sink");

    assert!(summary.passed, "bleaching is telemetry, not a sink failure");
    assert_eq!(summary.received, 8);
    assert_eq!(summary.v2_packets, 8);
    assert_eq!(summary.wire_session_id, Some(sid));
    assert_eq!(summary.wire_interval_us, Some(interval_us));
    assert_eq!(summary.intended_dscp, Some(intended_dscp));

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        assert!(summary.recv_tos_enabled);
        assert_eq!(summary.received_tos_packets, 8);
        assert_eq!(summary.received_dscp, Some(0));
        assert_eq!(summary.dscp_mismatches, 8);
        assert_eq!(summary.received_dscp_counts.get(&0), Some(&8));
    }

    let raw = fs::read_to_string(&event_log_path).expect("read event log");
    let lines: Vec<serde_json::Value> = raw
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid jsonl"))
        .collect();
    assert_eq!(lines.len() as u64, summary.event_log_entries.unwrap() + 1);

    for kind in ["missing_seq", "late_recovery", "rx_long_gap", "rx_burst"] {
        let ev = lines
            .iter()
            .find(|v| v["event"].as_str() == Some(kind))
            .unwrap_or_else(|| panic!("expected {kind} event"));
        assert_eq!(ev["wire_session_id"].as_u64(), Some(sid));
        assert_eq!(ev["wire_interval_us"].as_u64(), Some(interval_us as u64));
        assert_eq!(ev["intended_dscp"].as_u64(), Some(intended_dscp as u64));
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            assert_eq!(ev["received_dscp"].as_u64(), Some(0));
            assert_eq!(ev["received_tos"].as_u64(), Some(0));
        }
    }

    let summary_line = &lines.last().unwrap()["summary"];
    assert_eq!(summary_line["wire_session_id"].as_u64(), Some(sid));
    assert_eq!(
        summary_line["wire_interval_us"].as_u64(),
        Some(interval_us as u64)
    );
    assert_eq!(
        summary_line["intended_dscp"].as_u64(),
        Some(intended_dscp as u64)
    );
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        assert_eq!(summary_line["received_dscp"].as_u64(), Some(0));
        assert_eq!(summary_line["dscp_mismatches"].as_u64(), Some(8));
        assert_eq!(summary_line["received_dscp_counts"]["0"].as_u64(), Some(8));
    }
}

#[test]
fn sink_tracks_mixed_dscp_counts_and_ipv6_tclass() {
    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_bg = Arc::clone(&sink_stop);
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_sock,
            SinkOptions {
                bind: sink_addr,
                expect_bytes: Some(41),
                expect_stamped: true,
                max_long_gap_pct: 100.0,
                max_loss_pct: 0.0,
                ..Default::default()
            },
            sink_stop_bg,
        )
    });

    let (tx_cs1, _) =
        create_tx_socket("127.0.0.1:0".parse().unwrap(), Dscp::CS1, None).expect("tx cs1");
    let (tx_cs0, _) =
        create_tx_socket("127.0.0.1:0".parse().unwrap(), Dscp::CS0, None).expect("tx cs0");
    let (tx_le, _) =
        create_tx_socket("127.0.0.1:0".parse().unwrap(), Dscp::LE, None).expect("tx le");

    let sid = 999_888_777u64;
    let mut pkt = [0u8; 41];
    let mut seq = 0u64;

    // 5 matching CS1 packets
    for _ in 0..5 {
        encode_stamped_v2(&mut pkt, seq, seq * 2_500_000, sid, 2_500, 8);
        tx_cs1.send_to(&pkt, sink_addr).unwrap();
        seq += 1;
    }
    // 3 bleached packets (intended CS1=8, sent as CS0=0)
    for _ in 0..3 {
        encode_stamped_v2(&mut pkt, seq, seq * 2_500_000, sid, 2_500, 8);
        tx_cs0.send_to(&pkt, sink_addr).unwrap();
        seq += 1;
    }
    // 2 matching LE packets
    for _ in 0..2 {
        encode_stamped_v2(&mut pkt, seq, seq * 2_500_000, sid, 2_500, 1);
        tx_le.send_to(&pkt, sink_addr).unwrap();
        seq += 1;
    }

    thread::sleep(Duration::from_millis(40));
    sink_stop.store(true, Ordering::Relaxed);
    let summary = sink_handle.join().expect("join").expect("sink");

    assert_eq!(summary.received, 10);
    assert_eq!(summary.v2_packets, 10);
    assert_eq!(summary.intended_dscp, Some(1));
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        assert_eq!(summary.received_dscp, Some(1));
        assert_eq!(summary.dscp_mismatches, 3);
        assert_eq!(summary.received_dscp_counts.get(&8), Some(&5));
        assert_eq!(summary.received_dscp_counts.get(&0), Some(&3));
        assert_eq!(summary.received_dscp_counts.get(&1), Some(&2));
    }

    // Also verify IPv6 loopback pacer -> sink carries v2 + IPV6_RECVTCLASS when available.
    let v6_bind: SocketAddr = "[::1]:0".parse().unwrap();
    if let Ok((v6_sock, v6_addr)) = bind_sink_socket(v6_bind) {
        let v6_overrides = ConfigOverrides {
            target: Some(v6_addr.to_string()),
            bind: Some("[::1]:0".to_string()),
            interval: Some("2.5ms".to_string()),
            payload_bytes: Some(41),
            payload_mode: Some(PayloadMode::Stamped),
            duration: Some("200ms".to_string()),
            dscp: Some("cs1".to_string()),
            report_interval: Some("0s".to_string()),
            ..Default::default()
        };
        let v6_cfg =
            resolve_and_validate(RawConfig::default(), None, &v6_overrides).expect("v6 validate");
        let v6_stop = Arc::new(AtomicBool::new(false));
        let v6_stop_bg = Arc::clone(&v6_stop);
        let v6_handle = thread::spawn(move || {
            run_sink_on_socket(
                v6_sock,
                SinkOptions {
                    bind: v6_addr,
                    expect_bytes: Some(41),
                    expect_stamped: true,
                    max_long_gap_pct: 100.0,
                    max_loss_pct: 0.0,
                    ..Default::default()
                },
                v6_stop_bg,
            )
        });
        let v6_sender = run_pacer(v6_cfg, Arc::new(AtomicBool::new(false)), false).expect("v6 tx");
        thread::sleep(Duration::from_millis(40));
        v6_stop.store(true, Ordering::Relaxed);
        let v6_rx = v6_handle.join().expect("v6 join").expect("v6 rx");

        assert!(v6_rx.received >= 10);
        assert_eq!(v6_rx.v2_packets, v6_rx.received);
        assert_eq!(v6_rx.wire_session_id, Some(v6_sender.session_id));
        assert_eq!(v6_rx.intended_dscp, Some(8));
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            assert!(v6_rx.recv_tos_enabled);
            assert_eq!(v6_rx.received_dscp, Some(8));
            assert_eq!(v6_rx.dscp_mismatches, 0);
        }
    }
}

#[test]
fn selftest_json_exposes_v2_wire_and_dscp_fields() {
    let bin = env!("CARGO_BIN_EXE_sprinkler");
    let out = Command::new(bin)
        .args(["selftest", "--duration", "1s", "--json"])
        .output()
        .expect("run selftest");
    assert!(
        out.status.success(),
        "selftest failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let json: serde_json::Value = serde_json::from_slice(&out.stdout).expect("valid json");
    let sender_sid = json["sender"]["session_id"].as_u64().expect("session_id");
    let recv = &json["receiver"];
    let received = recv["received"].as_u64().expect("received");

    assert!(received > 100);
    assert_eq!(recv["v2_packets"].as_u64(), Some(received));
    assert_eq!(recv["wire_session_id"].as_u64(), Some(sender_sid));
    assert_eq!(recv["wire_interval_us"].as_u64(), Some(2_500));
    assert_eq!(recv["intended_dscp"].as_u64(), Some(8));
    assert_eq!(recv["dscp_mismatches"].as_u64(), Some(0));

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        assert_eq!(recv["recv_tos_enabled"].as_bool(), Some(true));
        assert_eq!(recv["received_tos_packets"].as_u64(), Some(received));
        assert_eq!(recv["received_dscp"].as_u64(), Some(8));
        assert_eq!(recv["received_dscp_counts"]["8"].as_u64(), Some(received));
    }
}

#[test]
fn v2_multi_session_missing_seq0_resets_cleanly_over_udp() {
    let dir = TempDir::new().expect("tempdir");
    let event_log_path = dir.path().join("v2-session-boundary.jsonl");
    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_bg = Arc::clone(&sink_stop);
    let log_clone = event_log_path.clone();
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_sock,
            SinkOptions {
                bind: sink_addr,
                duration: None,
                expect_interval: Some(Duration::from_millis(2)),
                expect_bytes: Some(41),
                expect_stamped: true,
                long_gap_multiplier: 2.0,
                max_long_gap_pct: 100.0,
                max_loss_pct: 0.0,
                event_log_path: Some(log_clone),
                multi_session: true,
            },
            sink_stop_bg,
        )
    });

    // Adversarial repro: same UDP sender switches from session 101 (seq 0..=63, CS1)
    // to session 202 (seq 1..=5, CS0, omitting seq 0) ~3 ms apart.
    let (tx_cs1, _) =
        create_tx_socket("127.0.0.1:0".parse().unwrap(), Dscp::CS1, None).expect("tx cs1");
    let (tx_cs0, _) =
        create_tx_socket("127.0.0.1:0".parse().unwrap(), Dscp::CS0, None).expect("tx cs0");
    let mut pkt = [0u8; 41];

    for seq in 0..=63u64 {
        assert!(encode_stamped_v2(
            &mut pkt,
            seq,
            seq * 1_667_000,
            101,
            1_667,
            Dscp::CS1.codepoint()
        ));
        tx_cs1.send_to(&pkt, sink_addr).unwrap();
    }

    thread::sleep(Duration::from_millis(3));

    for seq in 1..=5u64 {
        assert!(encode_stamped_v2(
            &mut pkt,
            seq,
            seq * 2_500_000,
            202,
            2_500,
            Dscp::CS0.codepoint()
        ));
        tx_cs0.send_to(&pkt, sink_addr).unwrap();
    }

    thread::sleep(Duration::from_millis(50));
    sink_stop.store(true, Ordering::Relaxed);
    let summary = sink_handle.join().expect("join").expect("sink");

    assert!(summary.passed, "sink failed: {:?}", summary.failures);
    assert_eq!(summary.received, 69);
    assert_eq!(summary.v2_packets, 69);
    assert_eq!(summary.missing, 0);
    assert_eq!(summary.out_of_order, 0);
    assert_eq!(summary.session_resets, 1);
    assert_eq!(summary.stale_session_packets, 0);
    assert_eq!(summary.wire_session_id, Some(202));
    assert_eq!(summary.wire_interval_us, Some(2_500));
    assert_eq!(summary.intended_dscp, Some(0));

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        assert_eq!(summary.dscp_mismatches, 0);
        assert_eq!(summary.received_dscp_counts.get(&8), Some(&64));
        assert_eq!(summary.received_dscp_counts.get(&0), Some(&5));
    }

    let raw = fs::read_to_string(&event_log_path).expect("read event log");
    let lines: Vec<serde_json::Value> = raw
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid jsonl"))
        .collect();
    let reset_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("session_reset"))
        .expect("expected session_reset event");
    assert_eq!(reset_ev["seq"].as_u64(), Some(1));
    assert_eq!(reset_ev["from_seq"].as_u64(), Some(63));
    assert_eq!(reset_ev["wire_session_id"].as_u64(), Some(202));
}

#[test]
fn v2_multi_session_delayed_previous_session_straggler_does_not_corrupt_active_session() {
    let dir = TempDir::new().expect("tempdir");
    let event_log_path = dir.path().join("v2-stale-straggler.jsonl");
    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_bg = Arc::clone(&sink_stop);
    let log_clone = event_log_path.clone();
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_sock,
            SinkOptions {
                bind: sink_addr,
                duration: None,
                expect_interval: Some(Duration::from_millis(2)),
                expect_bytes: Some(41),
                expect_stamped: true,
                long_gap_multiplier: 2.0,
                max_long_gap_pct: 100.0,
                max_loss_pct: 0.0,
                event_log_path: Some(log_clone),
                multi_session: true,
            },
            sink_stop_bg,
        )
    });

    let (tx, _) = create_tx_socket("127.0.0.1:0".parse().unwrap(), Dscp::CS1, None).expect("tx");
    let mut pkt = [0u8; 41];

    // Session 101: seq 0..=10
    for seq in 0..=10u64 {
        assert!(encode_stamped_v2(
            &mut pkt,
            seq,
            seq * 2_000_000,
            101,
            2_000,
            Dscp::CS1.codepoint()
        ));
        tx.send_to(&pkt, sink_addr).unwrap();
    }

    // Session 202 starts at seq 1..=5 (omitting seq 0)
    for seq in 1..=5u64 {
        assert!(encode_stamped_v2(
            &mut pkt,
            seq,
            seq * 2_500_000,
            202,
            2_500,
            Dscp::CS1.codepoint()
        ));
        tx.send_to(&pkt, sink_addr).unwrap();
    }

    // Delayed straggler from retired session 101 arrives mid-session 202
    assert!(encode_stamped_v2(
        &mut pkt,
        9,
        9 * 2_000_000,
        101,
        2_000,
        Dscp::CS1.codepoint()
    ));
    tx.send_to(&pkt, sink_addr).unwrap();

    // Session 202 continues cleanly at seq 6..=8
    for seq in 6..=8u64 {
        assert!(encode_stamped_v2(
            &mut pkt,
            seq,
            seq * 2_500_000,
            202,
            2_500,
            Dscp::CS1.codepoint()
        ));
        tx.send_to(&pkt, sink_addr).unwrap();
    }

    thread::sleep(Duration::from_millis(50));
    sink_stop.store(true, Ordering::Relaxed);
    let summary = sink_handle.join().expect("join").expect("sink");

    assert!(summary.passed, "sink failed: {:?}", summary.failures);
    assert_eq!(summary.received, 20);
    assert_eq!(summary.missing, 0);
    assert_eq!(summary.out_of_order, 0);
    assert_eq!(summary.session_resets, 1);
    assert_eq!(summary.stale_session_packets, 1);
    assert_eq!(summary.wire_session_id, Some(202));
    assert_eq!(summary.wire_interval_us, Some(2_500));

    let raw = fs::read_to_string(&event_log_path).expect("read event log");
    let lines: Vec<serde_json::Value> = raw
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid jsonl"))
        .collect();
    let stale_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("stale_session_packet"))
        .expect("expected stale_session_packet event");
    assert_eq!(stale_ev["wire_session_id"].as_u64(), Some(101));
    assert_eq!(stale_ev["seq"].as_u64(), Some(9));
    assert_eq!(stale_ev["recovered_missing"].as_bool(), Some(false));
}

#[test]
fn v2_multi_session_delayed_boundary_packet_reconciles_closing_loss() {
    let dir = TempDir::new().expect("tempdir");
    let event_log_path = dir.path().join("v2-closing-recovery.jsonl");
    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_bg = Arc::clone(&sink_stop);
    let log_clone = event_log_path.clone();
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_sock,
            SinkOptions {
                bind: sink_addr,
                duration: None,
                expect_interval: Some(Duration::from_millis(4)),
                expect_bytes: Some(41),
                expect_stamped: true,
                long_gap_multiplier: 2.0,
                max_long_gap_pct: 100.0,
                max_loss_pct: 0.0,
                event_log_path: Some(log_clone),
                multi_session: true,
            },
            sink_stop_bg,
        )
    });

    let (tx, _) = create_tx_socket("127.0.0.1:0".parse().unwrap(), Dscp::CS1, None).expect("tx");
    let mut pkt = [0u8; 41];
    let interval_us: u32 = 4_000;
    let dscp = Dscp::CS1.codepoint();

    // Arrival order: A0, A2, B0, A1, B1 (~4 ms apart)
    let packets: [(u64, u64, u64); 5] = [
        (101, 0, 0),
        (101, 2, 8_000_000),
        (202, 0, 0),
        (101, 1, 4_000_000),
        (202, 1, 4_000_000),
    ];
    for (idx, (sid, seq, tx_ns)) in packets.iter().enumerate() {
        if idx > 0 {
            thread::sleep(Duration::from_millis(4));
        }
        assert!(encode_stamped_v2(
            &mut pkt,
            *seq,
            *tx_ns,
            *sid,
            interval_us,
            dscp
        ));
        tx.send_to(&pkt, sink_addr).unwrap();
    }

    thread::sleep(Duration::from_millis(50));
    sink_stop.store(true, Ordering::Relaxed);
    let summary = sink_handle.join().expect("join").expect("sink");

    assert!(summary.passed, "sink failed: {:?}", summary.failures);
    assert_eq!(summary.received, 5);
    assert_eq!(summary.missing, 0);
    assert_eq!(summary.loss_pct, 0.0);
    assert_eq!(summary.session_resets, 1);
    assert_eq!(summary.stale_session_packets, 1);
    assert_eq!(summary.out_of_order, 0);
    assert_eq!(summary.wire_session_id, Some(202));

    let raw = fs::read_to_string(&event_log_path).expect("read event log");
    let lines: Vec<serde_json::Value> = raw
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid jsonl"))
        .collect();
    let stale_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("stale_session_packet"))
        .expect("expected stale_session_packet event");
    assert_eq!(stale_ev["wire_session_id"].as_u64(), Some(101));
    assert_eq!(stale_ev["seq"].as_u64(), Some(1));
    assert_eq!(stale_ev["recovered_missing"].as_bool(), Some(true));

    // Verify tools/correlate.py reconciles closing-session recovery so missing_seq is not ConfirmedSendLoss.
    let tx_log_path = dir.path().join("v2-closing-recovery-tx.jsonl");
    let base_ns: u64 = 1_765_300_000_000_000_000;
    let tx_lines = [
        format!(
            r#"{{"seq":0,"session_id":101,"scheduled_unix_ns":{},"actual_unix_ns":{},"send_late_us":10}}"#,
            base_ns,
            base_ns + 10_000
        ),
        format!(
            r#"{{"seq":1,"session_id":101,"scheduled_unix_ns":{},"actual_unix_ns":{},"send_late_us":10}}"#,
            base_ns + 4_000_000,
            base_ns + 4_010_000
        ),
        format!(
            r#"{{"seq":2,"session_id":101,"scheduled_unix_ns":{},"actual_unix_ns":{},"send_late_us":10}}"#,
            base_ns + 8_000_000,
            base_ns + 8_010_000
        ),
        format!(
            r#"{{"seq":0,"session_id":202,"scheduled_unix_ns":{},"actual_unix_ns":{},"send_late_us":10}}"#,
            base_ns + 12_000_000,
            base_ns + 12_010_000
        ),
        format!(
            r#"{{"seq":1,"session_id":202,"scheduled_unix_ns":{},"actual_unix_ns":{},"send_late_us":10}}"#,
            base_ns + 16_000_000,
            base_ns + 16_010_000
        ),
        r#"{"summary":{"interval_us":4000.0,"packets_sent":5}}"#.to_string(),
    ];
    fs::write(&tx_log_path, tx_lines.join("\n") + "\n").expect("write tx log");

    let correlate_py = format!("{}/../../tools/correlate.py", env!("CARGO_MANIFEST_DIR"));
    let corr_out = Command::new("python3")
        .args([
            &correlate_py,
            "--tx-log",
            tx_log_path.to_str().unwrap(),
            "--rx-log",
            event_log_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run correlate.py");
    assert!(
        corr_out.status.success(),
        "correlate.py failed: {}",
        String::from_utf8_lossy(&corr_out.stderr)
    );
    let corr: serde_json::Value =
        serde_json::from_slice(&corr_out.stdout).expect("parse correlate json");
    assert_eq!(corr["stale_session_packets"].as_u64(), Some(1));
    assert_eq!(
        corr["attribution_counts"]["ConfirmedSendLoss"].as_u64(),
        Some(0)
    );
    assert_eq!(
        corr["confirmed_sent_unrecovered_missing_pkts"].as_u64(),
        Some(0)
    );
    assert_eq!(
        corr["unknown_send_unrecovered_missing_pkts"].as_u64(),
        Some(0)
    );

    // Also verify duplicate A1 after reconciliation leaves missing == 0 and logs recovered_missing == false.
    let dup_log_path = dir.path().join("v2-closing-recovery-dup.jsonl");
    let (dup_sock, dup_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind dup sink");
    let dup_stop = Arc::new(AtomicBool::new(false));
    let dup_stop_bg = Arc::clone(&dup_stop);
    let dup_log_clone = dup_log_path.clone();
    let dup_handle = thread::spawn(move || {
        run_sink_on_socket(
            dup_sock,
            SinkOptions {
                bind: dup_addr,
                duration: None,
                expect_interval: Some(Duration::from_millis(4)),
                expect_bytes: Some(41),
                expect_stamped: true,
                long_gap_multiplier: 2.0,
                max_long_gap_pct: 100.0,
                max_loss_pct: 0.0,
                event_log_path: Some(dup_log_clone),
                multi_session: true,
            },
            dup_stop_bg,
        )
    });

    let dup_packets: [(u64, u64, u64); 6] = [
        (101, 0, 0),
        (101, 2, 8_000_000),
        (202, 0, 0),
        (101, 1, 4_000_000),
        (202, 1, 4_000_000),
        (101, 1, 4_000_000),
    ];
    for (idx, (sid, seq, tx_ns)) in dup_packets.iter().enumerate() {
        if idx > 0 {
            thread::sleep(Duration::from_millis(4));
        }
        assert!(encode_stamped_v2(
            &mut pkt,
            *seq,
            *tx_ns,
            *sid,
            interval_us,
            dscp
        ));
        tx.send_to(&pkt, dup_addr).unwrap();
    }

    thread::sleep(Duration::from_millis(50));
    dup_stop.store(true, Ordering::Relaxed);
    let dup_summary = dup_handle.join().expect("dup join").expect("dup sink");

    assert!(
        dup_summary.passed,
        "dup sink failed: {:?}",
        dup_summary.failures
    );
    assert_eq!(dup_summary.received, 6);
    assert_eq!(dup_summary.missing, 0);
    assert_eq!(dup_summary.loss_pct, 0.0);
    assert_eq!(dup_summary.session_resets, 1);
    assert_eq!(dup_summary.stale_session_packets, 2);
    assert_eq!(dup_summary.out_of_order, 0);
    assert_eq!(dup_summary.wire_session_id, Some(202));

    let dup_raw = fs::read_to_string(&dup_log_path).expect("read dup event log");
    let dup_lines: Vec<serde_json::Value> = dup_raw
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid dup jsonl"))
        .collect();
    let stale_evs: Vec<&serde_json::Value> = dup_lines
        .iter()
        .filter(|v| v["event"].as_str() == Some("stale_session_packet"))
        .collect();
    assert_eq!(stale_evs.len(), 2);
    assert_eq!(stale_evs[0]["wire_session_id"].as_u64(), Some(101));
    assert_eq!(stale_evs[0]["seq"].as_u64(), Some(1));
    assert_eq!(stale_evs[0]["recovered_missing"].as_bool(), Some(true));
    assert_eq!(stale_evs[1]["wire_session_id"].as_u64(), Some(101));
    assert_eq!(stale_evs[1]["seq"].as_u64(), Some(1));
    assert_eq!(stale_evs[1]["recovered_missing"].as_bool(), Some(false));
}

#[test]
fn v1_fallback_multi_session_resets_cleanly_over_udp() {
    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_bg = Arc::clone(&sink_stop);
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_sock,
            SinkOptions {
                bind: sink_addr,
                duration: None,
                expect_interval: None,
                expect_bytes: Some(20),
                expect_stamped: true,
                long_gap_multiplier: 2.0,
                max_long_gap_pct: 100.0,
                max_loss_pct: 0.0,
                event_log_path: None,
                multi_session: true,
            },
            sink_stop_bg,
        )
    });

    let (tx, _) = create_tx_socket("127.0.0.1:0".parse().unwrap(), Dscp::CS0, None).expect("tx");
    let mut pkt = [0u8; 20];

    // v1 session 1: seq 0..=64 (hi >= 64)
    for seq in 0..=64u64 {
        assert!(encode_stamped(&mut pkt, seq, seq * 1_000_000));
        tx.send_to(&pkt, sink_addr).unwrap();
    }
    // v1 session 2: seq 0..=4 -> resets via legacy v1 heuristic
    for seq in 0..=4u64 {
        assert!(encode_stamped(&mut pkt, seq, seq * 1_000_000));
        tx.send_to(&pkt, sink_addr).unwrap();
    }

    thread::sleep(Duration::from_millis(50));
    sink_stop.store(true, Ordering::Relaxed);
    let summary = sink_handle.join().expect("join").expect("sink");

    assert!(summary.passed, "sink failed: {:?}", summary.failures);
    assert_eq!(summary.received, 70);
    assert_eq!(summary.v2_packets, 0);
    assert_eq!(summary.missing, 0);
    assert_eq!(summary.out_of_order, 0);
    assert_eq!(summary.session_resets, 1);
    assert_eq!(summary.stale_session_packets, 0);
    assert_eq!(summary.wire_session_id, None);
}

#[test]
fn v2_multi_session_257_delayed_boundary_packets_exposes_overflow_and_correlator_reconciles() {
    let dir = TempDir::new().expect("tempdir");
    let event_log_path = dir.path().join("v2-closing-overflow.jsonl");
    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_bg = Arc::clone(&sink_stop);
    let log_clone = event_log_path.clone();
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_sock,
            SinkOptions {
                bind: sink_addr,
                duration: None,
                expect_interval: Some(Duration::from_millis(4)),
                expect_bytes: Some(41),
                expect_stamped: true,
                long_gap_multiplier: 2.0,
                max_long_gap_pct: 100.0,
                max_loss_pct: 100.0,
                event_log_path: Some(log_clone),
                multi_session: true,
            },
            sink_stop_bg,
        )
    });

    let (tx, _) = create_tx_socket("127.0.0.1:0".parse().unwrap(), Dscp::CS1, None).expect("tx");
    let mut pkt = [0u8; 41];
    let interval_us: u32 = 4_000;
    let dscp = Dscp::CS1.codepoint();

    // Send A0, A258, B0 -> 257 missing entries transferred across session switch, overflowing
    // the 256-entry ClosingMissingLedger by 1 (seq 257).
    for (sid, seq, tx_ns) in [
        (101u64, 0u64, 0u64),
        (101, 258, 258 * 4_000_000),
        (202, 0, 0),
    ] {
        assert!(encode_stamped_v2(
            &mut pkt,
            seq,
            tx_ns,
            sid,
            interval_us,
            dscp
        ));
        tx.send_to(&pkt, sink_addr).unwrap();
        thread::sleep(Duration::from_millis(2));
    }

    // Send delayed A1..=A257 after the session switch (pacing slightly so loopback stays lossless).
    for seq in 1u64..=257 {
        assert!(encode_stamped_v2(
            &mut pkt,
            seq,
            seq * 4_000_000,
            101,
            interval_us,
            dscp
        ));
        tx.send_to(&pkt, sink_addr).unwrap();
        if seq % 16 == 0 {
            thread::sleep(Duration::from_micros(200));
        }
    }

    thread::sleep(Duration::from_millis(2));

    // Send B1 to continue session 202.
    assert!(encode_stamped_v2(
        &mut pkt,
        1,
        4_000_000,
        202,
        interval_us,
        dscp
    ));
    tx.send_to(&pkt, sink_addr).unwrap();

    thread::sleep(Duration::from_millis(60));
    sink_stop.store(true, Ordering::Relaxed);
    let summary = sink_handle.join().expect("join").expect("sink");

    assert!(summary.passed, "sink failed: {:?}", summary.failures);
    assert_eq!(summary.received, 261);
    assert_eq!(summary.session_resets, 1);
    assert_eq!(summary.stale_session_packets, 257);
    assert_eq!(summary.missing, 1);
    assert_eq!(summary.closing_ledger_overflow, 1);
    assert_eq!(summary.missing_window_overflow, 0);
    assert!(summary.loss_accounting_provisional);
    assert_eq!(summary.out_of_order, 0);
    assert_eq!(summary.wire_session_id, Some(202));

    let human = summary.format_human();
    assert!(
        human.contains("[provisional: missing_window_overflow=0, closing_ledger_overflow=1]"),
        "expected provisional note in format_human: {human}"
    );
    let pretty = format_sink_summary_pretty(&summary);
    assert!(
        pretty.contains("[provisional]")
            && pretty.contains("missing_window_overflow=0")
            && pretty.contains("closing_ledger_overflow=1"),
        "expected provisional note in format_sink_summary_pretty: {pretty}"
    );

    let raw = fs::read_to_string(&event_log_path).expect("read event log");
    let lines: Vec<serde_json::Value> = raw
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid jsonl"))
        .collect();
    assert_eq!(lines.len() as u64, summary.event_log_entries.unwrap() + 1);

    let stale_evs: Vec<&serde_json::Value> = lines
        .iter()
        .filter(|v| v["event"].as_str() == Some("stale_session_packet"))
        .collect();
    assert_eq!(stale_evs.len(), 257);
    let recovered_count = stale_evs
        .iter()
        .filter(|v| v["recovered_missing"].as_bool() == Some(true))
        .count();
    let unrecovered_count = stale_evs
        .iter()
        .filter(|v| v["recovered_missing"].as_bool() == Some(false))
        .count();
    assert_eq!(recovered_count, 256);
    assert_eq!(unrecovered_count, 1);

    let summary_line = &lines.last().unwrap()["summary"];
    assert_eq!(summary_line["closing_ledger_overflow"].as_u64(), Some(1));
    assert_eq!(summary_line["missing_window_overflow"].as_u64(), Some(0));
    assert_eq!(
        summary_line["loss_accounting_provisional"].as_bool(),
        Some(true)
    );

    // Verify tools/correlate.py reconciles all 257 delayed boundary packets on the real UDP log
    // (including A257 whose live recovered_missing=false due to the 256-entry cap) in BOTH
    // legacy UTC mode and sequence-matched mode.
    let correlate_py = format!("{}/../../tools/correlate.py", env!("CARGO_MANIFEST_DIR"));
    let utc_out = Command::new("python3")
        .args([
            &correlate_py,
            "--event-log",
            event_log_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run correlate.py utc mode");
    assert!(
        utc_out.status.success(),
        "correlate.py utc mode failed: {}",
        String::from_utf8_lossy(&utc_out.stderr)
    );
    let utc_corr: serde_json::Value =
        serde_json::from_slice(&utc_out.stdout).expect("parse utc correlate json");
    assert_eq!(utc_corr["mode"].as_str(), Some("utc_association"));
    assert_eq!(utc_corr["rx_unrecovered_missing_pkts"].as_u64(), Some(0));
    assert_eq!(utc_corr["unrecovered_missing_pkts"].as_u64(), Some(0));
    assert_eq!(
        utc_corr["confirmed_sent_unrecovered_missing_pkts"].as_u64(),
        Some(0)
    );
    assert_eq!(
        utc_corr["unknown_send_unrecovered_missing_pkts"].as_u64(),
        Some(0)
    );
    assert_eq!(utc_corr["reconciled_missing_pkts"].as_u64(), Some(257));
    assert_eq!(
        utc_corr["live_ledger_overflow_detected"].as_bool(),
        Some(true)
    );

    // Sequence-matched mode with a matching 261-packet TX log.
    let tx_log_path = dir.path().join("v2-closing-overflow-tx.jsonl");
    let base_ns: u64 = 1_765_300_000_000_000_000;
    let mut tx_lines: Vec<String> = Vec::with_capacity(262);
    for seq in 0u64..=258 {
        let sched = base_ns + seq * 4_000_000;
        tx_lines.push(format!(
            r#"{{"seq":{seq},"session_id":101,"scheduled_unix_ns":{sched},"actual_unix_ns":{},"send_late_us":10}}"#,
            sched + 10_000
        ));
    }
    for seq in 0u64..=1 {
        let sched = base_ns + (259 + seq) * 4_000_000;
        tx_lines.push(format!(
            r#"{{"seq":{seq},"session_id":202,"scheduled_unix_ns":{sched},"actual_unix_ns":{},"send_late_us":10}}"#,
            sched + 10_000
        ));
    }
    tx_lines.push(r#"{"summary":{"interval_us":4000.0,"packets_sent":261}}"#.to_string());
    fs::write(&tx_log_path, tx_lines.join("\n") + "\n").expect("write tx log");

    let seq_out = Command::new("python3")
        .args([
            &correlate_py,
            "--tx-log",
            tx_log_path.to_str().unwrap(),
            "--rx-log",
            event_log_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run correlate.py seq mode");
    assert!(
        seq_out.status.success(),
        "correlate.py seq mode failed: {}",
        String::from_utf8_lossy(&seq_out.stderr)
    );
    let seq_corr: serde_json::Value =
        serde_json::from_slice(&seq_out.stdout).expect("parse seq correlate json");
    assert_eq!(seq_corr["reconciled_missing_pkts"].as_u64(), Some(257));
    assert_eq!(seq_corr["unrecovered_missing_pkts"].as_u64(), Some(0));
    assert_eq!(
        seq_corr["confirmed_sent_unrecovered_missing_pkts"].as_u64(),
        Some(0)
    );
    assert_eq!(
        seq_corr["unknown_send_unrecovered_missing_pkts"].as_u64(),
        Some(0)
    );
    assert_eq!(
        seq_corr["live_ledger_overflow_detected"].as_bool(),
        Some(true)
    );
    assert_eq!(
        seq_corr["attribution_counts"]["ConfirmedSendLoss"].as_u64(),
        Some(0)
    );
    assert_eq!(
        seq_corr["attribution_counts"]["RecoveredReorder"].as_u64(),
        Some(1)
    );
}

#[test]
fn v2_delayed_duplicate_packet_never_becomes_verified_path_hold() {
    let dir = TempDir::new().expect("tempdir");
    let event_log_path = dir.path().join("v2-delayed-dup-rx.jsonl");
    let tx_log_path = dir.path().join("v2-delayed-dup-tx.jsonl");
    let stalls_path = dir.path().join("v2-delayed-dup-stalls.jsonl");

    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_bg = Arc::clone(&sink_stop);
    let log_clone = event_log_path.clone();
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_sock,
            SinkOptions {
                bind: sink_addr,
                duration: None,
                expect_interval: Some(Duration::from_micros(2_500)),
                expect_bytes: Some(41),
                expect_stamped: true,
                long_gap_multiplier: 2.0,
                max_long_gap_pct: 100.0,
                max_loss_pct: 100.0,
                event_log_path: Some(log_clone),
                multi_session: false,
            },
            sink_stop_bg,
        )
    });

    // Give the sink thread time to enter recvmsg so dequeue delay stays low.
    thread::sleep(Duration::from_millis(15));

    let (tx, _) = create_tx_socket("127.0.0.1:0".parse().unwrap(), Dscp::CS1, None).expect("tx");
    let mut pkt = [0u8; 41];
    let sid: u64 = 1_796_710_000_000_000_001;
    let interval_us: u32 = 2_500;
    let dscp = Dscp::CS1.codepoint();

    // Exact localhost repro: seq 0, seq 1 (~2.5 ms apart), then duplicate seq 1 (~50 ms later).
    assert!(encode_stamped_v2(&mut pkt, 0, 0, sid, interval_us, dscp));
    tx.send_to(&pkt, sink_addr).unwrap();
    thread::sleep(Duration::from_micros(2_500));

    assert!(encode_stamped_v2(
        &mut pkt,
        1,
        2_500_000,
        sid,
        interval_us,
        dscp
    ));
    tx.send_to(&pkt, sink_addr).unwrap();

    thread::sleep(Duration::from_millis(50));
    assert!(encode_stamped_v2(
        &mut pkt,
        1,
        2_500_000,
        sid,
        interval_us,
        dscp
    ));
    tx.send_to(&pkt, sink_addr).unwrap();

    thread::sleep(Duration::from_millis(40));
    sink_stop.store(true, Ordering::Relaxed);
    let summary = sink_handle.join().expect("join").expect("sink");

    assert_eq!(summary.received, 3);
    assert_eq!(summary.missing, 0);
    assert_eq!(summary.out_of_order, 1);
    assert_eq!(summary.rx_long_gaps, 0);

    let raw = fs::read_to_string(&event_log_path).expect("read event log");
    let lines: Vec<serde_json::Value> = raw
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid jsonl"))
        .collect();
    let dup_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("late_recovery"))
        .expect("expected late_recovery event for delayed duplicate");
    assert_eq!(dup_ev["seq"].as_u64(), Some(1));
    assert_eq!(dup_ev["prev_seq"].as_u64(), Some(1));
    assert_eq!(dup_ev["prev_wire_session_id"].as_u64(), Some(sid));
    assert_eq!(dup_ev["rx_packet_kind"].as_str(), Some("duplicate"));
    assert_eq!(dup_ev["recovered_missing"].as_bool(), Some(false));
    assert!(
        lines
            .iter()
            .all(|v| v["event"].as_str() != Some("rx_long_gap")),
        "duplicate arrival must not emit spurious rx_long_gap: {lines:?}"
    );

    let dup_unix_ns = dup_ev["unix_ns"].as_u64().expect("dup unix_ns");

    // Matching clean TX log for seq 0 and seq 1 (2.5 ms apart).
    let base_ns: u64 = 1_765_600_000_000_000_000;
    let tx_lines = [
        format!(
            r#"{{"seq":0,"session_id":{sid},"scheduled_unix_ns":{},"actual_unix_ns":{},"send_late_us":15,"payload_bytes":41,"dscp":8}}"#,
            base_ns,
            base_ns + 15_000
        ),
        format!(
            r#"{{"seq":1,"session_id":{sid},"scheduled_unix_ns":{},"actual_unix_ns":{},"send_late_us":15,"payload_bytes":41,"dscp":8}}"#,
            base_ns + 2_500_000,
            base_ns + 2_515_000
        ),
        format!(r#"{{"summary":{{"session_id":{sid},"interval_us":2500.0,"packets_sent":2}}}}"#),
    ];
    fs::write(&tx_log_path, tx_lines.join("\n") + "\n").expect("write tx log");
    fs::write(
        &stalls_path,
        format!(
            r#"{{"start_unix_ns":{},"end_unix_ns":{},"peak_ms":50.0}}"#,
            dup_unix_ns.saturating_sub(1_000_000),
            dup_unix_ns.saturating_add(1_000_000)
        ) + "\n",
    )
    .expect("write stalls");

    let correlate_py = format!("{}/../../tools/correlate.py", env!("CARGO_MANIFEST_DIR"));

    // 1. Sequence-matched mode
    let seq_out = Command::new("python3")
        .args([
            &correlate_py,
            "--tx-log",
            tx_log_path.to_str().unwrap(),
            "--rx-log",
            event_log_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run correlate.py seq");
    assert!(
        seq_out.status.success(),
        "correlate.py seq failed: {}",
        String::from_utf8_lossy(&seq_out.stderr)
    );
    let seq_corr: serde_json::Value =
        serde_json::from_slice(&seq_out.stdout).expect("parse seq json");
    assert_eq!(
        seq_corr["attribution_counts"]["VerifiedPathHold"].as_u64(),
        Some(0)
    );
    assert_eq!(
        seq_corr["attribution_counts"]["DuplicateOrReorder"].as_u64(),
        Some(1)
    );
    assert_eq!(seq_corr["duplicate_rx_packets"].as_u64(), Some(1));
    assert_eq!(
        seq_corr["events"][0]["attribution"].as_str(),
        Some("DuplicateOrReorder")
    );
    assert_eq!(seq_corr["events"][0]["added_rx_gap_us"].as_u64(), Some(0));
    assert_eq!(
        seq_corr["events"][0]["rx_adjacency_valid"].as_bool(),
        Some(false)
    );
    assert_eq!(
        seq_corr["events"][0]["duplicate_or_reorder"].as_bool(),
        Some(true)
    );

    // 2. Legacy UTC mode
    let utc_out = Command::new("python3")
        .args([
            &correlate_py,
            "--event-log",
            event_log_path.to_str().unwrap(),
            "--stalls",
            stalls_path.to_str().unwrap(),
            "--pad-ms",
            "20",
            "--json",
        ])
        .output()
        .expect("run correlate.py utc");
    assert!(
        utc_out.status.success(),
        "correlate.py utc failed: {}",
        String::from_utf8_lossy(&utc_out.stderr)
    );
    let utc_corr: serde_json::Value =
        serde_json::from_slice(&utc_out.stdout).expect("parse utc json");
    assert_eq!(utc_corr["duplicate_rx_packets"].as_u64(), Some(1));
    assert_eq!(
        utc_corr["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"].as_u64(),
        Some(0)
    );
    assert_eq!(
        utc_corr["stall_classifications"]["duplicate_or_reorder_association"].as_u64(),
        Some(1)
    );
    assert_eq!(
        utc_corr["stall_classifications"]["kernel_verified_hold_or_burst_association"].as_u64(),
        Some(0)
    );
}

#[test]
fn v2_genuine_delayed_first_arrival_becomes_verified_path_hold() {
    let dir = TempDir::new().expect("tempdir");
    let event_log_path = dir.path().join("v2-genuine-hold-rx.jsonl");
    let tx_log_path = dir.path().join("v2-genuine-hold-tx.jsonl");

    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_bg = Arc::clone(&sink_stop);
    let log_clone = event_log_path.clone();
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_sock,
            SinkOptions {
                bind: sink_addr,
                duration: None,
                expect_interval: Some(Duration::from_micros(2_500)),
                expect_bytes: Some(41),
                expect_stamped: true,
                long_gap_multiplier: 2.0,
                max_long_gap_pct: 100.0,
                max_loss_pct: 100.0,
                event_log_path: Some(log_clone),
                multi_session: false,
            },
            sink_stop_bg,
        )
    });

    // Give the sink thread time to enter recvmsg so dequeue delay stays low.
    thread::sleep(Duration::from_millis(15));

    let (tx, _) = create_tx_socket("127.0.0.1:0".parse().unwrap(), Dscp::CS1, None).expect("tx");
    let mut pkt = [0u8; 41];
    let sid: u64 = 1_796_710_000_000_000_002;
    let interval_us: u32 = 2_500;
    let dscp = Dscp::CS1.codepoint();

    // seq 0, seq 1 (~2.5 ms apart), then genuine delayed first arrival of seq 2
    // (stamped 2.5 ms after seq 1, held ~50 ms in path before delivery).
    assert!(encode_stamped_v2(&mut pkt, 0, 0, sid, interval_us, dscp));
    tx.send_to(&pkt, sink_addr).unwrap();
    thread::sleep(Duration::from_micros(2_500));

    assert!(encode_stamped_v2(
        &mut pkt,
        1,
        2_500_000,
        sid,
        interval_us,
        dscp
    ));
    tx.send_to(&pkt, sink_addr).unwrap();

    thread::sleep(Duration::from_millis(50));
    assert!(encode_stamped_v2(
        &mut pkt,
        2,
        5_000_000,
        sid,
        interval_us,
        dscp
    ));
    tx.send_to(&pkt, sink_addr).unwrap();

    thread::sleep(Duration::from_millis(40));
    sink_stop.store(true, Ordering::Relaxed);
    let summary = sink_handle.join().expect("join").expect("sink");

    assert_eq!(summary.received, 3);
    assert_eq!(summary.missing, 0);
    assert_eq!(summary.out_of_order, 0);
    assert_eq!(summary.rx_long_gaps, 1);

    let raw = fs::read_to_string(&event_log_path).expect("read event log");
    let lines: Vec<serde_json::Value> = raw
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid jsonl"))
        .collect();
    let gap_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("rx_long_gap"))
        .expect("expected rx_long_gap event on seq 2");
    assert_eq!(gap_ev["seq"].as_u64(), Some(2));
    assert_eq!(gap_ev["prev_seq"].as_u64(), Some(1));
    assert_eq!(gap_ev["prev_wire_session_id"].as_u64(), Some(sid));
    assert_eq!(gap_ev["rx_packet_kind"].as_str(), Some("in_order"));
    assert_eq!(gap_ev["clock_continuity"].as_bool(), Some(true));
    assert_eq!(gap_ev["tx_gap_us"].as_f64(), Some(2_500.0));

    // Matching clean TX log for seq 0, 1, 2 (2.5 ms apart).
    let base_ns: u64 = 1_765_600_000_000_000_000;
    let tx_lines = [
        format!(
            r#"{{"seq":0,"session_id":{sid},"scheduled_unix_ns":{},"actual_unix_ns":{},"send_late_us":15,"payload_bytes":41,"dscp":8}}"#,
            base_ns,
            base_ns + 15_000
        ),
        format!(
            r#"{{"seq":1,"session_id":{sid},"scheduled_unix_ns":{},"actual_unix_ns":{},"send_late_us":15,"payload_bytes":41,"dscp":8}}"#,
            base_ns + 2_500_000,
            base_ns + 2_515_000
        ),
        format!(
            r#"{{"seq":2,"session_id":{sid},"scheduled_unix_ns":{},"actual_unix_ns":{},"send_late_us":15,"payload_bytes":41,"dscp":8}}"#,
            base_ns + 5_000_000,
            base_ns + 5_015_000
        ),
        format!(r#"{{"summary":{{"session_id":{sid},"interval_us":2500.0,"packets_sent":3}}}}"#),
    ];
    fs::write(&tx_log_path, tx_lines.join("\n") + "\n").expect("write tx log");

    let correlate_py = format!("{}/../../tools/correlate.py", env!("CARGO_MANIFEST_DIR"));
    let seq_out = Command::new("python3")
        .args([
            &correlate_py,
            "--tx-log",
            tx_log_path.to_str().unwrap(),
            "--rx-log",
            event_log_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run correlate.py seq");
    assert!(
        seq_out.status.success(),
        "correlate.py seq failed: {}",
        String::from_utf8_lossy(&seq_out.stderr)
    );
    let seq_corr: serde_json::Value =
        serde_json::from_slice(&seq_out.stdout).expect("parse seq json");
    assert_eq!(seq_corr["duplicate_rx_packets"].as_u64(), Some(0));
    assert_eq!(
        seq_corr["attribution_counts"]["DuplicateOrReorder"].as_u64(),
        Some(0)
    );

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        assert_eq!(
            seq_corr["attribution_counts"]["VerifiedPathHold"].as_u64(),
            Some(1),
            "expected VerifiedPathHold for genuine delayed seq 2: {seq_corr}"
        );
        let ev = &seq_corr["events"][0];
        assert_eq!(ev["prev_seq"].as_u64(), Some(1));
        assert_eq!(ev["rx_adjacency_valid"].as_bool(), Some(true));
        assert_eq!(ev["duplicate_or_reorder"].as_bool(), Some(false));
        assert!(
            ev["added_rx_gap_us"].as_u64().unwrap_or(0) >= 35_000,
            "expected added_rx_gap_us >= 35000, got: {ev}"
        );

        let utc_out = Command::new("python3")
            .args([
                &correlate_py,
                "--event-log",
                event_log_path.to_str().unwrap(),
                "--json",
            ])
            .output()
            .expect("run correlate.py utc");
        assert!(
            utc_out.status.success(),
            "correlate.py utc failed: {}",
            String::from_utf8_lossy(&utc_out.stderr)
        );
        let utc_corr: serde_json::Value =
            serde_json::from_slice(&utc_out.stdout).expect("parse utc json");
        assert_eq!(
            utc_corr["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"].as_u64(),
            Some(1)
        );
        assert_eq!(utc_corr["duplicate_rx_packets"].as_u64(), Some(0));
    }
}

#[test]
fn v2_delayed_first_arrival_followed_by_duplicate_reports_one_hold_and_one_duplicate() {
    let dir = TempDir::new().expect("tempdir");
    let event_log_path = dir.path().join("v2-combined-hold-then-dup.jsonl");
    let tx_log_path = dir.path().join("v2-combined-hold-then-dup-tx.jsonl");
    let stalls_path = dir.path().join("v2-combined-hold-then-dup-stalls.jsonl");
    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_bg = Arc::clone(&sink_stop);
    let log_clone = event_log_path.clone();
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_sock,
            SinkOptions {
                bind: sink_addr,
                duration: None,
                expect_interval: Some(Duration::from_micros(2_500)),
                expect_bytes: Some(41),
                expect_stamped: true,
                long_gap_multiplier: 2.0,
                max_long_gap_pct: 100.0,
                max_loss_pct: 100.0,
                event_log_path: Some(log_clone),
                multi_session: false,
            },
            sink_stop_bg,
        )
    });

    thread::sleep(Duration::from_millis(15));

    let (tx, _) = create_tx_socket("127.0.0.1:0".parse().unwrap(), Dscp::CS1, None).expect("tx");
    let mut pkt = [0u8; 41];
    let sid: u64 = 1_796_710_000_000_000_003;
    let interval_us: u32 = 2_500;
    let dscp = Dscp::CS1.codepoint();

    // Send seq 0 and seq 1 (~2.5 ms apart).
    assert!(encode_stamped_v2(&mut pkt, 0, 0, sid, interval_us, dscp));
    tx.send_to(&pkt, sink_addr).unwrap();
    thread::sleep(Duration::from_micros(2_500));

    assert!(encode_stamped_v2(
        &mut pkt,
        1,
        2_500_000,
        sid,
        interval_us,
        dscp
    ));
    tx.send_to(&pkt, sink_addr).unwrap();

    // Delay first arrival of seq 2 by ~50 ms (stamped 2.5 ms after seq 1).
    thread::sleep(Duration::from_millis(50));
    assert!(encode_stamped_v2(
        &mut pkt,
        2,
        5_000_000,
        sid,
        interval_us,
        dscp
    ));
    tx.send_to(&pkt, sink_addr).unwrap();

    // Send a duplicate seq 2 ~50 ms later.
    thread::sleep(Duration::from_millis(50));
    tx.send_to(&pkt, sink_addr).unwrap();

    thread::sleep(Duration::from_millis(40));
    sink_stop.store(true, Ordering::Relaxed);
    let summary = sink_handle.join().expect("join").expect("sink");

    assert_eq!(summary.received, 4);
    assert_eq!(summary.missing, 0);
    assert_eq!(summary.out_of_order, 1);
    assert_eq!(summary.rx_socket_drops, 0);
    assert_eq!(summary.rx_long_gaps, 1);

    let raw = fs::read_to_string(&event_log_path).expect("read event log");
    let lines: Vec<serde_json::Value> = raw
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid jsonl"))
        .collect();
    let gap_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("rx_long_gap"))
        .expect("expected rx_long_gap for first seq 2");
    let dup_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("late_recovery"))
        .expect("expected late_recovery for duplicate seq 2");
    assert_eq!(gap_ev["rx_receipt_id"].as_u64(), Some(3));
    assert_eq!(gap_ev["seq"].as_u64(), Some(2));
    assert_eq!(gap_ev["prev_seq"].as_u64(), Some(1));
    assert_eq!(gap_ev["rx_packet_kind"].as_str(), Some("in_order"));
    assert_eq!(gap_ev["clock_continuity"].as_bool(), Some(true));
    assert_eq!(dup_ev["rx_receipt_id"].as_u64(), Some(4));
    assert_eq!(dup_ev["seq"].as_u64(), Some(2));
    assert_eq!(dup_ev["prev_seq"].as_u64(), Some(2));
    assert_eq!(dup_ev["rx_packet_kind"].as_str(), Some("duplicate"));
    assert_eq!(dup_ev["recovered_missing"].as_bool(), Some(false));

    // Nominal 2.5 ms TX fixture covering seq 0, 1, 2.
    let base_ns: u64 = 1_765_610_000_000_000_000;
    let tx_lines = [
        format!(
            r#"{{"seq":0,"session_id":{sid},"scheduled_unix_ns":{},"actual_unix_ns":{},"send_late_us":15,"payload_bytes":41,"dscp":8}}"#,
            base_ns,
            base_ns + 15_000
        ),
        format!(
            r#"{{"seq":1,"session_id":{sid},"scheduled_unix_ns":{},"actual_unix_ns":{},"send_late_us":15,"payload_bytes":41,"dscp":8}}"#,
            base_ns + 2_500_000,
            base_ns + 2_515_000
        ),
        format!(
            r#"{{"seq":2,"session_id":{sid},"scheduled_unix_ns":{},"actual_unix_ns":{},"send_late_us":15,"payload_bytes":41,"dscp":8}}"#,
            base_ns + 5_000_000,
            base_ns + 5_015_000
        ),
        format!(r#"{{"summary":{{"session_id":{sid},"interval_us":2500.0,"packets_sent":3}}}}"#),
    ];
    fs::write(&tx_log_path, tx_lines.join("\n") + "\n").expect("write tx log");

    let hold_unix_ns = gap_ev["unix_ns"].as_u64().expect("gap unix_ns");
    fs::write(
        &stalls_path,
        format!(
            r#"{{"start_unix_ns":{},"end_unix_ns":{},"peak_ms":50.0}}"#,
            hold_unix_ns.saturating_sub(2_000_000),
            hold_unix_ns.saturating_add(2_000_000)
        ) + "\n",
    )
    .expect("write stalls");

    let correlate_py = format!("{}/../../tools/correlate.py", env!("CARGO_MANIFEST_DIR"));
    let seq_out = Command::new("python3")
        .args([
            &correlate_py,
            "--tx-log",
            tx_log_path.to_str().unwrap(),
            "--rx-log",
            event_log_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run correlate.py seq");
    assert!(
        seq_out.status.success(),
        "correlate.py seq failed: {}",
        String::from_utf8_lossy(&seq_out.stderr)
    );
    let seq_corr: serde_json::Value =
        serde_json::from_slice(&seq_out.stdout).expect("parse seq json");
    assert_eq!(seq_corr["duplicate_rx_packets"].as_u64(), Some(1));
    assert_eq!(
        seq_corr["attribution_counts"]["DuplicateOrReorder"].as_u64(),
        Some(1),
        "expected 1 DuplicateOrReorder: {seq_corr}"
    );

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        assert_eq!(
            seq_corr["attribution_counts"]["VerifiedPathHold"].as_u64(),
            Some(1),
            "later duplicate must NOT erase genuine delayed first-arrival hold: {seq_corr}"
        );

        let utc_out = Command::new("python3")
            .args([
                &correlate_py,
                "--event-log",
                event_log_path.to_str().unwrap(),
                "--stalls",
                stalls_path.to_str().unwrap(),
                "--json",
            ])
            .output()
            .expect("run correlate.py utc");
        assert!(
            utc_out.status.success(),
            "correlate.py utc failed: {}",
            String::from_utf8_lossy(&utc_out.stderr)
        );
        let utc_corr: serde_json::Value =
            serde_json::from_slice(&utc_out.stdout).expect("parse utc json");
        assert_eq!(
            utc_corr["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"].as_u64(),
            Some(1),
            "UTC mode must preserve kernel_verified_zero_loss_gap: {utc_corr}"
        );
        assert_eq!(
            utc_corr["rx_long_gap_breakdown"]["duplicate_or_reorder"].as_u64(),
            Some(0)
        );
        assert_eq!(utc_corr["duplicate_rx_packets"].as_u64(), Some(1));
        assert_eq!(
            utc_corr["stall_classifications"]["kernel_verified_hold_or_burst_association"].as_u64(),
            Some(1),
            "UTC stall classification must preserve kernel_verified_hold_or_burst_association: {utc_corr}"
        );
    }
}
