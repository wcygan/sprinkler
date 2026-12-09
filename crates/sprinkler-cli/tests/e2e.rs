use std::fs;
use std::net::{SocketAddr, UdpSocket};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use tempfile::TempDir;

use sprinkler::config::{ConfigOverrides, Dscp, load_raw_config, resolve_and_validate};
use sprinkler::net::{KernelTsSource, create_tx_socket, read_socket_tos};
use sprinkler::pacer::run_pacer;
use sprinkler::sink::{SinkOptions, bind_sink_socket, run_sink_on_socket};
use sprinkler::wire::encode_stamped;
use sprinkler_core::rx_classify::{RxAttribution, RxDropTracker, classify_rx_event};

fn run_loopback_case(interval_str: &str, expected_pps: f64) {
    let dir = TempDir::new().expect("tempdir");
    let (sink_socket, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let cfg_path = dir.path().join("sprinkler.toml");
    let toml_content = format!(
        r#"
[target]
address = "{sink_addr}"
bind = "127.0.0.1:0"

[pacing]
interval = "{interval_str}"
payload_bytes = 41
payload_mode = "stamped"
spin_lead = "auto"
duration = "2s"
allow_infinite = false

[network]
dscp = "cs1"

[safety]
min_interval = "500us"
max_wire_kbps = 1000.0

[telemetry]
report_interval = "0s"
long_gap_multiplier = 2.0
max_long_gap_pct = 1.0
"#
    );
    fs::write(&cfg_path, toml_content).expect("write temp sprinkler.toml");

    let (raw, src) = load_raw_config(Some(&cfg_path)).expect("load config");
    let cfg = resolve_and_validate(raw, src, &ConfigOverrides::default()).expect("validate");

    let sink_opts = SinkOptions {
        bind: sink_addr,
        duration: None,
        expect_interval: Some(cfg.interval),
        expect_bytes: Some(41),
        expect_stamped: true,
        long_gap_multiplier: cfg.long_gap_multiplier,
        max_long_gap_pct: 1.0,
        max_loss_pct: 0.0,
        event_log_path: None,
        multi_session: false,
    };

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_thread = Arc::clone(&sink_stop);
    let sink_handle =
        thread::spawn(move || run_sink_on_socket(sink_socket, sink_opts, sink_stop_thread));

    let tx_stop = Arc::new(AtomicBool::new(false));
    let sender = run_pacer(cfg.clone(), tx_stop, false).expect("pacer run");

    thread::sleep(Duration::from_millis(50));
    sink_stop.store(true, Ordering::Relaxed);
    let receiver = sink_handle.join().expect("sink join").expect("sink run");

    let expected_count = (2.0 * expected_pps).round() as u64;
    let min_count = ((expected_count as f64) * 0.90) as u64;
    let max_count = ((expected_count as f64) * 1.10) as u64 + 2;

    assert_eq!(sender.write_errors, 0, "write_errors should be 0");
    assert_eq!(sender.applied_tos_hex, "0x20", "CS1 TOS should be 0x20");
    assert!(sender.started_at_utc.ends_with('Z'));
    assert!(sender.ended_at_utc.ends_with('Z'));
    assert!(sender.started_at_unix_ns > 1_700_000_000_000_000_000);
    assert!(sender.tx_gap_p50_us > 0.0);
    assert!(sender.tx_gap_p99_us >= sender.tx_gap_p50_us);
    assert!(sender.tx_gap_p999_us >= sender.tx_gap_p99_us);
    assert!(
        sender.long_gap_pct <= 1.0,
        "sender long_gap_pct {:.3}% > 1.0% (interval={})",
        sender.long_gap_pct,
        interval_str
    );

    assert_eq!(receiver.missing, 0, "expected 0 packet loss");
    assert_eq!(receiver.out_of_order, 0, "expected 0 reorders");
    assert_eq!(receiver.size_mismatches, 0, "expected exact 41 B payloads");
    assert_eq!(receiver.invalid_magic, 0, "expected valid SPRK headers");
    assert!(receiver.rx_gap_p999_us >= receiver.rx_gap_p99_us);
    assert!(
        receiver.received >= min_count && receiver.received <= max_count,
        "received {} outside [{}..={}] for interval={}",
        receiver.received,
        min_count,
        max_count,
        interval_str
    );
    assert!(
        receiver.rx_long_gap_pct <= 1.0,
        "receiver rx_long_gap_pct {:.3}% > 1.0% (interval={})",
        receiver.rx_long_gap_pct,
        interval_str
    );
    assert!(receiver.passed, "sink failed: {:?}", receiver.failures);
}

#[test]
fn loopback_e2e_2_5ms_400pps() {
    run_loopback_case("2.5ms", 400.0);
}

#[test]
fn loopback_e2e_1667us_600pps() {
    run_loopback_case("1667us", 600.0);
}

#[test]
fn verifies_ip_tos_readback_via_socket2() {
    let bind: SocketAddr = "127.0.0.1:0".parse().unwrap();

    let (sock_cs1, applied_cs1) = create_tx_socket(bind, Dscp::CS1, None).expect("cs1 socket");
    assert_eq!(applied_cs1, 0x20);
    assert_eq!(read_socket_tos(&sock_cs1).expect("read tos"), 0x20);

    let (sock_le, applied_le) = create_tx_socket(bind, Dscp::LE, None).expect("le socket");
    assert_eq!(applied_le, 0x04);
    assert_eq!(read_socket_tos(&sock_le).expect("read tos"), 0x04);

    let (sock_cs0, applied_cs0) = create_tx_socket(bind, Dscp::CS0, None).expect("cs0 socket");
    assert_eq!(applied_cs0, 0x00);
    assert_eq!(read_socket_tos(&sock_cs0).expect("read tos"), 0x00);

    // Also verify IPv6 IPV6_TCLASS readback when loopback IPv6 is available.
    let bind_v6: SocketAddr = "[::1]:0".parse().unwrap();
    if let Ok((sock_v6, applied_v6)) = create_tx_socket(bind_v6, Dscp::CS1, None) {
        assert_eq!(applied_v6, 0x20);
        assert_eq!(read_socket_tos(&sock_v6).expect("read tclass"), 0x20);
    }
}

#[test]
fn gap_log_is_uncapped_and_matches_summary_long_gaps() {
    let dir = TempDir::new().expect("tempdir");
    let (sink_socket, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");
    let gap_log_path = dir.path().join("sprinkler-gaps.jsonl");
    let cfg_path = dir.path().join("sprinkler.toml");

    let toml_content = format!(
        r#"
[target]
address = "{sink_addr}"
bind = "127.0.0.1:0"

[pacing]
interval = "500us"
payload_bytes = 20
payload_mode = "stamped"
spin_lead = "0s"
duration = "1.5s"

[network]
dscp = "cs1"

[safety]
min_interval = "500us"
max_wire_kbps = 1000.0

[telemetry]
report_interval = "0s"
long_gap_multiplier = 1.0001
max_long_gap_pct = 100.0
gap_log_path = "{gap_log}"
"#,
        gap_log = gap_log_path.display()
    );
    fs::write(&cfg_path, toml_content).expect("write toml");

    let (raw, src) = load_raw_config(Some(&cfg_path)).expect("load");
    let cfg = resolve_and_validate(raw, src, &ConfigOverrides::default()).expect("validate");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_thread = Arc::clone(&sink_stop);
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_socket,
            SinkOptions {
                bind: sink_addr,
                ..Default::default()
            },
            sink_stop_thread,
        )
    });

    let tx_stop = Arc::new(AtomicBool::new(false));
    let summary = run_pacer(cfg, tx_stop, false).expect("pacer");
    sink_stop.store(true, Ordering::Relaxed);
    let _ = sink_handle.join();

    assert_eq!(summary.gap_log_entries, Some(summary.long_gaps));
    assert!(
        summary.long_gaps > 256,
        "expected > 256 long gaps to verify uncapped logging, got {}",
        summary.long_gaps
    );

    let raw_lines = fs::read_to_string(&gap_log_path).expect("read gap log");
    let lines: Vec<&str> = raw_lines.lines().collect();
    assert_eq!(lines.len() as u64, summary.long_gaps + 1);

    let first: serde_json::Value = serde_json::from_str(lines[0]).expect("parse gap record");
    assert!(first.get("seq").is_some());
    assert!(first.get("t_ns").is_some());
    assert!(first["unix_ns"].as_u64().unwrap_or(0) >= summary.started_at_unix_ns);
    assert!(
        first["utc"]
            .as_str()
            .is_some_and(|s| s.ends_with('Z') && s.len() == 30),
        "expected RFC3339 nanosecond UTC timestamp, got {:?}",
        first["utc"]
    );
    assert!(first.get("gap_us").is_some());
    assert!(first.get("wake_overshoot_us").is_some());
    assert!(first.get("send_us").is_some());
    assert!(summary.tx_cpu_pct.is_some());

    let last: serde_json::Value =
        serde_json::from_str(lines.last().unwrap()).expect("parse summary line");
    assert_eq!(
        last["summary"]["long_gaps"].as_u64(),
        Some(summary.long_gaps)
    );
    assert!(
        last["summary"]["started_at_utc"]
            .as_str()
            .is_some_and(|s| s.ends_with('Z'))
    );
    assert!(last["summary"]["tx_gap_p99_us"].as_f64().unwrap_or(0.0) > 0.0);
    assert!(last["summary"]["tx_gap_p999_us"].as_f64().unwrap_or(0.0) > 0.0);
}

#[test]
fn early_cancellation_via_atomic_flag_terminates_cleanly_and_flushes() {
    let dir = TempDir::new().expect("tempdir");
    let (sink_socket, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");
    let gap_log_path = dir.path().join("cancel-gaps.jsonl");
    let cfg_path = dir.path().join("sprinkler.toml");

    let toml_content = format!(
        r#"
[target]
address = "{sink_addr}"
bind = "127.0.0.1:0"

[pacing]
interval = "2.5ms"
payload_bytes = 41
payload_mode = "stamped"
spin_lead = "auto"
duration = "30s"

[telemetry]
report_interval = "0s"
gap_log_path = "{gap_log}"
"#,
        gap_log = gap_log_path.display()
    );
    fs::write(&cfg_path, toml_content).expect("write toml");

    let (raw, src) = load_raw_config(Some(&cfg_path)).expect("load");
    let cfg = resolve_and_validate(raw, src, &ConfigOverrides::default()).expect("validate");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_thread = Arc::clone(&sink_stop);
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_socket,
            SinkOptions {
                bind: sink_addr,
                ..Default::default()
            },
            sink_stop_thread,
        )
    });

    let stop = Arc::new(AtomicBool::new(false));
    let stop_tx = Arc::clone(&stop);
    let t0 = Instant::now();
    let pacer_handle = thread::spawn(move || run_pacer(cfg, stop_tx, false));

    thread::sleep(Duration::from_millis(300));
    stop.store(true, Ordering::Relaxed);

    let summary = pacer_handle.join().expect("join pacer").expect("pacer ok");
    let elapsed = t0.elapsed();

    sink_stop.store(true, Ordering::Relaxed);
    let _ = sink_handle.join();

    assert!(
        elapsed < Duration::from_secs(1),
        "early cancellation took too long: {:?}",
        elapsed
    );
    assert!(
        summary.packets_sent > 20,
        "should have sent packets before cancel"
    );
    assert_eq!(summary.gap_log_entries, Some(summary.long_gaps));
    assert!(gap_log_path.is_file(), "gap log should be flushed to disk");
}

#[test]
fn two_process_cli_smoke_test_and_selftest() {
    let bin = env!("CARGO_BIN_EXE_sprinkler");
    let dir = TempDir::new().expect("tempdir");

    let probe = UdpSocket::bind("127.0.0.1:0").expect("probe bind");
    let port = probe.local_addr().unwrap().port();
    drop(probe);

    let cfg_path = dir.path().join("sprinkler.toml");
    let toml_content = format!(
        r#"
[target]
address = "127.0.0.1:{port}"
bind = "127.0.0.1:0"

[pacing]
interval = "2.5ms"
payload_bytes = 41
payload_mode = "stamped"
spin_lead = "auto"
duration = "2h"

[network]
dscp = "cs1"

[safety]
min_interval = "500us"
max_wire_kbps = 1000.0

[telemetry]
report_interval = "0s"
long_gap_multiplier = 2.0
max_long_gap_pct = 1.0
"#
    );
    fs::write(&cfg_path, toml_content).expect("write temp toml");

    // 1. Verify `sprinkler check` exits 0 on valid config.
    let check_ok = Command::new(bin)
        .args(["check", "--config", cfg_path.to_str().unwrap()])
        .output()
        .expect("run check");
    assert!(
        check_ok.status.success(),
        "check failed: {}",
        String::from_utf8_lossy(&check_ok.stderr)
    );

    // 2. Verify `sprinkler check` exits 2 on invalid config.
    let bad_cfg = dir.path().join("bad.toml");
    fs::write(
        &bad_cfg,
        "[target]\naddress = \"127.0.0.1:54321\"\n[network]\nttl = 3\n",
    )
    .expect("write bad toml");
    let check_bad = Command::new(bin)
        .args(["check", "--config", bad_cfg.to_str().unwrap()])
        .output()
        .expect("run bad check");
    assert_eq!(check_bad.status.code(), Some(2));

    // 3. Verify `sprinkler run --dry-run` exits 0 without sending.
    let dry_run = Command::new(bin)
        .args(["run", "--config", cfg_path.to_str().unwrap(), "--dry-run"])
        .output()
        .expect("run dry-run");
    assert!(dry_run.status.success());

    // 4. Two-process smoke test: spawn `sink` and `run --strict` as separate OS processes.
    let sink_child = Command::new(bin)
        .args([
            "sink",
            "--bind",
            &format!("127.0.0.1:{port}"),
            "--duration",
            "4s",
            "--expect-interval",
            "2.5ms",
            "--expect-bytes",
            "41",
            "--json",
        ])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn sink");

    thread::sleep(Duration::from_millis(200));

    let run_out = Command::new(bin)
        .args([
            "run",
            "--config",
            cfg_path.to_str().unwrap(),
            "--duration",
            "2s",
            "--strict",
            "--json",
        ])
        .output()
        .expect("run pacer");

    assert!(
        run_out.status.success(),
        "sprinkler run failed: stdout={} stderr={}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    let run_json: serde_json::Value =
        serde_json::from_slice(&run_out.stdout).expect("valid run JSON");
    assert_eq!(run_json["strict_passed"].as_bool(), Some(true));

    let sink_out = sink_child.wait_with_output().expect("wait sink");
    assert!(
        sink_out.status.success(),
        "sprinkler sink failed: stdout={} stderr={}",
        String::from_utf8_lossy(&sink_out.stdout),
        String::from_utf8_lossy(&sink_out.stderr)
    );
    let sink_json: serde_json::Value =
        serde_json::from_slice(&sink_out.stdout).expect("valid sink JSON");
    assert_eq!(sink_json["passed"].as_bool(), Some(true));
    assert_eq!(sink_json["missing"].as_u64(), Some(0));
    assert_eq!(sink_json["size_mismatches"].as_u64(), Some(0));

    // 5. Run `sprinkler selftest --duration 3s` directly and verify exit 0.
    let selftest_out = Command::new(bin)
        .args(["selftest", "--duration", "3s", "--json"])
        .output()
        .expect("run selftest");
    assert!(
        selftest_out.status.success(),
        "selftest failed: stdout={} stderr={}",
        String::from_utf8_lossy(&selftest_out.stdout),
        String::from_utf8_lossy(&selftest_out.stderr)
    );
    let st_json: serde_json::Value =
        serde_json::from_slice(&selftest_out.stdout).expect("valid selftest JSON");
    assert_eq!(st_json["passed"].as_bool(), Some(true));
    assert_eq!(st_json["receiver"]["invalid_magic"].as_u64(), Some(0));
}

#[test]
fn probe_detects_silent_closed_and_echoing_targets_on_loopback() {
    let bin = env!("CARGO_BIN_EXE_sprinkler");

    // 1. Silent listening socket (simulates a cloud DROP / sink target) -> PASS.
    let silent_sock = UdpSocket::bind("127.0.0.1:0").expect("bind silent");
    let silent_addr = silent_sock.local_addr().unwrap();
    let silent_out = Command::new(bin)
        .args([
            "probe",
            "--target",
            &silent_addr.to_string(),
            "--bind",
            "127.0.0.1:0",
            "--count",
            "2",
            "--spacing",
            "20ms",
            "--wait",
            "60ms",
            "--json",
        ])
        .output()
        .expect("run probe silent");
    assert!(
        silent_out.status.success(),
        "probe should pass on silent target: stdout={} stderr={}",
        String::from_utf8_lossy(&silent_out.stdout),
        String::from_utf8_lossy(&silent_out.stderr)
    );
    let silent_json: serde_json::Value =
        serde_json::from_slice(&silent_out.stdout).expect("probe silent json");
    assert_eq!(silent_json["passed"].as_bool(), Some(true));
    assert_eq!(silent_json["icmp_unreachable"].as_bool(), Some(false));
    assert_eq!(silent_json["udp_replies"].as_u64(), Some(0));
    drop(silent_sock);

    // 2. Closed port on loopback -> detects ICMP Port Unreachable (ECONNREFUSED) -> FAIL.
    let closed_probe = UdpSocket::bind("127.0.0.1:0").expect("bind ephemeral");
    let closed_addr = closed_probe.local_addr().unwrap();
    drop(closed_probe);

    let closed_out = Command::new(bin)
        .args([
            "probe",
            "--target",
            &closed_addr.to_string(),
            "--bind",
            "127.0.0.1:0",
            "--count",
            "3",
            "--spacing",
            "20ms",
            "--wait",
            "100ms",
            "--json",
        ])
        .output()
        .expect("run probe closed");
    assert!(
        !closed_out.status.success(),
        "probe should fail on closed loopback port: stdout={}",
        String::from_utf8_lossy(&closed_out.stdout)
    );
    let closed_json: serde_json::Value =
        serde_json::from_slice(&closed_out.stdout).expect("probe closed json");
    assert_eq!(closed_json["passed"].as_bool(), Some(false));
    assert_eq!(closed_json["icmp_unreachable"].as_bool(), Some(true));

    // 3. Echoing UDP socket -> detects unexpected UDP replies -> FAIL.
    let echo_sock = UdpSocket::bind("127.0.0.1:0").expect("bind echo");
    echo_sock
        .set_read_timeout(Some(Duration::from_millis(500)))
        .expect("set timeout");
    let echo_addr = echo_sock.local_addr().unwrap();
    let echo_thread = thread::spawn(move || {
        let mut buf = [0u8; 256];
        if let Ok((n, peer)) = echo_sock.recv_from(&mut buf) {
            let _ = echo_sock.send_to(&buf[..n], peer);
        }
    });

    let echo_out = Command::new(bin)
        .args([
            "probe",
            "--target",
            &echo_addr.to_string(),
            "--bind",
            "127.0.0.1:0",
            "--count",
            "2",
            "--spacing",
            "30ms",
            "--wait",
            "80ms",
            "--json",
        ])
        .output()
        .expect("run probe echo");
    let _ = echo_thread.join();

    assert!(
        !echo_out.status.success(),
        "probe should fail on echoing target: stdout={}",
        String::from_utf8_lossy(&echo_out.stdout)
    );
    let echo_json: serde_json::Value =
        serde_json::from_slice(&echo_out.stdout).expect("probe echo json");
    assert_eq!(echo_json["passed"].as_bool(), Some(false));
    assert!(echo_json["udp_replies"].as_u64().unwrap_or(0) >= 1);
}

#[test]
fn cli_full_overrides_check_json_and_expect_stamped() {
    let bin = env!("CARGO_BIN_EXE_sprinkler");

    // 1. Full CLI overrides on `check --json` without a config file.
    let check_out = Command::new(bin)
        .args([
            "check",
            "--target",
            "127.0.0.1:54321",
            "--bind",
            "127.0.0.1:0",
            "--interval",
            "1667us",
            "--payload-bytes",
            "16",
            "--payload-mode",
            "zero",
            "--spin-lead",
            "500us",
            "--duration",
            "none",
            "--allow-infinite",
            "--dscp",
            "le",
            "--ttl",
            "64",
            "--report-interval",
            "0s",
            "--long-gap-multiplier",
            "2.5",
            "--max-long-gap-pct",
            "0.5",
            "--json",
        ])
        .output()
        .expect("run check --json");
    assert!(
        check_out.status.success(),
        "check --json failed: {}",
        String::from_utf8_lossy(&check_out.stderr)
    );
    let cfg_json: serde_json::Value =
        serde_json::from_slice(&check_out.stdout).expect("valid check JSON");
    assert_eq!(cfg_json["payload_bytes"].as_u64(), Some(16));
    assert_eq!(cfg_json["payload_mode"].as_str(), Some("zero"));
    assert_eq!(cfg_json["spin_lead_us"].as_f64(), Some(500.0));
    assert_eq!(cfg_json["allow_infinite"].as_bool(), Some(true));
    assert!(cfg_json["duration_secs"].is_null());
    assert_eq!(cfg_json["dscp_tos_hex"].as_str(), Some("0x04"));
    assert_eq!(cfg_json["ttl"].as_u64(), Some(64));
    assert_eq!(cfg_json["long_gap_multiplier"].as_f64(), Some(2.5));
    assert_eq!(cfg_json["max_long_gap_pct"].as_f64(), Some(0.5));

    // 2. Verify `sink --expect-stamped` fails when sender uses `--payload-mode zero`.
    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");
    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_thread = Arc::clone(&sink_stop);
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_sock,
            SinkOptions {
                bind: sink_addr,
                expect_stamped: true,
                ..Default::default()
            },
            sink_stop_thread,
        )
    });

    let zero_out = Command::new(bin)
        .args([
            "run",
            "--target",
            &sink_addr.to_string(),
            "--bind",
            "127.0.0.1:0",
            "--interval",
            "5ms",
            "--payload-bytes",
            "16",
            "--payload-mode",
            "zero",
            "--duration",
            "150ms",
            "--report-interval",
            "0s",
            "--json",
        ])
        .output()
        .expect("run zero mode");
    assert!(
        zero_out.status.success(),
        "zero run failed: {}",
        String::from_utf8_lossy(&zero_out.stderr)
    );

    thread::sleep(Duration::from_millis(50));
    sink_stop.store(true, Ordering::Relaxed);
    let sink_summary = sink_handle.join().expect("join").expect("sink ok");
    assert!(sink_summary.received > 5);
    assert_eq!(sink_summary.invalid_magic, sink_summary.received);
    assert!(
        !sink_summary.passed,
        "expect_stamped should fail on zero payload"
    );
}

#[test]
fn sink_event_log_captures_missing_seq_late_recovery_and_rx_long_gap() {
    let dir = TempDir::new().expect("tempdir");
    let event_log_path = dir.path().join("sink-events.jsonl");
    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_thread = Arc::clone(&sink_stop);
    let log_path_clone = event_log_path.clone();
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
                event_log_path: Some(log_path_clone),
                multi_session: false,
            },
            sink_stop_thread,
        )
    });

    let tx = UdpSocket::bind("127.0.0.1:0").expect("bind tx");
    let mut pkt = [0u8; 41];

    // Send seq 0, seq 1 (2.5 ms apart)
    encode_stamped(&mut pkt, 0, 0);
    tx.send_to(&pkt, sink_addr).unwrap();
    thread::sleep(Duration::from_millis(2));

    encode_stamped(&mut pkt, 1, 2_500_000);
    tx.send_to(&pkt, sink_addr).unwrap();
    thread::sleep(Duration::from_millis(2));

    // Skip seq 2, 3, 4 -> send seq 5 (triggers MissingSeq: from_seq=2, to_seq=4, missing_count=3)
    encode_stamped(&mut pkt, 5, 12_500_000);
    tx.send_to(&pkt, sink_addr).unwrap();
    thread::sleep(Duration::from_millis(2));

    // Late arrival of seq 3 (triggers LateRecovery: recovered_missing=true)
    encode_stamped(&mut pkt, 3, 7_500_000);
    tx.send_to(&pkt, sink_addr).unwrap();

    // Sleep 30 ms (> 2x 5 ms = 10 ms threshold) -> send seq 6, 7, 8, 9 back-to-back with 5 ms tx_ns spacing
    // (simulates H3 network hold-and-release: triggers RxLongGap on seq 6 AND RxBurst across 6..=9!)
    thread::sleep(Duration::from_millis(30));
    encode_stamped(&mut pkt, 6, 15_000_000);
    tx.send_to(&pkt, sink_addr).unwrap();
    encode_stamped(&mut pkt, 7, 20_000_000);
    tx.send_to(&pkt, sink_addr).unwrap();
    encode_stamped(&mut pkt, 8, 25_000_000);
    tx.send_to(&pkt, sink_addr).unwrap();
    encode_stamped(&mut pkt, 9, 30_000_000);
    tx.send_to(&pkt, sink_addr).unwrap();

    thread::sleep(Duration::from_millis(40));
    sink_stop.store(true, Ordering::Relaxed);
    let summary = sink_handle.join().expect("join").expect("sink ok");

    assert_eq!(summary.received, 8);
    assert_eq!(summary.missing, 2); // 3 skipped - 1 late recovered
    assert_eq!(summary.out_of_order, 1);
    assert!(summary.rx_long_gaps >= 1);
    assert!(summary.started_at_utc.ends_with('Z'));
    assert!(summary.ended_at_utc.ends_with('Z'));
    assert!(summary.event_log_entries.unwrap_or(0) >= 4);

    let raw = fs::read_to_string(&event_log_path).expect("read event log");
    let lines: Vec<serde_json::Value> = raw
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid jsonl"))
        .collect();
    assert_eq!(lines.len() as u64, summary.event_log_entries.unwrap() + 1);

    // Verify all 4 diagnostic event kinds (missing_seq, late_recovery, rx_long_gap, rx_burst) + UTC + tx_ns
    let missing_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("missing_seq"))
        .expect("missing_seq event");
    assert_eq!(missing_ev["from_seq"].as_u64(), Some(2));
    assert_eq!(missing_ev["to_seq"].as_u64(), Some(4));
    assert_eq!(missing_ev["missing_count"].as_u64(), Some(3));
    assert_eq!(missing_ev["tx_ns"].as_u64(), Some(12_500_000));
    assert!(missing_ev["utc"].as_str().is_some_and(|s| s.ends_with('Z')));

    let late_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("late_recovery"))
        .expect("late_recovery event");
    assert_eq!(late_ev["seq"].as_u64(), Some(3));
    assert_eq!(late_ev["recovered_missing"].as_bool(), Some(true));

    let hold_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("rx_long_gap") && v["seq"].as_u64() == Some(6))
        .expect("rx_long_gap event on seq 6");
    assert!(hold_ev["rx_gap_us"].as_f64().unwrap_or(0.0) >= 20_000.0);
    assert_eq!(hold_ev["tx_gap_us"].as_f64(), Some(2_500.0));
    assert_eq!(hold_ev["tx_ns"].as_u64(), Some(15_000_000));
    assert_eq!(hold_ev["prev_seq"].as_u64(), Some(5));
    assert_eq!(hold_ev["rx_packet_kind"].as_str(), Some("in_order"));
    assert_eq!(hold_ev["clock_continuity"].as_bool(), Some(true));
    assert!(hold_ev["utc"].as_str().is_some_and(|s| s.ends_with('Z')));

    let burst_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("rx_burst"))
        .expect("rx_burst event for bunched release");
    assert_eq!(burst_ev["from_seq"].as_u64(), Some(6));
    assert_eq!(burst_ev["to_seq"].as_u64(), Some(9));
    assert_eq!(burst_ev["burst_count"].as_u64(), Some(4));
    assert_eq!(burst_ev["tx_span_us"].as_f64(), Some(15_000.0));
    assert!(burst_ev["burst_span_us"].as_f64().unwrap_or(99_999.0) < 5_000.0);

    let last = lines.last().unwrap();
    assert_eq!(last["summary"]["received"].as_u64(), Some(8));
    assert_eq!(last["summary"]["missing"].as_u64(), Some(2));
}

#[test]
fn sink_multi_session_resets_cleanly_between_runs() {
    let dir = TempDir::new().expect("tempdir");
    let event_log_path = dir.path().join("multi-events.jsonl");

    let (sink_sock, sink_addr) = bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind");
    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_thread = Arc::clone(&sink_stop);

    let log_path_clone = event_log_path.clone();
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_sock,
            SinkOptions {
                bind: sink_addr,
                duration: None,
                expect_interval: Some(Duration::from_millis(2)),
                expect_bytes: Some(41),
                expect_stamped: true,
                long_gap_multiplier: 3.0,
                max_long_gap_pct: 100.0,
                max_loss_pct: 100.0,
                event_log_path: Some(log_path_clone),
                multi_session: true,
            },
            sink_stop_thread,
        )
    });

    let tx = UdpSocket::bind("127.0.0.1:0").expect("bind tx");
    let mut pkt = [0u8; 41];

    // Run 1: seq 0..=80 (>= 64 triggers clean session reset on next seq == 0)
    for s in 0..=80u64 {
        encode_stamped(&mut pkt, s, s * 2_000_000);
        tx.send_to(&pkt, sink_addr).unwrap();
    }

    // Pause > 20 ms between blocks (would falsely log rx_long_gap if not reset!)
    thread::sleep(Duration::from_millis(25));

    // Run 2: fresh sender starting at seq 0, skipping seq 5
    for s in [0u64, 1, 2, 3, 4, 6, 7] {
        encode_stamped(&mut pkt, s, s * 2_000_000);
        tx.send_to(&pkt, sink_addr).unwrap();
    }

    thread::sleep(Duration::from_millis(40));
    sink_stop.store(true, Ordering::Relaxed);
    let summary = sink_handle.join().expect("join").expect("sink ok");

    assert_eq!(summary.received, 88);
    assert_eq!(summary.session_resets, 1);
    assert_eq!(
        summary.out_of_order, 0,
        "new session must not look out-of-order"
    );
    assert_eq!(
        summary.missing, 1,
        "must still detect seq 5 missing in run 2"
    );
    assert_eq!(
        summary.rx_long_gaps, 0,
        "inter-session pause must not count as rx_long_gap"
    );

    let raw = fs::read_to_string(&event_log_path).expect("read event log");
    let lines: Vec<serde_json::Value> = raw
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid jsonl"))
        .collect();
    let reset_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("session_reset"))
        .expect("session_reset event");
    assert_eq!(reset_ev["seq"].as_u64(), Some(0));
    assert_eq!(reset_ev["from_seq"].as_u64(), Some(80));
    let miss_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("missing_seq"))
        .expect("missing_seq in run 2");
    assert_eq!(miss_ev["from_seq"].as_u64(), Some(5));
    assert_eq!(miss_ev["to_seq"].as_u64(), Some(5));
}

#[test]
fn sink_kernel_rx_timestamps_and_wire_burst_attribution() {
    let dir = TempDir::new().expect("tempdir");
    let event_log_path = dir.path().join("kernel-ts-wire-burst.jsonl");
    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_thread = Arc::clone(&sink_stop);
    let log_path_clone = event_log_path.clone();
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
                event_log_path: Some(log_path_clone),
                multi_session: false,
            },
            sink_stop_thread,
        )
    });

    // Give the sink thread a moment to enter recvmsg so dequeue delay stays low.
    thread::sleep(Duration::from_millis(15));

    let tx = UdpSocket::bind("127.0.0.1:0").expect("bind tx");
    let mut pkt = [0u8; 41];

    // Normal spaced packets seq 0, 1
    encode_stamped(&mut pkt, 0, 0);
    tx.send_to(&pkt, sink_addr).unwrap();
    thread::sleep(Duration::from_millis(5));

    encode_stamped(&mut pkt, 1, 5_000_000);
    tx.send_to(&pkt, sink_addr).unwrap();
    thread::sleep(Duration::from_millis(5));

    // Skip seq 2, 3 -> send seq 4 (wire_loss with rx_socket_drops == 0)
    encode_stamped(&mut pkt, 4, 20_000_000);
    tx.send_to(&pkt, sink_addr).unwrap();

    // Sleep 25 ms then send seq 5, 6, 7, 8 back-to-back (wire hold-and-release -> wire_burst)
    thread::sleep(Duration::from_millis(25));
    for s in 5..=8u64 {
        encode_stamped(&mut pkt, s, s * 5_000_000);
        tx.send_to(&pkt, sink_addr).unwrap();
    }

    thread::sleep(Duration::from_millis(40));
    sink_stop.store(true, Ordering::Relaxed);
    let summary = sink_handle.join().expect("join").expect("sink ok");

    assert_eq!(summary.received, 7);
    assert_eq!(summary.missing, 2);
    assert_eq!(summary.rx_socket_drops, 0);
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        assert_ne!(
            summary.kernel_ts_source,
            KernelTsSource::Unavailable,
            "kernel RX timestamps should be active on loopback"
        );
        assert_eq!(summary.kernel_ts_packets, summary.received);
    }
    assert!(summary.attribution.wire_loss >= 1);
    assert!(summary.attribution.wire_burst >= 1);

    let raw = fs::read_to_string(&event_log_path).expect("read event log");
    let lines: Vec<serde_json::Value> = raw
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid jsonl"))
        .collect();

    let missing_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("missing_seq"))
        .expect("missing_seq event");
    assert_eq!(missing_ev["attribution"].as_str(), Some("wire_loss"));
    assert_eq!(missing_ev["rx_socket_drops"].as_u64(), Some(0));
    assert!(missing_ev["userspace_rx_unix_ns"].as_u64().unwrap_or(0) > 0);
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        assert!(missing_ev["kernel_rx_unix_ns"].as_u64().unwrap_or(0) > 0);
        assert!(missing_ev["rx_queue_delay_us"].as_f64().is_some());
    }

    let burst_ev = lines
        .iter()
        .find(|v| v["event"].as_str() == Some("rx_burst"))
        .expect("rx_burst event");
    assert_eq!(burst_ev["from_seq"].as_u64(), Some(5));
    assert_eq!(burst_ev["to_seq"].as_u64(), Some(8));
    assert_eq!(burst_ev["attribution"].as_str(), Some("wire_burst"));
    assert_eq!(burst_ev["rx_socket_drops"].as_u64(), Some(0));
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        assert!(burst_ev["kernel_rx_unix_ns"].as_u64().unwrap_or(0) > 0);
        assert_eq!(burst_ev["kernel_ts_count"].as_u64(), Some(4));
        assert!(
            burst_ev["kernel_burst_span_us"]
                .as_f64()
                .is_some_and(|v| (0.0..5_000.0).contains(&v)),
            "wire burst should report full-range kernel_burst_span_us: {burst_ev}"
        );
        assert!(
            burst_ev["rx_queue_delay_us"].as_f64().unwrap_or(99_999.0) < 2_500.0,
            "wire burst should have low kernel-to-userspace queue delay: {burst_ev}"
        );
    }

    let last = lines.last().unwrap();
    assert_eq!(
        last["summary"]["kernel_ts_packets"].as_u64(),
        Some(summary.kernel_ts_packets)
    );
    assert_eq!(last["summary"]["rx_socket_drops"].as_u64(), Some(0));
    assert!(
        last["summary"]["attribution"]["wire_burst"]
            .as_u64()
            .unwrap_or(0)
            >= 1
    );
}

#[test]
fn sink_vm_read_delay_attribution_on_loopback() {
    let dir = TempDir::new().expect("tempdir");
    let event_log_path = dir.path().join("vm-read-delay.jsonl");
    let (sink_sock, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");

    let tx = UdpSocket::bind("127.0.0.1:0").expect("bind tx");
    let mut pkt = [0u8; 41];

    // Send 6 evenly-spaced packets BEFORE the sink starts reading so they genuinely sit
    // in the kernel UDP receive buffer (simulating a VM scheduling / userspace read stall).
    for s in 0..6u64 {
        encode_stamped(&mut pkt, s, s * 5_000_000);
        tx.send_to(&pkt, sink_addr).unwrap();
        thread::sleep(Duration::from_millis(5));
    }
    thread::sleep(Duration::from_millis(25));

    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_thread = Arc::clone(&sink_stop);
    let log_path_clone = event_log_path.clone();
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
                event_log_path: Some(log_path_clone),
                multi_session: false,
            },
            sink_stop_thread,
        )
    });

    thread::sleep(Duration::from_millis(50));
    sink_stop.store(true, Ordering::Relaxed);
    let summary = sink_handle.join().expect("join").expect("sink ok");

    assert_eq!(summary.received, 6);
    assert_eq!(summary.missing, 0);

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    {
        assert_eq!(summary.kernel_ts_packets, 6);
        assert!(
            summary.rx_queue_delay_max_us >= 15_000.0,
            "expected >= 15ms kernel queue delay, got {:.1}us",
            summary.rx_queue_delay_max_us
        );
        assert!(
            summary.attribution.vm_read_delay >= 4,
            "expected >= 4 vm_read_delay packets, got {:?}",
            summary.attribution
        );

        let raw = fs::read_to_string(&event_log_path).expect("read event log");
        let lines: Vec<serde_json::Value> = raw
            .lines()
            .map(|l| serde_json::from_str(l).expect("valid jsonl"))
            .collect();
        let burst_ev = lines
            .iter()
            .find(|v| v["event"].as_str() == Some("rx_burst"))
            .expect("rx_burst event from draining queued packets");
        assert_eq!(
            burst_ev["attribution"].as_str(),
            Some("vm_read_delay"),
            "draining packets queued in kernel buffer must be attributed to vm_read_delay, not wire_burst: {burst_ev}"
        );
        assert!(
            burst_ev["rx_queue_delay_us"].as_f64().unwrap_or(0.0) >= 15_000.0,
            "burst event should report kernel dequeue delay: {burst_ev}"
        );
    }
}

#[test]
fn rx_socket_drop_attribution_overrides_loss_and_delay() {
    let mut tracker = RxDropTracker::new();
    assert_eq!(tracker.observe(0), 0);
    let delta = tracker.observe(4);
    assert_eq!(delta, 4);
    assert_eq!(tracker.total_drops, 4);

    // Even with missing_seq_count > 0, clock_step, high queue delay, and compressed kernel gap,
    // a non-zero kernel socket drop delta must attribute to RxSocketDrop.
    let attr = classify_rx_event(
        Some(50_000),
        20_000_000,
        delta,
        4,
        1_250_000,
        2_500_000,
        true,
    );
    assert_eq!(attr, RxAttribution::RxSocketDrop);

    // Subsequent identical reading yields delta == 0; missing seqs now attribute to WireLoss.
    let delta2 = tracker.observe(4);
    assert_eq!(delta2, 0);
    let attr2 = classify_rx_event(
        Some(50_000),
        20_000_000,
        delta2,
        2,
        1_250_000,
        2_500_000,
        true,
    );
    assert_eq!(attr2, RxAttribution::WireLoss);

    // With zero drops and zero missing seqs, a clock step wins over VmReadDelay and WireBurst.
    let attr3 = classify_rx_event(Some(50_000), 20_000_000, 0, 0, 1_250_000, 2_500_000, true);
    assert_eq!(attr3, RxAttribution::ClockStep);
}

#[test]
fn tx_log_streams_every_packet_and_correlates_with_sink_loopback() {
    let dir = TempDir::new().expect("tempdir");
    let tx_log_path = dir.path().join("tx.jsonl");
    let rx_log_path = dir.path().join("rx.jsonl");

    // Pick an ephemeral free loopback UDP port.
    let probe_sock = UdpSocket::bind("127.0.0.1:0").expect("bind ephemeral");
    let sink_addr = probe_sock.local_addr().expect("local_addr");
    drop(probe_sock);

    let bin = env!("CARGO_BIN_EXE_sprinkler");
    let sink_child = Command::new(bin)
        .args([
            "sink",
            "--bind",
            &sink_addr.to_string(),
            "--duration",
            "3s",
            "--expect-interval",
            "2.5ms",
            "--expect-bytes",
            "41",
            "--expect-stamped",
            "--event-log",
            rx_log_path.to_str().unwrap(),
            "--no-tui",
            "--json",
        ])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn sprinkler sink");

    // Give sink a moment to bind.
    thread::sleep(Duration::from_millis(150));

    let run_out = Command::new(bin)
        .args([
            "run",
            "--target",
            &sink_addr.to_string(),
            "--bind",
            "127.0.0.1:0",
            "--interval",
            "2.5ms",
            "--payload-bytes",
            "41",
            "--payload-mode",
            "stamped",
            "--duration",
            "1.5s",
            "--dscp",
            "cs1",
            "--report-interval",
            "0s",
            "--tx-log",
            tx_log_path.to_str().unwrap(),
            "--no-tui",
            "--json",
        ])
        .output()
        .expect("run sprinkler run");
    assert!(
        run_out.status.success(),
        "sprinkler run failed: {}",
        String::from_utf8_lossy(&run_out.stderr)
    );

    let sink_out = sink_child.wait_with_output().expect("wait sink");
    assert!(
        sink_out.status.success(),
        "sprinkler sink failed: {}",
        String::from_utf8_lossy(&sink_out.stderr)
    );

    let run_summary: serde_json::Value =
        serde_json::from_slice(&run_out.stdout).expect("parse run json");
    let packets_sent = run_summary["packets_sent"].as_u64().expect("packets_sent");
    let session_id = run_summary["session_id"].as_u64().expect("session_id");
    assert!(
        packets_sent >= 400,
        "expected >= 400 packets, got {packets_sent}"
    );
    assert_eq!(run_summary["tx_log_entries"].as_u64(), Some(packets_sent));

    let tx_raw = fs::read_to_string(&tx_log_path).expect("read tx log");
    let tx_lines: Vec<serde_json::Value> = tx_raw
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid tx jsonl"))
        .collect();
    assert_eq!(tx_lines.len() as u64, packets_sent + 1);

    // Check first and last packet records + trailing summary.
    for (idx, rec) in tx_lines[..packets_sent as usize].iter().enumerate() {
        assert_eq!(rec["seq"].as_u64(), Some(idx as u64));
        assert_eq!(rec["session_id"].as_u64(), Some(session_id));
        assert!(rec["scheduled_unix_ns"].as_u64().unwrap_or(0) > 1_700_000_000_000_000_000);
        assert!(rec["actual_unix_ns"].as_u64().unwrap_or(0) > 1_700_000_000_000_000_000);
        assert!(rec.get("send_late_us").is_some());
        assert_eq!(rec["payload_bytes"].as_u64(), Some(41));
        assert_eq!(rec["dscp"].as_u64(), Some(8)); // CS1
    }
    assert_eq!(
        tx_lines.last().unwrap()["summary"]["packets_sent"].as_u64(),
        Some(packets_sent)
    );

    // Run tools/correlate.py in sequence-matched JSON and Markdown modes.
    let correlate_py = format!("{}/../../tools/correlate.py", env!("CARGO_MANIFEST_DIR"));
    let corr_json_out = Command::new("python3")
        .args([
            &correlate_py,
            "--tx-log",
            tx_log_path.to_str().unwrap(),
            "--rx-log",
            rx_log_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run correlate.py --json");
    assert!(
        corr_json_out.status.success(),
        "correlate.py --json failed: {}",
        String::from_utf8_lossy(&corr_json_out.stderr)
    );
    let corr: serde_json::Value =
        serde_json::from_slice(&corr_json_out.stdout).expect("parse correlate json");
    assert_eq!(corr["mode"].as_str(), Some("sequence_matched"));
    assert_eq!(corr["tx_records_loaded"].as_u64(), Some(packets_sent));
    assert_eq!(corr["unmatched_rx_events"].as_u64(), Some(0));

    let corr_md_out = Command::new("python3")
        .args([
            &correlate_py,
            "--tx-log",
            tx_log_path.to_str().unwrap(),
            "--rx-log",
            rx_log_path.to_str().unwrap(),
            "--markdown",
        ])
        .output()
        .expect("run correlate.py --markdown");
    assert!(
        corr_md_out.status.success(),
        "correlate.py --markdown failed: {}",
        String::from_utf8_lossy(&corr_md_out.stderr)
    );
    let md = String::from_utf8_lossy(&corr_md_out.stdout);
    assert!(
        md.contains("VerifiedPathHold")
            && md.contains("ConfirmedSendLoss")
            && md.contains("SenderGap")
            && md.contains("DuplicateOrReorder")
            && md.contains("AppObservedBurst")
            && md.contains("RxSocketDrop")
            && md.contains("ClockStep")
            && md.contains("UnmatchedTx")
            && md.contains("RecoveredReorder")
            && md.contains("UnverifiedRxGap")
            && !md.contains("WireBurstH3")
            && !md.contains("WireLossH4")
    );
}

#[test]
fn correlate_py_synthetic_fault_injection_covers_all_six_classes() {
    let dir = TempDir::new().expect("tempdir");
    let tx_log_path = dir.path().join("synth-tx.jsonl");
    let rx_log_path = dir.path().join("synth-rx.jsonl");

    let sid: u64 = 1_765_200_000_000_000_000;
    let interval_ns: u64 = 2_500_000;

    // Emit 70 TX records; inject a LateTx slip on seq 20 (send_late_us = 8500).
    let mut tx_lines = Vec::new();
    for seq in 0..70u64 {
        let sched = sid + seq * interval_ns;
        let late_us = if seq == 20 { 8_500 } else { 20 };
        let actual = sched + late_us * 1_000;
        tx_lines.push(format!(
            r#"{{"seq":{seq},"session_id":{sid},"scheduled_unix_ns":{sched},"actual_unix_ns":{actual},"send_late_us":{late_us},"payload_bytes":41,"dscp":8}}"#
        ));
    }
    tx_lines.push(format!(
        r#"{{"summary":{{"session_id":{sid},"interval_us":2500.0,"packets_sent":70}}}}"#
    ));
    fs::write(&tx_log_path, tx_lines.join("\n") + "\n").expect("write synth tx");

    // Inject RX events covering all 6 core classes:
    // 1. Clean (seq 10)
    // 2. LateTx (seq 20 -> matches TX send_late_us=8500)
    // 3. VmReadDelay (seq 30 -> kernel_rx_unix_ns 9ms before unix_ns)
    // 4. RxSocketDrop (seq 40 -> so_rxq_ovfl=2 overrides missing_seq & rx_gap)
    // 5. VerifiedPathHold (seq 45 -> full-range kernel-verified compressed burst, 0% loss, clean TX & VM)
    // 6. ConfirmedSendLoss (missing_seq 50..=51 + following rx_long_gap at seq 52)
    let rx_lines = [
        format!(
            r#"{{"event":"rx_packet","session_id":{sid},"seq":10,"unix_ns":{},"rx_delta_us":2510,"utc":"2026-12-08T12:00:00.025000000Z"}}"#,
            sid + 10 * interval_ns
        ),
        format!(
            r#"{{"event":"rx_long_gap","session_id":{sid},"seq":20,"unix_ns":{},"rx_gap_us":11000.0,"tx_gap_us":11000.0,"utc":"2026-12-08T12:00:00.058500000Z"}}"#,
            sid + 20 * interval_ns + 8_500_000
        ),
        format!(
            r#"{{"event":"rx_long_gap","session_id":{sid},"seq":30,"unix_ns":{},"kernel_rx_unix_ns":{},"rx_gap_us":11500.0,"tx_gap_us":2500.0,"utc":"2026-12-08T12:00:00.084000000Z"}}"#,
            sid + 30 * interval_ns + 9_000_000,
            sid + 30 * interval_ns
        ),
        format!(
            r#"{{"event":"rx_long_gap","session_id":{sid},"seq":40,"unix_ns":{},"rx_gap_us":15000.0,"missing_seq":2,"so_rxq_ovfl":2,"utc":"2026-12-08T12:00:00.100000000Z"}}"#,
            sid + 40 * interval_ns
        ),
        format!(
            r#"{{"event":"rx_burst","seq":45,"from_seq":42,"to_seq":46,"burst_count":5,"tx_span_us":12500.0,"burst_span_us":800.0,"kernel_burst_span_us":800.0,"kernel_ts_count":5,"unix_ns":{},"utc":"2026-12-08T12:00:00.112500000Z"}}"#,
            sid + 45 * interval_ns
        ),
        format!(
            r#"{{"event":"missing_seq","from_seq":50,"to_seq":51,"missing_count":2,"unix_ns":{},"utc":"2026-12-08T12:00:00.130000000Z"}}"#,
            sid + 52 * interval_ns
        ),
        format!(
            r#"{{"event":"rx_long_gap","seq":52,"unix_ns":{},"rx_gap_us":7500.0,"tx_gap_us":7500.0,"utc":"2026-12-08T12:00:00.130000000Z"}}"#,
            sid + 52 * interval_ns
        ),
    ];
    fs::write(&rx_log_path, rx_lines.join("\n") + "\n").expect("write synth rx");

    let correlate_py = format!("{}/../../tools/correlate.py", env!("CARGO_MANIFEST_DIR"));
    let out = Command::new("python3")
        .args([
            &correlate_py,
            "--tx-log",
            tx_log_path.to_str().unwrap(),
            "--rx-log",
            rx_log_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run correlate.py synthetic");
    assert!(
        out.status.success(),
        "correlate.py failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let res: serde_json::Value = serde_json::from_slice(&out.stdout).expect("parse json");
    assert_eq!(res["mode"].as_str(), Some("sequence_matched"));
    assert_eq!(
        res["attribution_scope"].as_str(),
        Some("end_to_end_tx_rx_observation")
    );
    assert_eq!(res["matched_by_seq"].as_u64(), Some(7));
    assert_eq!(res["unmatched_rx_events"].as_u64(), Some(0));
    assert_eq!(
        res["confirmed_sent_unrecovered_missing_pkts"].as_u64(),
        Some(2)
    );
    assert_eq!(
        res["unknown_send_unrecovered_missing_pkts"].as_u64(),
        Some(0)
    );

    let counts = &res["attribution_counts"];
    assert_eq!(counts["Clean"].as_u64(), Some(1));
    assert_eq!(counts["LateTx"].as_u64(), Some(1));
    assert_eq!(counts["SenderGap"].as_u64(), Some(0));
    assert_eq!(counts["VmReadDelay"].as_u64(), Some(1));
    assert_eq!(counts["RxSocketDrop"].as_u64(), Some(1));
    assert_eq!(counts["VerifiedPathHold"].as_u64(), Some(1));
    assert_eq!(counts["ConfirmedSendLoss"].as_u64(), Some(2));
    assert_eq!(counts["ClockStep"].as_u64(), Some(0));
    assert_eq!(counts["DuplicateOrReorder"].as_u64(), Some(0));
    assert_eq!(counts["UnmatchedTx"].as_u64(), Some(0));
    assert_eq!(counts["RecoveredReorder"].as_u64(), Some(0));
    assert_eq!(counts["AppObservedBurst"].as_u64(), Some(0));
    assert_eq!(counts["UnverifiedRxGap"].as_u64(), Some(0));

    // Also verify backwards-compatible legacy UTC association mode (--rx-events alias).
    let legacy_out = Command::new("python3")
        .args([
            &correlate_py,
            "--rx-events",
            rx_log_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run correlate.py legacy");
    assert!(
        legacy_out.status.success(),
        "correlate.py legacy failed: {}",
        String::from_utf8_lossy(&legacy_out.stderr)
    );
    let legacy: serde_json::Value =
        serde_json::from_slice(&legacy_out.stdout).expect("legacy json");
    assert_eq!(legacy["mode"].as_str(), Some("utc_association"));
    assert_eq!(legacy["rx_missing_events"].as_u64(), Some(1));
    assert_eq!(legacy["rx_burst_count"].as_u64(), Some(1));
    assert_eq!(
        legacy["rx_burst_breakdown"]["kernel_verified_burst"].as_u64(),
        Some(1)
    );
    assert_eq!(
        legacy["confirmed_sent_unrecovered_missing_pkts"].as_u64(),
        Some(0)
    );
    assert_eq!(
        legacy["unknown_send_unrecovered_missing_pkts"].as_u64(),
        Some(2)
    );
}

#[test]
fn correlate_py_hardened_classes_block_clock_step_unmatched_unverified_and_recovered() {
    let dir = TempDir::new().expect("tempdir");
    let tx_log_path = dir.path().join("hardened-tx.jsonl");
    let rx_log_path = dir.path().join("hardened-rx.jsonl");
    let stalls_path = dir.path().join("hardened-stalls.jsonl");

    let sid: u64 = 101;
    let base_ns: u64 = 1_765_400_000_000_000_000;
    let interval_ns: u64 = 2_500_000;

    let mut tx_lines = Vec::new();
    for seq in 0..40u64 {
        let sched = base_ns + seq * interval_ns;
        tx_lines.push(format!(
            r#"{{"seq":{seq},"session_id":{sid},"scheduled_unix_ns":{sched},"actual_unix_ns":{},"send_late_us":15,"payload_bytes":41,"dscp":8}}"#,
            sched + 15_000
        ));
    }
    tx_lines.push(format!(
        r#"{{"summary":{{"session_id":{sid},"interval_us":2500.0,"packets_sent":40}}}}"#
    ));
    fs::write(&tx_log_path, tx_lines.join("\n") + "\n").expect("write hardened tx");

    // 1. ClockStep (seq 10: 50ms app gap + attribution=clock_step)
    // 2. UnverifiedRxGap (seq 15: 50ms app gap, no kernel gap, no burst)
    // 3. UnmatchedTx (seq 99: absent from TX log, even with kernel_rx_gap_us=50000)
    // 4. RecoveredReorder (missing_seq 20..=20 + late_recovery seq 20)
    let t10 = base_ns + 10 * interval_ns;
    let t15 = base_ns + 15 * interval_ns;
    let t20 = base_ns + 21 * interval_ns;
    let t99 = base_ns + 99 * interval_ns;
    let rx_lines = [
        format!(
            r#"{{"event":"rx_long_gap","wire_session_id":{sid},"seq":10,"unix_ns":{t10},"userspace_rx_unix_ns":{t10},"rx_gap_us":50000.0,"tx_gap_us":2500.0,"rx_queue_delay_us":1000.0,"rx_socket_drops":0,"attribution":"clock_step"}}"#
        ),
        format!(
            r#"{{"event":"rx_long_gap","wire_session_id":{sid},"seq":15,"unix_ns":{t15},"userspace_rx_unix_ns":{t15},"rx_gap_us":50000.0,"tx_gap_us":2500.0,"rx_queue_delay_us":1000.0,"rx_socket_drops":0,"attribution":"on_time"}}"#
        ),
        format!(
            r#"{{"event":"rx_long_gap","wire_session_id":{sid},"seq":99,"prev_seq":98,"prev_wire_session_id":{sid},"rx_packet_kind":"in_order","clock_continuity":true,"unix_ns":{t99},"userspace_rx_unix_ns":{t99},"rx_gap_us":50000.0,"kernel_rx_gap_us":50000.0,"tx_gap_us":2500.0,"rx_queue_delay_us":50.0,"rx_socket_drops":0,"attribution":"on_time"}}"#
        ),
        format!(
            r#"{{"event":"missing_seq","wire_session_id":{sid},"seq":21,"from_seq":20,"to_seq":20,"missing_count":1,"unix_ns":{t20},"rx_socket_drops":0,"attribution":"wire_loss"}}"#
        ),
        format!(
            r#"{{"event":"late_recovery","wire_session_id":{sid},"seq":20,"unix_ns":{},"recovered_missing":true,"rx_socket_drops":0,"attribution":"on_time"}}"#,
            t20 + 1_000_000
        ),
    ];
    fs::write(&rx_log_path, rx_lines.join("\n") + "\n").expect("write hardened rx");

    let stall_lines = [
        format!(
            r#"{{"start_unix_ns":{t10},"end_unix_ns":{},"peak_ms":50.0}}"#,
            t10 + 1_000_000
        ),
        format!(
            r#"{{"start_unix_ns":{t15},"end_unix_ns":{},"peak_ms":50.0}}"#,
            t15 + 1_000_000
        ),
        format!(
            r#"{{"start_unix_ns":{t20},"end_unix_ns":{},"peak_ms":45.0}}"#,
            t20 + 1_000_000
        ),
    ];
    fs::write(&stalls_path, stall_lines.join("\n") + "\n").expect("write hardened stalls");

    let correlate_py = format!("{}/../../tools/correlate.py", env!("CARGO_MANIFEST_DIR"));
    let seq_out = Command::new("python3")
        .args([
            &correlate_py,
            "--tx-log",
            tx_log_path.to_str().unwrap(),
            "--rx-log",
            rx_log_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run correlate.py hardened seq");
    assert!(
        seq_out.status.success(),
        "correlate.py hardened seq failed: {}",
        String::from_utf8_lossy(&seq_out.stderr)
    );
    let seq_json: serde_json::Value =
        serde_json::from_slice(&seq_out.stdout).expect("parse hardened seq json");
    let counts = &seq_json["attribution_counts"];
    assert_eq!(counts["ClockStep"].as_u64(), Some(1));
    assert_eq!(counts["UnverifiedRxGap"].as_u64(), Some(1));
    assert_eq!(counts["UnmatchedTx"].as_u64(), Some(1));
    assert_eq!(counts["RecoveredReorder"].as_u64(), Some(1));
    assert_eq!(counts["SenderGap"].as_u64(), Some(0));
    assert_eq!(counts["DuplicateOrReorder"].as_u64(), Some(0));
    assert_eq!(counts["AppObservedBurst"].as_u64(), Some(0));
    assert_eq!(counts["VerifiedPathHold"].as_u64(), Some(0));
    assert_eq!(counts["ConfirmedSendLoss"].as_u64(), Some(0));
    assert_eq!(seq_json["reconciled_missing_pkts"].as_u64(), Some(1));
    assert_eq!(seq_json["unrecovered_missing_pkts"].as_u64(), Some(0));

    let utc_out = Command::new("python3")
        .args([
            &correlate_py,
            "--rx-events",
            rx_log_path.to_str().unwrap(),
            "--stalls",
            stalls_path.to_str().unwrap(),
            "--pad-ms",
            "5",
            "--json",
        ])
        .output()
        .expect("run correlate.py hardened utc");
    assert!(
        utc_out.status.success(),
        "correlate.py hardened utc failed: {}",
        String::from_utf8_lossy(&utc_out.stderr)
    );
    let utc_json: serde_json::Value =
        serde_json::from_slice(&utc_out.stdout).expect("parse hardened utc json");
    assert_eq!(utc_json["mode"].as_str(), Some("utc_association"));
    assert_eq!(utc_json["rx_unrecovered_missing_pkts"].as_u64(), Some(0));
    assert_eq!(utc_json["rx_recovered_missing_pkts"].as_u64(), Some(1));
    assert_eq!(
        utc_json["rx_long_gap_breakdown"]["clock_step"].as_u64(),
        Some(1)
    );
    assert_eq!(
        utc_json["rx_long_gap_breakdown"]["unverified_rx_gap"].as_u64(),
        Some(1)
    );
    assert_eq!(
        utc_json["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"].as_u64(),
        Some(1)
    );
    let sc = &utc_json["stall_classifications"];
    assert_eq!(sc["clock_step_artifact"].as_u64(), Some(1));
    assert_eq!(sc["unverified_rx_gap_association"].as_u64(), Some(1));
    assert_eq!(sc["recovered_reorder_association"].as_u64(), Some(1));
    assert_eq!(sc["unverified_rx_hole_association"].as_u64(), Some(0));
    assert_eq!(
        sc["kernel_verified_hold_or_burst_association"].as_u64(),
        Some(0)
    );
    assert_eq!(sc["app_observed_burst_association"].as_u64(), Some(0));
}

#[test]
fn correlate_py_residuals_a_b_c_end_to_end_sequence_and_utc_modes() {
    let dir = TempDir::new().expect("tempdir");
    let tx_log_path = dir.path().join("residuals-tx.jsonl");
    let rx_log_path = dir.path().join("residuals-rx.jsonl");
    let stalls_path = dir.path().join("residuals-stalls.jsonl");

    let sid: u64 = 707;
    let base_ns: u64 = 1_765_500_000_000_000_000;
    let interval_ns: u64 = 2_500_000;

    // Build TX records 0..140, omitting seq 52 (Residual C partial hole [51, 52]),
    // injecting a 50ms sender pause between seq 9 and 10 (send_late_us=20 -> Residual A),
    // and a borderline 4.5ms sender spacing between seq 14 and 15 (send_late_us=20).
    // Space independent events >16 sequences apart so preceding-hole lookback stays isolated.
    let mut tx_lines = Vec::new();
    let mut seq_time_ns: std::collections::HashMap<u64, u64> = std::collections::HashMap::new();
    let mut cur_ns = base_ns;
    for seq in 0..140u64 {
        if seq == 10 {
            cur_ns += 50_000_000; // 50 ms sender pause
        } else if seq == 15 {
            cur_ns += 4_500_000; // 4.5 ms borderline TX delta
        } else if seq > 0 {
            cur_ns += interval_ns;
        }
        seq_time_ns.insert(seq, cur_ns);
        if seq == 52 {
            continue; // Intentionally absent from TX log for Residual C!
        }
        let actual = cur_ns + 20_000;
        tx_lines.push(format!(
            r#"{{"seq":{seq},"session_id":{sid},"scheduled_unix_ns":{cur_ns},"actual_unix_ns":{actual},"send_late_us":20,"payload_bytes":41,"dscp":8}}"#
        ));
    }
    tx_lines.push(format!(
        r#"{{"summary":{{"session_id":{sid},"interval_us":2500.0,"packets_sent":139}}}}"#
    ));
    fs::write(&tx_log_path, tx_lines.join("\n") + "\n").expect("write residuals tx");

    let t10 = seq_time_ns[&10];
    let t15 = seq_time_ns[&15];
    let t25 = seq_time_ns[&25];
    let t35 = seq_time_ns[&35];
    let t53 = seq_time_ns[&53];
    let t75 = seq_time_ns[&75];
    let t100 = seq_time_ns[&100];
    let t124 = seq_time_ns[&124];

    let rx_lines = [
        // Residual A1: 50ms sender pause + 50ms kernel RX gap -> SenderGap / host_tx_gap
        format!(
            r#"{{"event":"rx_long_gap","wire_session_id":{sid},"seq":10,"prev_seq":9,"prev_wire_session_id":{sid},"rx_packet_kind":"in_order","clock_continuity":true,"unix_ns":{t10},"userspace_rx_unix_ns":{t10},"rx_gap_us":50000.0,"kernel_rx_gap_us":50000.0,"tx_gap_us":50000.0,"rx_queue_delay_us":35.0,"rx_socket_drops":0,"attribution":"on_time"}}"#
        ),
        // Residual A2: borderline tx_delta=4500, rx_delta=5100 (added 600 <= 2500) -> UnverifiedRxGap
        format!(
            r#"{{"event":"rx_long_gap","wire_session_id":{sid},"seq":15,"prev_seq":14,"prev_wire_session_id":{sid},"rx_packet_kind":"in_order","clock_continuity":true,"unix_ns":{t15},"userspace_rx_unix_ns":{t15},"rx_gap_us":5100.0,"kernel_rx_gap_us":5100.0,"tx_gap_us":4500.0,"rx_queue_delay_us":35.0,"rx_socket_drops":0,"attribution":"on_time"}}"#
        ),
        // Residual B1: userspace burst with only single kernel_rx_gap_us=100 (no kernel_burst_span_us) -> AppObservedBurst
        format!(
            r#"{{"event":"rx_burst","wire_session_id":{sid},"seq":25,"from_seq":25,"to_seq":28,"burst_count":4,"tx_span_us":7500.0,"burst_span_us":200.0,"kernel_rx_gap_us":100.0,"unix_ns":{t25},"rx_queue_delay_us":30.0,"rx_socket_drops":0,"attribution":"wire_burst"}}"#
        ),
        // Residual B2: incomplete kernel coverage (kernel_ts_count=2 < burst_count=4) -> AppObservedBurst
        format!(
            r#"{{"event":"rx_burst","wire_session_id":{sid},"seq":35,"from_seq":35,"to_seq":38,"burst_count":4,"tx_span_us":7500.0,"burst_span_us":200.0,"kernel_burst_span_us":200.0,"kernel_ts_count":2,"unix_ns":{t35},"rx_queue_delay_us":30.0,"rx_socket_drops":0,"attribution":"wire_burst"}}"#
        ),
        // Residual C: missing_seq [51, 52] with TX only for 51 (52 absent) -> UnmatchedTx (seq) / unverified_rx_hole_association (UTC)
        format!(
            r#"{{"event":"missing_seq","wire_session_id":{sid},"seq":53,"from_seq":51,"to_seq":52,"missing_count":2,"unix_ns":{t53},"rx_queue_delay_us":25.0,"rx_socket_drops":0,"attribution":"wire_loss"}}"#
        ),
        // Positive Control 1: 3-packet full-range kernel-verified burst -> VerifiedPathHold
        format!(
            r#"{{"event":"rx_burst","wire_session_id":{sid},"seq":75,"from_seq":75,"to_seq":77,"burst_count":3,"tx_span_us":5000.0,"burst_span_us":200.0,"kernel_burst_span_us":200.0,"kernel_ts_count":3,"unix_ns":{t75},"rx_queue_delay_us":25.0,"rx_socket_drops":0,"attribution":"wire_burst"}}"#
        ),
        // Positive Control 2: clean TX 2500us + 50ms kernel RX gap -> VerifiedPathHold
        format!(
            r#"{{"event":"rx_long_gap","wire_session_id":{sid},"seq":100,"prev_seq":99,"prev_wire_session_id":{sid},"rx_packet_kind":"in_order","clock_continuity":true,"unix_ns":{t100},"userspace_rx_unix_ns":{t100},"rx_gap_us":50000.0,"kernel_rx_gap_us":50000.0,"tx_gap_us":2500.0,"rx_queue_delay_us":25.0,"rx_socket_drops":0,"attribution":"on_time"}}"#
        ),
        // Positive Control 3: fully covered missing hole [122, 123] (both in TX log) -> ConfirmedSendLoss
        format!(
            r#"{{"event":"missing_seq","wire_session_id":{sid},"seq":124,"from_seq":122,"to_seq":123,"missing_count":2,"unix_ns":{t124},"rx_queue_delay_us":25.0,"rx_socket_drops":0,"attribution":"wire_loss"}}"#
        ),
    ];
    fs::write(&rx_log_path, rx_lines.join("\n") + "\n").expect("write residuals rx");

    let stall_lines: Vec<String> = [t10, t15, t25, t35, t53, t75, t100, t124]
        .iter()
        .map(|ts| {
            format!(
                r#"{{"start_unix_ns":{ts},"end_unix_ns":{},"peak_ms":50.0}}"#,
                ts + 200_000
            )
        })
        .collect();
    fs::write(&stalls_path, stall_lines.join("\n") + "\n").expect("write residuals stalls");

    let correlate_py = format!("{}/../../tools/correlate.py", env!("CARGO_MANIFEST_DIR"));

    // 1. Sequence-matched mode
    let seq_out = Command::new("python3")
        .args([
            &correlate_py,
            "--tx-log",
            tx_log_path.to_str().unwrap(),
            "--rx-log",
            rx_log_path.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("run correlate.py residuals seq");
    assert!(
        seq_out.status.success(),
        "correlate.py residuals seq failed: {}",
        String::from_utf8_lossy(&seq_out.stderr)
    );
    let seq_json: serde_json::Value =
        serde_json::from_slice(&seq_out.stdout).expect("parse residuals seq json");
    assert_eq!(seq_json["mode"].as_str(), Some("sequence_matched"));
    assert_eq!(
        seq_json["attribution_scope"].as_str(),
        Some("end_to_end_tx_rx_observation")
    );
    // Hole [51, 52] has 1 confirmed (51) + 1 unknown (52); hole [122, 123] has 2 confirmed -> 3 confirmed, 1 unknown.
    assert_eq!(seq_json["unrecovered_missing_pkts"].as_u64(), Some(4));
    assert_eq!(
        seq_json["confirmed_sent_unrecovered_missing_pkts"].as_u64(),
        Some(3)
    );
    assert_eq!(
        seq_json["unknown_send_unrecovered_missing_pkts"].as_u64(),
        Some(1)
    );

    let sc_seq = &seq_json["attribution_counts"];
    assert_eq!(sc_seq["SenderGap"].as_u64(), Some(1));
    assert_eq!(sc_seq["DuplicateOrReorder"].as_u64(), Some(0));
    assert_eq!(sc_seq["UnverifiedRxGap"].as_u64(), Some(1));
    assert_eq!(sc_seq["AppObservedBurst"].as_u64(), Some(2));
    assert_eq!(sc_seq["UnmatchedTx"].as_u64(), Some(1));
    assert_eq!(sc_seq["VerifiedPathHold"].as_u64(), Some(2));
    assert_eq!(sc_seq["ConfirmedSendLoss"].as_u64(), Some(1));
    assert_eq!(seq_json["events"][0]["added_rx_gap_us"].as_u64(), Some(0));
    assert_eq!(
        seq_json["events"][4]["tx_coverage"].as_str(),
        Some("partial")
    );
    assert_eq!(
        seq_json["events"][7]["tx_coverage"].as_str(),
        Some("complete")
    );

    // 2. UTC association mode (small pad_ms=1 so adjacent events stay isolated per stall)
    let utc_out = Command::new("python3")
        .args([
            &correlate_py,
            "--rx-events",
            rx_log_path.to_str().unwrap(),
            "--stalls",
            stalls_path.to_str().unwrap(),
            "--pad-ms",
            "1",
            "--json",
        ])
        .output()
        .expect("run correlate.py residuals utc");
    assert!(
        utc_out.status.success(),
        "correlate.py residuals utc failed: {}",
        String::from_utf8_lossy(&utc_out.stderr)
    );
    let utc_json: serde_json::Value =
        serde_json::from_slice(&utc_out.stdout).expect("parse residuals utc json");
    assert_eq!(utc_json["mode"].as_str(), Some("utc_association"));
    assert_eq!(
        utc_json["attribution_scope"].as_str(),
        Some("utc_window_association_without_per_packet_tx_log")
    );
    assert_eq!(
        utc_json["confirmed_sent_unrecovered_missing_pkts"].as_u64(),
        Some(0)
    );
    assert_eq!(
        utc_json["unknown_send_unrecovered_missing_pkts"].as_u64(),
        Some(4)
    );
    assert_eq!(
        utc_json["rx_long_gap_breakdown"]["host_tx_attributed"].as_u64(),
        Some(1)
    );
    assert_eq!(
        utc_json["rx_long_gap_breakdown"]["unverified_rx_gap"].as_u64(),
        Some(1)
    );
    assert_eq!(
        utc_json["rx_long_gap_breakdown"]["kernel_verified_zero_loss_gap"].as_u64(),
        Some(1)
    );
    assert_eq!(
        utc_json["rx_burst_breakdown"]["app_observed_burst"].as_u64(),
        Some(2)
    );
    assert_eq!(
        utc_json["rx_burst_breakdown"]["kernel_verified_burst"].as_u64(),
        Some(1)
    );

    let sc_utc = &utc_json["stall_classifications"];
    assert_eq!(sc_utc["host_tx_gap"].as_u64(), Some(1));
    assert_eq!(sc_utc["unverified_rx_gap_association"].as_u64(), Some(1));
    assert_eq!(sc_utc["app_observed_burst_association"].as_u64(), Some(2));
    assert_eq!(sc_utc["unverified_rx_hole_association"].as_u64(), Some(2));
    assert_eq!(
        sc_utc["kernel_verified_hold_or_burst_association"].as_u64(),
        Some(2)
    );
}

#[test]
fn watch_ladder_loopback_e2e_bookmarks_only_non_duplicate_type_b() {
    use std::io::{Read, Write};
    use std::net::TcpListener;

    let dir = TempDir::new().expect("tempdir");
    let out_path = dir.path().join("typeb-bookmarks.jsonl");

    // Spin up a local HTTP/1.1 chunked mock server on 127.0.0.1:0 emitting authentic Ladder lines.
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock ladder server");
    let addr = listener.local_addr().expect("local_addr");
    let server_stop = Arc::new(AtomicBool::new(false));
    let server_stop_bg = Arc::clone(&server_stop);

    let payload_body = concat!(
        "b live-20261120-2300 20000 1795215600\n",
        "v 100\n",
        "h u 1795215700000 55 55000 chi,iowa,va f\n",
        "h u 1795215707250 834 834511 chi,iowa,va f\n",
        "h u 1795215711250 840 840000 chi,iowa,va p\n",
        "r 1795215712 gw=1010 modem=3100\n",
        ".\n"
    );

    listener
        .set_nonblocking(true)
        .expect("set_nonblocking listener");

    let server_handle = thread::spawn(move || {
        let mut served = 0u32;
        while !server_stop_bg.load(Ordering::Relaxed) {
            match listener.accept() {
                Ok((mut conn, _)) => {
                    let _ = conn.set_read_timeout(Some(Duration::from_millis(500)));
                    let mut req_buf = [0u8; 512];
                    let _ = conn.read(&mut req_buf);
                    let headers = concat!(
                        "HTTP/1.1 200 OK\r\n",
                        "Content-Type: text/plain; charset=utf-8\r\n",
                        "Transfer-Encoding: chunked\r\n",
                        "\r\n"
                    );
                    let _ = conn.write_all(headers.as_bytes());
                    let chunk_hdr = format!("{:x}\r\n", payload_body.len());
                    let _ = conn.write_all(chunk_hdr.as_bytes());
                    let _ = conn.write_all(payload_body.as_bytes());
                    let _ = conn.write_all(b"\r\n0\r\n\r\n");
                    let _ = conn.flush();
                    served += 1;
                    // Keep accepting reconnects cleanly until test signals stop.
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
        served
    });

    let url = format!("http://{addr}/ladder/live");
    let bin = env!("CARGO_BIN_EXE_sprinkler");
    let child = Command::new(bin)
        .args([
            "watch-ladder",
            "--url",
            &url,
            "--out",
            out_path.to_str().unwrap(),
            "--threshold-ms",
            "250",
            "--cooldown-secs",
            "10",
            "--json",
        ])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn sprinkler watch-ladder");

    // Wait up to 3s for the bookmark to appear on disk (immediate flush + fsync).
    let deadline = Instant::now() + Duration::from_secs(3);
    while Instant::now() < deadline {
        if let Ok(contents) = fs::read_to_string(&out_path)
            && contents.contains("\"kind\":\"bookmark\"")
        {
            break;
        }
        thread::sleep(Duration::from_millis(25));
    }

    // Give it a brief moment to process any reconnect/duplicate lines, then send SIGINT.
    thread::sleep(Duration::from_millis(200));
    let _ = Command::new("kill")
        .args(["-INT", &child.id().to_string()])
        .status();
    let output = child.wait_with_output().expect("wait watch-ladder");

    server_stop.store(true, Ordering::Relaxed);
    let served = server_handle.join().expect("join mock server");
    assert!(served >= 1, "mock server should have served at least once");
    assert!(
        output.status.success(),
        "watch-ladder should exit cleanly on SIGINT: stderr={}",
        String::from_utf8_lossy(&output.stderr)
    );

    let summary: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("valid watch-ladder summary JSON");
    assert!(summary["conn_gen"].as_u64().unwrap_or(0) >= 1);
    assert_eq!(summary["bookmarks_written"].as_u64(), Some(1));
    assert!(summary["heartbeats_written"].as_u64().unwrap_or(0) >= 2);
    assert!(summary["lines_read"].as_u64().unwrap_or(0) >= 7);
    assert!(summary["holds_seen"].as_u64().unwrap_or(0) >= 3);

    // Re-read final bookmark file after graceful exit.
    let raw = fs::read_to_string(&out_path).expect("read bookmarks file");
    let records: Vec<serde_json::Value> = raw
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid bookmark JSONL"))
        .collect();

    let bookmarks: Vec<&serde_json::Value> = records
        .iter()
        .filter(|r| r["kind"].as_str() == Some("bookmark"))
        .collect();
    let heartbeats: Vec<&serde_json::Value> = records
        .iter()
        .filter(|r| r["kind"].as_str() == Some("heartbeat"))
        .collect();

    assert_eq!(
        bookmarks.len() + heartbeats.len(),
        records.len(),
        "every record must have kind=bookmark or kind=heartbeat: {records:?}"
    );
    assert_eq!(
        bookmarks.len(),
        1,
        "expected exactly 1 non-duplicate >=250ms bookmark, got: {bookmarks:?}"
    );
    assert_eq!(
        heartbeats.len() as u64,
        summary["heartbeats_written"].as_u64().unwrap(),
        "heartbeat line count must match summary.heartbeats_written"
    );

    let rec = bookmarks[0];
    assert_eq!(rec["kind"].as_str(), Some("bookmark"));
    assert_eq!(rec["unix_ns"].as_u64(), Some(1_795_215_707_250_000_000));
    assert_eq!(rec["hold_class"].as_str(), Some("TypeB"));
    assert_eq!(rec["peak_ms"].as_f64(), Some(834.511));
    assert_eq!(rec["duration_ms"].as_f64(), Some(834.0));
    assert_eq!(rec["settled"].as_bool(), Some(true));
    assert_eq!(rec["direction"].as_str(), Some("u"));
    assert_eq!(
        rec["raw_line"].as_str(),
        Some("h u 1795215707250 834 834511 chi,iowa,va f")
    );
    assert!(
        rec["utc"].as_str().unwrap_or("").ends_with('Z'),
        "utc must be RFC 3339 UTC: {:?}",
        rec["utc"]
    );
    assert!(
        rec["observed_utc"].as_str().unwrap_or("").ends_with('Z'),
        "observed_utc must be RFC 3339 UTC: {:?}",
        rec["observed_utc"]
    );
    assert!(rec["observed_unix_ns"].as_u64().unwrap_or(0) > 1_700_000_000_000_000_000);
    assert!(rec["observation_lag_ms"].as_f64().is_some_and(|v| v >= 0.0));
    assert!(rec["conn_gen"].as_u64().unwrap_or(0) >= 1);

    // Connect heartbeat first, shutdown heartbeat last with final stream progress.
    assert_eq!(heartbeats[0]["reason"].as_str(), Some("connect"));
    assert_eq!(heartbeats[0]["stream_health"].as_str(), Some("unproven"));
    assert_eq!(heartbeats[0]["conn_gen"].as_u64(), Some(1));
    let shutdown_hb = heartbeats.last().unwrap();
    assert_eq!(shutdown_hb["reason"].as_str(), Some("shutdown"));
    assert_eq!(shutdown_hb["bookmarks_written"].as_u64(), Some(1));
    assert_eq!(
        shutdown_hb["last_event_utc"].as_str(),
        Some("2026-11-20T23:01:52.000000000Z")
    );
    assert!(
        shutdown_hb["uptime_secs"]
            .as_f64()
            .is_some_and(|v| v >= 0.0)
    );
}

#[test]
fn watch_ladder_periodic_heartbeats_and_reconnect_conn_gen() {
    use std::io::{Read, Write};
    use std::net::TcpListener;

    let dir = TempDir::new().expect("tempdir");
    let out_path = dir.path().join("quiet-coverage.jsonl");

    let listener = TcpListener::bind("127.0.0.1:0").expect("bind mock quiet server");
    let addr = listener.local_addr().expect("local_addr");
    let server_stop = Arc::new(AtomicBool::new(false));
    let server_stop_bg = Arc::clone(&server_stop);

    listener
        .set_nonblocking(true)
        .expect("set_nonblocking listener");

    let base_s = sprinkler::time::unix_now_ns() / 1_000_000_000;
    let b_s = base_s.saturating_sub(10);
    let r1_s = base_s.saturating_sub(2);
    let r2_s = base_s;

    let server_handle = thread::spawn(move || {
        let mut conn_num = 0u32;
        while !server_stop_bg.load(Ordering::Relaxed) {
            match listener.accept() {
                Ok((mut conn, _)) => {
                    conn_num += 1;
                    let _ = conn.set_read_timeout(Some(Duration::from_millis(500)));
                    let mut req_buf = [0u8; 512];
                    let _ = conn.read(&mut req_buf);

                    let headers =
                        "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\n\r\n";
                    let _ = conn.write_all(headers.as_bytes());
                    if conn_num == 1 {
                        // Quiet stream with zero holds and current timestamps; stay open across periodic heartbeat ticks, then drop.
                        let body =
                            format!("b live-test 20000 {b_s}\nr {r1_s} gw=1000 modem=3100\n.\n");
                        let _ = conn.write_all(body.as_bytes());
                        let _ = conn.flush();
                        let hold_until = Instant::now() + Duration::from_millis(260);
                        while Instant::now() < hold_until && !server_stop_bg.load(Ordering::Relaxed)
                        {
                            thread::sleep(Duration::from_millis(15));
                        }
                    } else {
                        // Second generation sends a newer current rung line and stays open until test stops.
                        let body = format!("r {r2_s} gw=1010 modem=3100\n.\n");
                        let _ = conn.write_all(body.as_bytes());
                        let _ = conn.flush();
                        while !server_stop_bg.load(Ordering::Relaxed) {
                            thread::sleep(Duration::from_millis(20));
                        }
                    }
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
        conn_num
    });

    let url = format!("http://{addr}/ladder/live");
    let bin = env!("CARGO_BIN_EXE_sprinkler");
    let child = Command::new(bin)
        .args([
            "watch-ladder",
            "--url",
            &url,
            "--out",
            out_path.to_str().unwrap(),
            "--heartbeat-interval",
            "100ms",
            "--json",
        ])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn sprinkler watch-ladder");

    // Wait up to 4s until both a periodic heartbeat AND conn_gen >= 2 appear on disk.
    let deadline = Instant::now() + Duration::from_secs(4);
    while Instant::now() < deadline {
        if let Ok(contents) = fs::read_to_string(&out_path)
            && contents.contains("\"reason\":\"periodic\"")
            && contents.contains("\"conn_gen\":2")
        {
            // Wait one extra heartbeat cycle on conn_gen 2 so r 1796778020 is read.
            thread::sleep(Duration::from_millis(130));
            break;
        }
        thread::sleep(Duration::from_millis(25));
    }

    let _ = Command::new("kill")
        .args(["-INT", &child.id().to_string()])
        .status();
    let output = child.wait_with_output().expect("wait watch-ladder");

    server_stop.store(true, Ordering::Relaxed);
    let served = server_handle.join().expect("join mock server");
    assert!(served >= 2, "expected >=2 connections, got {served}");
    assert!(
        output.status.success(),
        "watch-ladder should exit cleanly on SIGINT: stderr={}",
        String::from_utf8_lossy(&output.stderr)
    );

    let summary: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("valid summary JSON");
    assert_eq!(summary["bookmarks_written"].as_u64(), Some(0));
    assert_eq!(summary["holds_seen"].as_u64(), Some(0));
    assert_eq!(summary["backlog_heartbeats_written"].as_u64(), Some(0));
    assert!(summary["conn_gen"].as_u64().unwrap_or(0) >= 2);
    assert!(summary["reconnects"].as_u64().unwrap_or(0) >= 1);
    assert!(summary["heartbeats_written"].as_u64().unwrap_or(0) >= 4);

    let raw = fs::read_to_string(&out_path).expect("read coverage file");
    let records: Vec<serde_json::Value> = raw
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|l| serde_json::from_str(l).expect("valid JSONL"))
        .collect();

    assert!(
        records
            .iter()
            .all(|r| r["kind"].as_str() == Some("heartbeat")),
        "zero-bookmark quiet run should emit only heartbeat records: {records:?}"
    );
    assert_eq!(
        records.len() as u64,
        summary["heartbeats_written"].as_u64().unwrap()
    );
    assert!(records.iter().any(|r| {
        r["reason"].as_str() == Some("connect")
            && r["stream_health"].as_str() == Some("unproven")
            && r["conn_gen"].as_u64() == Some(1)
    }));
    assert!(records.iter().any(|r| {
        r["reason"].as_str() == Some("periodic") && r["stream_health"].as_str() == Some("active")
    }));
    assert!(records.iter().any(|r| {
        r["reason"].as_str() == Some("connect")
            && r["stream_health"].as_str() == Some("unproven")
            && r["conn_gen"].as_u64() == Some(2)
    }));

    // Verify monotonic conn_gen and uptime_secs across all heartbeats.
    let mut prev_gen = 0u64;
    let mut prev_uptime = 0.0f64;
    for r in &records {
        let g = r["conn_gen"].as_u64().expect("conn_gen");
        let u = r["uptime_secs"].as_f64().expect("uptime_secs");
        assert!(
            g >= prev_gen,
            "conn_gen must be monotonic: {g} < {prev_gen}"
        );
        assert!(
            u >= prev_uptime,
            "uptime_secs must be monotonic: {u} < {prev_uptime}"
        );
        prev_gen = g;
        prev_uptime = u;
    }

    let last = records.last().unwrap();
    assert_eq!(last["reason"].as_str(), Some("shutdown"));
    assert!(last["lines_read"].as_u64().unwrap_or(0) >= 5);
    assert_eq!(
        last["last_event_utc"].as_str(),
        Some(sprinkler::time::format_utc_rfc3339(r2_s * 1_000_000_000).as_str())
    );
}
