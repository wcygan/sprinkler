use std::fs;
use std::net::UdpSocket;
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use tempfile::TempDir;

use sprinkler::config::{ConfigOverrides, RawConfig};
use sprinkler::sink::{SinkOptions, bind_sink_socket, run_sink_on_socket};
use sprinkler::sweep::{SweepBlockRecord, SweepMode, SweepOptions, build_sweep_plan, run_sweep};

fn reserve_free_port() -> u16 {
    let sock = UdpSocket::bind("127.0.0.1:0").expect("bind ephemeral port");
    sock.local_addr().unwrap().port()
}

fn read_manifest(path: &Path) -> Vec<SweepBlockRecord> {
    let content = fs::read_to_string(path).expect("read manifest.jsonl");
    content
        .lines()
        .filter(|l| !l.trim().is_empty())
        .map(|line| serde_json::from_str::<SweepBlockRecord>(line).expect("parse manifest line"))
        .collect()
}

#[test]
fn sweep_spacing_mode_loopback_e2e() {
    let bin = env!("CARGO_BIN_EXE_sprinkler");
    let dir = TempDir::new().expect("tempdir");
    let out_dir = dir.path().join("spacing-out");
    let port = reserve_free_port();

    let sink_child = Command::new(bin)
        .args([
            "sink",
            "--bind",
            &format!("127.0.0.1:{port}"),
            "--duration",
            "6s",
            "--expect-bytes",
            "41",
            "--expect-stamped",
            "--multi-session",
            "--no-tui",
            "--json",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn sprinkler sink");

    thread::sleep(Duration::from_millis(150));

    let sweep_out = Command::new(bin)
        .args([
            "sweep",
            "--mode",
            "spacing",
            "--target",
            &format!("127.0.0.1:{port}"),
            "--bind",
            "127.0.0.1:0",
            "--payload-bytes",
            "41",
            "--intervals",
            "5ms,2.5ms,1.667ms",
            "--pairs",
            "2",
            "--block-duration",
            "350ms",
            "--gap-between-blocks",
            "40ms",
            "--max-long-gap-pct",
            "5.0",
            "--out-dir",
            out_dir.to_str().unwrap(),
            "--strict",
            "--json",
        ])
        .output()
        .expect("run sprinkler sweep spacing");

    assert!(
        sweep_out.status.success(),
        "spacing sweep failed: stdout={} stderr={}",
        String::from_utf8_lossy(&sweep_out.stdout),
        String::from_utf8_lossy(&sweep_out.stderr)
    );

    let sink_res = sink_child.wait_with_output().expect("wait sink");
    assert!(
        sink_res.status.success(),
        "sink failed: stdout={} stderr={}",
        String::from_utf8_lossy(&sink_res.stdout),
        String::from_utf8_lossy(&sink_res.stderr)
    );

    let sink_json: serde_json::Value =
        serde_json::from_slice(&sink_res.stdout).expect("parse sink json");
    assert_eq!(sink_json["invalid_magic"].as_u64(), Some(0));
    assert_eq!(sink_json["size_mismatches"].as_u64(), Some(0));
    assert_eq!(sink_json["out_of_order"].as_u64(), Some(0));
    assert_eq!(sink_json["session_resets"].as_u64(), Some(5));
    assert!(sink_json["received"].as_u64().unwrap_or(0) > 600);

    let manifest_path = out_dir.join("manifest.jsonl");
    assert!(manifest_path.is_file(), "manifest.jsonl must exist");
    let records = read_manifest(&manifest_path);
    assert_eq!(records.len(), 6, "2 pairs * 3 intervals = 6 blocks");

    // Verify cyclic Latin-square arm ordering: [0, 1, 2, 1, 2, 0]
    let arm_order: Vec<usize> = records.iter().map(|r| r.arm_idx).collect();
    assert_eq!(arm_order, vec![0, 1, 2, 1, 2, 0]);

    let intervals: Vec<u64> = records
        .iter()
        .map(|r| r.interval_us.round() as u64)
        .collect();
    assert_eq!(intervals, vec![5_000, 2_500, 1_667, 2_500, 1_667, 5_000]);

    for r in &records {
        assert_eq!(r.mode, SweepMode::Spacing);
        assert_eq!(r.payload_bytes, 41);
        assert!(r.started_at_utc.ends_with('Z'));
        assert!(r.ended_at_utc.ends_with('Z'));
        assert!(r.sent > 0);
        assert!(r.tx_gap_p99_us > 0.0);
        assert!(r.tx_gap_p999_us >= r.tx_gap_p99_us);
        assert!(
            r.gate_passed,
            "expected gate_passed for block {}",
            r.block_idx
        );
        assert!(
            Path::new(&r.gap_log_path).is_file(),
            "per-block gap log should exist: {}",
            r.gap_log_path
        );
    }
}

#[test]
fn sweep_payload_mode_loopback_e2e() {
    let bin = env!("CARGO_BIN_EXE_sprinkler");
    let dir = TempDir::new().expect("tempdir");
    let out_dir = dir.path().join("payload-out");
    let port = reserve_free_port();

    let sink_child = Command::new(bin)
        .args([
            "sink",
            "--bind",
            &format!("127.0.0.1:{port}"),
            "--duration",
            "6s",
            "--expect-stamped",
            "--multi-session",
            "--no-tui",
            "--json",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn sprinkler sink");

    thread::sleep(Duration::from_millis(150));

    let sweep_out = Command::new(bin)
        .args([
            "sweep",
            "--mode",
            "payload",
            "--target",
            &format!("127.0.0.1:{port}"),
            "--bind",
            "127.0.0.1:0",
            "--interval",
            "5ms",
            "--payloads",
            "41,120,276",
            "--pairs",
            "2",
            "--block-duration",
            "350ms",
            "--gap-between-blocks",
            "40ms",
            "--max-long-gap-pct",
            "5.0",
            "--out-dir",
            out_dir.to_str().unwrap(),
            "--strict",
            "--json",
        ])
        .output()
        .expect("run sprinkler sweep payload");

    assert!(
        sweep_out.status.success(),
        "payload sweep failed: stdout={} stderr={}",
        String::from_utf8_lossy(&sweep_out.stdout),
        String::from_utf8_lossy(&sweep_out.stderr)
    );

    let sink_res = sink_child.wait_with_output().expect("wait sink");
    assert!(
        sink_res.status.success(),
        "sink failed: stdout={} stderr={}",
        String::from_utf8_lossy(&sink_res.stdout),
        String::from_utf8_lossy(&sink_res.stderr)
    );

    let records = read_manifest(&out_dir.join("manifest.jsonl"));
    assert_eq!(records.len(), 6, "2 pairs * 3 payloads = 6 blocks");

    let payloads: Vec<usize> = records.iter().map(|r| r.payload_bytes).collect();
    assert_eq!(payloads, vec![41, 120, 276, 120, 276, 41]);

    for r in &records {
        assert_eq!(r.mode, SweepMode::Payload);
        assert_eq!(r.interval_us.round() as u64, 5_000);
        assert_eq!(r.wire_bytes, r.payload_bytes + 28);
        assert!(r.sent > 0);
        assert!(r.gate_passed);
        assert!(Path::new(&r.gap_log_path).is_file());
    }
}

#[test]
fn sweep_dscp_mode_loopback_e2e() {
    let bin = env!("CARGO_BIN_EXE_sprinkler");
    let dir = TempDir::new().expect("tempdir");
    let out_dir = dir.path().join("dscp-out");
    let port = reserve_free_port();

    let sink_child = Command::new(bin)
        .args([
            "sink",
            "--bind",
            &format!("127.0.0.1:{port}"),
            "--duration",
            "5s",
            "--expect-bytes",
            "41",
            "--expect-stamped",
            "--multi-session",
            "--no-tui",
            "--json",
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn sprinkler sink");

    thread::sleep(Duration::from_millis(150));

    let sweep_out = Command::new(bin)
        .args([
            "sweep",
            "--mode",
            "dscp",
            "--target",
            &format!("127.0.0.1:{port}"),
            "--bind",
            "127.0.0.1:0",
            "--interval",
            "5ms",
            "--payload-bytes",
            "41",
            "--pairs",
            "2",
            "--block-duration",
            "350ms",
            "--gap-between-blocks",
            "40ms",
            "--max-long-gap-pct",
            "5.0",
            "--out-dir",
            out_dir.to_str().unwrap(),
            "--strict",
            "--json",
        ])
        .output()
        .expect("run sprinkler sweep dscp");

    assert!(
        sweep_out.status.success(),
        "dscp sweep failed: stdout={} stderr={}",
        String::from_utf8_lossy(&sweep_out.stdout),
        String::from_utf8_lossy(&sweep_out.stderr)
    );

    let sink_res = sink_child.wait_with_output().expect("wait sink");
    assert!(
        sink_res.status.success(),
        "sink failed: stdout={} stderr={}",
        String::from_utf8_lossy(&sink_res.stdout),
        String::from_utf8_lossy(&sink_res.stderr)
    );

    let records = read_manifest(&out_dir.join("manifest.jsonl"));
    assert_eq!(records.len(), 4, "2 pairs * 2 DSCP arms = 4 blocks");

    // Verify strict counterbalanced AB / BA ordering: CS0, CS1, CS1, CS0
    let labels: Vec<&str> = records.iter().map(|r| r.dscp_label.as_str()).collect();
    assert_eq!(labels, vec!["cs0", "cs1", "cs1", "cs0"]);

    let tos_hex: Vec<&str> = records.iter().map(|r| r.applied_tos_hex.as_str()).collect();
    assert_eq!(tos_hex, vec!["0x00", "0x20", "0x20", "0x00"]);

    for r in &records {
        assert_eq!(r.mode, SweepMode::Dscp);
        assert!(r.sent > 0);
        assert!(r.gate_passed);
        assert!(Path::new(&r.gap_log_path).is_file());
    }
}

#[test]
fn sweep_rejects_unsafe_arms_before_opening_sockets() {
    let bin = env!("CARGO_BIN_EXE_sprinkler");
    let dir = TempDir::new().expect("tempdir");

    // 1. Spacing arm below min_interval / hard 200us floor
    let out1 = dir.path().join("bad-spacing");
    let res1 = Command::new(bin)
        .args([
            "sweep",
            "--mode",
            "spacing",
            "--target",
            "127.0.0.1:54321",
            "--intervals",
            "5ms,100us",
            "--block-duration",
            "200ms",
            "--out-dir",
            out1.to_str().unwrap(),
        ])
        .output()
        .expect("run bad spacing sweep");
    assert_eq!(res1.status.code(), Some(2));
    assert!(
        !out1.exists(),
        "out_dir must not be created when guardrails reject an arm"
    );

    // 2. Payload arm exceeding 1000 kbps wire ceiling (512 B @ 1ms = 4320 kbps)
    let out2 = dir.path().join("bad-payload-bitrate");
    let res2 = Command::new(bin)
        .args([
            "sweep",
            "--mode",
            "payload",
            "--target",
            "127.0.0.1:54321",
            "--interval",
            "1ms",
            "--payloads",
            "41,512",
            "--block-duration",
            "200ms",
            "--out-dir",
            out2.to_str().unwrap(),
        ])
        .output()
        .expect("run bad payload sweep");
    assert_eq!(res2.status.code(), Some(2));
    assert!(!out2.exists());

    // 3. Payload arm exceeding 1200 B hard ceiling
    let out3 = dir.path().join("bad-payload-size");
    let res3 = Command::new(bin)
        .args([
            "sweep",
            "--mode",
            "payload",
            "--target",
            "127.0.0.1:54321",
            "--interval",
            "20ms",
            "--payloads",
            "41,1201",
            "--block-duration",
            "200ms",
            "--out-dir",
            out3.to_str().unwrap(),
        ])
        .output()
        .expect("run oversized payload sweep");
    assert_eq!(res3.status.code(), Some(2));
    assert!(!out3.exists());

    // 4. Low TTL (< 8) rejected
    let out4 = dir.path().join("bad-ttl");
    let res4 = Command::new(bin)
        .args([
            "sweep",
            "--mode",
            "dscp",
            "--target",
            "127.0.0.1:54321",
            "--ttl",
            "4",
            "--block-duration",
            "200ms",
            "--out-dir",
            out4.to_str().unwrap(),
        ])
        .output()
        .expect("run low ttl sweep");
    assert_eq!(res4.status.code(), Some(2));
    assert!(!out4.exists());
}

#[test]
fn sweep_dry_run_and_graceful_shutdown() {
    let bin = env!("CARGO_BIN_EXE_sprinkler");
    let dir = TempDir::new().expect("tempdir");
    let dry_out_dir = dir.path().join("dry-run-dir");

    let dry = Command::new(bin)
        .args([
            "sweep",
            "--mode",
            "dscp",
            "--target",
            "127.0.0.1:54321",
            "--pairs",
            "2",
            "--block-duration",
            "1s",
            "--out-dir",
            dry_out_dir.to_str().unwrap(),
            "--dry-run",
            "--json",
        ])
        .output()
        .expect("run sweep dry-run");
    assert!(dry.status.success());
    assert!(!dry_out_dir.exists(), "dry-run must not create out_dir");
    let dry_json: serde_json::Value =
        serde_json::from_slice(&dry.stdout).expect("parse dry-run json");
    assert_eq!(dry_json["planned_blocks"].as_u64(), Some(4));

    // In-process graceful shutdown during inter-block gap / mid-sweep.
    let (sink_socket, sink_addr) =
        bind_sink_socket("127.0.0.1:0".parse().unwrap()).expect("bind sink");
    let sink_stop = Arc::new(AtomicBool::new(false));
    let sink_stop_thread = Arc::clone(&sink_stop);
    let sink_handle = thread::spawn(move || {
        run_sink_on_socket(
            sink_socket,
            SinkOptions {
                bind: sink_addr,
                multi_session: true,
                ..Default::default()
            },
            sink_stop_thread,
        )
    });

    let cancel_out_dir = dir.path().join("cancel-out");
    let opts = SweepOptions {
        mode: SweepMode::Dscp,
        intervals: vec![],
        payloads: vec![],
        pairs: 4,
        block_duration: Duration::from_millis(150),
        gap_between_blocks: Duration::from_secs(5),
        max_long_gap_pct: Some(5.0),
        out_dir: cancel_out_dir.clone(),
        base_overrides: ConfigOverrides {
            target: Some(sink_addr.to_string()),
            bind: Some("127.0.0.1:0".to_string()),
            interval: Some("5ms".to_string()),
            payload_bytes: Some(41),
            ..Default::default()
        },
    };
    let plan = build_sweep_plan(RawConfig::default(), None, &opts).expect("plan");

    let stop = Arc::new(AtomicBool::new(false));
    let stop_tx = Arc::clone(&stop);
    let t0 = Instant::now();
    let sweep_handle = thread::spawn(move || run_sweep(&plan, stop_tx, false));

    // Let block 0 finish (150ms) and enter the 5s inter-block gap, then trigger shutdown.
    thread::sleep(Duration::from_millis(300));
    stop.store(true, Ordering::Relaxed);

    let summary = sweep_handle.join().expect("join sweep").expect("sweep ok");
    let elapsed = t0.elapsed();

    sink_stop.store(true, Ordering::Relaxed);
    let _ = sink_handle.join();

    assert!(
        elapsed < Duration::from_secs(2),
        "graceful shutdown during inter-block gap took too long: {:?}",
        elapsed
    );
    assert!(summary.aborted);
    assert_eq!(summary.completed_blocks, 1);
    let records = read_manifest(&cancel_out_dir.join("manifest.jsonl"));
    assert_eq!(records.len(), 1);
}
