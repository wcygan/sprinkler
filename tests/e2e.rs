use std::fs;
use std::net::{SocketAddr, UdpSocket};
use std::process::Command;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use tempfile::TempDir;

use sprinkler::config::{ConfigOverrides, Dscp, load_raw_config, resolve_and_validate};
use sprinkler::net::{create_tx_socket, read_socket_tos};
use sprinkler::pacer::run_pacer;
use sprinkler::sink::{SinkOptions, bind_sink_socket, run_sink_on_socket};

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
        long_gap_multiplier: cfg.long_gap_multiplier,
        max_long_gap_pct: 1.0,
        max_loss_pct: 0.0,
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
    assert!(
        sender.long_gap_pct <= 1.0,
        "sender long_gap_pct {:.3}% > 1.0% (interval={})",
        sender.long_gap_pct,
        interval_str
    );

    assert_eq!(receiver.missing, 0, "expected 0 packet loss");
    assert_eq!(receiver.out_of_order, 0, "expected 0 reorders");
    assert_eq!(receiver.size_mismatches, 0, "expected exact 41 B payloads");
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
long_gap_multiplier = 1.01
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
    assert!(first.get("gap_us").is_some());

    let last: serde_json::Value =
        serde_json::from_str(lines.last().unwrap()).expect("parse summary line");
    assert_eq!(
        last["summary"]["long_gaps"].as_u64(),
        Some(summary.long_gaps)
    );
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
}
