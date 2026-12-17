//! Fixed-rate crossover trial. Keep trial cadence and logs separate from normal
//! periodic pacing, whose long-gap statistics assume a constant interval.
use sprinkler::{
    config::{ConfigOverrides, PayloadMode, load_raw_config, resolve_and_validate},
    net::{configure_sink_rx_metadata, create_tx_socket, recv_with_metadata},
    qos::{elevate_thread_qos, sleep_precise},
    sink::bind_sink_socket,
    time::unix_now_ns,
    wire::{decode_stamped_packet, encode_stamped_v2},
};
use std::{
    fs::File,
    io::{self, BufWriter, Write},
    net::SocketAddrV4,
    path::{Path, PathBuf},
    process::ExitCode,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    thread,
    time::{Duration, Instant},
};

const PLAN: &str = include_str!("../../../experiments/spacing.csv");
const CYCLE_US: u64 = 10_000;
const MAX_LATE_US: u64 = 400;

#[derive(Debug, Clone, Copy, PartialEq, clap::ValueEnum)]
enum Mode {
    Check,
    Rehearse,
    Pilot,
    Night,
}

#[derive(Debug, clap::Args)]
pub struct Args {
    /// Check sends nothing. Rehearse is loopback only. Pilot uses one pair.
    #[arg(long, value_enum, default_value = "check")]
    mode: Mode,
    #[arg(long, value_parser=clap::value_parser!(u8).range(1..=6))]
    night: u8,
    /// Owned IPv4 receiver. Defaults to loopback.
    #[arg(long, default_value = "127.0.0.1:54321")]
    target: SocketAddrV4,
    /// Standard TOML safety limits and source binding apply.
    #[arg(long)]
    config: Option<PathBuf>,
    /// UTC epoch second, 3 to 300 seconds ahead. Required for pilot/night.
    #[arg(long)]
    start_unix: Option<u64>,
    /// New CSV file. Required except in check mode.
    #[arg(long)]
    output: Option<PathBuf>,
}

#[derive(Debug, clap::Args)]
pub struct Receive {
    #[arg(long)]
    bind: SocketAddrV4,
    #[arg(long)]
    output: PathBuf,
    /// Sender's --start-unix, required off loopback.
    #[arg(long)]
    session: Option<u64>,
    #[arg(long,value_parser=clap::value_parser!(u64).range(1..=7800))]
    seconds: u64,
}

pub fn dispatch(task: impl FnOnce() -> io::Result<()>) -> ExitCode {
    match task() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("spacing: {e}");
            ExitCode::FAILURE
        }
    }
}

#[derive(Clone, Copy)]
struct Arm {
    name: &'static str,
    offsets: [u64; 4],
}

fn plan(night: u8) -> Vec<Arm> {
    // Rotate within each period so a phase near 10 ms cannot spill into the next arm.
    PLAN.lines()
        .skip(1)
        .filter_map(|row| {
            let mut parts = row.split(',');
            if parts.next()?.parse::<u8>().ok()? != night {
                return None;
            }
            let _slot = parts.next()?;
            let name = parts.next()?;
            let phase = parts.next()?.parse::<u64>().ok()?;
            let mut offsets = match name {
                "even" => [0, 2500, 5000, 7500],
                "grouped" => [0, 1000, 2000, 3000],
                _ => return None,
            };
            for v in &mut offsets {
                *v = (*v + phase) % CYCLE_US;
            }
            offsets.sort_unstable();
            Some(Arm { name, offsets })
        })
        .collect()
}

fn require(ok: bool, msg: &str) -> io::Result<()> {
    if ok {
        Ok(())
    } else {
        Err(io::Error::other(msg))
    }
}

// Neither filesystem latency nor a slow consumer may stall the pacing thread.
fn with_log<T: Send + 'static>(
    path: &Path,
    header: &str,
    write_row: fn(&mut BufWriter<File>, T) -> io::Result<()>,
    work: impl FnOnce(mpsc::SyncSender<T>) -> io::Result<()>,
) -> io::Result<()> {
    let mut file = BufWriter::new(File::create_new(path)?);
    writeln!(file, "{header}")?;
    let (tx, rx) = mpsc::sync_channel(8192);
    let writer = thread::spawn(move || {
        for row in rx {
            write_row(&mut file, row)?;
        }
        file.flush()
    });
    let result = work(tx);
    writer
        .join()
        .map_err(|_| io::Error::other("log writer panic"))??;
    result
}

fn record<T>(log: &mpsc::SyncSender<T>, row: T) -> io::Result<()> {
    log.try_send(row)
        .map_err(|_| io::Error::other("log failed or queue full, invalidate trial"))
}

fn wait_until(at: Instant, stop: &AtomicBool) -> io::Result<()> {
    loop {
        if stop.load(Ordering::Relaxed) {
            return Err(io::Error::other("cancelled, partial trace"));
        }
        let remaining = at.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            return Ok(());
        }
        // Long sleeps on macOS coalesced across the 7 ms gap in rehearsal.
        // Use short sleeps on the packet path and coarse sleeps before launch.
        if remaining > Duration::from_millis(25) {
            thread::sleep(Duration::from_millis(20));
        } else if let Some(sleep) = remaining.checked_sub(Duration::from_micros(1000)) {
            sleep_precise(sleep.min(Duration::from_micros(1500)));
        } else {
            std::hint::spin_loop();
        }
    }
}

fn on_time(due: Instant, now: Instant, previous_end: Option<Instant>, floor: Duration) -> bool {
    now >= due
        && now.duration_since(due) <= Duration::from_micros(MAX_LATE_US)
        && previous_end.is_none_or(|last| now.saturating_duration_since(last) >= floor)
}

struct Tx {
    session: u64,
    night: u8,
    index: usize,
    name: &'static str,
    tick: u64,
    seq: Option<u64>,
    due_us: u64,
    actual_ns: u64,
    wall: u64,
    call_ns: u64,
}

fn write_tx(f: &mut BufWriter<File>, r: Tx) -> io::Result<()> {
    write!(
        f,
        "{},{},{},{},{},",
        r.session,
        r.night,
        r.index / 2 + 1,
        r.name,
        r.tick
    )?;
    if let Some(seq) = r.seq {
        write!(f, "{seq}")?
    }
    writeln!(f, ",{},{},{},{}", r.due_us, r.actual_ns, r.wall, r.call_ns)
}

pub fn send(args: Args, stop: Arc<AtomicBool>) -> io::Result<()> {
    let mut arms = plan(args.night);
    require(arms.len() == 24, "invalid embedded night")?;
    let ip = args.target.ip();
    require(
        args.target.port() != 0 && !ip.is_unspecified() && !ip.is_multicast() && !ip.is_broadcast(),
        "expected unicast target with port",
    )?;
    require(
        args.mode != Mode::Rehearse || ip.is_loopback(),
        "rehearsal must use loopback",
    )?;
    if args.mode == Mode::Pilot {
        arms.truncate(2);
    }
    let half_s = if args.mode == Mode::Rehearse {
        1u64
    } else {
        300
    };
    let duration = half_s * arms.len() as u64;
    let (raw, src) = load_raw_config(args.config.as_deref()).map_err(io::Error::other)?;
    // Validate the fastest planned interval, including the full 552 kbps short train.
    let cfg = resolve_and_validate(
        raw,
        src,
        &ConfigOverrides {
            target: Some(args.target.to_string()),
            interval: Some("1ms".into()),
            payload_bytes: Some(41),
            payload_mode: Some(PayloadMode::Stamped),
            duration: Some(format!("{duration}s")),
            dscp: Some("cs1".into()),
            ..Default::default()
        },
    )
    .map_err(io::Error::other)?;
    println!(
        "night={} arms={} seconds={} pps=400 ipv4_kbps=220.8 peak_kbps={} target={}",
        args.night,
        arms.len(),
        duration,
        cfg.wire_kbps,
        args.target
    );
    if args.mode == Mode::Check {
        return Ok(());
    }
    let output = args
        .output
        .ok_or_else(|| io::Error::other("missing --output"))?;
    let session = match args.start_unix {
        Some(s) => s,
        None if args.mode == Mode::Rehearse => unix_now_ns() / 1_000_000_000 + 4,
        None => return Err(io::Error::other("supply --start-unix")),
    };
    let epoch = session
        .checked_mul(1_000_000_000)
        .ok_or_else(|| io::Error::other("bad epoch"))?;
    let reference = Instant::now();
    let delay = epoch.saturating_sub(unix_now_ns());
    require(
        (3_000_000_000..=300_000_000_000).contains(&delay),
        "start must be 3 to 300 seconds ahead",
    )?;
    let start = reference + Duration::from_nanos(delay);
    let (socket, tos) = create_tx_socket(cfg.bind_addr, cfg.dscp, cfg.ttl)?;
    require(tos == 32, "CS1 readback failed")?;
    socket.set_nonblocking(true)?;
    println!(
        "session={session} local={} starting at UTC epoch {session}",
        socket.local_addr()?
    );
    let floor = cfg.min_interval.max(Duration::from_micros(500));
    with_log(
        &output,
        "session,night,slot,arm,tick,seq,planned_us,actual_ns,unix_ns,call_ns",
        write_tx,
        move |log| {
            thread::Builder::new()
                .name("spacing-tx".into())
                .spawn(move || {
                    elevate_thread_qos();
                    let mut payload = [0u8; 41];
                    let mut previous_end = None;
                    let mut seq = 0;
                    let mut tick = 0;
                    for (index, arm) in arms.iter().enumerate() {
                        for cycle in 0..half_s * 100 {
                            for offset in arm.offsets {
                                let due_us =
                                    (index as u64 * half_s * 100 + cycle) * CYCLE_US + offset;
                                let due = start + Duration::from_micros(due_us);
                                wait_until(due, &stop)?;
                                let now = Instant::now();
                                let actual_ns = now.duration_since(start).as_nanos() as u64;
                                let wall = unix_now_ns();
                                require(
                                    wall.abs_diff(epoch + actual_ns) < 10_000_000,
                                    "wall clock stepped, invalidate trial",
                                )?;
                                require(
                                    now.duration_since(due) < Duration::from_millis(100),
                                    "sender suspended, invalidate trial",
                                )?;
                                let mut row = Tx {
                                    session,
                                    night: args.night,
                                    index,
                                    name: arm.name,
                                    tick,
                                    seq: None,
                                    due_us,
                                    actual_ns,
                                    wall,
                                    call_ns: 0,
                                };
                                if on_time(due, now, previous_end, floor) {
                                    // Average period on wire. Exact deadlines are in the sender trace.
                                    encode_stamped_v2(
                                        &mut payload,
                                        seq,
                                        actual_ns,
                                        session,
                                        2500,
                                        8,
                                    );
                                    require(
                                        socket.send_to(&payload, cfg.target_addr)? == 41,
                                        "short send",
                                    )?;
                                    let end = Instant::now();
                                    previous_end = Some(end);
                                    row.call_ns = end.duration_since(now).as_nanos() as u64;
                                    row.seq = Some(seq);
                                    seq += 1;
                                }
                                record(&log, row)?;
                                tick += 1;
                            }
                        }
                    }
                    println!("planned={tick} sent={seq} skipped={}", tick - seq);
                    Ok(())
                })?
                .join()
                .map_err(|_| io::Error::other("sender panic"))?
        },
    )
}

struct Rx {
    session: u64,
    seq: u64,
    tx_ns: u64,
    wall: u64,
    meta: sprinkler::net::RxDatagramMeta,
}

fn write_rx(f: &mut BufWriter<File>, r: Rx) -> io::Result<()> {
    write!(f, "{},{},{},{}", r.session, r.seq, r.tx_ns, r.wall)?;
    for value in [
        r.meta.kernel_rx_unix_ns,
        r.meta.rx_socket_drops_raw,
        r.meta.received_dscp.map(u64::from),
    ] {
        write!(f, ",")?;
        if let Some(v) = value {
            write!(f, "{v}")?
        }
    }
    writeln!(f)
}

pub fn receive(args: Receive, stop: Arc<AtomicBool>) -> io::Result<()> {
    require(
        args.bind.ip().is_loopback() || args.session.is_some(),
        "supply --session for remote recording",
    )?;
    let (socket, addr) = bind_sink_socket(args.bind.into())?;
    let caps = configure_sink_rx_metadata(&socket);
    println!(
        "listening={addr} timestamps={} socket_drop_tracking={}",
        caps.kernel_ts_source.as_str(),
        caps.rxq_ovfl_enabled
    );
    with_log(
        &args.output,
        "session,seq,tx_ns,user_unix_ns,kernel_unix_ns,drops_raw,dscp",
        write_rx,
        |log| {
            let end = Instant::now() + Duration::from_secs(args.seconds);
            let mut count = 0;
            let mut buf = [0u8; 2048];
            while Instant::now() < end && !stop.load(Ordering::Relaxed) {
                let meta = match recv_with_metadata(&socket, &mut buf) {
                    Ok(m) => m,
                    Err(e)
                        if matches!(
                            e.kind(),
                            io::ErrorKind::WouldBlock
                                | io::ErrorKind::TimedOut
                                | io::ErrorKind::Interrupted
                        ) =>
                    {
                        continue;
                    }
                    Err(e) => return Err(e),
                };
                let wall = unix_now_ns();
                if meta.bytes_read != 41 {
                    continue;
                }
                let Some(pkt) = decode_stamped_packet(&buf[..41]) else {
                    continue;
                };
                let Some(info) = pkt.v2 else { continue };
                if args.session.is_some_and(|id| info.session_id != id)
                    || info.intended_dscp != 8
                    || info.interval_us != 2500
                {
                    continue;
                }
                record(
                    &log,
                    Rx {
                        session: info.session_id,
                        seq: pkt.seq,
                        tx_ns: pkt.tx_ns,
                        wall,
                        meta,
                    },
                )?;
                count += 1;
            }
            println!("received={count}");
            require(
                !stop.load(Ordering::Relaxed) && count > 0,
                "incomplete receiver run",
            )
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_pair_matches_the_committed_plan() {
        let mut lines = PLAN.lines().skip(1);
        for night in 1..=6 {
            let arms = plan(night);
            assert_eq!(arms.len(), 24);
            for (index, pair) in arms.chunks_exact(2).enumerate() {
                assert_ne!(pair[0].name, pair[1].name);
                let mut phases = vec![];
                for (half, arm) in pair.iter().enumerate() {
                    let fields: Vec<_> = lines.next().unwrap().split(',').collect();
                    assert_eq!(fields[0], night.to_string());
                    assert_eq!(fields[1], (index + 1).to_string());
                    assert_eq!(fields[2], arm.name);
                    phases.push(fields[3]);
                    assert!(arm.offsets.contains(&fields[3].parse::<u64>().unwrap()));
                    assert_eq!(fields[4], (half * 300).to_string());
                    assert_eq!(fields[5], (half * 300 + 30).to_string());
                    assert_eq!(fields[6], (half * 300 + 270).to_string());
                    let [a, b, c, d] = arm.offsets;
                    let mut gaps = [b - a, c - b, d - c, CYCLE_US + a - d];
                    gaps.sort();
                    assert_eq!(
                        gaps,
                        if arm.name == "even" {
                            [2500; 4]
                        } else {
                            [1000, 1000, 1000, 7000]
                        }
                    );
                }
                assert_eq!(phases[0], phases[1]);
            }
        }
        assert!(lines.next().is_none());
    }

    #[test]
    fn late_ticks_and_too_close_transitions_are_skipped() {
        let t = Instant::now();
        let us = Duration::from_micros;
        assert!(on_time(t, t + us(400), None, us(500)));
        assert!(!on_time(t, t + us(401), None, us(500)));
        assert!(!on_time(t + us(300), t + us(300), Some(t), us(500)));
        assert!(on_time(t + us(1000), t + us(1000), Some(t), us(500)));
    }
}
