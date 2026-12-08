//! Opt-in pre-flight target check (`sprinkler probe`).
//!
//! Sends a handful of tiny UDP datagrams over a **connected** UDP socket so the
//! OS surfaces any ICMP `Port Unreachable` reply as `ECONNREFUSED` without
//! requiring `sudo tcpdump`. A clean one-way discard target (such as an owned
//! cloud VM port blocked by an NSG/firewall `DROP` rule, or an active `sink`)
//! returns zero ICMP errors and zero UDP replies.

use std::io;
use std::net::SocketAddr;
use std::thread;
use std::time::{Duration, Instant};

use serde::Serialize;

use crate::config::{Dscp, MAX_PAYLOAD_BYTES, PayloadMode};
use crate::net::create_tx_socket;
use crate::time::{format_utc_rfc3339, unix_now_ns};
use crate::wire::encode_stamped;

#[derive(Debug, Clone)]
pub struct ProbeOptions {
    pub target: SocketAddr,
    pub bind: SocketAddr,
    pub payload_bytes: usize,
    pub payload_mode: PayloadMode,
    pub dscp: Dscp,
    pub ttl: Option<u32>,
    pub count: u32,
    pub spacing: Duration,
    pub wait_after: Duration,
}

#[derive(Debug, Clone, Serialize)]
pub struct ProbeReport {
    pub checked_at_utc: String,
    pub target: SocketAddr,
    pub probes_sent: u32,
    pub dscp_hex: String,
    pub applied_tos_hex: String,
    pub icmp_unreachable: bool,
    pub udp_replies: u32,
    pub send_errors: u32,
    pub last_error: Option<String>,
    pub passed: bool,
    pub verdict: String,
}

/// Sends `opts.count` small UDP probes over a connected socket and checks for
/// ICMP `Port Unreachable` (`ConnectionRefused`) or unexpected UDP replies.
pub fn run_probe(opts: &ProbeOptions) -> io::Result<ProbeReport> {
    let checked_at_utc = format_utc_rfc3339(unix_now_ns());
    let (socket, applied_tos) = create_tx_socket(opts.bind, opts.dscp, opts.ttl)?;
    socket.connect(opts.target)?;
    socket.set_read_timeout(Some(Duration::from_millis(25)))?;

    let mut payload = [0u8; MAX_PAYLOAD_BYTES];
    let slice = &mut payload[..opts.payload_bytes];
    let mut recv_buf = [0u8; 256];

    let start = Instant::now();
    let mut probes_sent: u32 = 0;
    let mut icmp_unreachable = false;
    let mut udp_replies: u32 = 0;
    let mut send_errors: u32 = 0;
    let mut last_error: Option<String> = None;

    for seq in 0..opts.count {
        let tx_ns = start.elapsed().as_nanos() as u64;
        if opts.payload_mode == PayloadMode::Stamped {
            encode_stamped(slice, seq as u64, tx_ns);
        }

        match socket.send(slice) {
            Ok(_) => probes_sent += 1,
            Err(e) if e.kind() == io::ErrorKind::ConnectionRefused => {
                icmp_unreachable = true;
                last_error = Some(e.to_string());
                break;
            }
            Err(e) => {
                send_errors += 1;
                last_error = Some(e.to_string());
            }
        }

        // Drain any immediate ICMP error or UDP reply during spacing window.
        let step_deadline = Instant::now() + opts.spacing;
        while Instant::now() < step_deadline {
            match socket.recv(&mut recv_buf) {
                Ok(_) => udp_replies += 1,
                Err(e) if e.kind() == io::ErrorKind::ConnectionRefused => {
                    icmp_unreachable = true;
                    last_error = Some(e.to_string());
                    break;
                }
                Err(e)
                    if e.kind() == io::ErrorKind::WouldBlock
                        || e.kind() == io::ErrorKind::TimedOut
                        || e.kind() == io::ErrorKind::Interrupted =>
                {
                    if let Ok(Some(so_err)) = socket.take_error() {
                        if so_err.kind() == io::ErrorKind::ConnectionRefused {
                            icmp_unreachable = true;
                        } else {
                            send_errors += 1;
                        }
                        last_error = Some(so_err.to_string());
                        break;
                    }
                }
                Err(e) => {
                    send_errors += 1;
                    last_error = Some(e.to_string());
                    break;
                }
            }
        }
        if icmp_unreachable {
            break;
        }
    }

    // Final settle window to catch delayed ICMP Port Unreachable responses.
    if !icmp_unreachable && !opts.wait_after.is_zero() {
        let end_deadline = Instant::now() + opts.wait_after;
        while Instant::now() < end_deadline {
            match socket.recv(&mut recv_buf) {
                Ok(_) => udp_replies += 1,
                Err(e) if e.kind() == io::ErrorKind::ConnectionRefused => {
                    icmp_unreachable = true;
                    last_error = Some(e.to_string());
                    break;
                }
                Err(e)
                    if e.kind() == io::ErrorKind::WouldBlock
                        || e.kind() == io::ErrorKind::TimedOut
                        || e.kind() == io::ErrorKind::Interrupted =>
                {
                    if let Ok(Some(so_err)) = socket.take_error() {
                        if so_err.kind() == io::ErrorKind::ConnectionRefused {
                            icmp_unreachable = true;
                        } else {
                            send_errors += 1;
                        }
                        last_error = Some(so_err.to_string());
                        break;
                    }
                    thread::sleep(Duration::from_millis(5));
                }
                Err(e) => {
                    send_errors += 1;
                    last_error = Some(e.to_string());
                    break;
                }
            }
        }
    }

    let passed = !icmp_unreachable && udp_replies == 0 && send_errors == 0 && probes_sent > 0;
    let verdict = if icmp_unreachable {
        "ICMP Port Unreachable detected (ECONNREFUSED) — configure a firewall/NSG DROP rule instead of REJECT/closed port".to_string()
    } else if udp_replies > 0 {
        format!(
            "received {udp_replies} unexpected UDP reply packet(s) — target is echoing traffic instead of silently discarding"
        )
    } else if send_errors > 0 || probes_sent == 0 {
        format!(
            "probe encountered socket error: {}",
            last_error.as_deref().unwrap_or("unknown error")
        )
    } else {
        "quiet one-way discard confirmed (zero ICMP Port Unreachable or UDP replies)".to_string()
    };

    Ok(ProbeReport {
        checked_at_utc,
        target: opts.target,
        probes_sent,
        dscp_hex: opts.dscp.tos_hex(),
        applied_tos_hex: format!("0x{:02x}", applied_tos),
        icmp_unreachable,
        udp_replies,
        send_errors,
        last_error,
        passed,
        verdict,
    })
}
