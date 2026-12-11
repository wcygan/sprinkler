use std::io::IsTerminal;

use crate::config::{EffectiveConfig, SpinLeadSpec};
use crate::duration::format_duration;
use crate::pacer::RunSummary;
use crate::probe::ProbeReport;
use crate::selftest::SelftestReport;
use crate::sink::SinkSummary;

/// Returns `true` if stdout is an interactive terminal and `NO_COLOR` is not set.
pub fn use_color() -> bool {
    std::env::var_os("NO_COLOR").is_none() && std::io::stdout().is_terminal()
}

struct Palette {
    color: bool,
}

impl Palette {
    fn auto() -> Self {
        Self { color: use_color() }
    }

    fn style(&self, code: &str, text: &str) -> String {
        if self.color {
            format!("\x1b[{code}m{text}\x1b[0m")
        } else {
            text.to_string()
        }
    }

    fn bold(&self, s: &str) -> String {
        self.style("1", s)
    }

    fn dim(&self, s: &str) -> String {
        self.style("2", s)
    }

    fn cyan(&self, s: &str) -> String {
        self.style("36", s)
    }

    fn bold_cyan(&self, s: &str) -> String {
        self.style("1;36", s)
    }

    fn green(&self, s: &str) -> String {
        self.style("32", s)
    }

    fn yellow(&self, s: &str) -> String {
        self.style("33", s)
    }

    fn red(&self, s: &str) -> String {
        self.style("31", s)
    }

    fn badge_pass(&self) -> String {
        if self.color {
            "\x1b[1;30;42m PASS \x1b[0m".to_string()
        } else {
            "[PASS]".to_string()
        }
    }

    fn badge_fail(&self) -> String {
        if self.color {
            "\x1b[1;37;41m FAIL \x1b[0m".to_string()
        } else {
            "[FAIL]".to_string()
        }
    }

    fn badge_ok(&self, label: &str) -> String {
        if self.color {
            format!("\x1b[1;30;46m {label} \x1b[0m")
        } else {
            format!("[{label}]")
        }
    }

    fn pct_color(&self, pct: f64, limit: f64, text: &str) -> String {
        if pct == 0.0 {
            self.green(text)
        } else if pct <= limit {
            self.yellow(text)
        } else {
            self.red(text)
        }
    }

    fn zero_or_red(&self, count: u64, text: &str) -> String {
        if count == 0 {
            self.green(text)
        } else {
            self.red(text)
        }
    }
}

/// Renders the effective configuration for `sprinkler check` and `sprinkler run --dry-run`.
pub fn format_config_pretty(cfg: &EffectiveConfig, header: &str) -> String {
    let p = Palette::auto();
    let src = cfg
        .source_path
        .as_ref()
        .map(|path| path.display().to_string())
        .unwrap_or_else(|| "<built-in defaults>".to_string());
    let dur = cfg
        .duration
        .map(format_duration)
        .unwrap_or_else(|| "infinite".to_string());
    let spin_mode = match cfg.spin_lead_spec {
        SpinLeadSpec::Adaptive => "adaptive".into(),
        SpinLeadSpec::Auto if cfg.spin_lead_clamped => {
            format!(
                "{} {}",
                format_duration(cfg.spin_lead),
                p.dim("(auto, clamped to 50%)")
            )
        }
        SpinLeadSpec::Auto => format!("{} {}", format_duration(cfg.spin_lead), p.dim("(auto)")),
        SpinLeadSpec::Explicit(_) if cfg.pure_spin => {
            format!(
                "{} {}",
                format_duration(cfg.spin_lead),
                p.yellow("(pure-spin: 1 CPU core)")
            )
        }
        SpinLeadSpec::Explicit(_) => format_duration(cfg.spin_lead),
    };
    let ttl_str = cfg
        .ttl
        .map(|t| t.to_string())
        .unwrap_or_else(|| "os-default".to_string());
    let gap_log = cfg
        .gap_log_path
        .as_ref()
        .map(|path| path.display().to_string())
        .unwrap_or_else(|| "disabled".to_string());
    let tx_log = cfg
        .tx_log_path
        .as_ref()
        .map(|path| path.display().to_string())
        .unwrap_or_else(|| "disabled".to_string());
    let family = if cfg.target_addr.is_ipv6() {
        "IPv6"
    } else {
        "IPv4"
    };

    let row = |k: &str, v: String| format!("  {} {}", p.dim(&format!("{k:<11}")), v);

    [
        format!(
            "{} {}",
            p.badge_ok(header),
            p.bold("sprinkler configuration")
        ),
        row("config", src),
        row(
            "target",
            format!(
                "{} {} {} {}",
                p.bold_cyan(&cfg.target_raw),
                p.dim("->"),
                cfg.target_addr,
                p.dim(&format!("({family})"))
            ),
        ),
        row("bind", cfg.bind_addr.to_string()),
        row(
            "pacing",
            format!(
                "{} {}",
                p.bold(&format_duration(cfg.interval)),
                p.cyan(&format!("({:.2} pps)", cfg.pps))
            ),
        ),
        row(
            "payload",
            format!(
                "{} B ({}) {} {} B wire {}",
                cfg.payload_bytes,
                cfg.payload_mode,
                p.dim("->"),
                cfg.wire_bytes,
                p.cyan(&format!("({:.2} kbps)", cfg.wire_kbps))
            ),
        ),
        row("spin_lead", spin_mode),
        row("duration", dur),
        row("dscp", p.cyan(&cfg.dscp.to_string())),
        row("ttl", ttl_str),
        row(
            "safety",
            format!(
                "min_interval={}, max_wire_kbps={:.1}",
                format_duration(cfg.min_interval),
                cfg.max_wire_kbps
            ),
        ),
        row(
            "telemetry",
            format!(
                "report={}, long_gap={}x, max_long_gap={}%, gap_log={}, tx_log={}",
                format_duration(cfg.report_interval),
                cfg.long_gap_multiplier,
                cfg.max_long_gap_pct,
                gap_log,
                tx_log
            ),
        ),
    ]
    .join("\n")
}

/// Renders the final run summary for `sprinkler run`.
pub fn format_run_summary_pretty(s: &RunSummary, max_long_gap_pct: f64) -> String {
    let p = Palette::auto();
    let badge = if s.strict_passed {
        p.badge_pass()
    } else {
        p.badge_fail()
    };
    let lg_text = format!("{} ({:.3}%)", s.long_gaps, s.long_gap_pct);
    let err_text = s.write_errors.to_string();

    let row = |k: &str, v: String| format!("  {} {}", p.dim(&format!("{k:<11}")), v);

    let mut lines = vec![
        format!(
            "{} {} {}",
            badge,
            p.bold("sprinkler run"),
            p.dim(&format!("-> {}", s.target))
        ),
        row(
            "window",
            format!("{} {} {}", s.started_at_utc, p.dim("->"), s.ended_at_utc),
        ),
        row(
            "transmitted",
            format!(
                "{} pkts ({} B) in {:.3}s",
                p.bold_cyan(&s.packets_sent.to_string()),
                s.bytes_sent,
                s.elapsed_secs
            ),
        ),
        row(
            "rate",
            format!(
                "{} pps  {} kbps wire",
                p.cyan(&format!("{:.1}", s.actual_pps)),
                p.cyan(&format!("{:.1}", s.actual_wire_kbps))
            ),
        ),
        row(
            "tx_gap_us",
            format!(
                "p50={:.0}  p99={:.0}  p999={:.0}  max={:.1}",
                s.tx_gap_p50_us, s.tx_gap_p99_us, s.tx_gap_p999_us, s.max_gap_us
            ),
        ),
        row(
            "pacing",
            format!(
                "long_gaps={}  slipped={}  max_wake_overshoot={:.1}us",
                p.pct_color(s.long_gap_pct, max_long_gap_pct, &lg_text),
                s.slipped_slots,
                s.max_wake_overshoot_us
            ),
        ),
        row(
            "socket",
            format!(
                "write_errors={}  tos={}  spin_lead={:.0}us  qos={}  tx_cpu={}",
                p.zero_or_red(s.write_errors, &err_text),
                p.cyan(&s.applied_tos_hex),
                s.spin_lead_us,
                if s.qos_elevated {
                    "interactive"
                } else {
                    "default"
                },
                s.tx_cpu_pct
                    .map(|c| format!("{c:.1}%"))
                    .unwrap_or_else(|| "n/a".to_string()),
            ),
        ),
    ];

    if let Some(entries) = s.gap_log_entries {
        lines.push(row(
            "gap_log",
            format!("{} entries flushed", p.green(&entries.to_string())),
        ));
    }
    if let Some(entries) = s.tx_log_entries {
        lines.push(row(
            "tx_log",
            format!("{} entries flushed", p.green(&entries.to_string())),
        ));
    }

    lines.join("\n")
}

/// Renders the final summary for `sprinkler sink`.
pub fn format_sink_summary_pretty(s: &SinkSummary) -> String {
    let p = Palette::auto();
    let badge = if s.passed {
        p.badge_pass()
    } else {
        p.badge_fail()
    };
    let row = |k: &str, v: String| format!("  {} {}", p.dim(&format!("{k:<11}")), v);

    let miss_text = if s.loss_accounting_provisional {
        format!("{} ({:.3}%) [provisional]", s.missing, s.loss_pct)
    } else {
        format!("{} ({:.3}%)", s.missing, s.loss_pct)
    };
    let ooo_text = s.out_of_order.to_string();
    let sm_text = s.size_mismatches.to_string();
    let im_text = s.invalid_magic.to_string();
    let ssp_text = s.stale_session_packets.to_string();
    let rxl_text = format!("{} ({:.3}%)", s.rx_long_gaps, s.rx_long_gap_pct);

    let mut lines = vec![
        format!(
            "{} {} {}",
            badge,
            p.bold("sprinkler sink"),
            p.dim(&format!("@ {}", s.bind))
        ),
        row(
            "window",
            format!("{} {} {}", s.started_at_utc, p.dim("->"), s.ended_at_utc),
        ),
        row(
            "packets",
            format!(
                "received={}  missing={}  out_of_order={}  size_mismatches={}  invalid_magic={}  stale_session={}",
                p.bold_cyan(&s.received.to_string()),
                p.zero_or_red(s.missing, &miss_text),
                p.zero_or_red(s.out_of_order, &ooo_text),
                p.zero_or_red(s.size_mismatches, &sm_text),
                p.zero_or_red(s.invalid_magic, &im_text),
                p.zero_or_red(s.stale_session_packets, &ssp_text),
            ),
        ),
        row(
            "tx_gap_us",
            format!(
                "p50={:.1}  p99={:.1}  p999={:.1}  max={:.1}",
                s.tx_gap_p50_us, s.tx_gap_p99_us, s.tx_gap_p999_us, s.tx_gap_max_us
            ),
        ),
        row(
            "rx_gap_us",
            format!(
                "p50={:.1}  p99={:.1}  p999={:.1}  max={:.1}  rx_long_gaps={}",
                s.rx_gap_p50_us,
                s.rx_gap_p99_us,
                s.rx_gap_p999_us,
                s.rx_gap_max_us,
                p.pct_color(s.rx_long_gap_pct, 1.0, &rxl_text),
            ),
        ),
        row(
            "rx_queue_us",
            format!(
                "p50={:.1}  p99={:.1}  p999={:.1}  max={:.1}  src={} ({}/{})  drops={}",
                s.rx_queue_delay_p50_us,
                s.rx_queue_delay_p99_us,
                s.rx_queue_delay_p999_us,
                s.rx_queue_delay_max_us,
                p.cyan(s.kernel_ts_source.as_str()),
                s.kernel_ts_packets,
                s.received,
                p.zero_or_red(s.rx_socket_drops, &s.rx_socket_drops.to_string()),
            ),
        ),
        row(
            "attribution",
            format!(
                "on_time={}  wire_burst={}  vm_read_delay={}  clock_step={}  rx_socket_drop={}  wire_loss={}",
                s.attribution.on_time,
                s.attribution.wire_burst,
                s.attribution.vm_read_delay,
                s.attribution.clock_step,
                s.attribution.rx_socket_drop,
                s.attribution.wire_loss,
            ),
        ),
        row(
            "wire_dscp",
            format!(
                "v2={}/{}  intended={}  received={}  mismatches={}  recv_tos={} ({}/{})",
                s.v2_packets,
                s.received,
                s.intended_dscp
                    .map(|d| d.to_string())
                    .unwrap_or_else(|| "n/a".to_string()),
                s.received_dscp
                    .map(|d| d.to_string())
                    .unwrap_or_else(|| "n/a".to_string()),
                p.zero_or_red(s.dscp_mismatches, &s.dscp_mismatches.to_string()),
                if s.recv_tos_enabled { "on" } else { "off" },
                s.received_tos_packets,
                s.received,
            ),
        ),
    ];

    if s.loss_accounting_provisional {
        lines.push(row(
            "provisional",
            p.yellow(&format!(
                "missing_window_overflow={}  closing_ledger_overflow={}",
                s.missing_window_overflow, s.closing_ledger_overflow
            )),
        ));
    }

    if let Some(entries) = s.event_log_entries {
        lines.push(row(
            "event_log",
            format!("{} entries flushed", p.green(&entries.to_string())),
        ));
    }

    if !s.failures.is_empty() {
        lines.push(format!("  {}", p.red("failures:")));
        for f in &s.failures {
            lines.push(format!("    {} {}", p.red("•"), f));
        }
    }

    lines.join("\n")
}

/// Renders the final report for `sprinkler selftest`.
pub fn format_selftest_pretty(r: &SelftestReport) -> String {
    let p = Palette::auto();
    let badge = if r.passed {
        p.badge_pass()
    } else {
        p.badge_fail()
    };
    let row = |k: &str, v: String| format!("  {} {}", p.dim(&format!("{k:<11}")), v);

    let tos_str = if r.dscp_verified {
        p.green(&format!("{} (verified)", r.sender.applied_tos_hex))
    } else {
        p.red(&format!(
            "{} (expected {})",
            r.sender.applied_tos_hex, r.sender.dscp_hex
        ))
    };
    let s_lg = format!("{} ({:.3}%)", r.sender.long_gaps, r.sender.long_gap_pct);
    let r_lg = format!(
        "{} ({:.3}%)",
        r.receiver.rx_long_gaps, r.receiver.rx_long_gap_pct
    );

    let mut lines = vec![
        format!(
            "{} {} {}",
            badge,
            p.bold("sprinkler selftest"),
            p.dim(&format!(
                "(duration={:.2}s, wall={:.3}s, overshoot={:.1}ms)",
                r.duration_secs, r.wall_elapsed_secs, r.shutdown_overshoot_ms
            ))
        ),
        row(
            "sender",
            format!(
                "sent={} (expected~={})  errors={}  long_gaps={}  p99={:.0}us  max={:.1}us  tos={}",
                p.bold_cyan(&r.sender.packets_sent.to_string()),
                r.expected_packets,
                p.zero_or_red(r.sender.write_errors, &r.sender.write_errors.to_string()),
                p.pct_color(r.sender.long_gap_pct, 1.0, &s_lg),
                r.sender.tx_gap_p99_us,
                r.sender.max_gap_us,
                tos_str,
            ),
        ),
        row(
            "receiver",
            format!(
                "recv={}  missing={}  ooo={}  size_err={}  rx_long_gaps={}  p50={:.1}us  p99={:.1}us  p999={:.1}us  max={:.1}us",
                p.bold_cyan(&r.receiver.received.to_string()),
                p.zero_or_red(r.receiver.missing, &r.receiver.missing.to_string()),
                p.zero_or_red(
                    r.receiver.out_of_order,
                    &r.receiver.out_of_order.to_string()
                ),
                p.zero_or_red(
                    r.receiver.size_mismatches,
                    &r.receiver.size_mismatches.to_string()
                ),
                p.pct_color(r.receiver.rx_long_gap_pct, 1.0, &r_lg),
                r.receiver.rx_gap_p50_us,
                r.receiver.rx_gap_p99_us,
                r.receiver.rx_gap_p999_us,
                r.receiver.rx_gap_max_us,
            ),
        ),
    ];

    if !r.failures.is_empty() {
        lines.push(format!("  {}", p.red("failures:")));
        for f in &r.failures {
            lines.push(format!("    {} {}", p.red("•"), f));
        }
    }

    lines.join("\n")
}

/// Renders the final report for `sprinkler probe`.
pub fn format_probe_pretty(r: &ProbeReport) -> String {
    let p = Palette::auto();
    let badge = if r.passed {
        p.badge_pass()
    } else {
        p.badge_fail()
    };
    let row = |k: &str, v: String| format!("  {} {}", p.dim(&format!("{k:<11}")), v);
    let icmp_str = if r.icmp_unreachable {
        p.red("yes (ECONNREFUSED)")
    } else {
        p.green("no")
    };
    let verdict_str = if r.passed {
        p.green(&r.verdict)
    } else {
        p.red(&r.verdict)
    };

    [
        format!(
            "{} {} {}",
            badge,
            p.bold("sprinkler probe"),
            p.dim(&format!("-> {}", r.target))
        ),
        row("checked_at", r.checked_at_utc.clone()),
        row(
            "probes",
            format!(
                "sent={}  icmp_unreachable={}  udp_replies={}  send_errors={}",
                p.bold_cyan(&r.probes_sent.to_string()),
                icmp_str,
                p.zero_or_red(r.udp_replies as u64, &r.udp_replies.to_string()),
                p.zero_or_red(r.send_errors as u64, &r.send_errors.to_string()),
            ),
        ),
        row(
            "socket",
            format!(
                "tos={} {}",
                p.cyan(&r.applied_tos_hex),
                p.dim(&format!("(requested {})", r.dscp_hex))
            ),
        ),
        row("verdict", verdict_str),
    ]
    .join("\n")
}
