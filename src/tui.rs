use std::io;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

use crossterm::event::{self, Event, KeyCode, KeyModifiers};
use crossterm::execute;
use crossterm::terminal::{
    EnterAlternateScreen, LeaveAlternateScreen, disable_raw_mode, enable_raw_mode,
};
use ratatui::Terminal;
use ratatui::backend::CrosstermBackend;
use ratatui::layout::{Constraint, Direction, Layout};
use ratatui::style::{Color, Modifier, Style};
use ratatui::text::{Line, Span};
use ratatui::widgets::{Block, Borders, Gauge, Paragraph, Sparkline};

use crate::config::EffectiveConfig;
use crate::duration::format_duration;
use crate::pacer::LiveStats;
use crate::sink::{LiveSinkStats, SinkOptions};

/// RAII guard that ensures raw mode and alternate screen are always restored on exit or panic.
struct TerminalGuard {
    terminal: Terminal<CrosstermBackend<io::Stdout>>,
}

impl TerminalGuard {
    fn enter() -> io::Result<Self> {
        enable_raw_mode()?;
        let mut stdout = io::stdout();
        execute!(stdout, EnterAlternateScreen)?;
        let backend = CrosstermBackend::new(stdout);
        let terminal = Terminal::new(backend)?;
        Ok(Self { terminal })
    }
}

impl Drop for TerminalGuard {
    fn drop(&mut self) {
        let _ = disable_raw_mode();
        let _ = execute!(self.terminal.backend_mut(), LeaveAlternateScreen);
        let _ = self.terminal.show_cursor();
    }
}

fn poll_quit_key(timeout: Duration) -> io::Result<bool> {
    if event::poll(timeout)?
        && let Event::Key(key) = event::read()?
    {
        let is_quit = matches!(key.code, KeyCode::Char('q') | KeyCode::Esc)
            || (key.code == KeyCode::Char('c') && key.modifiers.contains(KeyModifiers::CONTROL));
        return Ok(is_quit);
    }
    Ok(false)
}

/// Runs the live `ratatui` dashboard for `sprinkler run` until `done` or `shutdown` is set
/// (or the user presses `q`, `Esc`, or `Ctrl-C`).
pub fn run_pacer_tui(
    cfg: &EffectiveConfig,
    stats: Arc<LiveStats>,
    shutdown: Arc<AtomicBool>,
    done: Arc<AtomicBool>,
) -> io::Result<()> {
    let mut guard = TerminalGuard::enter()?;
    let started = Instant::now();

    while !done.load(Ordering::Relaxed) && !shutdown.load(Ordering::Relaxed) {
        let sent = stats.packets_sent.load(Ordering::Relaxed);
        let bytes = stats.bytes_sent.load(Ordering::Relaxed);
        let errors = stats.write_errors.load(Ordering::Relaxed);
        let long_gaps = stats.long_gaps.load(Ordering::Relaxed);
        let slipped = stats.slipped_slots.load(Ordering::Relaxed);
        let max_gap_us = stats.max_gap_ns.load(Ordering::Relaxed) as f64 / 1000.0;
        let last_gap_us = stats.last_gap_ns.load(Ordering::Relaxed) as f64 / 1000.0;
        let spark_data = stats.recent_gaps_us.snapshot();

        let elapsed = started.elapsed();
        let elapsed_secs = elapsed.as_secs_f64().max(1e-9);
        let actual_pps = sent as f64 / elapsed_secs;
        let actual_kbps = (sent as f64 * cfg.wire_bytes as f64 * 8.0) / (elapsed_secs * 1000.0);
        let lg_pct = if sent > 1 {
            (long_gaps as f64 / (sent - 1) as f64) * 100.0
        } else {
            0.0
        };

        let gap_color = if long_gaps == 0 {
            Color::Green
        } else if lg_pct <= cfg.max_long_gap_pct {
            Color::Yellow
        } else {
            Color::Red
        };

        guard.terminal.draw(|f| {
            let chunks = Layout::default()
                .direction(Direction::Vertical)
                .margin(1)
                .constraints([
                    Constraint::Length(3), // Header / target bar
                    Constraint::Length(3), // Progress gauge
                    Constraint::Length(6), // Metrics row
                    Constraint::Min(6),    // Sparkline
                    Constraint::Length(1), // Footer help
                ])
                .split(f.area());

            // 1. Header
            let header = Paragraph::new(Line::from(vec![
                Span::styled(
                    " SPRINKLER ",
                    Style::default()
                        .fg(Color::Black)
                        .bg(Color::Cyan)
                        .add_modifier(Modifier::BOLD),
                ),
                Span::raw("  target "),
                Span::styled(
                    cfg.target_addr.to_string(),
                    Style::default()
                        .fg(Color::Cyan)
                        .add_modifier(Modifier::BOLD),
                ),
                Span::raw("  │  interval "),
                Span::styled(
                    format_duration(cfg.interval),
                    Style::default()
                        .fg(Color::White)
                        .add_modifier(Modifier::BOLD),
                ),
                Span::raw("  │  payload "),
                Span::styled(
                    format!("{} B ({} B wire)", cfg.payload_bytes, cfg.wire_bytes),
                    Style::default().fg(Color::White),
                ),
                Span::raw("  │  DSCP "),
                Span::styled(cfg.dscp.to_string(), Style::default().fg(Color::Magenta)),
            ]))
            .block(
                Block::default()
                    .borders(Borders::ALL)
                    .title("One-Way UDP Pacer"),
            );
            f.render_widget(header, chunks[0]);

            // 2. Duration Gauge
            let (ratio, label) = match cfg.duration {
                Some(total) => {
                    let r = (elapsed.as_secs_f64() / total.as_secs_f64()).clamp(0.0, 1.0);
                    let rem = total.saturating_sub(elapsed);
                    (
                        r,
                        format!(
                            "elapsed {:.1}s / {}  (remaining {})",
                            elapsed_secs,
                            format_duration(total),
                            format_duration(rem)
                        ),
                    )
                }
                None => (
                    1.0,
                    format!("elapsed {:.1}s  (infinite mode)", elapsed_secs),
                ),
            };
            let gauge = Gauge::default()
                .block(Block::default().borders(Borders::ALL).title("Progress"))
                .gauge_style(Style::default().fg(Color::Cyan).bg(Color::DarkGray))
                .ratio(ratio)
                .label(label);
            f.render_widget(gauge, chunks[1]);

            // 3. Metrics columns
            let cols = Layout::default()
                .direction(Direction::Horizontal)
                .constraints([
                    Constraint::Percentage(34),
                    Constraint::Percentage(33),
                    Constraint::Percentage(33),
                ])
                .split(chunks[2]);

            let tx_card = Paragraph::new(vec![
                Line::from(vec![
                    Span::styled("Packets: ", Style::default().fg(Color::DarkGray)),
                    Span::styled(
                        sent.to_string(),
                        Style::default()
                            .fg(Color::Cyan)
                            .add_modifier(Modifier::BOLD),
                    ),
                ]),
                Line::from(vec![
                    Span::styled("Rate:    ", Style::default().fg(Color::DarkGray)),
                    Span::styled(
                        format!("{:.1} pps", actual_pps),
                        Style::default().fg(Color::Green),
                    ),
                ]),
                Line::from(vec![
                    Span::styled("Wire:    ", Style::default().fg(Color::DarkGray)),
                    Span::styled(
                        format!("{:.1} kbps ({} B)", actual_kbps, bytes),
                        Style::default().fg(Color::White),
                    ),
                ]),
            ])
            .block(Block::default().borders(Borders::ALL).title("Throughput"));
            f.render_widget(tx_card, cols[0]);

            let pace_card = Paragraph::new(vec![
                Line::from(vec![
                    Span::styled("Long gaps: ", Style::default().fg(Color::DarkGray)),
                    Span::styled(
                        format!("{} ({:.3}%)", long_gaps, lg_pct),
                        Style::default().fg(gap_color).add_modifier(Modifier::BOLD),
                    ),
                ]),
                Line::from(vec![
                    Span::styled("Last gap:  ", Style::default().fg(Color::DarkGray)),
                    Span::raw(format!("{:.1} us", last_gap_us)),
                ]),
                Line::from(vec![
                    Span::styled("Max gap:   ", Style::default().fg(Color::DarkGray)),
                    Span::styled(
                        format!("{:.1} us", max_gap_us),
                        Style::default().fg(Color::Yellow),
                    ),
                ]),
            ])
            .block(
                Block::default()
                    .borders(Borders::ALL)
                    .title("Pacing Jitter"),
            );
            f.render_widget(pace_card, cols[1]);

            let health_card = Paragraph::new(vec![
                Line::from(vec![
                    Span::styled("Errors:    ", Style::default().fg(Color::DarkGray)),
                    Span::styled(
                        errors.to_string(),
                        Style::default()
                            .fg(if errors == 0 {
                                Color::Green
                            } else {
                                Color::Red
                            })
                            .add_modifier(Modifier::BOLD),
                    ),
                ]),
                Line::from(vec![
                    Span::styled("Slipped:   ", Style::default().fg(Color::DarkGray)),
                    Span::raw(slipped.to_string()),
                ]),
                Line::from(vec![
                    Span::styled("Spin lead: ", Style::default().fg(Color::DarkGray)),
                    if cfg.pure_spin {
                        Span::styled(
                            format!("{} (pure-spin)", format_duration(cfg.spin_lead)),
                            Style::default().fg(Color::Yellow),
                        )
                    } else if cfg.spin_lead_clamped {
                        Span::raw(format!("{} (50% cap)", format_duration(cfg.spin_lead)))
                    } else {
                        Span::raw(format_duration(cfg.spin_lead))
                    },
                ]),
            ])
            .block(Block::default().borders(Borders::ALL).title("Health"));
            f.render_widget(health_card, cols[2]);

            // 4. Sparkline of recent inter-packet TX gaps (us)
            let spark = Sparkline::default()
                .block(
                    Block::default()
                        .borders(Borders::ALL)
                        .title("Recent TX Inter-Packet Gaps (us)"),
                )
                .data(&spark_data)
                .style(Style::default().fg(Color::Cyan));
            f.render_widget(spark, chunks[3]);

            // 5. Footer
            let footer = Paragraph::new(Line::from(vec![
                Span::styled(" q ", Style::default().fg(Color::Black).bg(Color::DarkGray)),
                Span::raw(" or "),
                Span::styled(
                    " Ctrl-C ",
                    Style::default().fg(Color::Black).bg(Color::DarkGray),
                ),
                Span::raw(" stop cleanly and print summary"),
            ]));
            f.render_widget(footer, chunks[4]);
        })?;

        if poll_quit_key(Duration::from_millis(80))? {
            shutdown.store(true, Ordering::Relaxed);
            break;
        }
    }

    Ok(())
}

/// Runs the live `ratatui` dashboard for `sprinkler sink`.
pub fn run_sink_tui(
    opts: &SinkOptions,
    stats: Arc<LiveSinkStats>,
    shutdown: Arc<AtomicBool>,
    done: Arc<AtomicBool>,
) -> io::Result<()> {
    let mut guard = TerminalGuard::enter()?;
    let started = Instant::now();

    while !done.load(Ordering::Relaxed) && !shutdown.load(Ordering::Relaxed) {
        let received = stats.received.load(Ordering::Relaxed);
        let missing = stats.missing.load(Ordering::Relaxed);
        let ooo = stats.out_of_order.load(Ordering::Relaxed);
        let size_err = stats.size_mismatches.load(Ordering::Relaxed);
        let rx_long = stats.rx_long_gaps.load(Ordering::Relaxed);
        let max_rx_us = stats.max_rx_gap_ns.load(Ordering::Relaxed) as f64 / 1000.0;
        let last_rx_us = stats.last_rx_gap_ns.load(Ordering::Relaxed) as f64 / 1000.0;
        let spark_data = stats.recent_rx_gaps_us.snapshot();

        let elapsed = started.elapsed();
        let elapsed_secs = elapsed.as_secs_f64().max(1e-9);
        let rx_pps = received as f64 / elapsed_secs;
        let rx_lg_pct = if received > 1 {
            (rx_long as f64 / (received - 1) as f64) * 100.0
        } else {
            0.0
        };

        guard.terminal.draw(|f| {
            let chunks = Layout::default()
                .direction(Direction::Vertical)
                .margin(1)
                .constraints([
                    Constraint::Length(3),
                    Constraint::Length(6),
                    Constraint::Min(6),
                    Constraint::Length(1),
                ])
                .split(f.area());

            let header = Paragraph::new(Line::from(vec![
                Span::styled(
                    " SPRINKLER SINK ",
                    Style::default()
                        .fg(Color::Black)
                        .bg(Color::Green)
                        .add_modifier(Modifier::BOLD),
                ),
                Span::raw("  listening on "),
                Span::styled(
                    opts.bind.to_string(),
                    Style::default()
                        .fg(Color::Cyan)
                        .add_modifier(Modifier::BOLD),
                ),
                Span::raw("  │  elapsed "),
                Span::raw(format!("{:.1}s", elapsed_secs)),
            ]))
            .block(Block::default().borders(Borders::ALL).title("UDP Receiver"));
            f.render_widget(header, chunks[0]);

            let cols = Layout::default()
                .direction(Direction::Horizontal)
                .constraints([Constraint::Percentage(50), Constraint::Percentage(50)])
                .split(chunks[1]);

            let rx_card = Paragraph::new(vec![
                Line::from(vec![
                    Span::styled("Received: ", Style::default().fg(Color::DarkGray)),
                    Span::styled(
                        format!("{} ({:.1} pps)", received, rx_pps),
                        Style::default()
                            .fg(Color::Cyan)
                            .add_modifier(Modifier::BOLD),
                    ),
                ]),
                Line::from(vec![
                    Span::styled("Missing:  ", Style::default().fg(Color::DarkGray)),
                    Span::styled(
                        missing.to_string(),
                        Style::default()
                            .fg(if missing == 0 {
                                Color::Green
                            } else {
                                Color::Red
                            })
                            .add_modifier(Modifier::BOLD),
                    ),
                ]),
                Line::from(vec![
                    Span::styled(
                        "Reorders / Size err: ",
                        Style::default().fg(Color::DarkGray),
                    ),
                    Span::styled(
                        format!("{} / {}", ooo, size_err),
                        Style::default().fg(if ooo == 0 && size_err == 0 {
                            Color::Green
                        } else {
                            Color::Red
                        }),
                    ),
                ]),
            ])
            .block(Block::default().borders(Borders::ALL).title("Integrity"));
            f.render_widget(rx_card, cols[0]);

            let gap_card = Paragraph::new(vec![
                Line::from(vec![
                    Span::styled("RX long gaps: ", Style::default().fg(Color::DarkGray)),
                    Span::styled(
                        format!("{} ({:.3}%)", rx_long, rx_lg_pct),
                        Style::default().fg(if rx_long == 0 {
                            Color::Green
                        } else if rx_lg_pct <= opts.max_long_gap_pct {
                            Color::Yellow
                        } else {
                            Color::Red
                        }),
                    ),
                ]),
                Line::from(vec![
                    Span::styled("Last RX gap:  ", Style::default().fg(Color::DarkGray)),
                    Span::raw(format!("{:.1} us", last_rx_us)),
                ]),
                Line::from(vec![
                    Span::styled("Max RX gap:   ", Style::default().fg(Color::DarkGray)),
                    Span::styled(
                        format!("{:.1} us", max_rx_us),
                        Style::default().fg(Color::Yellow),
                    ),
                ]),
            ])
            .block(Block::default().borders(Borders::ALL).title("RX Timing"));
            f.render_widget(gap_card, cols[1]);

            let spark = Sparkline::default()
                .block(
                    Block::default()
                        .borders(Borders::ALL)
                        .title("Recent RX Inter-Packet Gaps (us)"),
                )
                .data(&spark_data)
                .style(Style::default().fg(Color::Green));
            f.render_widget(spark, chunks[2]);

            let footer = Paragraph::new(Line::from(vec![
                Span::styled(" q ", Style::default().fg(Color::Black).bg(Color::DarkGray)),
                Span::raw(" or "),
                Span::styled(
                    " Ctrl-C ",
                    Style::default().fg(Color::Black).bg(Color::DarkGray),
                ),
                Span::raw(" stop cleanly and print summary"),
            ]));
            f.render_widget(footer, chunks[3]);
        })?;

        if poll_quit_key(Duration::from_millis(80))? {
            shutdown.store(true, Ordering::Relaxed);
            break;
        }
    }

    Ok(())
}
