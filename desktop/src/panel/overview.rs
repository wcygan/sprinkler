use super::*;
use gpui::{
    Bounds, PathBuilder, canvas, linear_color_stop, linear_gradient, point, quad, rgba, size,
};
use std::time::{Duration, Instant};

fn number(n: u64) -> String {
    let digits = n.to_string();
    let mut s = String::new();
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            s.push(',')
        }
        s.push(c);
    }
    s
}

const SPAN: Duration = Duration::from_secs(60);
pub(super) fn sample(
    history: &mut std::collections::VecDeque<(Instant, f64)>,
    previous: &Value,
    current: &Value,
    now: Instant,
) {
    if previous["session"] != current["session"] {
        history.clear();
    }
    if !current["session"].is_string()
        || !matches!(current["observed"].as_str(), Some("running" | "degraded"))
    {
        history.clear();
        return;
    }
    history.retain(|(t, _)| now.duration_since(*t) <= SPAN);
    if let Some(rate) = current["pps"].as_f64() {
        history.push_back((now, rate));
    }
}

impl Panel {
    fn graph(&self, t: Theme, target: f64) -> impl IntoElement {
        let points: Vec<_> = self
            .history
            .iter()
            .map(|(when, rate)| {
                let age = self.history.back().unwrap().0.duration_since(*when);
                (
                    1. - age.as_secs_f32() / SPAN.as_secs_f32(),
                    (*rate - target) as f32,
                )
            })
            .collect();
        let scale = points
            .iter()
            .map(|(_, d)| d.abs())
            .fold((target as f32 * 0.025).max(1.), f32::max);
        canvas(
            |_, _, _| (),
            move |bounds, _, window, _| {
                let mid = bounds.origin.y + bounds.size.height * 0.5;
                let mut grid = PathBuilder::stroke(px(1.));
                for i in 0..=4 {
                    let x = bounds.origin.x + bounds.size.width * (i as f32 / 4.);
                    grid.move_to(point(x, bounds.origin.y));
                    grid.line_to(point(x, bounds.bottom()));
                }
                if let Ok(path) = grid.build() {
                    window.paint_path(path, rgb(t.rule));
                }
                let mut line = PathBuilder::stroke(px(1.)).dash_array(&[px(3.), px(3.)]);
                line.move_to(point(bounds.origin.x, mid));
                line.line_to(point(bounds.right(), mid));
                if let Ok(path) = line.build() {
                    window.paint_path(path, rgb(t.secondary));
                }
                let mut stroke = PathBuilder::stroke(px(1.8));
                let mut fill = PathBuilder::fill();
                let mut last = None;
                for (x, delta) in points {
                    let p = point(
                        bounds.origin.x + bounds.size.width * x,
                        mid - bounds.size.height * (0.44 * delta / scale),
                    );
                    if last.is_none() {
                        fill.move_to(point(p.x, bounds.bottom()));
                        stroke.move_to(p)
                    } else {
                        stroke.line_to(p)
                    }
                    fill.line_to(p);
                    last = Some(p);
                }
                if let Some(p) = last {
                    fill.line_to(point(p.x, bounds.bottom()));
                    fill.close();
                    if let Ok(path) = fill.build() {
                        window.paint_path(
                            path,
                            linear_gradient(
                                180.,
                                linear_color_stop(rgba(t.accent << 8 | 0x48), 0.),
                                linear_color_stop(rgba(t.accent << 8 | 0x04), 1.),
                            ),
                        );
                    }
                }
                if let Ok(path) = stroke.build() {
                    window.paint_path(path, rgb(t.accent))
                }
                if let Some(p) = last {
                    let dot = Bounds::new(point(p.x - px(3.), p.y - px(3.)), size(px(6.), px(6.)));
                    window.paint_quad(quad(
                        dot,
                        px(3.),
                        rgb(t.accent),
                        px(0.),
                        rgb(t.accent),
                        Default::default(),
                    ));
                }
            },
        )
        .w_full()
        .h(px(79.))
    }

    fn refresh(&self, t: Theme, cx: &mut Context<Self>) -> Div {
        let mut options = t.segments();
        for seconds in [2, 10] {
            options = options.child(
                t.segment(
                    100 + seconds as usize,
                    &format!("Refresh every {seconds} seconds"),
                    &format!("{seconds} s"),
                    self.interval == seconds,
                )
                .on_click(cx.listener(move |p, _, _, cx| {
                    if p.interval != seconds {
                        p.interval = seconds;
                        let _ = p.commands.send(Action::Refresh(seconds));
                        cx.notify()
                    }
                })),
            );
        }
        line().child(t.subtitle("Refresh")).child(options)
    }

    fn unavailable(&self, t: Theme, cx: &mut Context<Self>) -> Div {
        let (symbol, label, hint) = match self.status["observed"].as_str() {
            Some("unpaired") => (
                Icon::Server,
                "Pair a sender",
                "Run setup from your Sprinkler checkout, then reopen this window.",
            ),
            Some("connecting") => (
                Icon::Server,
                "Connecting…",
                "Reading the sender’s current settings and activity.",
            ),
            Some("disconnected") if self.local => (
                Icon::WifiOff,
                "Sender unavailable",
                "Check the local service and state directory. Sprinkler will retry automatically.",
            ),
            Some("disconnected") => (
                Icon::WifiOff,
                "Connection lost",
                "Check your network and SSH connection. The sender may still be running. Sprinkler will retry automatically.",
            ),
            _ => (
                Icon::CircleAlert,
                "Status unavailable",
                "Check that the controller and sender use compatible versions.",
            ),
        };
        let mut center = col()
            .flex_1()
            .justify_center()
            .items_center()
            .gap_3()
            .text_center()
            .child(icon(symbol, 32.).text_color(rgb(t.secondary)))
            .child(title(label))
            .child(
                div()
                    .max_w(px(318.))
                    .text_color(rgb(t.secondary))
                    .child(hint),
            );
        if self.status["observed"] == "unpaired" {
            center = center.child(t.group().py_2().child(if cfg!(windows) {
                "py desktop/install.py --pair-only"
            } else {
                "python3 desktop/install.py --pair-only"
            }));
        } else if self.status["observed"] != "connecting" {
            center = center
                .when(!self.message.is_empty(), |s| {
                    s.child(t.subtitle(self.message.clone()))
                })
                .child(
                    t.button(40, "Retry now")
                        .child("Retry now")
                        .on_click(cx.listener(|p, _, _, cx| {
                            p.status = serde_json::json!({"observed":"connecting"});
                            let _ = p.commands.send(Action::Request("status".into()));
                            cx.notify()
                        })),
                );
        }
        pane().child(center)
    }

    pub(super) fn overview(&self, t: Theme, cx: &mut Context<Self>) -> Div {
        let v = &self.status;
        let cfg = &v["effective"];
        if self.active().is_empty() {
            return self.unavailable(t, cx);
        }
        let state = v["observed"].as_str().unwrap_or_default();
        let (label, color, hint) = match state {
            "running" => ("Running", t.good, ""),
            "degraded" => (
                "Degraded",
                t.warn,
                "Check the gap rate and write errors below.",
            ),
            "stale" => (
                "No progress",
                t.warn,
                "Packet counts have stopped advancing. Check the sender.",
            ),
            "paused" => (
                "Paused",
                t.secondary,
                "Resume to start a new session with fresh counters.",
            ),
            "starting" => ("Starting", t.accent, "Waiting for the first sample…"),
            "stopped" => (
                "Stopped",
                t.secondary,
                "Start the service locally to begin sending.",
            ),
            "failed" => (
                "Failed",
                t.bad,
                "Check the sender logs before restarting on the host.",
            ),
            _ => (
                "Unknown",
                t.warn,
                "Check that the sender and controller versions are compatible.",
            ),
        };
        let mut header = row().h(px(74.)).flex_shrink_0().child(
            line().gap(px(14.)).child(title("Overview")).child(
                line()
                    .id("status")
                    .role(Role::Status)
                    .aria_label(label)
                    .gap(px(6.))
                    .child(dot(color))
                    .child(div().text_color(rgb(t.secondary)).child(label)),
            ),
        );
        let paused = v["requested"] == "paused";
        if self.pending.is_some() {
            header = header.child(t.subtitle("Applying…"));
        } else if self.can_control() && (paused || v["requested"] == "running") {
            let (text, command, symbol) = if paused {
                ("Resume", "resume", Icon::Play)
            } else {
                ("Pause", "pause", Icon::Pause)
            };
            header = header.child(
                t.button(40, text)
                    .child(icon(symbol, 14.).text_color(rgb(t.ink)))
                    .child(text)
                    .on_click(cx.listener(move |p, _, _, cx| p.send(command.into(), cx))),
            );
        }
        let target = cfg["pps"].as_f64().unwrap_or_default();
        let active = matches!(state, "running" | "degraded") && v["pps"].is_number();
        let rate = if active {
            format!("{:.1}", v["pps"].as_f64().unwrap())
        } else if matches!(state, "paused" | "stopped") {
            "0".into()
        } else {
            "—".into()
        };
        let mut chart = t.group().py(px(14.)).child(
            row()
                .items_start()
                .child(
                    col()
                        .id("rate")
                        .role(Role::Group)
                        .aria_label(format!(
                            "Send rate {rate} packets per second, target {target:.1}"
                        ))
                        .child(t.subtitle("Send rate").font_weight(FontWeight::MEDIUM))
                        .child(
                            line()
                                .items_baseline()
                                .gap(px(6.))
                                .child(
                                    div()
                                        .text_size(px(31.))
                                        .line_height(px(39.))
                                        .font_weight(FontWeight::SEMIBOLD)
                                        .child(rate),
                                )
                                .child(div().text_color(rgb(t.secondary)).child("pps")),
                        ),
                )
                .child(
                    line()
                        .child(div().w(px(15.)).h(px(1.)).bg(rgb(t.secondary)))
                        .child(t.subtitle(format!("Target  {target:.1} pps"))),
                ),
        );
        if active {
            chart = chart
                .child(div().mt(px(5.)).px(px(3.)).child(self.graph(t, target)))
                .child(
                    row()
                        .mt(px(5.))
                        .text_size(px(11.))
                        .text_color(rgb(t.secondary))
                        .child("60 s ago")
                        .child("45 s")
                        .child("30 s")
                        .child("15 s")
                        .child("Now"),
                );
        }
        if !hint.is_empty() {
            chart = chart.child(t.subtitle(hint).mt_2());
        }
        let count = |key: &str| number(v[key].as_u64().unwrap_or_default());
        let pct = v["long_gap_pct"].as_f64().unwrap_or_default();
        let metrics = if active {
            [
                ("Packets sent", count("packets_sent"), false),
                (
                    "Long gaps",
                    format!("{}  ({pct:.3}%)", count("long_gaps")),
                    pct > cfg["max_long_gap_pct"].as_f64().unwrap_or(1.),
                ),
                (
                    "Worst gap",
                    format!(
                        "{:.2} ms",
                        v["max_gap_us"].as_f64().unwrap_or_default() / 1000.
                    ),
                    false,
                ),
                ("Slipped slots", count("slipped_slots"), false),
                (
                    "Write errors",
                    count("write_errors"),
                    v["write_errors"].as_u64().unwrap_or_default() > 0,
                ),
            ]
        } else {
            [
                (
                    "Packet interval",
                    format!("{} µs", cfg["interval_us"].as_f64().unwrap_or_default()),
                    false,
                ),
                ("Payload", format!("{} bytes", cfg["payload_bytes"]), false),
                (
                    "Traffic class",
                    cfg["dscp_label"]
                        .as_str()
                        .unwrap_or("—")
                        .to_ascii_uppercase(),
                    false,
                ),
                (
                    "Spin lead",
                    format!("{} µs", cfg["spin_lead_us"].as_f64().unwrap_or_default()),
                    false,
                ),
                (
                    "Wire rate",
                    format!("{:.1} kbps", cfg["wire_kbps"].as_f64().unwrap_or_default()),
                    false,
                ),
            ]
        };
        let mut table = t.group();
        for (i, (name, value, alert)) in metrics.into_iter().enumerate() {
            table = table.child(
                row()
                    .id(("metric", i))
                    .role(Role::Label)
                    .aria_label(format!("{name}, {value}"))
                    .h(px(35.))
                    .when(i > 0, |s| s.border_t_1().border_color(rgb(t.rule)))
                    .child(div().text_color(rgb(t.secondary)).child(name))
                    .child(
                        div()
                            .font_weight(FontWeight::MEDIUM)
                            .text_color(rgb(if alert { t.bad } else { t.ink }))
                            .child(value),
                    ),
            );
        }
        let section = row()
            .mt(px(15.))
            .mb(px(7.))
            .child(heading(if active {
                "Session"
            } else {
                "Profile settings"
            }))
            .child(
                t.control(
                    41,
                    &format!("View profile {}", self.profile_label(self.active())),
                )
                .max_w(px(230.))
                .h(px(25.))
                .px(px(5.))
                .text_color(rgb(t.accent))
                .gap(px(3.))
                .child(
                    div()
                        .truncate()
                        .child(self.profile_label(self.active()).to_owned()),
                )
                .child(icon(Icon::ChevronRight, 14.).text_color(rgb(t.accent)))
                .on_click(cx.listener(|p, _, w, cx| {
                    p.navigate(Destination::Profile(p.active().to_owned()), w, cx)
                })),
            );
        let info = if self.message.is_empty() {
            format!("Sample age  {} ms", v["sample_age_ms"])
        } else {
            self.message.clone()
        };
        pane()
            .child(header)
            .child(content().child(chart).child(section).child(table))
            .child(footer(t).child(t.subtitle(info)).child(self.refresh(t, cx)))
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    #[test]
    fn counters_group_complete_thousands() {
        assert_eq!(number(0), "0");
        assert_eq!(number(999), "999");
        assert_eq!(number(1234567), "1,234,567");
    }

    #[test]
    fn chart_uses_only_recent_samples_from_one_live_session() {
        let now = Instant::now();
        let mut history = Default::default();
        let first = json!({"observed":"running","session":"a","pps":600});
        let second = json!({"observed":"degraded","session":"b","pps":450});
        sample(&mut history, &Value::Null, &first, now);
        sample(&mut history, &first, &first, now + SPAN);
        assert_eq!(history.len(), 2);
        let later = now + SPAN + Duration::from_secs(1);
        sample(&mut history, &first, &first, later);
        assert_eq!(history.len(), 2);
        sample(&mut history, &first, &second, later);
        assert_eq!(history.len(), 1);
        assert_eq!(history[0].1, 450.);
        for state in ["paused", "stale", "disconnected"] {
            sample(&mut history, &second, &second, later);
            sample(
                &mut history,
                &second,
                &json!({"observed":state,"session":"b","pps":450}),
                later,
            );
            assert!(history.is_empty());
        }
    }
}
