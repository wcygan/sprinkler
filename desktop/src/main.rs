#![cfg_attr(target_os = "windows", windows_subsystem = "windows")]
use gpui::{
    App, Bounds, Context, QuitMode, Window, WindowBounds, WindowOptions, div, prelude::*, px, rgb,
    size,
};
use serde_json::{Value, json};
use std::{
    process::{Command, Stdio},
    sync::mpsc,
    thread,
    time::{Duration, Instant},
};

fn request(target: &str, words: &str) -> Option<Value> {
    let mut cmd = if let Some(path) = target.strip_prefix("local:") {
        let mut c = Command::new("sprinkler");
        c.args(["ctl", "--state", path]);
        c
    } else {
        let mut c = Command::new("ssh");
        c.args([
            "-T",
            "-oBatchMode=yes",
            "-oStrictHostKeyChecking=yes",
            "-oConnectTimeout=3",
            "--",
            target,
        ]);
        c
    };
    #[cfg(windows)]
    {
        use std::os::windows::process::CommandExt;
        cmd.creation_flags(0x08000000);
    }
    let mut proc = cmd
        .args(words.split_whitespace())
        .stdin(Stdio::null())
        .stderr(Stdio::null())
        .stdout(Stdio::piped())
        .spawn()
        .ok()?;
    let start = Instant::now();
    while proc.try_wait().ok()?.is_none() {
        if start.elapsed() > Duration::from_secs(6) {
            let _ = proc.kill();
            let _ = proc.wait();
            return None;
        }
        thread::sleep(Duration::from_millis(50));
    }
    let out = proc.wait_with_output().ok()?;
    let v: Value = serde_json::from_slice(&out.stdout).ok()?;
    if v["version"] != 1 {
        return Some(json!({"observed":"unknown"}));
    }
    Some(v)
}

enum Action {
    Request(String),
    Refresh(u64),
}
struct Panel {
    interval: u64,
    status: Value,
    commands: mpsc::Sender<Action>,
    pending: bool,
    message: String,
}
impl Panel {
    fn new(target: String, cx: &mut Context<Self>) -> Self {
        let (commands, rx) = mpsc::channel::<Action>();
        let (tx, results) = async_channel::unbounded();
        thread::spawn(move || {
            let mut interval = 2;
            let mut action = "status".to_string();
            loop {
                let result = request(&target, &action);
                if tx.send_blocking((action != "status", result)).is_err() {
                    break;
                }
                action = match rx.recv_timeout(Duration::from_secs(interval)) {
                    Ok(Action::Request(a)) => a,
                    Ok(Action::Refresh(seconds)) => {
                        interval = seconds;
                        "status".into()
                    }
                    Err(mpsc::RecvTimeoutError::Timeout) => "status".into(),
                    Err(_) => break,
                };
            }
        });
        cx.spawn(async move |this, cx| {
            while let Ok((changed, result)) = results.recv().await {
                if this
                    .update(cx, |panel, cx| {
                        panel.status = result.unwrap_or_else(|| json!({"observed":"disconnected"}));
                        if changed {
                            panel.pending = false;
                            panel.message = if panel.status["error"].is_string() {
                                "Conflict · check current state"
                            } else if panel.status["revision"].is_string() {
                                "Sender acknowledged"
                            } else {
                                "Unconfirmed · check status"
                            }
                            .into();
                        }
                        cx.notify();
                    })
                    .is_err()
                {
                    break;
                }
            }
        })
        .detach();
        Self {
            interval: 2,
            commands,
            status: json!({"observed":"unknown"}),
            pending: false,
            message: String::new(),
        }
    }
}
impl Render for Panel {
    fn render(&mut self, _: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let v = &self.status;
        let state = v["observed"].as_str().unwrap_or("unknown");
        let color = match state {
            "running" => 0x68edbc,
            "paused" | "stopped" => 0x94bfff,
            _ => 0xffbe78,
        };
        let access = v["access"].as_str().unwrap_or("offline");
        let profile = v["profile"].as_str().unwrap_or("—");
        let mut body = div()
            .id("panel")
            .size_full()
            .overflow_y_scroll()
            .flex()
            .flex_col()
            .gap_3()
            .p_5()
            .bg(rgb(0x111b2b))
            .text_color(rgb(0xdde8f6))
            .child(
                div()
                    .text_sm()
                    .text_color(rgb(0x9eb4cb))
                    .child(format!("SPRINKLER    /    {}", access.to_uppercase())),
            )
            .child(
                div()
                    .text_2xl()
                    .text_color(rgb(color))
                    .child(format!("{state}   ·   {profile}")),
            );
        if let Some(rate) = v["pps"].as_f64() {
            body = body
                .child(format!(
                    "{rate:.1} packets/s    ·    {} ms old at source",
                    v["sample_age_ms"]
                ))
                .child(format!(
                    "{} long gaps    ·    {} µs worst",
                    v["long_gaps"], v["max_gap_us"]
                ))
                .child(format!(
                    "{} write errors    ·    {} slips",
                    v["write_errors"], v["slipped_slots"]
                ));
        } else {
            body = body.child("Sender state unknown. Retrying…")
        }
        if matches!(access, "local" | "control") && !self.pending {
            let rev = v["revision"].as_str().unwrap_or("");
            let mut buttons = vec![];
            match v["requested"].as_str() {
                Some("running") => buttons.push(("Pause".to_string(), format!("pause {rev}"))),
                Some("paused") => buttons.push(("Resume".to_string(), format!("resume {rev}"))),
                _ => {}
            }
            if let Some(names) = v["profiles"].as_array() {
                for name in names
                    .iter()
                    .filter_map(Value::as_str)
                    .filter(|n| *n != profile)
                {
                    buttons.push((format!("Select {name}"), format!("profile {name} {rev}")));
                }
            }
            for (i, (label, cmd)) in buttons.into_iter().enumerate() {
                body = body.child(
                    div()
                        .id(("action", i))
                        .cursor_pointer()
                        .rounded_md()
                        .px_3()
                        .py_2()
                        .bg(rgb(0x24476a))
                        .hover(|s| s.bg(rgb(0x305e86)))
                        .child(label)
                        .on_click(cx.listener(move |panel, _, _, cx| {
                            if !panel.pending {
                                panel.pending =
                                    panel.commands.send(Action::Request(cmd.clone())).is_ok();
                                cx.notify();
                            }
                        })),
                );
            }
        }
        body.child(
            div()
                .id("refresh")
                .cursor_pointer()
                .text_sm()
                .text_color(rgb(0x94bfff))
                .child(format!("Refresh every {} s  ·  Change", self.interval))
                .on_click(cx.listener(|panel, _, _, cx| {
                    panel.interval = if panel.interval == 2 { 10 } else { 2 };
                    let _ = panel.commands.send(Action::Refresh(panel.interval));
                    cx.notify();
                })),
        )
        .child(if self.pending {
            "Awaiting sender…".into()
        } else {
            self.message.clone()
        })
    }
}
fn open(cx: &mut App, target: String) {
    if let Some(w) = cx.windows().first() {
        let _ = w.update(cx, |_, window, _| window.activate_window());
        return;
    }
    let bounds = Bounds::centered(None, size(px(390.), px(400.)), cx);
    cx.open_window(
        WindowOptions {
            window_bounds: Some(WindowBounds::Windowed(bounds)),
            ..Default::default()
        },
        |_, cx| cx.new(|cx| Panel::new(target, cx)),
    )
    .detach();
}

#[cfg(feature = "tray")]
fn tray(
    events: async_channel::Sender<bool>,
) -> Result<tray_icon::TrayIcon, Box<dyn std::error::Error>> {
    use tray_icon::{
        Icon, TrayIconBuilder,
        menu::{Menu, MenuEvent, MenuItem},
    };
    let menu = Menu::new();
    let show = MenuItem::new("Show Sprinkler", true, None);
    let quit = MenuItem::new("Quit controller", true, None);
    menu.append_items(&[&show, &quit])?;
    let id = show.id().clone();
    MenuEvent::set_event_handler(Some(move |event: MenuEvent| {
        let _ = events.try_send(event.id == id);
    }));
    let mut rgba = vec![];
    for y in -16i32..16 {
        for x in -16i32..16 {
            let r = x * x + y * y;
            rgba.extend([
                56,
                196,
                170,
                if r < 20 || (100..196).contains(&r) {
                    255
                } else {
                    0
                },
            ]);
        }
    }
    Ok(TrayIconBuilder::new()
        .with_tooltip("Sprinkler")
        .with_menu(Box::new(menu))
        .with_icon(Icon::from_rgba(rgba, 32, 32)?)
        .build()?)
}
fn main() {
    let target = std::env::args()
        .nth(1)
        .expect("supply SSH alias or local:STATE_DIR");
    gpui_platform::application()
        .with_quit_mode(QuitMode::LastWindowClosed)
        .run(move |cx| {
            #[cfg(feature = "tray")]
            {
                let (tx, rx) = async_channel::unbounded();
                #[cfg(target_os = "linux")]
                let ready = {
                    let (ready, wait) = mpsc::channel();
                    thread::spawn(move || {
                        if gtk::init().is_ok()
                            && let Ok(_icon) = tray(tx)
                        {
                            let _ = ready.send(true);
                            gtk::main();
                        }
                    });
                    wait.recv().unwrap_or(false)
                };
                #[cfg(not(target_os = "linux"))]
                let icon = tray(tx).ok();
                #[cfg(not(target_os = "linux"))]
                let ready = icon.is_some();
                if ready {
                    cx.set_quit_mode(QuitMode::Explicit);
                    let host = target.clone();
                    cx.spawn(async move |cx| {
                        #[cfg(not(target_os = "linux"))]
                        let _icon = icon;
                        while let Ok(show) = rx.recv().await {
                            cx.update(|cx| {
                                if show {
                                    open(cx, host.clone())
                                } else {
                                    cx.quit()
                                }
                            });
                        }
                    })
                    .detach();
                }
                if ready && std::env::args().nth(2).as_deref() == Some("--hidden") {
                    return;
                }
            }
            open(cx, target);
        });
}
