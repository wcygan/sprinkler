#![cfg_attr(target_os = "windows", windows_subsystem = "windows")]
mod panel;
mod settings;
use gpui::{
    App, Bounds, Context, QuitMode, Window, WindowBounds, WindowOptions, prelude::*, px, size,
};
use serde_json::{Value, json};
use std::{
    io::Read,
    process::{Command, Stdio},
    sync::mpsc,
    thread,
    time::{Duration, Instant},
};

// A normal launch uses the independent OpenSSH profile written by install.py.
// Explicit aliases and local: paths still work for one-off use and diagnostics.
fn connection(target: &str) -> Option<Command> {
    let cmd = if let Some(path) = target.strip_prefix("local:") {
        let mut c = Command::new("sprinkler");
        c.args(["ctl", "--state", path]);
        c
    } else {
        let mut c = Command::new("ssh");
        let host = if target.is_empty() {
            let home = std::env::var_os(if cfg!(windows) { "USERPROFILE" } else { "HOME" })?;
            let config = std::path::PathBuf::from(home).join(".ssh/sprinkler-controller.conf");
            if !config.is_file() {
                return None;
            }
            c.arg("-F").arg(config);
            "sprinkler-controller"
        } else {
            target
        };
        c.args([
            "-T",
            "-oBatchMode=yes",
            "-oStrictHostKeyChecking=yes",
            "-oConnectTimeout=3",
            "--",
            host,
        ]);
        c
    };
    Some(cmd)
}

fn request(target: &str, words: &str) -> Option<Value> {
    let mut cmd = connection(target)?;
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
    // A full list of profiles can exceed a Windows pipe buffer. Drain while
    // the child is alive, still bounding time and size on an untrusted reply.
    let stdout = proc.stdout.take()?;
    let reader = thread::spawn(move || {
        let mut bytes = vec![];
        stdout.take(65537).read_to_end(&mut bytes).ok()?;
        (bytes.len() <= 65536).then_some(bytes)
    });
    let start = Instant::now();
    while proc.try_wait().ok()?.is_none() {
        if start.elapsed() > Duration::from_secs(6) {
            let _ = proc.kill();
            let _ = proc.wait();
            return None;
        }
        thread::sleep(Duration::from_millis(50));
    }
    let v: Value = serde_json::from_slice(&reader.join().ok()??).ok()?;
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
    pending: Option<String>,
    message: String,
    history: std::collections::VecDeque<(Instant, f64)>,
    editor: Option<panel::Editor>,
    confirm: Option<panel::Confirm>,
    local: bool,
    focus: gpui::FocusHandle,
}
impl Panel {
    fn new(target: String, window: &mut Window, cx: &mut Context<Self>) -> Self {
        let weak = cx.weak_entity();
        window.on_window_should_close(cx, move |_, cx| {
            weak.update(cx, |panel, cx| {
                if panel.pending.is_some() {
                    return false;
                }
                if panel.editor.as_ref().is_some_and(|ed| ed.dirty(cx)) {
                    panel.confirm = Some(panel::Confirm::Discard(panel::Destination::Close));
                    cx.notify();
                    return false;
                }
                true
            })
            .unwrap_or(true)
        });
        let focus = cx.focus_handle();
        window.focus(&focus, cx);
        gpui_component::Theme::sync_system_appearance(Some(window), cx);
        cx.observe_window_appearance(window, |_, window, cx| {
            gpui_component::Theme::sync_system_appearance(Some(window), cx);
        })
        .detach();
        let (commands, rx) = mpsc::channel::<Action>();
        let mut panel = Self {
            interval: 2,
            commands,
            status: json!({"observed":"connecting"}),
            pending: None,
            message: String::new(),
            history: Default::default(),
            editor: None,
            confirm: None,
            local: target.starts_with("local:"),
            focus,
        };
        if target.is_empty() && connection(&target).is_none() {
            panel.status = json!({"observed":"unpaired"});
            return panel;
        }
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
        cx.spawn_in(window, async move |this, cx| {
            while let Ok((changed, result)) = results.recv().await {
                if this
                    .update_in(cx, |panel, window, cx| {
                        panel.observe(
                            result.unwrap_or_else(|| json!({"observed":"disconnected"})),
                            changed,
                            window,
                            cx,
                        );
                        cx.notify();
                    })
                    .is_err()
                {
                    break;
                }
            }
        })
        .detach();
        panel
    }
}
fn open(cx: &mut App, target: String) {
    cx.activate(true);
    if let Some(w) = cx.windows().first() {
        let _ = w.update(cx, |_, window, _| window.activate_window());
        return;
    }
    let bounds = Bounds::centered(None, size(px(730.), px(616.)), cx);
    cx.open_window(
        WindowOptions {
            window_bounds: Some(WindowBounds::Windowed(bounds)),
            window_min_size: Some(size(px(670.), px(456.))),
            ..Default::default()
        },
        |window, cx| {
            window.set_window_title("Sprinkler");
            let panel = cx.new(|cx| Panel::new(target, window, cx));
            cx.new(|cx| gpui_component::Root::new(panel, window, cx))
        },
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
    let mut rgba = Vec::with_capacity(32 * 32 * 4);
    for y in 0..32 {
        for x in 0..32 {
            let r = (x as f32 - 15.5).hypot(y as f32 - 15.5);
            let coverage = (4.5 - r).max(2.25 - (r - 11.75).abs()).clamp(0., 1.);
            rgba.extend([56, 196, 170, (255. * coverage) as u8]);
        }
    }
    let icon = Icon::from_rgba(rgba, 32, 32)?;
    let builder = TrayIconBuilder::new()
        .with_tooltip("Sprinkler")
        .with_menu(Box::new(menu));
    #[cfg(target_os = "macos")]
    let builder = builder.with_icon_templated(icon);
    #[cfg(not(target_os = "macos"))]
    let builder = builder.with_icon(icon);
    Ok(builder.build()?)
}
fn main() {
    #[cfg(feature = "tray")]
    let hidden = std::env::args().skip(1).any(|arg| arg == "--hidden");
    let target = std::env::args()
        .skip(1)
        .find(|arg| !arg.starts_with('-'))
        .unwrap_or_default();
    let app = gpui_platform::application()
        .with_assets(gpui_kit_assets::AllAssets)
        .with_quit_mode(QuitMode::LastWindowClosed);
    #[cfg(target_os = "macos")]
    {
        let host = target.clone();
        app.on_reopen(move |cx| open(cx, host.clone()));
    }
    app.run(move |cx| {
        gpui_component::init(cx);
        panel::bind_keys(cx);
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
                #[cfg(target_os = "macos")]
                cx.set_activation_policy(gpui::ActivationPolicy::Accessory);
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
            if ready && hidden {
                return;
            }
        }
        open(cx, target);
    });
}
