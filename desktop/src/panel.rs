//! A single native window. Live sampling and in-progress edits are independent.
mod editor;
mod overview;
use super::{Action, Panel, settings};
pub(super) use editor::Editor;
use gpui::{
    App, Context, Div, FontWeight, KeyBinding, Role, Stateful, Window, WindowAppearance, actions,
    div, prelude::*, px, rgb, svg,
};
use gpui_kit_assets::IconName as Icon;
use serde_json::Value;

actions!(
    controller,
    [Next, Previous, Dismiss, Settings, CreateProfile]
);
pub(super) fn bind_keys(cx: &mut App) {
    cx.bind_keys([
        KeyBinding::new(
            if cfg!(target_os = "macos") {
                "cmd-n"
            } else {
                "ctrl-n"
            },
            CreateProfile,
            None,
        ),
        KeyBinding::new("tab", Next, None),
        KeyBinding::new("shift-tab", Previous, None),
        KeyBinding::new("escape", Dismiss, None),
        KeyBinding::new(
            if cfg!(target_os = "macos") {
                "cmd-,"
            } else {
                "ctrl-,"
            },
            Settings,
            None,
        ),
    ]);
}

#[derive(Clone, Copy)]
struct Theme {
    sidebar: u32,
    base: u32,
    surface: u32,
    ink: u32,
    secondary: u32,
    rule: u32,
    edge: u32,
    hover: u32,
    selected: u32,
    accent: u32,
    primary: u32,
    good: u32,
    warn: u32,
    bad: u32,
}
impl Theme {
    fn new(appearance: WindowAppearance) -> Self {
        match appearance {
            WindowAppearance::Dark | WindowAppearance::VibrantDark => Self {
                sidebar: 0x1c1d20,
                base: 0x232427,
                surface: 0x2d2e32,
                ink: 0xf6f7fa,
                secondary: 0xb2b4bd,
                rule: 0x3f4046,
                edge: 0x505157,
                hover: 0x383a41,
                selected: 0x263e5b,
                accent: 0x82bbff,
                primary: 0x116bdc,
                good: 0x5cd999,
                warn: 0xffc478,
                bad: 0xff948e,
            },
            _ => Self {
                sidebar: 0xecedf1,
                base: 0xf7f7f9,
                surface: 0xffffff,
                ink: 0x191b21,
                secondary: 0x5d616b,
                rule: 0xdfe0e5,
                edge: 0xc9cbd1,
                hover: 0xe5e7ed,
                selected: 0xd4e5ff,
                accent: 0x075fbe,
                primary: 0x0868d6,
                good: 0x12804a,
                warn: 0x945600,
                bad: 0xb93228,
            },
        }
    }

    fn control(self, id: usize, label: &str) -> Stateful<Div> {
        div()
            .id(("control", id))
            .tab_index(id as isize)
            .role(Role::Button)
            .aria_label(label.to_owned())
            .flex()
            .items_center()
            .justify_center()
            .gap(px(7.))
            .flex_shrink_0()
            .rounded(px(7.))
            .border_1()
            .border_color(gpui::transparent_black())
            .cursor_pointer()
            .hover(|s| s.bg(rgb(self.hover)))
            .focus_visible(|s| s.border_color(rgb(self.accent)))
            .active(|s| s.bg(rgb(self.rule)))
    }

    fn button(self, id: usize, label: &str) -> Stateful<Div> {
        self.control(id, label)
            .h(px(30.))
            .px(px(12.))
            .border_color(rgb(self.edge))
            .bg(rgb(self.surface))
            .text_color(rgb(self.ink))
            .font_weight(FontWeight::MEDIUM)
    }

    fn primary(self, id: usize, label: &str) -> Stateful<Div> {
        self.control(id, label)
            .h(px(30.))
            .px(px(14.))
            .bg(rgb(self.primary))
            .text_color(rgb(0xffffff))
            .font_weight(FontWeight::SEMIBOLD)
            .hover(|s| s.bg(rgb(0x075bc2)))
            .active(|s| s.bg(rgb(0x074ca1)))
            .child(label.to_string())
    }

    fn group(self) -> Div {
        col()
            .bg(rgb(self.surface))
            .border_1()
            .border_color(rgb(self.rule))
            .rounded(px(11.))
            .px(px(16.))
            .flex_shrink_0()
    }
    fn subtitle(self, label: impl Into<gpui::SharedString>) -> Div {
        div()
            .text_size(px(12.))
            .text_color(rgb(self.secondary))
            .child(label.into())
    }
    fn segment(self, id: usize, title: &str, label: &str, selected: bool) -> Stateful<Div> {
        self.control(id, title)
            .aria_selected(selected)
            .px(px(11.))
            .h(px(24.))
            .text_size(px(12.))
            .rounded(px(5.))
            .child(label.to_owned())
            .when(selected, |s| {
                s.bg(rgb(self.surface))
                    .text_color(rgb(self.ink))
                    .font_weight(FontWeight::MEDIUM)
                    .shadow_sm()
            })
    }
    fn segments(self) -> Div {
        line().gap_0().bg(rgb(self.rule)).rounded(px(7.)).p(px(2.))
    }
}

fn col() -> Div {
    div().flex().flex_col()
}
fn line() -> Div {
    div().flex().items_center().gap(px(8.))
}
fn row() -> Div {
    line().justify_between()
}
fn icon(name: Icon, size: f32) -> gpui::Svg {
    svg().path(name.path()).size(px(size)).flex_shrink_0()
}
fn heading(label: impl Into<gpui::SharedString>) -> Div {
    div()
        .text_size(px(14.))
        .font_weight(FontWeight::SEMIBOLD)
        .child(label.into())
}
fn title(label: impl Into<gpui::SharedString>) -> Div {
    div()
        .min_w_0()
        .truncate()
        .text_size(px(22.))
        .font_weight(FontWeight::SEMIBOLD)
        .child(label.into())
}
fn dot(color: u32) -> Div {
    div()
        .size(px(8.))
        .flex_shrink_0()
        .rounded_full()
        .bg(rgb(color))
}
fn pane() -> Div {
    col().flex_1().min_w_0().h_full().px(px(26.))
}
fn content() -> Stateful<Div> {
    col()
        .id("content")
        .flex_1()
        .min_h_0()
        .overflow_y_scroll()
        .pb(px(16.))
}
fn footer(t: Theme) -> Div {
    row()
        .min_h(px(61.))
        .py(px(10.))
        .flex_shrink_0()
        .border_t_1()
        .border_color(rgb(t.rule))
}

#[derive(Clone)]
pub(super) enum Destination {
    Overview,
    Close,
    Profile(String),
    New(String),
    Blank,
}
#[derive(Clone)]
pub(super) enum Confirm {
    Discard(Destination),
    Reset(String),
    Remove(String),
}

impl Panel {
    fn can_control(&self) -> bool {
        matches!(
            self.status["access"].as_str(),
            Some("control" | "local" | "editor")
        )
    }
    fn can_edit(&self) -> bool {
        self.status["settings"].is_object()
            && matches!(self.status["access"].as_str(), Some("local" | "editor"))
    }
    fn profile_label<'a>(&'a self, name: &'a str) -> &'a str {
        self.status["settings"][name]["standard"]
            .as_str()
            .unwrap_or(name)
    }
    fn active(&self) -> &str {
        self.status["profile"].as_str().unwrap_or_default()
    }

    pub(super) fn observe(
        &mut self,
        v: Value,
        changed: bool,
        w: &mut Window,
        cx: &mut Context<Self>,
    ) {
        overview::sample(
            &mut self.history,
            &self.status,
            &v,
            std::time::Instant::now(),
        );
        if self.status["revision"] != v["revision"]
            && !matches!(self.confirm, Some(Confirm::Discard(_)))
        {
            self.confirm = None;
        }
        self.status = v;
        if changed {
            let command = self.pending.take().unwrap_or_default();
            match self.status["error"].as_str() {
                Some("conflict") => {
                    self.message = "The sender changed. Check its latest settings.".into()
                }
                Some("duplicate standard profile") => {
                    self.message = "These values match a standard profile. Use it directly.".into()
                }
                Some("standard profile locked") => {
                    self.message = "This name belongs to a standard profile.".into()
                }
                Some("profile limit reached") => {
                    self.message = "All 32 profiles are in use.".into()
                }
                Some(_) => {
                    self.message =
                        "The sender declined this change. Check the profile limits.".into()
                }
                None if self.status["revision"].is_string() => {
                    let mut parts = command.split_whitespace();
                    let action = parts.next();
                    let dest = match (action, parts.next()) {
                        (Some("save" | "reset"), Some(name)) => Destination::Profile(name.into()),
                        _ => Destination::Overview,
                    };
                    self.open_page(dest, w, cx);
                    self.message = match action {
                        Some("save") => "Profile saved",
                        Some("reset") => "Defaults restored",
                        Some("remove") => "Profile removed",
                        Some("profile") => "Profile selected",
                        _ => "",
                    }
                    .into();
                }
                _ => self.message = "Change unconfirmed. Check the sender before retrying.".into(),
            }
        } else if matches!(
            self.message.as_str(),
            "Profile saved" | "Defaults restored" | "Profile removed" | "Profile selected"
        ) {
            self.message.clear();
        }
    }

    fn send(&mut self, command: String, cx: &mut Context<Self>) {
        if self.pending.is_some() || !self.can_control() {
            return;
        }
        let Some(rev) = self.status["revision"].as_str() else {
            return;
        };
        if rev.len() != 64
            || !rev.bytes().all(|b| b.is_ascii_hexdigit())
            || self.editor.as_ref().is_some_and(|ed| ed.revision != rev)
        {
            return;
        }
        self.confirm = None;
        self.message.clear();
        if self
            .commands
            .send(Action::Request(format!("{command} {rev}")))
            .is_ok()
        {
            self.pending = Some(command);
        } else {
            self.message = "Connection closed. Reopen Sprinkler.".into();
        }
        cx.notify();
    }

    fn navigate(&mut self, dest: Destination, w: &mut Window, cx: &mut Context<Self>) {
        if self.pending.is_some() {
            return;
        }
        if let Some(ed) = &self.editor {
            if matches!(&dest, Destination::Profile(name) if !ed.new && &ed.source == name) {
                return;
            }
            if ed.dirty(cx) {
                self.confirm = Some(Confirm::Discard(dest));
                cx.notify();
                return;
            }
        }
        self.open_page(dest, w, cx);
    }

    fn open_page(&mut self, dest: Destination, w: &mut Window, cx: &mut Context<Self>) {
        self.message.clear();
        self.confirm = None;
        w.focus(&self.focus, cx);
        let blank = matches!(dest, Destination::Blank);
        let new = matches!(dest, Destination::New(_) | Destination::Blank);
        self.editor = match dest {
            Destination::Overview => None,
            Destination::Close => {
                w.remove_window();
                return;
            }
            Destination::Blank => self.status["template"]
                .as_str()
                .filter(|_| self.can_edit())
                .map(|name| Editor::load(&self.status, name.to_owned(), true, blank, w, cx)),
            Destination::New(name) | Destination::Profile(name) => {
                if !(new && self.status["settings"][&name]["standard"].is_string())
                    && settings::valid_name(&name)
                    && self.status["profiles"]
                        .as_array()
                        .is_some_and(|a| a.iter().any(|n| *n == name))
                {
                    Some(Editor::load(&self.status, name, new, blank, w, cx))
                } else {
                    None
                }
            }
        };
        let title = match &self.editor {
            Some(ed) if ed.new => "Sprinkler — New profile".to_owned(),
            Some(ed) => format!("Sprinkler — {}", self.profile_label(&ed.source)),
            None => "Sprinkler".to_owned(),
        };
        w.set_window_title(&title);
        cx.notify();
    }

    fn sidebar(&self, t: Theme, cx: &mut Context<Self>) -> Div {
        let current = self.editor.as_ref();
        let overview = current.is_none();
        let bar = col()
            .w(px(191.))
            .h_full()
            .flex_shrink_0()
            .px(px(12.))
            .pt(px(20.))
            .pb(px(16.))
            .bg(rgb(t.sidebar))
            .border_r_1()
            .border_color(rgb(t.rule))
            .child(
                t.control(1, "Overview")
                    .justify_start()
                    .gap(px(10.))
                    .px(px(10.))
                    .h(px(34.))
                    .aria_selected(overview)
                    .font_weight(FontWeight::MEDIUM)
                    .when(overview, |s| {
                        s.bg(rgb(t.selected)).text_color(rgb(t.accent))
                    })
                    .child(icon(Icon::Activity, 17.).text_color(rgb(if overview {
                        t.accent
                    } else {
                        t.ink
                    })))
                    .child("Overview")
                    .on_click(cx.listener(|p, _, w, cx| p.navigate(Destination::Overview, w, cx))),
            );
        let names = self.status["profiles"]
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default();
        let mut list = col()
            .id("profiles")
            .flex_1()
            .min_h_0()
            .overflow_y_scroll()
            .gap(px(2.));
        let section = |label: &'static str| {
            t.subtitle(label)
                .mt(px(21.))
                .mb(px(5.))
                .pl(px(10.))
                .font_weight(FontWeight::SEMIBOLD)
        };
        let mut sorted: Vec<_> = names.iter().filter_map(Value::as_str).collect();
        let cfg = |name: &str| &self.status["settings"][name];
        sorted.sort_by_key(|name| {
            if cfg(name)["standard"].is_string() {
                cfg(name)["interval_ns"].as_u64().unwrap_or_default()
            } else {
                u64::MAX
            }
        });
        let mut custom = false;
        for (i, name) in sorted.into_iter().enumerate() {
            let standard = cfg(name)["standard"].is_string();
            if i == 0 && standard {
                list = list.child(section("Standard profiles"));
            }
            if !standard && !custom {
                list = list.child(section("Custom profiles"));
                custom = true;
            }
            let display = self.profile_label(name);
            let selected = current.is_some_and(|ed| !ed.new && ed.source == name);
            let active = self.active() == name;
            let mut text = col().flex_1().min_w_0().gap(px(1.)).child(
                div()
                    .truncate()
                    .font_weight(FontWeight::MEDIUM)
                    .child(display.to_owned()),
            );
            if let Some(ns) = self.status["settings"][name]["interval_ns"].as_u64() {
                text = text.child(
                    t.subtitle(format!(
                        "{} pps",
                        if standard {
                            settings::standard_rate_label(ns)
                        } else {
                            settings::rate_label(ns)
                        }
                    ))
                    .text_size(px(11.)),
                );
            }
            let dest = Destination::Profile(name.into());
            list = list.child(
                t.control(
                    3 + i,
                    &format!(
                        "{display}{}{}",
                        if standard { ", locked" } else { "" },
                        if active { ", selected profile" } else { "" }
                    ),
                )
                .aria_selected(selected)
                .justify_start()
                .px(px(10.))
                .py(px(7.))
                .gap(px(10.))
                .when(selected, |s| s.bg(rgb(t.selected)))
                .child(
                    icon(
                        if standard {
                            Icon::LockKeyhole
                        } else {
                            Icon::SlidersHorizontal
                        },
                        16.,
                    )
                    .text_color(rgb(if selected {
                        t.accent
                    } else {
                        t.secondary
                    })),
                )
                .child(text)
                .when(active, |s| {
                    s.child(icon(Icon::Check, 15.).text_color(rgb(t.accent)))
                })
                .on_click(cx.listener(move |p, _, w, cx| p.navigate(dest.clone(), w, cx))),
            );
        }
        if self.can_edit() && self.status["can_create"] == true {
            if !custom {
                list = list.child(section("Custom profiles"));
            }
            let new = current.is_some_and(|ed| ed.new);
            list = list.child(
                t.control(38, "New profile")
                    .justify_start()
                    .px(px(10.))
                    .h(px(34.))
                    .gap(px(10.))
                    .when(new, |s| s.bg(rgb(t.selected)))
                    .text_color(rgb(t.accent))
                    .child(icon(Icon::Plus, 16.).text_color(rgb(t.accent)))
                    .child("New profile")
                    .on_click(cx.listener(|p, _, w, cx| p.navigate(Destination::Blank, w, cx))),
            );
        }
        let (symbol, label) = match self.status["access"].as_str() {
            Some("local") => (Icon::Server, "Local sender"),
            Some(_) => (Icon::LockKeyhole, "SSH connected"),
            None if self.status["observed"] == "connecting" => (Icon::Server, "Connecting"),
            _ => (Icon::WifiOff, "Not connected"),
        };
        let role = match self.status["access"].as_str() {
            Some("editor" | "local") => "Editor access",
            Some("control") => "Control access",
            Some("monitor") => "Read only",
            _ => "",
        };
        bar.child(list).child(
            line()
                .border_t_1()
                .border_color(rgb(t.rule))
                .pt(px(14.))
                .px(px(9.))
                .gap(px(10.))
                .child(icon(symbol, 16.).text_color(rgb(t.secondary)))
                .child(
                    col()
                        .child(
                            div()
                                .text_size(px(12.))
                                .font_weight(FontWeight::MEDIUM)
                                .child(label),
                        )
                        .when(!role.is_empty(), |s| {
                            s.child(t.subtitle(role).text_size(px(11.)))
                        }),
                ),
        )
    }
}

impl Render for Panel {
    fn render(&mut self, w: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let t = Theme::new(w.appearance());
        let body = div()
            .id("panel")
            .track_focus(&self.focus)
            .on_action(|_: &Next, w, cx| w.focus_next(cx))
            .on_action(|_: &Previous, w, cx| w.focus_prev(cx))
            .on_action(cx.listener(|panel, _: &CreateProfile, w, cx| {
                if panel.can_edit() && panel.status["can_create"] == true {
                    panel.navigate(Destination::Blank, w, cx)
                }
            }))
            .on_action(cx.listener(|panel, _: &Settings, w, cx| {
                if !panel.active().is_empty() {
                    panel.navigate(Destination::Profile(panel.active().to_owned()), w, cx)
                }
            }))
            .on_action(cx.listener(|panel, _: &Dismiss, w, cx| {
                if panel.confirm.take().is_some() {
                    cx.notify()
                } else if panel.editor.is_some() {
                    panel.navigate(Destination::Overview, w, cx)
                } else {
                    w.remove_window()
                }
            }))
            .size_full()
            .flex()
            .bg(rgb(t.base))
            .text_color(rgb(t.ink))
            .text_size(px(13.))
            .child(self.sidebar(t, cx));
        if let Some(ed) = &self.editor {
            body.child(self.profile_page(ed, t, cx))
        } else {
            body.child(self.overview(t, cx))
        }
    }
}
