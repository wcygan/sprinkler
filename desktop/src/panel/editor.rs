use super::*;
use crate::settings::{Spin, Values};
use gpui::Entity;
use gpui_component::{
    Sizable,
    input::{Input, InputEvent, InputState},
};

pub(crate) struct Editor {
    pub(super) source: String,
    pub(super) revision: String,
    pub(super) new: bool,
    blank: bool,
    cfg: Value,
    initial: Values,
    name: Entity<InputState>,
    rate: Entity<InputState>,
    size: Entity<InputState>,
    dscp: Entity<InputState>,
    lead: Entity<InputState>,
    stamped: bool,
    spin: Spin,
}

impl Editor {
    pub(super) fn load(
        status: &Value,
        source: String,
        new: bool,
        blank: bool,
        w: &mut Window,
        cx: &mut Context<Panel>,
    ) -> Self {
        let mut cfg = status["settings"][&source].clone();
        if blank {
            // Inherit only the operator's route and limits. Never clone the
            // pacing values of a locked profile, even if it is selected.
            cfg["standard"] = Value::Null;
            cfg["edited"] = Value::Bool(false);
            cfg["interval_ns"] = Value::from(2500000);
            cfg["spin"] = Value::from("auto");
            cfg["payload_mode"] = Value::from("stamped");
            cfg["payload_bytes"] = Value::from(41);
            cfg["dscp"] = Value::from(8);
        }
        let mut initial =
            Values::load(if new { "" } else { &source }, &cfg).unwrap_or_else(|| Values {
                name: source.clone(),
                rate: String::new(),
                size: String::new(),
                dscp: String::new(),
                stamped: true,
                spin: Spin::Auto,
                lead: String::new(),
            });
        if blank {
            initial.rate.clear();
        }
        let mut field = |value: &str, hint: &'static str| {
            let state = cx.new(|cx| {
                InputState::new(w, cx)
                    .default_value(value.to_owned())
                    .placeholder(hint)
            });
            cx.subscribe(&state, |p, _, event: &InputEvent, cx| {
                if matches!(event, InputEvent::Change) {
                    p.message.clear();
                    p.confirm = None;
                    cx.notify()
                }
            })
            .detach();
            state
        };
        let editor = Self {
            source,
            new,
            blank,
            cfg,
            revision: status["revision"].as_str().unwrap_or_default().to_owned(),
            name: field(&initial.name, "Profile name"),
            rate: field(&initial.rate, "Required"),
            size: field(&initial.size, "Required"),
            dscp: field(&initial.dscp, "0–63"),
            lead: field(&initial.lead, "Required"),
            stamped: initial.stamped,
            spin: initial.spin,
            initial,
        };
        if new {
            editor.name.update(cx, |input, cx| input.focus(w, cx));
        }
        editor
    }

    fn values(&self, cx: &App) -> Values {
        let read = |field: &Entity<InputState>| field.read(cx).value().to_string();
        Values {
            name: read(&self.name),
            rate: read(&self.rate),
            size: read(&self.size),
            stamped: self.stamped,
            dscp: read(&self.dscp),
            spin: self.spin,
            lead: if self.spin == Spin::Fixed {
                read(&self.lead)
            } else {
                self.initial.lead.clone()
            },
        }
    }

    pub(crate) fn dirty(&self, cx: &App) -> bool {
        self.values(cx) != self.initial
    }
}

fn setting(
    t: Theme,
    label: &'static str,
    description: &str,
    first: bool,
    control: impl IntoElement,
) -> Div {
    row()
        .min_h(px(46.))
        .py(px(7.))
        .gap(px(14.))
        .when(!first, |s| s.border_t_1().border_color(rgb(t.rule)))
        .child(
            col()
                .flex_1()
                .min_w_0()
                .gap(px(2.))
                .child(div().font_weight(FontWeight::MEDIUM).child(label))
                .when(!description.is_empty(), |s| {
                    s.child(t.subtitle(description.to_owned()))
                }),
        )
        .child(control)
}

fn standard_info(t: Theme, label: &str, cfg: &Value) -> Div {
    let (summary, evidence) = match label {
        "Peak gaming" => (
            "For gaming during heavy congestion",
            "The busiest comparison recorded no severe stalls at this rate, 3 at 400 pps and 276 with pacing off.",
        ),
        "Balanced" => (
            "For gaming with less upload traffic",
            "This rate used about a third less bandwidth than Peak gaming. The busiest comparison recorded 3 severe stalls, down from 276 with pacing off.",
        ),
        _ => (
            "For lighter traffic",
            "A separate test recorded 54 severe stalls with pacing and 116 without it. Prefer Peak gaming during heavy congestion.",
        ),
    };
    let ns = cfg["interval_ns"].as_u64().unwrap_or(1);
    let rate = 1e9 / ns as f64;
    let kbps = rate * if cfg["is_ipv6"] == true { 89. } else { 69. } * 0.008;
    let mut table = t.group();
    for (i, (name, value)) in [
        (
            "Send rate",
            format!("{} pps", settings::standard_rate_label(ns)),
        ),
        ("Packet interval", format!("{} µs", ns / 1000)),
        ("Wire rate", format!("{kbps:.1} kbps")),
        ("Payload", "41 bytes, stamped".into()),
        ("Traffic class", "CS1".into()),
        ("Spin lead", "Fixed, 500 µs".into()),
    ]
    .into_iter()
    .enumerate()
    {
        table = table.child(
            row()
                .id(("setting", i))
                .role(Role::Label)
                .aria_label(format!("{name}, {value}"))
                .h(px(40.))
                .when(i > 0, |s| s.border_t_1().border_color(rgb(t.rule)))
                .child(div().text_color(rgb(t.secondary)).child(name))
                .child(div().font_weight(FontWeight::MEDIUM).child(value)),
        );
    }
    col()
        .child(
            line()
                .mb(px(11.))
                .child(icon(Icon::LockKeyhole, 15.).text_color(rgb(t.secondary)))
                .child(heading("Standard profile")),
        )
        .child(table)
        .child(heading(summary).mt(px(20.)))
        .child(
            div()
                .mt(px(6.))
                .text_color(rgb(t.secondary))
                .child(evidence),
        )
        .child(
            t.subtitle("Severe stalls lasted at least 40 ms. Results vary by connection.")
                .mt(px(8.)),
        )
}

impl Panel {
    pub(super) fn profile_page(&self, ed: &Editor, t: Theme, cx: &mut Context<Self>) -> Div {
        let active = !ed.new && self.active() == ed.source;
        let values = ed.values(cx);
        let dirty = values != ed.initial;
        let standard = ed.cfg["standard"].as_str();
        let locked = self.pending.is_some() || self.confirm.is_some();
        let editable = standard.is_none()
            && self.can_edit()
            && !locked
            && self.status["revision"] == ed.revision;
        let mut header = row().h(px(70.)).flex_shrink_0().child(
            line()
                .min_w_0()
                .gap(px(12.))
                .child(title(if ed.new {
                    "New profile".into()
                } else {
                    standard.unwrap_or(&ed.source).to_owned()
                }))
                .when(active, |s| {
                    s.child(
                        t.subtitle("Selected")
                            .flex_shrink_0()
                            .text_color(rgb(t.accent)),
                    )
                }),
        );
        if editable && !ed.new && !dirty && ed.cfg["edited"] == true {
            let name = ed.source.clone();
            let built_in = ed.cfg["base"] == name;
            if built_in || !active {
                let (symbol, label) = if built_in {
                    (Icon::RotateCcw, "Restore defaults")
                } else {
                    (Icon::Trash, "Remove")
                };
                header = header.child(
                    t.control(40, label)
                        .text_color(rgb(t.secondary))
                        .px_2()
                        .h(px(28.))
                        .child(icon(symbol, 14.).text_color(rgb(t.secondary)))
                        .child(label)
                        .on_click(cx.listener(move |p, _, _, cx| {
                            p.confirm = Some(if built_in {
                                Confirm::Reset(name.clone())
                            } else {
                                Confirm::Remove(name.clone())
                            });
                            cx.notify()
                        })),
                );
            }
        }
        let mut form = content().id(("form", ed.rate.entity_id()));
        let mut preview = values.preview(&ed.cfg, &self.status["settings"]);
        if ed.new
            && self.status["settings"].as_object().is_some_and(|items| {
                items.iter().any(|(name, profile)| {
                    name.eq_ignore_ascii_case(&values.name)
                        || profile["standard"]
                            .as_str()
                            .is_some_and(|label| label.eq_ignore_ascii_case(&values.name))
                })
            })
        {
            preview = Err("A profile already uses this name.".into());
        }
        if let Some(label) = standard {
            form = form.child(standard_info(t, label, &ed.cfg));
        } else if ed.cfg.is_object() {
            let field = |state: &Entity<InputState>,
                         id: isize,
                         label: &'static str,
                         unit: &'static str,
                         width: f32| {
                div().w(px(width)).flex_shrink_0().child(
                    Input::new(state)
                        .aria_label(label)
                        .tab_index(id)
                        .small()
                        .readonly(!editable)
                        .when(!unit.is_empty(), |input| input.suffix(t.subtitle(unit))),
                )
            };
            let mut format = t.segments();
            for (i, label) in ["Stamped", "Zero"].into_iter().enumerate() {
                let stamped = i == 0;
                format = format.child(t.segment(44 + i, label, label, ed.stamped == stamped).when(
                    editable,
                    |s| {
                        s.on_click(cx.listener(move |p, _, _, cx| {
                            if let Some(ed) = &mut p.editor {
                                p.message.clear();
                                ed.stamped = stamped;
                                cx.notify()
                            }
                        }))
                    },
                ));
            }
            let mut spin = t.segments();
            for (i, (label, mode)) in [
                ("Auto", Spin::Auto),
                ("Adaptive", Spin::Adaptive),
                ("Fixed", Spin::Fixed),
            ]
            .into_iter()
            .enumerate()
            {
                spin = spin.child(t.segment(47 + i, label, label, ed.spin == mode).when(
                    editable,
                    |s| {
                        s.on_click(cx.listener(move |p, _, _, cx| {
                            if let Some(ed) = &mut p.editor {
                                p.message.clear();
                                ed.spin = mode;
                                cx.notify()
                            }
                        }))
                    },
                ));
            }
            let limit = ed.cfg["max_wire_kbps"].as_f64().unwrap_or_default();
            let estimate = match &preview {
                Ok(result) => format!(
                    "{:.1} of {limit} kbps  ·  {:.2} µs interval",
                    result.kbps, result.interval_us
                ),
                Err(_) => format!("Wire limit  {limit} kbps"),
            };
            if ed.new {
                form = form.child(t.group().mb(px(16.)).child(setting(
                    t,
                    "Name",
                    &if ed.blank {
                        "".to_owned()
                    } else {
                        format!("Based on {}", ed.source)
                    },
                    true,
                    field(&ed.name, 41, "New profile name", "", 188.),
                )));
            }
            let packets = t
                .group()
                .child(setting(
                    t,
                    "Send rate",
                    &estimate,
                    true,
                    field(&ed.rate, 42, "Send rate in packets per second", "pps", 122.),
                ))
                .child(setting(
                    t,
                    "Payload size",
                    "",
                    false,
                    field(&ed.size, 43, "Payload size in bytes", "bytes", 122.),
                ))
                .child(setting(t, "Payload format", "", false, format))
                .child(setting(
                    t,
                    "Traffic class",
                    "CS0, CS1, LE or a value from 0 to 63",
                    false,
                    field(&ed.dscp, 46, "DSCP traffic class", "DSCP", 122.),
                ));
            let policy = match ed.spin {
                Spin::Auto => "Uses the sender’s default, capped at half the interval.",
                Spin::Adaptive => "Adjusts to wake-up delays to reduce CPU use.",
                Spin::Fixed => "Time spent spinning before each packet.",
            };
            let mut pacing = t.group().child(setting(t, "Spin policy", "", true, spin));
            if ed.spin == Spin::Fixed {
                pacing = pacing.child(setting(
                    t,
                    "Spin lead",
                    policy,
                    false,
                    field(&ed.lead, 50, "Spin lead in microseconds", "µs", 122.),
                ));
            } else {
                pacing = pacing.child(t.subtitle(policy).pb(px(12.)));
            }
            form = form
                .child(heading("Packets").mb(px(9.)))
                .child(packets)
                .child(heading("Pacing").mt(px(18.)).mb(px(9.)))
                .child(pacing);
        } else {
            form = form.child(
                t.group()
                    .py_4()
                    .child(heading("Profile settings unavailable"))
                    .child(
                        t.subtitle("Update the sender to view or edit profile settings.")
                            .mt_2(),
                    ),
            );
        }
        let mut actions = footer(t);
        let running = self.status["requested"] == "running";
        if let Some(confirm) = &self.confirm {
            let (hint, label) = match confirm {
                Confirm::Discard(_) => ("Discard your unsaved changes?", "Discard"),
                Confirm::Reset(_) if active && running => (
                    "Restore the sender defaults and restart this session?",
                    "Restore",
                ),
                Confirm::Reset(_) => ("Restore the original sender settings?", "Restore"),
                Confirm::Remove(_) => ("Remove this saved profile from the sender?", "Remove"),
            };
            let confirm = confirm.clone();
            actions = actions.child(t.subtitle(hint)).child(
                line()
                    .child(t.button(60, "Cancel").child("Cancel").on_click(cx.listener(
                        |p, _, _, cx| {
                            p.confirm = None;
                            cx.notify()
                        },
                    )))
                    .child(
                        t.button(61, label)
                            .text_color(rgb(t.bad))
                            .child(label)
                            .on_click(cx.listener(move |p, _, w, cx| {
                                p.confirm = None;
                                match &confirm {
                                    Confirm::Discard(dest) => p.open_page(dest.clone(), w, cx),
                                    Confirm::Remove(name) => p.send(format!("remove {name}"), cx),
                                    Confirm::Reset(name) => p.send(format!("reset {name}"), cx),
                                }
                                cx.notify()
                            })),
                    ),
            );
        } else if self.pending.is_some() {
            actions = actions.child(t.subtitle("Waiting for the sender…"));
        } else if self.status["revision"].is_null() {
            actions = actions.child(
                t.subtitle(if dirty {
                    "Disconnected. Your draft is still here. Reconnecting…"
                } else {
                    "Disconnected. Showing the last known settings."
                })
                .text_color(rgb(t.warn)),
            );
        } else if self.status["revision"] != ed.revision {
            let dest = Destination::Profile(ed.source.clone());
            actions = actions
                .child(
                    t.subtitle("Settings changed on the sender. Reload before saving.")
                        .text_color(rgb(t.warn)),
                )
                .child(t.button(60, "Reload").child("Reload").on_click(cx.listener(
                    move |p, _, w, cx| {
                        if p.editor.as_ref().is_some_and(|e| e.dirty(cx)) {
                            p.confirm = Some(Confirm::Discard(dest.clone()));
                            cx.notify()
                        } else {
                            p.open_page(dest.clone(), w, cx)
                        }
                    },
                )));
        } else {
            let editing = ed.new || dirty;
            let mut buttons = line().flex_shrink_0();
            let mut hint = match (editing, active, running) {
                (true, false, _) => "Saving keeps the current profile selected.",
                (true, true, true) => "Applying starts a new session.",
                (true, true, false) => "Saving won’t start the sender.",
                (false, false, true) => "Switching starts a new session.",
                (false, false, false) => "Switching won’t start the sender.",
                (false, true, _) => "This profile is selected.",
            }
            .to_owned();
            if !self.can_control() {
                hint = "Read only. This device can monitor the sender.".into();
            } else if standard.is_none() && !self.can_edit() && active {
                hint = "Pair with editor access to change these settings.".into();
            }
            let mut error = false;
            if editing && self.can_edit() {
                let dest = Destination::Profile(ed.source.clone());
                let cancel = if ed.new { "Cancel" } else { "Revert" };
                buttons =
                    buttons.child(t.button(60, cancel).child(cancel).on_click(
                        cx.listener(move |p, _, w, cx| p.open_page(dest.clone(), w, cx)),
                    ));
                let label = if ed.new {
                    "Create profile"
                } else if active && running {
                    "Apply changes"
                } else {
                    "Save changes"
                };
                match preview {
                    Ok(result) => {
                        buttons = buttons.child(t.primary(61, label).on_click(
                            cx.listener(move |p, _, _, cx| p.send(result.command.clone(), cx)),
                        ))
                    }
                    Err(msg) => {
                        if ed.new && values.name.is_empty() {
                            hint = "Give this profile a name.".into();
                        } else {
                            hint = msg;
                            error = true;
                        }
                        buttons = buttons.child(
                            div()
                                .h(px(30.))
                                .flex()
                                .items_center()
                                .px(px(14.))
                                .rounded(px(7.))
                                .bg(rgb(t.rule))
                                .text_color(rgb(t.secondary))
                                .child(label),
                        );
                    }
                }
            } else if self.can_control() && !active {
                let cmd = format!("profile {}", ed.source);
                buttons = buttons.child(
                    t.primary(61, "Use profile")
                        .on_click(cx.listener(move |p, _, _, cx| p.send(cmd.clone(), cx))),
                );
            } else if standard.is_some() && active {
                hint = "This standard profile is selected.".into();
                buttons = buttons.child(
                    t.button(61, "View activity")
                        .child("View activity")
                        .on_click(
                            cx.listener(|p, _, w, cx| p.navigate(Destination::Overview, w, cx)),
                        ),
                );
            } else if self.can_edit() && standard.is_none() && self.status["can_create"] == true {
                let name = ed.source.clone();
                buttons = buttons.child(
                    t.button(61, "Duplicate")
                        .child(icon(Icon::Copy, 14.).text_color(rgb(t.ink)))
                        .child("Duplicate")
                        .on_click(cx.listener(move |p, _, w, cx| {
                            p.navigate(Destination::New(name.clone()), w, cx)
                        })),
                );
            }
            if !self.message.is_empty() {
                hint = self.message.clone();
                error = editing;
            }
            actions = actions
                .child(
                    t.subtitle(hint.clone())
                        .id("feedback")
                        .role(Role::Status)
                        .aria_label(hint)
                        .flex_1()
                        .min_w_0()
                        .when(error, |s| s.text_color(rgb(t.bad))),
                )
                .child(buttons);
        }
        pane().child(header).child(form).child(actions)
    }
}
