//! Single writer for durable intent and TX lifetime. The loopback capability
//! stays in the owner's private directory, including when invoked through ssh.
mod profiles;
use profiles::{Edits, Profiles, Templates};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sprinkler::{
    config::EffectiveConfig,
    pacer::{LiveStats, run_pacer_with_stats},
};
use std::{
    collections::BTreeMap,
    fs::{self, File},
    io::{self, BufRead, BufReader, Read, Write},
    net::{Ipv4Addr, TcpListener, TcpStream},
    path::{Path, PathBuf},
    process::ExitCode,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering::Relaxed},
    },
    thread,
    time::{Duration, Instant, SystemTime},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const SECOND: Duration = Duration::from_secs(1);
#[derive(Serialize, Deserialize)]
struct Endpoint {
    port: u16,
    key: String,
}
#[derive(Serialize, Deserialize, Clone, PartialEq)]
struct Intent {
    state: String,
    profile: String,
    // Remains bounded across pauses, profile changes and service restarts.
    #[serde(default)]
    remaining: Option<Duration>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    edits: Edits,
}
#[derive(PartialEq)]
pub enum Role {
    Local,
    Control,
    Monitor,
    Editor,
}

fn nonce() -> Result<String> {
    let mut b = [0; 32];
    getrandom::fill(&mut b).map_err(|_| "entropy unavailable")?;
    Ok(b.iter().map(|x| format!("{x:02x}")).collect())
}
fn save(path: &Path, data: &impl Serialize) -> Result<()> {
    let tmp = path.with_extension("new");
    let mut f = File::create(&tmp)?;
    serde_json::to_writer(&mut f, data)?;
    f.sync_all()?;
    drop(f);
    fs::rename(tmp, path)?;
    #[cfg(unix)]
    File::open(path.parent().unwrap())?.sync_all()?;
    Ok(())
}
fn line(s: &TcpStream) -> Result<String> {
    let mut buf = String::new();
    BufReader::new(s.take(65536)).read_line(&mut buf)?;
    if !buf.ends_with('\n') {
        return Err("short message".into());
    }
    Ok(buf)
}
pub fn finish(result: Result<()>) -> ExitCode {
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("sprinkler: {e}");
            ExitCode::FAILURE
        }
    }
}
fn allowed(words: &[String], role: &Role) -> bool {
    if words.iter().any(|w| w.len() > 64) {
        return false;
    }
    let edit = matches!(role, Role::Local | Role::Editor);
    match words {
        [verb, _, _, _, _, _, _, _, _] if edit => verb == "save",
        [verb, _, _] if edit && matches!(verb.as_str(), "reset" | "remove") => true,
        [a] if a == "status" => true,
        [a] if *role == Role::Local => matches!(a.as_str(), "start" | "stop" | "pause" | "resume"),
        [a, _] if *role == Role::Local && a == "profile" => true,
        [a, _] if *role != Role::Monitor => matches!(a.as_str(), "pause" | "resume"),
        [a, _, _] if *role != Role::Monitor => a == "profile",
        _ => false,
    }
}
pub fn client(dir: &Path, words: Vec<String>, role: Role) -> Result<()> {
    if !allowed(&words, &role) {
        return Err("unauthorized or invalid command".into());
    }
    let ep: Endpoint = serde_json::from_slice(&fs::read(dir.join("endpoint"))?)?;
    let mut s = TcpStream::connect_timeout(&(Ipv4Addr::LOCALHOST, ep.port).into(), SECOND)?;
    s.set_read_timeout(Some(4 * SECOND))?;
    writeln!(s, "{}", json!([ep.key, words]))?;
    let mut v: Value = serde_json::from_str(&line(&s)?)?;
    v["access"] = json!(match role {
        Role::Monitor => "monitor",
        Role::Control => "control",
        Role::Editor => "editor",
        Role::Local => "local",
    });
    println!("{v}");
    if v.get("error").is_some() {
        return Err("request rejected".into());
    }
    Ok(())
}

struct Worker {
    session: String,
    started: Instant,
    stop: Arc<AtomicBool>,
    stats: Arc<LiveStats>,
    join: thread::JoinHandle<io::Result<()>>,
}
impl Worker {
    fn finish(self) -> bool {
        self.stop.store(true, Relaxed);
        matches!(self.join.join(), Ok(Ok(())))
    }
}
struct Service {
    path: PathBuf,
    profiles: Profiles,
    templates: Templates,
    intent: Intent,
    revision: String,
    worker: Option<Worker>,
    failed: bool,
    sample: Instant,
    progress: SystemTime,
    sent: u64,
    rate: f64,
}
impl Service {
    fn apply(&mut self, mut next: Intent, profiles: Option<Profiles>) -> Result<()> {
        // Saving an inactive profile must not reset stats, advance the finite
        // budget twice or interrupt an active worker.
        let inactive_only = profiles.is_some()
            && next.edits.get(&next.profile) == self.intent.edits.get(&next.profile);
        let mut cfg = profiles.as_ref().unwrap_or(&self.profiles)[&next.profile].clone();
        if next.state != "stopped" && !inactive_only {
            if let Some(w) = &self.worker
                && let Some(remaining) = next.remaining
            {
                next.remaining = Some(remaining.saturating_sub(w.started.elapsed()));
            }
            if let Some(limit) = cfg.duration {
                next.remaining = Some(next.remaining.unwrap_or(limit).min(limit));
            }
            if next.remaining == Some(Duration::ZERO) {
                next.state = "stopped".into();
            }
            cfg.duration = next.remaining;
        }
        if next.state == "stopped" {
            next.remaining = None;
        }
        let running = next.state == "running";
        // A finite run is a one-shot. Never renew its budget on supervisor restart.
        let mut durable = next.clone();
        if running && next.remaining.is_some() {
            durable.state = "stopped".into();
            durable.remaining = None;
        }
        let revision = nonce()?;
        save(&self.path, &durable)?;
        self.revision = revision;
        self.intent = next;
        if let Some(profiles) = profiles {
            self.profiles = profiles;
        }
        if inactive_only {
            return Ok(());
        }
        self.failed = self.worker.take().is_some_and(|w| !w.finish());
        self.sent = 0;
        self.rate = 0.;
        if running && !self.failed {
            let stats = Arc::new(LiveStats::default());
            let stop = Arc::new(AtomicBool::new(false));
            let (tx, cancel) = (stats.clone(), stop.clone());
            let started = Instant::now();
            let join = thread::Builder::new()
                .name("sprinkler-tx".into())
                .spawn(move || run_pacer_with_stats(cfg, cancel, tx, false).map(|_| ()))?;
            self.sample = Instant::now();
            self.progress = SystemTime::now();
            self.worker = Some(Worker {
                session: self.revision.clone(),
                started,
                stop,
                stats,
                join,
            });
        }
        Ok(())
    }
    fn tick(&mut self) -> Result<()> {
        if let Some(w) = &self.worker {
            if w.join.is_finished() {
                let mut next = self.intent.clone();
                next.state = "stopped".into();
                self.apply(next, None)?;
            } else if self.sample.elapsed() >= Duration::from_millis(250) {
                let sent = w.stats.packets_sent.load(Relaxed);
                self.rate = (sent - self.sent) as f64 / self.sample.elapsed().as_secs_f64();
                if sent > self.sent {
                    self.progress = SystemTime::now()
                }
                self.sent = sent;
                self.sample = Instant::now();
            }
        }
        Ok(())
    }
    fn request(&mut self, words: &[String]) -> Result<Value> {
        self.tick()?;
        let mut next = self.intent.clone();
        let mut status = self.status();
        let error = |mut v: Value, msg: &str| {
            v["error"] = json!(msg);
            v
        };
        let verb = words[0].as_str();
        let required = match verb {
            "save" => 8,
            "profile" | "reset" | "remove" => 2,
            _ => 1,
        };
        if words.len() > required && words[required] != self.revision {
            return Ok(error(status, "conflict"));
        }
        if matches!(verb, "save" | "reset" | "remove") {
            if let Err(msg) = self.templates.modify(&mut next.edits, &next.profile, words) {
                return Ok(error(status, msg));
            }
            if next == self.intent {
                return Ok(status);
            }
            let profiles = match self.templates.resolve(&next.edits) {
                Ok(profiles) => profiles,
                Err(msg) => return Ok(error(status, msg)),
            };
            self.apply(next, Some(profiles))?;
            self.tick()?;
            return Ok(self.status());
        }
        match words[0].as_str() {
            "status" => return Ok(status),
            "start" => next.state = "running".into(),
            "stop" => next.state = "stopped".into(),
            "pause" | "resume" if next.state == "stopped" => {
                return Ok(error(status, "local start required"));
            }
            "pause" => next.state = "paused".into(),
            "resume" => next.state = "running".into(),
            "profile" if self.profiles.contains_key(&words[1]) => next.profile = words[1].clone(),
            _ => return Ok(error(status, "unapproved profile")),
        }
        if next != self.intent || self.failed {
            self.apply(next, None)?;
            self.tick()?;
            status = self.status();
        }
        Ok(status)
    }
    fn status(&self) -> Value {
        let cfg = &self.profiles[&self.intent.profile];
        let mut summary = cfg.to_json_summary();
        if self.intent.remaining.is_some() {
            summary.duration_secs = self.intent.remaining.map(|d| d.as_secs_f64());
        }
        let mut effective = json!(summary);
        for field in [
            "target_addr",
            "target_raw",
            "bind_addr",
            "source_path",
            "gap_log_path",
            "tx_log_path",
        ] {
            effective.as_object_mut().unwrap().remove(field);
        }
        let empty = LiveStats::default();
        let stats = self.worker.as_ref().map_or(&empty, |w| w.stats.as_ref());
        let age = self
            .progress
            .elapsed()
            .unwrap_or(Duration::MAX)
            .as_millis()
            .min(u64::MAX as u128) as u64;
        let errors = stats.write_errors.load(Relaxed);
        let gaps = stats.long_gaps.load(Relaxed);
        let packets = stats.packets_sent.load(Relaxed);
        let pct = 100. * gaps as f64 / packets.saturating_sub(1).max(1) as f64;
        let observed = if self.failed {
            "failed"
        } else if self.worker.is_none() {
            &self.intent.state
        } else if age as u128 > cfg.interval.saturating_mul(3).max(2 * SECOND).as_millis() {
            "stale"
        } else if errors > 0 || pct > cfg.max_long_gap_pct {
            "degraded"
        } else if self.sent == 0 {
            "starting"
        } else {
            "running"
        };
        json!({"version":1,"revision":self.revision,"session":self.worker.as_ref().map(|w|&w.session),
            "requested":self.intent.state,"observed":observed,"profile":self.intent.profile,
            "can_create":self.templates.has_room(&self.profiles), "template":self.templates.first, "settings":profiles::settings(&self.profiles,&self.intent.edits),
            "profiles":self.profiles.keys().collect::<Vec<_>>(),"effective":effective,
            "sample_age_ms":if self.worker.is_some(){self.sample.elapsed().as_millis()}else{0},
            "progress_age_ms":self.worker.as_ref().map(|_|age),"packets_sent":packets,"pps":self.rate,
            "effective_spin_us":stats.effective_spin_ns.load(Relaxed)/1000,"long_gaps":gaps,"long_gap_pct":pct,"max_gap_us":stats.max_gap_ns.load(Relaxed)/1000,
            "slipped_slots":stats.slipped_slots.load(Relaxed),"write_errors":errors})
    }
}
impl Drop for Service {
    fn drop(&mut self) {
        if let Some(w) = self.worker.take() {
            w.finish();
        }
    }
}
pub fn serve(dir: &Path, files: Vec<PathBuf>, shutdown: Arc<AtomicBool>) -> Result<()> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder.recursive(true).create(dir)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if fs::metadata(dir)?.permissions().mode() & 0o077 != 0 {
            return Err("use a dedicated mode 700 state directory".into());
        }
    }
    let lock = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(dir.join("owner"))?;
    lock.try_lock().map_err(|_| "deployment already owned")?;
    let templates = Templates::load(files)?;
    let path = dir.join("intent");
    let intent: Intent = if path.try_exists()? {
        serde_json::from_slice(&fs::read(&path)?)?
    } else {
        Intent {
            state: "stopped".into(),
            profile: templates.first.clone(),
            edits: Edits::new(),
            remaining: None,
        }
    };
    let profiles = templates.resolve(&intent.edits)?;
    if !profiles.contains_key(&intent.profile)
        || !matches!(intent.state.as_str(), "running" | "paused" | "stopped")
    {
        return Err("invalid saved intent".into());
    }
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0))?;
    listener.set_nonblocking(true)?;
    let ep = Endpoint {
        port: listener.local_addr()?.port(),
        key: nonce()?,
    };
    let mut svc = Service {
        path,
        templates,
        profiles,
        intent: intent.clone(),
        revision: String::new(),
        worker: None,
        failed: false,
        sample: Instant::now(),
        progress: SystemTime::now(),
        sent: 0,
        rate: 0.,
    };
    svc.apply(intent, None)?;
    save(&dir.join("endpoint"), &ep)?;
    while !shutdown.load(Relaxed) {
        svc.tick()?;
        match listener.accept() {
            Ok((mut stream, _)) => {
                stream.set_read_timeout(Some(SECOND))?;
                stream.set_write_timeout(Some(SECOND))?;
                if let Ok(msg) = line(&stream)
                    && let Ok((key, words)) = serde_json::from_str::<(String, Vec<String>)>(&msg)
                    && key == ep.key
                    && allowed(&words, &Role::Local)
                {
                    let v = svc.request(&words)?;
                    let _ = writeln!(stream, "{v}");
                }
            }
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                thread::sleep(Duration::from_millis(50))
            }
            Err(e) => return Err(e.into()),
        }
    }
    Ok(())
}
