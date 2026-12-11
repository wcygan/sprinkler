//! Best-effort thread scheduling QoS elevation, precise sub-25ms sleep,
//! Darwin background-throttling inspection, startup timer calibration, and per-thread CPU timing.
//!
//! - On macOS, headless SSH or `launchd` processes frequently inherit `DEFAULT`
//!   or `UTILITY` QoS classes (or `PRIO_DARWIN_BG` process throttling) where XNU
//!   applies multi-millisecond timer coalescing to `std::thread::sleep`.
//!   Requesting `QOS_CLASS_USER_INTERACTIVE` via `<pthread/qos.h>` and waiting
//!   via Mach `mach_wait_until()` removes POSIX `nanosleep` overhead for sub-25ms
//!   waits, while `is_darwin_bg_throttled()` + `calibrate_timer_overshoot_us()`
//!   detect process-level XNU coalescing even when `pthread_set_qos_class_self_np`
//!   returns `0`.
//! - Per-thread CPU time uses `CLOCK_THREAD_CPUTIME_ID` (`clock_gettime_nsec_np`
//!   on macOS, `clock_gettime` on Linux) with zero external crate dependencies.

use std::thread;
use std::time::{Duration, Instant};

use sprinkler_core::pacer::{CALIBRATION_SLEEP_US, compute_wake_overshoot_ns};

#[cfg(target_os = "macos")]
const MAX_PRECISE_SLEEP: Duration = Duration::from_millis(25);

#[cfg(target_os = "macos")]
const QOS_CLASS_USER_INTERACTIVE: libc::c_uint = 0x21;

#[cfg(target_os = "macos")]
const QOS_CLASS_BACKGROUND: u32 = 0x09;

#[cfg(target_os = "macos")]
mod darwin {
    use std::ffi::{c_int, c_uint};
    use std::sync::OnceLock;

    /// Darwin `getpriority`/`setpriority` selector for current thread background state (`PRIO_DARWIN_BG`).
    pub const PRIO_DARWIN_THREAD: c_int = 3;
    /// Darwin `getpriority`/`setpriority` selector for current process background state (`PRIO_DARWIN_BG`).
    pub const PRIO_DARWIN_PROCESS: c_int = 4;

    #[repr(C)]
    #[derive(Clone, Copy)]
    pub struct MachTimebaseInfo {
        pub numer: u32,
        pub denom: u32,
    }

    unsafe extern "C" {
        pub fn pthread_set_qos_class_self_np(qos_class: c_uint, relative_priority: c_int) -> c_int;
        pub fn pthread_get_qos_class_np(
            pthread: libc::pthread_t,
            qos_class: *mut c_uint,
            relative_priority: *mut c_int,
        ) -> c_int;
        pub fn mach_timebase_info(info: *mut MachTimebaseInfo) -> c_int;
        pub fn mach_absolute_time() -> u64;
        pub fn mach_wait_until(deadline: u64) -> c_int;
    }

    /// Cached `(numer, denom)` conversion ratio for `mach_absolute_time()` ticks.
    pub fn timebase_info() -> Option<MachTimebaseInfo> {
        static CACHE: OnceLock<Option<MachTimebaseInfo>> = OnceLock::new();
        *CACHE.get_or_init(|| {
            let mut info = MachTimebaseInfo { numer: 0, denom: 0 };
            // SAFETY: `info` is a valid, aligned stack struct for the duration of the call.
            let rc = unsafe { mach_timebase_info(&mut info as *mut MachTimebaseInfo) };
            if rc == 0 && info.numer > 0 && info.denom > 0 {
                Some(info)
            } else {
                None
            }
        })
    }
}

/// Requests low-jitter interactive scheduling QoS for the current thread on macOS.
///
/// Returns `true` if the QoS hint was applied cleanly, or `false` on unsupported
/// platforms / if the OS declined the request.
pub fn elevate_thread_qos() -> bool {
    #[cfg(target_os = "macos")]
    {
        // SAFETY: Pure value-argument libc call modifying only the calling
        // thread's QoS hint; cannot cause memory unsafety.
        unsafe { darwin::pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0) == 0 }
    }

    #[cfg(not(target_os = "macos"))]
    {
        false
    }
}

/// Sleeps for `dur` using Mach `mach_wait_until()` for sub-25 ms waits on macOS,
/// falling back to `std::thread::sleep` for longer durations or non-macOS platforms.
///
/// Note: on macOS, if `mach_wait_until()` returns early (e.g. `KERN_ABORTED` on a signal),
/// this function returns immediately so callers' deadline + shutdown loops remain responsive.
pub fn sleep_precise(dur: Duration) {
    if dur.is_zero() {
        return;
    }

    #[cfg(target_os = "macos")]
    {
        if dur <= MAX_PRECISE_SLEEP
            && let Some(tb) = darwin::timebase_info()
        {
            let ns = dur.as_nanos();
            let ticks = (ns.saturating_mul(tb.denom as u128) / (tb.numer as u128))
                .min(u64::MAX as u128) as u64;
            if ticks == 0 {
                return;
            }
            // SAFETY: Pure Mach time traps with value arguments; no memory access.
            unsafe {
                let deadline = darwin::mach_absolute_time().saturating_add(ticks);
                let _ = darwin::mach_wait_until(deadline);
            }
            return;
        }
        thread::sleep(dur);
    }

    #[cfg(not(target_os = "macos"))]
    {
        thread::sleep(dur);
    }
}

/// Queries the current thread's requested Darwin QoS class via `pthread_get_qos_class_np`.
///
/// Returns `None` on non-macOS platforms or if the OS query fails.
pub fn current_thread_qos_class() -> Option<u32> {
    #[cfg(target_os = "macos")]
    {
        let mut qos_class: libc::c_uint = 0;
        let mut rel_priority: libc::c_int = 0;
        // SAFETY: `pthread_self()` returns the calling thread handle; stack out-pointers are valid.
        let rc = unsafe {
            darwin::pthread_get_qos_class_np(
                libc::pthread_self(),
                &mut qos_class as *mut libc::c_uint,
                &mut rel_priority as *mut libc::c_int,
            )
        };
        if rc == 0 { Some(qos_class) } else { None }
    }

    #[cfg(not(target_os = "macos"))]
    {
        None
    }
}

/// Returns a human-readable label for a Darwin `qos_class_t` value (or `"n/a"` on non-macOS).
pub fn qos_class_label(qos_class: Option<u32>) -> &'static str {
    match qos_class {
        Some(0x21) => "user-interactive",
        Some(0x19) => "user-initiated",
        Some(0x15) => "default",
        Some(0x11) => "utility",
        Some(0x09) => "background",
        Some(0x00) => "unspecified",
        Some(_) => "unknown",
        None => "n/a",
    }
}

/// Returns `true` if the current macOS process or thread is in Darwin background-throttled state.
///
/// Inspects both `getpriority(PRIO_DARWIN_PROCESS, 0)` and `getpriority(PRIO_DARWIN_THREAD, 0)`
/// (which return `1` when `PRIO_DARWIN_BG` is active, `0` otherwise — note that `PRIO_DARWIN_BG`
/// is the `prio` value passed to `setpriority`, whereas `getpriority` takes `PRIO_DARWIN_PROCESS`
/// or `PRIO_DARWIN_THREAD` as `which`), plus `pthread_get_qos_class_np` for `QOS_CLASS_BACKGROUND`.
///
/// Always returns `false` on non-macOS platforms.
pub fn is_darwin_bg_throttled() -> bool {
    #[cfg(target_os = "macos")]
    {
        // SAFETY: Pure value-argument Darwin libc queries for the calling process/thread.
        let proc_bg = unsafe { libc::getpriority(darwin::PRIO_DARWIN_PROCESS, 0) } == 1;
        let thread_bg = unsafe { libc::getpriority(darwin::PRIO_DARWIN_THREAD, 0) } == 1;
        let qos_bg = current_thread_qos_class() == Some(QOS_CLASS_BACKGROUND);
        proc_bg || thread_bg || qos_bg
    }

    #[cfg(not(target_os = "macos"))]
    {
        false
    }
}

/// Runs a fast startup sleep calibration (~15–20 ms normally) using `sleep_precise(2 ms)` and
/// returns the median measured wakeup overshoot in microseconds.
///
/// Because macOS `launchd` / `taskpolicy -c utility` can clamp a process to coarse timer
/// coalescing (~4–8 ms) even when `pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE)`
/// succeeds and `PRIO_DARWIN_BG` is unset, directly measuring real wakeup overshoot before
/// opening sockets detects coalescing reliably across both macOS and Linux.
pub fn calibrate_timer_overshoot_us() -> u64 {
    const SAMPLES: usize = 7;
    const MIN_SAMPLES_BEFORE_BUDGET_CAP: usize = 3;
    const MAX_CALIBRATION_WALL: Duration = Duration::from_millis(60);

    let target = Duration::from_micros(CALIBRATION_SLEEP_US);
    let target_ns = CALIBRATION_SLEEP_US.saturating_mul(1_000);
    let mut overshoots_us = [0u64; SAMPLES];
    let mut count = 0usize;
    let cal_start = Instant::now();

    while count < SAMPLES {
        let t0 = Instant::now();
        sleep_precise(target);
        let elapsed_ns = t0.elapsed().as_nanos().min(u64::MAX as u128) as u64;
        overshoots_us[count] = compute_wake_overshoot_ns(elapsed_ns, target_ns) / 1_000;
        count += 1;
        if count >= MIN_SAMPLES_BEFORE_BUDGET_CAP && cal_start.elapsed() >= MAX_CALIBRATION_WALL {
            break;
        }
    }

    let samples = &mut overshoots_us[..count];
    samples.sort_unstable();
    samples[count / 2]
}

/// Returns cumulative CPU time consumed by the calling OS thread in nanoseconds,
/// or `None` if unavailable on the current platform.
pub fn thread_cpu_time_ns() -> Option<u64> {
    #[cfg(target_os = "macos")]
    {
        use std::ffi::c_int;

        // Defined in <usr/include/_time.h> as `_CLOCK_THREAD_CPUTIME_ID = 16`.
        const CLOCK_THREAD_CPUTIME_ID: c_int = 16;

        unsafe extern "C" {
            fn clock_gettime_nsec_np(clock_id: c_int) -> u64;
        }

        // SAFETY: Value-argument Darwin libc call returning u64 nanoseconds (0 on error).
        let ns = unsafe { clock_gettime_nsec_np(CLOCK_THREAD_CPUTIME_ID) };
        if ns == 0 { None } else { Some(ns) }
    }

    #[cfg(target_os = "linux")]
    {
        use std::ffi::{c_int, c_long};

        // Defined in Linux <uapi/linux/time.h> as `CLOCK_THREAD_CPUTIME_ID = 3`.
        const CLOCK_THREAD_CPUTIME_ID: c_int = 3;

        #[repr(C)]
        struct Timespec {
            tv_sec: c_long,
            tv_nsec: c_long,
        }

        unsafe extern "C" {
            fn clock_gettime(clk_id: c_int, tp: *mut Timespec) -> c_int;
        }

        let mut ts = Timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: `ts` is a valid aligned stack Timespec pointer for the duration of the call.
        let rc = unsafe { clock_gettime(CLOCK_THREAD_CPUTIME_ID, &mut ts as *mut Timespec) };
        if rc == 0 && ts.tv_sec >= 0 && ts.tv_nsec >= 0 {
            Some(
                (ts.tv_sec as u64)
                    .saturating_mul(1_000_000_000)
                    .saturating_add(ts.tv_nsec as u64),
            )
        } else {
            None
        }
    }

    #[cfg(windows)]
    {
        #[repr(C)]
        #[derive(Default)]
        struct FileTime {
            low: u32,
            high: u32,
        }
        impl FileTime {
            fn ticks(&self) -> u64 {
                (self.high as u64) << 32 | self.low as u64
            }
        }
        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn GetCurrentThread() -> *mut std::ffi::c_void;
            fn GetThreadTimes(
                thread: *mut std::ffi::c_void,
                created: *mut FileTime,
                exit: *mut FileTime,
                kernel: *mut FileTime,
                user: *mut FileTime,
            ) -> i32;
        }
        let mut times = [
            FileTime::default(),
            FileTime::default(),
            FileTime::default(),
            FileTime::default(),
        ];
        let [created, exit, kernel, user] = &mut times;
        // SAFETY: current-thread pseudo handle and four independent FILETIME buffers.
        let ok = unsafe { GetThreadTimes(GetCurrentThread(), created, exit, kernel, user) };
        (ok != 0).then(|| (kernel.ticks() + user.ticks()) * 100)
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux", windows)))]
    {
        None
    }
}

/// Computes single-thread CPU utilization percentage (`0.0..=100.0+`) over `elapsed_secs`.
pub fn compute_cpu_pct(
    start_ns: Option<u64>,
    end_ns: Option<u64>,
    elapsed_secs: f64,
) -> Option<f64> {
    let (s, e) = (start_ns?, end_ns?);
    if elapsed_secs <= 0.0 {
        return None;
    }
    let delta_secs = e.saturating_sub(s) as f64 / 1_000_000_000.0;
    Some((delta_secs / elapsed_secs) * 100.0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn elevate_thread_qos_succeeds_on_macos() {
        let ok = elevate_thread_qos();
        #[cfg(target_os = "macos")]
        {
            assert!(ok, "QOS_CLASS_USER_INTERACTIVE should succeed on macOS");
            assert_eq!(current_thread_qos_class(), Some(QOS_CLASS_USER_INTERACTIVE));
            assert_eq!(
                qos_class_label(current_thread_qos_class()),
                "user-interactive"
            );
        }
        #[cfg(not(target_os = "macos"))]
        {
            assert!(!ok);
            assert_eq!(current_thread_qos_class(), None);
            assert_eq!(qos_class_label(current_thread_qos_class()), "n/a");
        }
    }

    #[test]
    fn is_darwin_bg_throttled_detects_thread_bg_state() {
        #[cfg(target_os = "macos")]
        {
            // Toggle PRIO_DARWIN_BG on an isolated child thread so the test runner stays untouched.
            const PRIO_DARWIN_BG: libc::c_int = 0x1000;
            let handle = thread::spawn(|| {
                let _ = elevate_thread_qos();
                let initial = is_darwin_bg_throttled();
                let rc_set =
                    unsafe { libc::setpriority(darwin::PRIO_DARWIN_THREAD, 0, PRIO_DARWIN_BG) };
                assert_eq!(rc_set, 0, "setpriority(PRIO_DARWIN_THREAD, BG) should work");
                let while_bg = is_darwin_bg_throttled();
                let rc_clr = unsafe { libc::setpriority(darwin::PRIO_DARWIN_THREAD, 0, 0) };
                assert_eq!(rc_clr, 0, "clearing PRIO_DARWIN_BG should work");
                let after_clear = is_darwin_bg_throttled();
                (initial, while_bg, after_clear)
            });
            let (initial, while_bg, after_clear) = handle.join().expect("child thread");
            assert!(while_bg, "PRIO_DARWIN_BG thread must report throttled");
            assert_eq!(
                after_clear, initial,
                "clearing thread BG should restore initial process throttling state"
            );
        }
        #[cfg(not(target_os = "macos"))]
        {
            assert!(!is_darwin_bg_throttled());
        }
    }

    #[test]
    fn sleep_precise_and_calibration_complete_cleanly() {
        let t_zero = Instant::now();
        sleep_precise(Duration::ZERO);
        assert!(t_zero.elapsed() < Duration::from_millis(50));

        let t_short = Instant::now();
        sleep_precise(Duration::from_millis(2));
        assert!(
            t_short.elapsed() >= Duration::from_micros(1_500),
            "sleep_precise(2ms) returned too early: {:?}",
            t_short.elapsed()
        );

        // Exercises the >25ms fallback path cleanly.
        let t_long = Instant::now();
        sleep_precise(Duration::from_millis(26));
        assert!(t_long.elapsed() >= Duration::from_millis(20));

        let _ = elevate_thread_qos();
        let overshoot_us = calibrate_timer_overshoot_us();
        assert!(
            overshoot_us < 500_000,
            "calibration overshoot unexpectedly huge: {overshoot_us}us"
        );
    }

    #[test]
    fn thread_cpu_time_advances_monotonically() {
        let t0 = thread_cpu_time_ns();
        let mut acc: u64 = 0;
        for i in 0..100_000u64 {
            acc = acc.wrapping_add(i.wrapping_mul(3));
        }
        std::hint::black_box(acc);
        let t1 = thread_cpu_time_ns();
        #[cfg(any(target_os = "macos", target_os = "linux", windows))]
        {
            let (a, b) = (t0.expect("t0"), t1.expect("t1"));
            assert!(b >= a, "thread CPU time should be monotonic: {a} -> {b}");
        }
        #[cfg(not(any(target_os = "macos", target_os = "linux", windows)))]
        assert!(t0.is_none() && t1.is_none());
    }
}
