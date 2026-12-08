//! Best-effort thread scheduling QoS elevation and per-thread CPU timing.
//!
//! - On macOS, headless SSH or `launchd` processes frequently inherit `DEFAULT`
//!   or `UTILITY` QoS classes where XNU applies multi-millisecond timer
//!   coalescing to `std::thread::sleep`. Requesting `QOS_CLASS_USER_INTERACTIVE`
//!   via the public Apple `<pthread/qos.h>` API requires no elevated privileges
//!   and prevents background coalescing without starving other cores.
//! - Per-thread CPU time uses `CLOCK_THREAD_CPUTIME_ID` (`clock_gettime_nsec_np`
//!   on macOS, `clock_gettime` on Linux) with zero external crate dependencies.

/// Requests low-jitter interactive scheduling QoS for the current thread on macOS.
///
/// Returns `true` if the QoS hint was applied cleanly, or `false` on unsupported
/// platforms / if the OS declined the request.
pub fn elevate_thread_qos() -> bool {
    #[cfg(target_os = "macos")]
    {
        use std::ffi::{c_int, c_uint};

        // Defined in <sys/qos.h> since macOS 10.10.
        const QOS_CLASS_USER_INTERACTIVE: c_uint = 0x21;

        unsafe extern "C" {
            fn pthread_set_qos_class_self_np(qos_class: c_uint, relative_priority: c_int) -> c_int;
        }

        // SAFETY: Pure value-argument libc call modifying only the calling
        // thread's QoS hint; cannot cause memory unsafety.
        unsafe { pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0) == 0 }
    }

    #[cfg(not(target_os = "macos"))]
    {
        false
    }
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

    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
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
        assert!(ok, "QOS_CLASS_USER_INTERACTIVE should succeed on macOS");
        #[cfg(not(target_os = "macos"))]
        assert!(!ok);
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
        #[cfg(any(target_os = "macos", target_os = "linux"))]
        {
            let (a, b) = (t0.expect("t0"), t1.expect("t1"));
            assert!(b >= a, "thread CPU time should be monotonic: {a} -> {b}");
        }
        #[cfg(not(any(target_os = "macos", target_os = "linux")))]
        assert!(t0.is_none() && t1.is_none());
    }
}
