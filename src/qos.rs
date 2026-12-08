//! Best-effort thread scheduling QoS elevation for low-jitter pacing.
//!
//! On macOS, headless SSH or `launchd` processes frequently inherit `DEFAULT`
//! or `UTILITY` QoS classes where XNU applies multi-millisecond timer
//! coalescing to `std::thread::sleep`. Requesting `QOS_CLASS_USER_INTERACTIVE`
//! via the public Apple `<pthread/qos.h>` API requires no elevated privileges
//! and prevents background coalescing without starving other cores.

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
}
