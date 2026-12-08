use std::io;
use std::net::{SocketAddr, UdpSocket};

use serde::Serialize;
use socket2::{Domain, Protocol, SockAddr, Socket, Type};

use crate::config::Dscp;

/// Source of per-packet kernel receive timestamps on the sink UDP socket.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum KernelTsSource {
    SoTimestampns,
    SoTimestamp,
    Unavailable,
}

impl KernelTsSource {
    pub fn as_str(self) -> &'static str {
        match self {
            KernelTsSource::SoTimestampns => "so_timestampns",
            KernelTsSource::SoTimestamp => "so_timestamp",
            KernelTsSource::Unavailable => "unavailable",
        }
    }
}

/// Capabilities negotiated on the sink UDP socket for kernel RX telemetry.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SinkSocketCaps {
    pub kernel_ts_source: KernelTsSource,
    pub rxq_ovfl_enabled: bool,
}

/// Per-datagram metadata read synchronously via `recvmsg` (with zero heap allocations).
#[derive(Debug, Clone, Copy, Default)]
pub struct RxDatagramMeta {
    pub bytes_read: usize,
    pub kernel_rx_unix_ns: Option<u64>,
    pub rx_socket_drops_raw: Option<u64>,
}

/// Enables kernel RX timestamps (`SO_TIMESTAMPNS` on Linux with `SO_TIMESTAMP` fallback;
/// `SO_TIMESTAMP` on macOS/BSD) and `SO_RXQ_OVFL` (Linux) on a sink `UdpSocket`.
///
/// Always degrades gracefully if the OS or sandbox rejects an option.
pub fn configure_sink_rx_metadata(socket: &UdpSocket) -> SinkSocketCaps {
    #[cfg(unix)]
    {
        use std::os::fd::AsRawFd;
        let fd = socket.as_raw_fd();
        let enable: libc::c_int = 1;

        #[cfg(target_os = "linux")]
        let kernel_ts_source = {
            let rc_ns = unsafe {
                libc::setsockopt(
                    fd,
                    libc::SOL_SOCKET,
                    libc::SO_TIMESTAMPNS,
                    (&enable as *const libc::c_int).cast::<libc::c_void>(),
                    std::mem::size_of::<libc::c_int>() as libc::socklen_t,
                )
            };
            if rc_ns == 0 {
                KernelTsSource::SoTimestampns
            } else {
                let rc_us = unsafe {
                    libc::setsockopt(
                        fd,
                        libc::SOL_SOCKET,
                        libc::SO_TIMESTAMP,
                        (&enable as *const libc::c_int).cast::<libc::c_void>(),
                        std::mem::size_of::<libc::c_int>() as libc::socklen_t,
                    )
                };
                if rc_us == 0 {
                    KernelTsSource::SoTimestamp
                } else {
                    KernelTsSource::Unavailable
                }
            }
        };

        #[cfg(any(
            target_os = "macos",
            target_os = "freebsd",
            target_os = "netbsd",
            target_os = "openbsd",
            target_os = "ios"
        ))]
        let kernel_ts_source = {
            let rc_us = unsafe {
                libc::setsockopt(
                    fd,
                    libc::SOL_SOCKET,
                    libc::SO_TIMESTAMP,
                    (&enable as *const libc::c_int).cast::<libc::c_void>(),
                    std::mem::size_of::<libc::c_int>() as libc::socklen_t,
                )
            };
            if rc_us == 0 {
                KernelTsSource::SoTimestamp
            } else {
                KernelTsSource::Unavailable
            }
        };

        #[cfg(not(any(
            target_os = "linux",
            target_os = "macos",
            target_os = "freebsd",
            target_os = "netbsd",
            target_os = "openbsd",
            target_os = "ios"
        )))]
        let kernel_ts_source = KernelTsSource::Unavailable;

        #[cfg(target_os = "linux")]
        let rxq_ovfl_enabled = {
            let rc = unsafe {
                libc::setsockopt(
                    fd,
                    libc::SOL_SOCKET,
                    libc::SO_RXQ_OVFL,
                    (&enable as *const libc::c_int).cast::<libc::c_void>(),
                    std::mem::size_of::<libc::c_int>() as libc::socklen_t,
                )
            };
            rc == 0
        };

        #[cfg(not(target_os = "linux"))]
        let rxq_ovfl_enabled = false;

        SinkSocketCaps {
            kernel_ts_source,
            rxq_ovfl_enabled,
        }
    }

    #[cfg(not(unix))]
    {
        let _ = socket;
        SinkSocketCaps {
            kernel_ts_source: KernelTsSource::Unavailable,
            rxq_ovfl_enabled: false,
        }
    }
}

/// Receives a single UDP datagram along with any kernel RX timestamp and socket-drop
/// ancillary control messages (`SCM_TIMESTAMPNS`, `SCM_TIMESTAMP`, `SO_RXQ_OVFL`).
pub fn recv_with_metadata(socket: &UdpSocket, buf: &mut [u8]) -> io::Result<RxDatagramMeta> {
    #[cfg(unix)]
    {
        use std::os::fd::AsRawFd;

        let mut iov = libc::iovec {
            iov_base: buf.as_mut_ptr().cast::<libc::c_void>(),
            iov_len: buf.len(),
        };
        // 128-byte aligned stack buffer for ancillary control messages (timespec/timeval + u32 drops).
        let mut cmsg_buf = [0u64; 16];
        let mut msg: libc::msghdr = unsafe { std::mem::zeroed() };
        msg.msg_iov = &mut iov;
        msg.msg_iovlen = 1;
        msg.msg_control = cmsg_buf.as_mut_ptr().cast::<libc::c_void>();
        msg.msg_controllen = std::mem::size_of_val(&cmsg_buf) as _;

        let n = unsafe { libc::recvmsg(socket.as_raw_fd(), &mut msg, 0) };
        if n < 0 {
            return Err(io::Error::last_os_error());
        }

        let mut kernel_rx_unix_ns: Option<u64> = None;
        #[cfg_attr(not(target_os = "linux"), allow(unused_mut))]
        let mut rx_socket_drops_raw: Option<u64> = None;

        unsafe {
            let mut cmsg = libc::CMSG_FIRSTHDR(&msg);
            while !cmsg.is_null() {
                let hdr = &*cmsg;
                if hdr.cmsg_level == libc::SOL_SOCKET {
                    #[cfg(target_os = "linux")]
                    if hdr.cmsg_type == libc::SCM_TIMESTAMPNS
                        && (hdr.cmsg_len as usize)
                            >= (libc::CMSG_LEN(std::mem::size_of::<libc::timespec>() as _) as usize)
                    {
                        let ts = std::ptr::read_unaligned(
                            libc::CMSG_DATA(cmsg).cast::<libc::timespec>(),
                        );
                        if ts.tv_sec >= 0 && ts.tv_nsec >= 0 {
                            kernel_rx_unix_ns = Some(
                                (ts.tv_sec as u64)
                                    .saturating_mul(1_000_000_000)
                                    .saturating_add(ts.tv_nsec as u64),
                            );
                        }
                    }

                    #[cfg(any(
                        target_os = "linux",
                        target_os = "macos",
                        target_os = "freebsd",
                        target_os = "netbsd",
                        target_os = "openbsd",
                        target_os = "ios"
                    ))]
                    if kernel_rx_unix_ns.is_none()
                        && hdr.cmsg_type == libc::SCM_TIMESTAMP
                        && (hdr.cmsg_len as usize)
                            >= (libc::CMSG_LEN(std::mem::size_of::<libc::timeval>() as _) as usize)
                    {
                        let tv =
                            std::ptr::read_unaligned(libc::CMSG_DATA(cmsg).cast::<libc::timeval>());
                        if tv.tv_sec >= 0 && tv.tv_usec >= 0 {
                            kernel_rx_unix_ns = Some(
                                (tv.tv_sec as u64)
                                    .saturating_mul(1_000_000_000)
                                    .saturating_add((tv.tv_usec as u64).saturating_mul(1_000)),
                            );
                        }
                    }

                    #[cfg(target_os = "linux")]
                    if hdr.cmsg_type == libc::SO_RXQ_OVFL
                        && (hdr.cmsg_len as usize)
                            >= (libc::CMSG_LEN(std::mem::size_of::<u32>() as _) as usize)
                    {
                        let drops = std::ptr::read_unaligned(libc::CMSG_DATA(cmsg).cast::<u32>());
                        rx_socket_drops_raw = Some(drops as u64);
                    }
                }
                cmsg = libc::CMSG_NXTHDR(&msg, cmsg);
            }
        }

        Ok(RxDatagramMeta {
            bytes_read: n as usize,
            kernel_rx_unix_ns,
            rx_socket_drops_raw,
        })
    }

    #[cfg(not(unix))]
    {
        let (n, _peer) = socket.recv_from(buf)?;
        Ok(RxDatagramMeta {
            bytes_read: n,
            kernel_rx_unix_ns: None,
            rx_socket_drops_raw: None,
        })
    }
}

/// Creates an unconnected UDP socket bound to `bind_addr` with DSCP (and optional TTL) applied.
///
/// Using an unconnected socket (`bind` + `send_to`) ensures unexpected ICMP
/// Port Unreachable responses cannot trigger `ECONNREFUSED` errors on send.
pub fn create_tx_socket(
    bind_addr: SocketAddr,
    dscp: Dscp,
    ttl: Option<u32>,
) -> io::Result<(UdpSocket, u8)> {
    let domain = if bind_addr.is_ipv6() {
        Domain::IPV6
    } else {
        Domain::IPV4
    };
    let sock = Socket::new(domain, Type::DGRAM, Some(Protocol::UDP))?;

    let tos = dscp.tos_byte();
    let applied_tos = if bind_addr.is_ipv6() {
        #[cfg(any(
            target_os = "linux",
            target_os = "macos",
            target_os = "freebsd",
            target_os = "netbsd",
            target_os = "openbsd",
            target_os = "android",
            target_os = "ios"
        ))]
        {
            sock.set_tclass_v6(tos as u32)?;
            sock.tclass_v6()? as u8
        }
        #[cfg(not(any(
            target_os = "linux",
            target_os = "macos",
            target_os = "freebsd",
            target_os = "netbsd",
            target_os = "openbsd",
            target_os = "android",
            target_os = "ios"
        )))]
        {
            tos
        }
    } else {
        sock.set_tos_v4(tos as u32)?;
        sock.tos_v4()? as u8
    };

    if let Some(ttl_val) = ttl {
        if bind_addr.is_ipv6() {
            sock.set_unicast_hops_v6(ttl_val)?;
        } else {
            sock.set_ttl_v4(ttl_val)?;
        }
    }

    sock.bind(&SockAddr::from(bind_addr))?;

    Ok((sock.into(), applied_tos))
}

/// Reads back the IPv4 `IP_TOS` or IPv6 `IPV6_TCLASS` byte from an existing `UdpSocket`.
pub fn read_socket_tos(socket: &UdpSocket) -> io::Result<u8> {
    let is_v6 = socket.local_addr()?.is_ipv6();
    let sock_ref = socket2::SockRef::from(socket);
    if is_v6 {
        #[cfg(any(
            target_os = "linux",
            target_os = "macos",
            target_os = "freebsd",
            target_os = "netbsd",
            target_os = "openbsd",
            target_os = "android",
            target_os = "ios"
        ))]
        {
            Ok(sock_ref.tclass_v6()? as u8)
        }
        #[cfg(not(any(
            target_os = "linux",
            target_os = "macos",
            target_os = "freebsd",
            target_os = "netbsd",
            target_os = "openbsd",
            target_os = "android",
            target_os = "ios"
        )))]
        {
            Ok(0)
        }
    } else {
        Ok(sock_ref.tos_v4()? as u8)
    }
}
