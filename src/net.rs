use std::io;
use std::net::{SocketAddr, UdpSocket};

use socket2::{Domain, Protocol, SockAddr, Socket, Type};

use crate::config::Dscp;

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
