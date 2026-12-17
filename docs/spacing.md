# Finite packet spacing experiment

The opt-in `spacing` command uses [the fixed schedule](../experiments/spacing.csv) compiled into the binary. The standard service, wire decoder, constant-rate pacer and Lean core are unchanged. The experimental scheduler is covered by tests, outside the Lean proof.

Both arms send 41-byte stamped IPv4 UDP payloads with DSCP CS1. Each 10 ms cycle has four slots, for 400 packets/s and 220.8 kbps at IP. Even gaps are 2.5 ms. Grouped gaps are 1, 1, 1 and 7 ms. The schedule rotates both patterns by the same phase modulo 10 ms within each pair. The packet header reports average interval 2500 us. Use the trace for actual timing. Ordinary constant-interval long-gap alarms would misclassify planned silence.

## Local validation

Run from the checkout with no private TOML overrides. Commands below use loopback only. Use an unused port.

```sh
cargo build --locked --release
B=target/release/sprinkler
"$B" spacing --night 1
T=$(mktemp -d)
"$B" spacing-receive --bind 127.0.0.1:54871 --seconds 31 --output "$T/rx.csv" > "$T/rx.log" &
receiver=$!
sleep 1
"$B" spacing --night 1 --mode rehearse --target 127.0.0.1:54871 --output "$T/tx.csv"
wait "$receiver"
python3 tools/spacing_audit.py rehearse "$T/tx.csv" "$T/rx.csv"
python3 tools/test_spacing.py
```

Check mode resolves the standard config and verifies safety at the fastest planned interval (552 kbps). No sender socket opens. The finite mode fixes target, DSCP, interval pattern, payload and duration, retaining safety limits, source bind and TTL. Its dedicated sleep/spin loop and CSV telemetry replace normal spin and logging options. Rehearsal compresses the 24 halves to one second each. Pilot uses the first pair at full length. Night uses 12 pairs over two hours. Neither mode repeats. Pilot and night require an explicit UTC epoch second 3–300 seconds ahead and a fresh trace path.

## Measurement contract

One unconnected socket stays open. Tick numbers cover every planned slot. Sequence numbers increment only for successful sends. A blank sequence flags a skipped deadline. No retransmission. The sender skips slots over 400 us late and enforces a gap from the last completed send of at least 500 us or the configured minimum, whichever is greater. A 100 ms stall, 10 ms wall/monotonic discrepancy, send failure, full log channel or log write failure aborts the run. Retain partial traces. The two timing columns are relative to the planned epoch on a monotonic clock. Unix stamps are absolute nanoseconds.

The receiver requires a session ID off loopback and matches the start epoch in seconds. Restrict the existing owned receiver to the expected traffic source. The ID is a label, not authentication. Use a dedicated free port and a fresh file. A receiver run has a finite lifetime measured from process launch. Capture its stdout and exit status as well as the CSV. Empty kernel metadata means unavailable. Linux may only send a drop counter when drops occur. Check the logged capability before interpreting blank fields. A missing receiver sequence alone cannot prove RF loss.

The offline audit checks all TX rows against the schedule, validates received stamps, and counts missing sequences, duplicates, reordering, DSCP changes and observed socket drops. For timing it compares the largest of four actual gaps in each cycle with the planned maximum, including the first send of the following cycle. Incomplete cycles count against the gate. Exclude each arm's last cycle because the next phase can change. Require at least 95% within 0.5 ms separately per pattern in qualification. This describes application send timing. Independent WAN timing is needed to verify egress. Do not filter field outcomes by packet loss.

## Service coexistence

A standalone sender does not own the supervised service lock. Use the [session wrapper](../tools/spacing_session.py) on the sender host with the existing controller, a separately staged trial binary and a known running continuous gaming profile. The default mode checks only. Explicit pilot or night pauses the service under a revision guard 12 seconds before launch, checks it every two seconds, and resumes the original profile after the child has exited if the paused revision still matches. Avoid controller edits during the run. Another sender outside that service is invisible to the wrapper. Verify all computers before starting.

Use a persistent terminal or supervised one-shot job. Send SIGTERM to the wrapper to cancel. A host crash, forced kill, control timeout or an operator change can require manual recovery. Check for a surviving trial process and service state before resuming. Never blindly resume a second sender. Archive active service logs before switching if the profile reuses filenames.
