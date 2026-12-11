# Measuring a shared sender

## Standard profiles

These profiles use a stamped 41-byte payload, CS1 and a fixed 500 µs spin lead. The rates follow the spacing experiments. The spin policy follows the fixed pacing reference. They retain the operator’s approved destination and safety limits.

| Profile | Packet interval | IPv4 wire rate | Evidence |
| --- | ---: | ---: | --- |
| Peak gaming | 1,667 µs | 331.1 kbps | Fewest severe stalls in the busiest matched comparison |
| Balanced | 2,500 µs | 220.8 kbps | About one third less traffic than Peak gaming |
| Light | 5,000 µs | 110.4 kbps | Lower traffic option from a separate trial |

In the December 8 evening trial, four matched sets each compared three ten-minute conditions. The independent probe counted severe upload stalls lasting at least 40 ms. In the busiest set the counts were **276 with pacing off, 3 with Balanced and 0 with Peak gaming**. The other three sets together recorded **25, 12 and 11**. One set favored Balanced over Peak gaming. On December 7, a separate six-pair comparison recorded 116 severe stalls without pacing and 54 at 200 pps.

Peak gaming is the starting choice for heavy congestion on a similar uplink. One unusually busy set accounts for much of the difference. These measurements do not establish a universal optimum, guarantee smooth play or measure missed inputs. The minimum-rate study below uses a different threshold and needs its own data.

## Witness a benchmark without changing traffic

Run the witness for the entire benchmark, allowing time for the first and last polls. Install `sprinkler` on PATH for local observations. Use [monitor-only SSH aliases](service.md) for remote observations. Configure every possible sender, including local machines that should remain idle. A local witness needs a stopped or paused service in the specified directory. A missing service is unknown. The desktop by itself needs no local service.

```sh
python3 tools/window.py --duration 60 --period 1 \
  --host "pc=local:$HOME/.sprinkler-demo" --host box=sprinkler-monitor \
  --sender box --profile gaming > active.json
python3 tools/window.py --duration 60 --period 1 \
  --host "pc=local:$HOME/.sprinkler-demo" --host box=sprinkler-monitor \
  --sender idle > idle.json
```

Use only exit code zero and `valid=true`. The first and last entries of `history` are the boundary snapshots. Each poll records both monotonic offsets and the host snapshots. Relative times start at `started_unix_ns`. Polls are concurrent across hosts. A revision change catches even a pause/resume between polls. A gap over two periods, source sample older than one second, loss of progress beyond two seconds, clock discontinuity, missing host, unhealthy sender, profile mismatch or multiple active services invalidates the window. These thresholds suit high-rate profiles. The witness only covers the listed managed services. Disable unmanaged senders independently. It cannot infer link delivery.

## Spin comparison

`--spin-lead adaptive` starts at the verified automatic cap (platform default limited to half the interval). Each group of 64 sleeps targets the worst measured sleep overshoot plus 50 µs, shrinking by at most 25 µs or growing by at most 100 µs per group. A failed timer preflight, calibration at or above the cap or three sleeps at least that late in one group latches the automatic value until exit. No schedule or rate calculation changes. The Rust shell implements this policy. Existing Lean proofs cover the unchanged cap and scheduling code. They do not prove the adaptive heuristic.

Run `cargo build --release && python3 tools/spin_compare.py` from a checkout without local config overrides. It runs three-second real socket selftests at 1667 µs, CS1, 41 bytes on loopback, then reverses the order under one busy Python process. The JSON output includes TX thread CPU, final spin, fallback, maximum sleep lateness, maximum send duration including stamping, skipped slots, sender and receiver p99.9 and worst gaps, and packet accounting. Full `run --json` and `selftest --json` also include final deadline lateness and p99. CPU uses calling-thread clocks on macOS/Linux and GetThreadTimes on Windows. Unavailable readings are null.

One Apple Silicon development Mac produced the following smoke measurements. All packets arrived. Times are µs.

| Load | Policy | TX CPU | Final spin | Slips | TX p99.9 / worst | RX p99.9 / worst |
|---|---|---:|---:|---:|---:|---:|
| Idle | Fixed | 14.54% | 500 | 0 | 2350 / 2898 | 2500 / 3761 |
| Idle | Auto | 38.98% | 834 | 1 | 2730 / 11181 | 3040 / 11165 |
| Idle | Adaptive (fell back) | 27.30% | 834 | 2 | 6300 / 10038 | 4830 / 13058 |
| Loaded | Fixed | 13.44% | 500 | 0 | 1940 / 2290 | 2530 / 2831 |
| Loaded | Auto | 38.18% | 834 | 0 | 1674 / 1674 | 1710 / 1715 |
| Loaded | Adaptive | 16.09% | 385 | 0 | 1678 / 1678 | 1720 / 1723 |

Adaptive used less CPU than auto in both trials and more than fixed. Its idle receiver tail was worse. These short sequential trials cannot establish a load effect or a deployment benefit. Keep it opt-in. Before considering promotion, require at least four paired five-minute windows per load with no loss or write errors, long gaps at most 1%, no increase in slips or worst gaps, TX and RX p99.9 within 100 µs of fixed, at least 10% relative CPU savings versus fixed, and independent latency within the margins below.

## Minimum effective rate

`tools/rate_study.py` extends the spacing workflow by running the same validated CLI once per active arm, leaving idle blocks silent. Schedule a separate approved experiment with all other senders stopped. Never run it alongside the designated sender. Use an owned numeric target, the same machine and the same TOML in every window. Keep the private output directories local. They contain endpoints, logs and a config copy.

1. Start independent, continuous UTC latency collection against a controlled endpoint. Capture at least 10 observations per second before, during and after each window, including idle. Keep the measurement path, clock, probe rate and background conditions comparable. Record missing observations explicitly as null and treat timeouts consistently. For receiver association, run a synchronized `sprinkler sink --multi-session --event-log ...` on the controlled target.
2. Run the command below in four distinct time windows with indices 0, 1, 2 and 3 and fresh directories. Repeat additional sets with indices 4–7 and so on. Each Williams square balances order and immediate predecessors. Each block uses a two-second washout afterward. The 200, 400 and 600 nominal pps arms use 5000, 2500 and 1667 µs intervals with stamped 41-byte payloads, CS1 and 500 µs fixed lead. The study never changes defaults.
3. Place the independent trace in each directory as `latency.jsonl`, one object per line like `{"unix_ns":1797025233114465000,"latency_ms":12.4}`. Optionally place the sink event log there as `rx.jsonl`. The scorer uses the UTC analysis in `correlate.py` for gap counts. UTC associations depend on clock alignment. Use sequence-matched correlation in a separate diagnostic run for packet attribution.
4. Score the directories together. A short smoke run can verify collection but cannot qualify a rate.

```sh
python3 tools/rate_study.py collect study-0 --index 0 --seconds 300 \
  --config sprinkler.example.toml --owned-target 127.0.0.1:54321
python3 tools/rate_study.py score study-0 study-1 study-2 study-3
```

The minimum is four complete, nonoverlapping, balanced windows of at least 60 seconds per arm. The scorer rejects changed setups, incomplete rotations, a failed strict gate, over 1% sender gaps, over 1% rate error, incomplete gap logs, fewer than nine valid samples per second on average or trace gaps above 500 ms. It reports exclusions, per-arm means, long gaps, traffic cost and paired differences against 600 pps. A severe event begins when latency reaches 50 ms and ends below that threshold. Rates are events per minute. Tail latency uses nearest-rank p99 per block.

The prespecified regression margins are **2 ms p99** and **0.5 severe events/minute**. The analysis resamples whole paired windows 2,000 times with seed 42 for percentile 95% intervals. A single window contributing more than half the total absolute paired effect flags dominance. Require a positive lower bound for idle minus reference on at least one outcome and no material harm on either. Choose the lowest tested rate whose upper bounds satisfy both margins without dominance. Otherwise the result is inconclusive or only the reference qualifies. Four windows are a minimum screening sample. Collect more rotations to check stability before acting. No controlled uplink trace is included here, so there is no deployment rate recommendation.
