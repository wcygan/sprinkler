"""Offline, bounded-memory audit of paired Sprinkler spacing CSV traces."""
import argparse
import csv
from array import array
from collections import Counter
from pathlib import Path

PLAN = Path(__file__).resolve().parents[1] / 'experiments/spacing.csv'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def rows(path):
    with path.open() as stream:
        yield from csv.DictReader(stream)


def audit(tx, rx, mode):
    per_arm = 400 if mode == 'rehearse' else 120000
    expected = (2 if mode == 'pilot' else 24) * per_arm
    sent = array('Q')
    stats = {'even': Counter(), 'grouped': Counter()}
    trace = rows(tx)
    previous = None
    for tick in range(expected):
        r = next(trace, None)
        check(r is not None, f'partial trace at tick {tick}')
        if tick == 0:
            session = r['session']
            plan = [s for s in rows(PLAN) if s['night'] == r['night']]
            check(len(plan) == 24, 'unknown night')
        arm = plan[tick // per_arm]
        name = arm['arm']
        stat = stats[name]
        check(r['session'] == session and int(r['tick']) == tick and
              all(arm[k] == r[k] for k in ('night', 'slot', 'arm')), 'trace does not match schedule')
        if tick % per_arm == 0:
            phase = int(arm['phase_us'])
            step = 2500 if name == 'even' else 1000
            offsets = sorted((phase + step*i) % 10000 for i in range(4))
        due = tick//4 * 10000 + offsets[tick % 4]
        check(int(r['planned_us']) == due, 'wrong deadline')
        actual = int(r['actual_ns'])
        check(abs(int(r['unix_ns']) - int(session)*10**9 - actual) < 10**7, 'clock step')
        if tick % 4 == 0:
            cycle = []
        if r['seq']:
            check(int(r['seq']) == len(sent), 'TX sequence mismatch')
            check(0 <= actual - due*1000 <= 400000, 'late send')
            check(not sent or actual - sent[-1] >= 500000, 'catch-up burst')
            sent.append(actual)
            cycle.append(actual)
            stat['sent'] += 1
        else:
            stat['skipped'] += 1
        if tick % 4 == 3:
            if previous is not None:
                stat['cycles'] += 1
                if len(previous) == 4 and cycle:
                    gaps = [b-a for a,b in zip(previous, previous[1:] + cycle[:1])]
                    target = 2500000 if name == 'even' else 7000000
                    stat['pass'] += abs(max(gaps) - target) <= 500000
            previous = None if (tick+1) % per_arm == 0 else cycle
    check(next(trace, None) is None, 'extra TX rows')
    seen = bytearray(len(sent))
    counts = Counter()
    high = -1
    for r in rows(rx):
        seq = int(r['seq'])
        check(r['session'] == session and 0 <= seq < len(sent) and int(r['tx_ns']) == sent[seq],
              'unexpected RX session, sequence or stamp')
        counts['duplicates'] += seen[seq]
        counts['reordered'] += seq < high and not seen[seq]
        high = max(high, seq)
        seen[seq] = 1
        counts['missing_kernel_ts'] += not r['kernel_unix_ns']
        counts['dscp_unknown_or_changed'] += r['dscp'] != '8'
        counts['max_reported_drops'] = max(counts['max_reported_drops'], int(r['drops_raw'] or 0))
    counts['unreceived'] = len(sent) - sum(seen)
    print('session', session, 'sent', len(sent), 'received_unique', sum(seen), dict(counts))
    for name, stat in stats.items():
        print(name, dict(stat), f"{stat['pass']/stat['cycles']:.2%} cycles within 0.5 ms")
    check(all(s['pass'] >= .95*s['cycles'] for s in stats.values()), 'sender fidelity below 95%')
    check(sum(seen) and not counts['missing_kernel_ts'] and not counts['max_reported_drops'],
          'receiver coverage or socket drop problem')
    if mode == 'rehearse':
        check(not counts['unreceived'] and not counts['duplicates'], 'loopback delivery problem')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['rehearse','pilot','night'])
    parser.add_argument('tx', type=Path)
    parser.add_argument('rx', type=Path)
    args = parser.parse_args()
    audit(args.tx, args.rx, args.mode)
