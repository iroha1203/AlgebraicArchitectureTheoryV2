"""Reanalyse saved Geth balances, then independently enumerate one-path test designs."""
import csv
from collections import defaultdict
from itertools import product
from pathlib import Path
import sys

DATA = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / "geth" / "positions" / "data"
FIELDS = ('detect', 'count', 'positions', 'edit', 'placement')


def read(name):
    with (DATA / (name + '.csv')).open(encoding='utf-8', newline='') as stream:
        return list(csv.DictReader(stream))


def counts(p):
    c, g, v = ((p >> i) & 1 for i in range(3))
    return (c + g, c + v)


def edit(p):
    goals = [t for t in range(8) if counts(t) == (1, 1)]
    costs = [(p ^ t).bit_count() for t in goals]
    assert costs.count(min(costs)) == 1
    target = goals[costs.index(min(costs))]
    return ''.join('0' if not (p ^ target) & bit else '+' if target & bit else '-'
                   for bit in (1, 2, 4))


def analyse():
    table = {int(row['y']): row['delta'] for row in read('edits')}
    assert len(set(table.values())) == len(table) == 7
    for p in range(8):
        a, b = counts(p)
        assert edit(p) == table[a + 2 * b]
    cases = [r for r in read('outcomes') if r['n'] == '2']
    hidden = {r['tag']: tuple(map(int, r['before'])) for r in cases}
    assert len(hidden) == len(cases) == 64
    assert set(hidden.values()) == set(product(range(8), repeat=2))
    observations = [r for r in read('observed') if r['n'] == '2']
    published = {int(r['base']): r for r in read('collisions') if r['readout'] == 'pair'}
    assert set(published) == {1, 2, 3, 6, 7}
    assert len(observations) == 320 and {int(r['base']) for r in observations} == set(published)
    print('Gwei', 'groups', *FIELDS, 'false_passes')
    expected = {1: [1,7,7,13,13], 2: [0,6,6,12,19], 3: [0,0,0,0,13]}
    for b, ref in sorted(published.items()):
        groups = defaultdict(list)
        seen = set()
        for r in observations:
            if int(r['base']) != b:
                continue
            assert r['tag'] not in seen
            seen.add(r['tag'])
            p = hidden[r['tag']]
            obs = (int(r['g']), int(r['v']))
            assert obs == tuple(x + b*y for x, y in zip(*map(counts, p)))
            errors = tuple(i+1 for i, x in enumerate(p) if counts(x) != (1, 1))
            groups[obs].append((bool(errors), len(errors), errors, tuple(map(edit, p)), p))
        assert seen == set(hidden)
        splits = [sum(len({row[k] for row in group}) > 1 for group in groups.values())
                  for k in range(len(FIELDS))]
        assert len(groups) == int(ref['values']) and splits[3] == int(ref['ambiguous'])
        assert splits == expected.get(b, expected[3])
        correct_obs = groups[1+b, 1+b]
        false_passes = sum(row[0] for row in correct_obs)
        assert len(correct_obs) - false_passes == 4
        print((1, b), len(groups), *splits, false_passes)
        if b == 2:
            print('Witness for (2,2):', groups[2, 2])
            obs, group = next((obs, group) for obs, group in sorted(groups.items())
                              if len({r[1] for r in group}) == 1 and len({r[3] for r in group}) > 1)
            print('Known count, ambiguous edits:', obs, group)


def partitions(n, total, start=0):
    if n == 1:
        if total >= start:
            yield (total,)
        return
    for a in range(start, total//n + 1):
        for tail in partitions(n-1, total-a, a):
            yield (a,) + tail


def enumerate_designs():
    # Fix replay at 1. Inspect all ternary generation counts, without using a radix decoder.
    for n in range(1, 5):
        trits = [(x, sum(i != 1 for i in x)) for x in product(range(3), repeat=n)]
        bits = list(product(range(2), repeat=n))
        best = [None] * 3
        checked = 0
        for total in range((3**n-1)//2+1):
            for a in partitions(n, total):
                checked += 1
                rows = [(sum(i*j for i, j in zip(x, a)), c) for x, c in trits]
                detects = all(y != total or c == 0 for y, c in rows)
                decides_count = len(set(rows)) == len({y for y, _ in rows})
                recovers = len({y for y, _ in rows}) == 3**n
                assert detects == (len({sum(i*j for i,j in zip(x,a)) for x in bits}) == 2**n)
                assert decides_count == recovers
                for k, valid in enumerate((detects, decides_count, recovers)):
                    if valid and best[k] is None:
                        best[k] = total, a
        for k, base in enumerate((2, 3, 3)):
            assert best[k] == ((base**n-1)//(base-1), tuple(base**i for i in range(n)))
        print('n, designs, first minima (detect/count/recover):', n, checked, best)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    analyse()
    enumerate_designs()
