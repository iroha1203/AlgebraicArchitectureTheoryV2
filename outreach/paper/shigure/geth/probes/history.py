"""Run finite histories consecutively. Never carry balances between versions."""
from collections import defaultdict
from pathlib import Path
import sys

from measure import check, counts, measure, powers, save


def histories():
    n = 16
    start = "1" * n
    distinct = tuple(range(1, n + 1))
    for mode, a in [("distinct", distinct), ("tie", (1, 1) + distinct[2:])]:
        yield 1, mode, a, "idle", (start, start, start)
        for site, middle in zip("GVC", "350"):
            for i in range(n):
                state = start[:i] + middle + start[i+1:]
                yield 1, mode, a, site + str(i), (start, state, start)
    for mode, a in [("distinct", distinct), ("ternary", powers(3, n))]:
        for trace, prefix in [("idle", "111"), ("G01", "331"), ("G2", "113")]:
            yield 2, mode, a, trace, (start, prefix + start[3:], start)
    for mode, a in [("binary", (1, 2)), ("ternary", (1, 3))]:
        for trace, final in [("A", "24"), ("B", "50")]:
            yield 2, mode, a, trace, ("11", "00", final)


def decode(prev, pair, a, mask):
    """Width one, distinct amounts. The only known mask is the start."""
    g, v = (new - old for old, new in zip(prev, pair))
    if not (g or v):
        return mask
    assert not g or not v or g == v
    i = a.index(abs(g or v))
    flag = 1 if g and v else 2 if g else 4
    assert bool(int(mask[i]) & flag) == ((g or v) < 0)
    return mask[:i] + str(int(mask[i]) ^ flag) + mask[i+1:]


def run(work, out):
    traces = list(histories())
    jobs = [(str(i), mask, mode, a) for i, (_, mode, a, _, states) in enumerate(traces)
            for mask in states]
    _, records = measure(work, jobs, entry=False)
    check(records)
    observations = iter(records)
    data = []
    groups = defaultdict(lambda: defaultdict(set))
    for width, mode, a, trace, states in traces:
        n = len(a)
        readings = []
        seen = [False] * (2 * n)
        decoded = ["1" * n]
        for i, mask in enumerate(states):
            r = next(observations)
            pair = r["u"], r["w"]
            if i:
                assert sum((int(p) ^ int(q)).bit_count()
                           for p, q in zip(states[i-1], mask)) <= width
                if width == 1 and mode == "distinct":
                    decoded.append(decode(readings[-1], pair, a, decoded[-1]))
                elif mode == "ternary":
                    assert counts(mask) == tuple(x // w % 3 for x in pair for w in a)
            readings.append(pair)
            seen = [s or x == 2 for s, x in zip(seen, counts(mask))]
            data.append(dict(n=n, width=width, mode=mode, trace=trace, step=i, mask=mask,
                             amounts=r["amounts"], u=pair[0], w=pair[1],
                             seen="".join(str(int(bit)) for bit in seen)))
        if width == 1 and mode == "distinct":
            assert tuple(decoded) == states
        groups[n, width, mode][tuple(readings)].add(tuple(seen))
    for (n, width, mode), group in groups.items():
        split = sum(len(s) > 1 for s in group.values())
        print(n, width, mode, len(group), "readings", split, "split")
        assert bool(split) == (mode in ("binary", "tie") or (width == 2 and mode == "distinct"))
    save(out / "history.csv", data)


if __name__ == "__main__":
    work = Path(sys.argv[1]).resolve()
    out = work / "data"
    out.mkdir(exist_ok=True)
    run(work, out)
