"""Compare an extra block with an extra read at the build-side entry."""
from collections import defaultdict
from pathlib import Path
import sys

from measure import HERE, check, counts, increments, measure, powers, rows, save


def fiber(n, u, w):
    """Enumerate all compatible count vectors, without looking up any mask."""
    if n == 0:
        if u == w == 0:
            yield ()
        return
    for x, y in [(0, 0), (1, 0), (0, 1), (1, 1), (2, 1), (1, 2), (2, 2)]:
        if u >= x and w >= y and (u-x) % 2 == (w-y) % 2 == 0:
            for tail in fiber(n-1, (u-x)//2, (w-y)//2):
                yield (x,) + tail[:n-1] + (y,) + tail[n-1:]


def plan(n, candidates):
    """Thin the odd/even trit sets when the first reading permits it."""
    def separates(indices):
        keys = indices + [n+i for i in indices]
        return len({tuple(r[i] for i in keys) for r in candidates}) == len(candidates)

    options = []
    for parity in (1, 0):
        keep = list(range(parity, n, 2))
        assert separates(keep)
        for i in reversed(keep.copy()):
            smaller = [j for j in keep if j != i]
            if separates(smaller):
                keep = smaller
        a = [0] * n
        for j, i in enumerate(keep):
            a[i] = 3**j
        options.append(tuple(a))
    return min(options, key=sum)


def decode(n, u, w, x):
    c = u - x
    v = w - c
    assert all(0 <= value < (1 << n) for value in (c, x, v))
    return "".join(str(sum(((value >> i) & 1) << j for j, value in enumerate((c, x, v))))
                   for i in range(n))


def collisions(data):
    binary = {r["tag"]: r for r in data if r["mode"] == "binary" and r["n"] == 2}
    for mode in ("binary", "repeat", "equal", "single", "adaptive", "entry"):
        second = {r["tag"]: (r["u"], r["w"]) for r in data
                  if r["mode"] == mode and mode != "binary"}
        groups = defaultdict(list)
        for tag, r in binary.items():
            extra = r["x"] if mode == "entry" else second.get(tag)
            groups[r["u"], r["w"], extra].append(r["mask"])
        split = [g for g in groups.values() if len(set(map(counts, g))) > 1]
        sites = sum(len(g) > 1 for g in groups.values())
        print(mode, len(groups), "readings", len(split), "edit splits",
              sum(map(len, split)), "affected", sites, "placement splits")
        assert (len(groups), len(split), sites) == (
            (37, 12, 19) if mode in ("binary", "repeat") else
            (64, 0, 0) if mode == "entry" else (49, 0, 13))


def diagnose(work, out):
    original = rows(HERE.parent / "positions/data/outcomes.csv")
    masks = {r["tag"]: r["before"] for r in original}
    assert len(masks) == 136
    jobs = [(tag, mask, "binary", powers(2, len(mask))) for tag, mask in masks.items()]
    _, first = measure(work, jobs)
    candidates = {}
    tests = {}
    entry = {}
    for r in first:
        tag, n, u, w = (r[k] for k in ("tag", "n", "u", "w"))
        candidates[tag] = list(fiber(n, u, w))
        assert candidates[tag]
        if len(candidates[tag]) > 1:
            tests[tag] = plan(n, candidates[tag])
        entry[tag] = decode(n, u, w, r["x"])
    jobs = [(tag, masks[tag], "adaptive", a) for tag, a in tests.items()]
    jobs += [(tag, mask, mode, a) for tag, mask in masks.items() if len(mask) == 2
             for mode, a in [("repeat", (1, 2)), ("equal", (1, 1)), ("single", (0, 1))]]
    _, second = measure(work, jobs, entry=False)
    follow = {r["tag"]: (r["u"], r["w"]) for r in second if r["mode"] == "adaptive"}
    lookup = {int(r["y"]): r["delta"] for r in rows(HERE.parent / "positions/data/edits.csv")}
    predictions = []
    for tag, choices in candidates.items():
        if tag in tests:
            table = {increments(r, tests[tag]): r for r in choices}
            assert len(table) == len(choices)
            values = table[follow[tag]]
        else:
            values, = choices
        n = len(values)//2
        edits = [lookup[u + 2*w] for u, w in zip(values[:n], values[n:])]
        predictions.append(dict(tag=tag, n=n, candidates=len(choices),
                                extra=sum(tests.get(tag, ())), edits=" ".join(edits),
                                entry_mask=entry[tag]))
    save(out / "predictions.csv", predictions)

    # Reveal the placement after producing both predictions. Verify the
    # signed edits against the two actual binary goals, independently of cost data.
    check(first + second)
    jobs = []
    for row in predictions:
        tag = row["tag"]
        assert row["entry_mask"] == masks[tag]
        result = ""
        for p, delta in zip(map(int, masks[tag]), row["edits"].split(), strict=True):
            q = p
            for b, operation in zip((1, 2, 4), delta, strict=True):
                if operation != "0":
                    assert operation == ("-" if p & b else "+")
                    q ^= b
            assert q == min((1, 6), key=lambda goal: (p ^ goal).bit_count())
            result += str(q)
        jobs.append((tag, result, "repaired", powers(3, len(result))))
    _, repaired = measure(work, jobs, entry=False)
    check(repaired)
    for r in repaired:
        assert r["u"] == r["w"] == (3**r["n"]-1)//2
    data = first + second + repaired
    save(out / "observed.csv", data)
    collisions(data)
    for n in (2, 16):
        counts_by_amount = defaultdict(int)
        for row in predictions:
            if row["n"] == n:
                counts_by_amount[row["extra"]] += 1
        print(n, "additional Gwei and cases", sorted(counts_by_amount.items()))
    return repaired


if __name__ == "__main__":
    work = Path(sys.argv[1]).resolve()
    out = work / "data"
    out.mkdir(exist_ok=True)
    diagnose(work, out)
