"""Recover correct placements, then execute the actual toggle sequences."""
from itertools import combinations
from pathlib import Path
import sys

from measure import check, measure, powers, rows, save


def flip(mask, positions):
    values = list(map(int, mask))
    for pos in positions:
        values[pos // 3] ^= 1 << (pos % 3)
    return "".join(map(str, values))


def steps(initial, x, width):
    current = initial
    for i in range(len(initial)):
        if (x >> i) & 1:
            # A GV item switches G off, V off and C on, in batches of width w.
            positions = [3*i+1, 3*i+2, 3*i]
            for j in range(0, 3, width):
                current = flip(current, positions[j:j+width])
                yield current
    assert current == "1" * len(initial)


def run(work, out):
    starts = sorted({r["mask"] for r in rows(out / "observed.csv")
                     if r["mode"] == "repaired"})
    _, initial = measure(work, [(mask, mask, "start", powers(2, len(mask))) for mask in starts])
    check(initial)
    data = []
    for n in (2, 16):
        a = powers(2, n)
        group = [r for r in initial if r["n"] == n]
        assert len(set(r["x"] for r in group)) == len(group)
        assert all(r["u"] == r["w"] == sum(a) for r in group)
        for r in group:
            assert set(r["mask"]) <= {"1", "6"}
            data.append(dict(n=n, start=r["mask"], width=0, step=0, mask=r["mask"],
                             x=r["x"], u=r["u"], w=r["w"], valid=1))
        for width in (1, 2, 3):
            jobs = [(r["mask"], mask, str(i), a) for r in group
                    for i, mask in enumerate(steps(r["mask"], r["x"], width), 1)]
            _, results = measure(work, jobs, entry=False)
            check(results)
            failures = 0
            for r in results:
                valid = r["u"] == r["w"] == sum(a)
                assert valid == (set(r["mask"]) <= {"1", "6"})
                failures += not valid
                data.append(dict(n=n, start=r["tag"], width=width, step=r["mode"],
                                 mask=r["mask"], x="", u=r["u"], w=r["w"], valid=int(valid)))
            print(n, len(group), "starting points, width", width, len(jobs), "steps,", failures, "invalid")
        # Independent of the schedule, test all possible nonempty first steps
        # of size up to 2 for n=2 and for the all-GV n=16 control.
        for width in (1, 2):
            jobs = [(r["mask"], flip(r["mask"], bits), "first", a)
                    for r in group if n == 2 or r["mask"] == "6"*n
                    for bits in combinations(range(3*n), width)]
            _, results = measure(work, jobs, entry=False)
            check(results)
            for r in results:
                assert (r["u"], r["w"]) != (sum(a), sum(a))
                data.append(dict(n=n, start=r["tag"], width=width, step="first",
                                 mask=r["mask"], x="", u=r["u"], w=r["w"], valid=0))
            print(n, "first steps of size", width, "all", len(results), "invalid")
    save(out / "migration.csv", data)


if __name__ == "__main__":
    work = Path(sys.argv[1]).resolve()
    run(work, work / "data")
