"""One block per placement. Rotate amount and instrumentation conditions."""
from pathlib import Path
import statistics
import sys

from measure import HERE, check, measure, powers, rows, save


def summary(data):
    for base in (1, 3, 7):
        for entry in (0, 1):
            times = [int(r["ns"]) / 1e6 for r in data
                     if (int(r["base"]), int(r["entry"])) == (base, entry)]
            assert len(times) == 12
            print(base, entry, sum(powers(base, 16)), "Gwei",
                  min(times), statistics.median(times), max(times), "ms")


def run(work):
    inputs = rows(HERE.parent / "positions/data/outcomes.csv")
    orders = [(base, entry) for base in (1, 3, 7) for entry in (0, 1)]
    expected = {}
    requests = {}
    for base, entry in orders:
        jobs = [(r["tag"], r["before"], str(base), powers(base, 16))
                for r in inputs if r["n"] == "16"]
        assert len(jobs) == 72
        requests[base] = jobs
        _, observations = measure(work, jobs, entry)
        check(observations)
        expected[base, entry] = observations
        if entry:
            assert [dict(r, x="") for r in observations] == expected[base, 0]
    records = []
    for i in range(12):
        offset = i % 6
        batch = orders[offset:] + orders[:offset]
        if i >= 6:
            batch.reverse()
        for j, (base, entry) in enumerate(batch):
            ns, observations = measure(work, requests[base], entry)
            assert observations == expected[base, entry]
            records.append(dict(run=i, order=j, base=base, entry=entry, blocks=72,
                                total_gwei=sum(powers(base, 16)), ns=ns))
    out = work / 'data'
    out.mkdir(exist_ok=True)
    save(out / 'timings.csv', records)
    save(out / 'controls.csv', [r for (base, entry), tests in expected.items()
                                if entry for r in tests])
    summary(records)


if __name__ == "__main__":
    if len(sys.argv) == 1:
        summary(rows(HERE / "data/timings.csv"))
    else:
        run(Path(sys.argv[1]).resolve())
