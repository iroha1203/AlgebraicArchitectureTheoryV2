"""Run one Geth process per batch. One job = fresh parent, build, replay."""
import csv
import os
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent


def rows(file):
    with file.open() as f:
        return list(csv.DictReader(f))


def save(file, data):
    with file.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=data[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(data)


def powers(base, n):
    return tuple(base**i for i in range(n))


def counts(mask):
    return tuple((int(bool(p & 1)) + int(bool(p & flag))) for flag in (2, 4)
                 for p in map(int, mask))


def amount(values, amounts):
    return sum(x*y for x, y in zip(values, amounts, strict=True))


def increments(values, amounts):
    n = len(amounts)
    return amount(values[:n], amounts), amount(values[n:], amounts)


def increment(text):
    value, rem = divmod(int(text) - 7, 10**9)
    assert rem == 0 and value >= 0
    return value


def measure(work, jobs, entry=True):
    exe = work / ("entry.test" if entry else "plain.test")
    requests = " ".join(f"{i}:{mask}:" + ",".join(map(str, amounts))
                        for i, (_, mask, _, amounts) in enumerate(jobs))
    env = dict(os.environ, PROBE=requests, GOMAXPROCS="2")
    command = [exe, "-test.run", "^TestPosition$", "-test.timeout=90s"]
    t0 = time.perf_counter_ns()
    result = subprocess.run(command, env=env, capture_output=True, timeout=100)
    elapsed = time.perf_counter_ns() - t0
    assert result.returncode == 0, result.stdout[-2000:] + result.stderr[-2000:]
    records = []
    for line in result.stdout.decode().splitlines():
        if not line.startswith("ROW "):
            continue
        _, key, ts, gas, used, ga, gb, va, vb, rg, rv, wr, xa = line.split()
        assert int(key) == len(records)
        tag, mask, mode, amounts = jobs[len(records)]
        assert ts == "11" and gas == used == "0" and gb == vb == "11"
        assert wr.startswith("0x") and (rg == rv) == (ga == va)
        assert (xa != "-") == entry
        records.append(dict(tag=tag, n=len(mask), mask=mask, mode=mode,
                            amounts=" ".join(map(str, amounts)),
                            u=increment(ga), w=increment(va), x=increment(xa) if entry else ""))
    assert len(records) == len(jobs)
    return elapsed, records


def check(rows):
    for row in rows:
        a = tuple(map(int, row['amounts'].split()))
        mask = row['mask']
        assert increments(counts(mask), a) == (int(row['u']), int(row['w']))
        if row["x"] != "":
            assert amount((bool(p & 2) for p in map(int, mask)), a) == int(row['x'])
