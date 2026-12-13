"""Check saved Geth evidence by reading data/ only. Run with Python assertions enabled."""
import csv
from itertools import product
from pathlib import Path

DATA = Path(__file__).resolve().parent / "data"


def read(name, rows):
    with (DATA / (name + ".csv")).open() as f:
        values = list(csv.DictReader(f))
    assert len(values) == rows
    return values


def key(rows, fields):
    out = {tuple(row[name] for name in fields.split()): row for row in rows}
    assert len(out) == len(rows)
    return out


binary = ["S", "C", "G", "V", "CG", "CV", "GV", "CGV"]
runs = key(read("runs", 28), "trial gwei")
merges = read("merges", 3)
assert {m["trial"] for m in merges} == {"C+GV", "G+V", "C+G"}
assert len({m["ancestor"] for m in merges}) == 1
assert len({m["merged"] for m in merges}) == 3
for m in merges:
    assert m["conflicts"] == "0" and m["left"] != m["right"]
    for d in ("0", "42"):
        assert runs[m["trial"], d] | {"trial": m["result"]} == runs[m["result"], d]
for (name, d), row in runs.items():
    c, g, v = map(int, (row["c"], row["g"], row["v"]))
    if name in binary:
        assert (c, g, v) == tuple(int(x in name) for x in "CGV")
    a, b = int(row["build_wei"]), int(row["replay_wei"])
    assert (a-7, b-7) == ((c+g)*int(d)*10**9, (c+v)*int(d)*10**9)
    assert (row["validation"] == "ok") == (a == b) == (row["build_root"] == row["replay_root"])
    assert (row["TestWithdrawals"] == "PASS") == (name in {"C", "GV", "G+V"})
    for x, y in ((1, 1), (2, 1), (2, 2)):
        assert (row[f"fits{x}{y}"] == "1") == ((a-7, b-7) == (x*int(d)*10**9, y*int(d)*10**9))

reach = key(read("reach", 64), "start allowed target gwei")
for start, scope, target, d in product(("C", "GV"), binary, ("21", "22"), ("0", "42")):
    row = reach[start, scope, target, d]
    allowed = {p for p in binary if ((set(p) ^ set(start)) - {"S"}) <= set(scope)}
    feasible = allowed if d == "0" else allowed & {"CG" if target == "21" else "CGV"}
    assert row["expected"] == row["measured"] == str(int(bool(feasible)))
    assert row["endpoints"] == "|".join(sorted(feasible))

mixed = key(read("mixed", 16), "producer receiver time gwei")
for (source, receiver, t, d), row in mixed.items():
    assert row["sha256"] == mixed[source, source, t, d]["sha256"]
    if source == receiver or t == "9":
        assert row["stage"] == "ok" and row["build_wei"] == row["replay_wei"]
        assert row["build_root"] == row["replay_root"]
    else:
        assert row["stage"] == ("decode" if receiver == "P" else "header")
        assert row["error"] and not row["replay_root"] and not row["replay_wei"]

hive = key(read("hive", 10), "path case")
for path in ("Go", "RPC"):
    for case, values in {"empty": (0, 0), "single": (64, 0), "two": (32, 32), "zero": (0, 32)}.items():
        row = hive[path, case]
        assert row["ForkchoiceUpdatedV2"] == row["NewPayloadV2"] == "VALID"
        for account, gwei in zip(("a", "b"), values):
            assert row["expected_" + account] == row["measured_" + account] == str(gwei * 10**9)
    row = hive[path, "before-empty"]
    assert row["ForkchoiceUpdatedV2"] == "VALID" and row["NewPayloadV2"] == "INVALID"
print("Q5", sum(r["measured"] == "1" and r["gwei"] == "42" for r in reach.values()), "/32 at 42 Gwei")
print("Q7", len(merges), "merges, Q8", len(mixed), "RLP comparisons and", len(hive), "Hive controls")
