"""Check the published subtotals and solve the two-path linear conditions."""
import csv
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
KINDS = ("observation", "rule", "result")
COLUMNS = ("direct", "rechecked", "transformed", "new")
MASKS = ("", "C", "G", "V", "CG", "CV", "GV", "CGV")


def read(name):
    with (HERE / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def check_totals():
    data = read("summary.csv")
    rows = {(r["scope"], r["kind"], r["q"]): r for r in data}
    assert len(data) == len(rows) == 6 * 3 * 10
    for (scope, kind, q), r in rows.items():
        n = sum(int(r[k]) for k in COLUMNS)
        used = int(r["direct"]) + int(r["rechecked"])
        assert (int(r["n"]), int(r["reused"])) == (n, used)
        for field, count in (("pct", used), ("direct_pct", int(r["direct"]))):
            assert r[field] == (f"{100 * count / n:.3f}" if n and q != "1" else "")
        for k in COLUMNS:
            if q == "all":
                assert int(r[k]) == sum(int(rows[scope, kind, str(i)][k]) for i in range(2, 10))
            if scope == "all":
                assert int(r[k]) == int(rows["model", kind, q][k]) + int(rows["check", kind, q][k])
            if scope in ("before9", "model_before9") and q != "all":
                original = "all" if scope == "before9" else "model"
                assert int(r[k]) == (0 if q == "9" else int(rows[original, kind, q][k]))
        if q == "all" and scope in ("all", "model"):
            print(scope, kind, used, "/", n, r["pct"])
    links = read("matrix.csv")
    keys = {(r["kind"], int(r["source"]), int(r["target"])) for r in links}
    expected = {(k, i, j) for k in KINDS for j in range(2, 10) for i in range(1, j)}
    assert keys == expected and len(links) == len(expected)
    for kind in KINDS:
        for j in range(2, 10):
            incoming = [r for r in links if r["kind"] == kind and r["target"] == str(j)]
            for k in COLUMNS[:3]:
                counts = [int(r[k]) for r in incoming]
                # Multiple sources can point to one item at the destination.
                assert max(counts) <= int(rows["all", kind, str(j)][k]) <= sum(counts)


def feasible(mask, u, v):
    # With two distinct columns of [(1,1), (1,0), (0,1)] every pair is reachable.
    if len(mask) >= 2 or (u, v) == (0, 0):
        return True
    return (mask == "C" and u == v) or (mask == "G" and v == 0) or (mask == "V" and u == 0)


def check_profiles():
    data = read("profiles.csv")
    keys = {(r["series"], r["design"], r["case"], r["who"], r["r"], r["s"]) for r in data}
    assert len(keys) == len(data) == 62
    old = {m for m in MASKS if feasible(m, 1, 1)}
    totals = Counter()
    for row in data:
        d, r, s = (int(row[k]) for k in ("d", "r", "s"))
        allowed = {m for m in MASKS if feasible(m, d * r, d * s)}
        minimal = {m for m in allowed if not any(set(n) < set(m) for n in allowed)}
        assert row["bits"] == "".join(str(int(m in allowed)) for m in MASKS)
        assert int(row["transfer"]) == (old == allowed)
        for field, masks in (("minimal", minimal), ("false_yes", old - allowed),
                             ("false_no", allowed - old)):
            assert row[field] == "|".join(m or "empty" for m in MASKS if m in masks)
        label = row["series"]
        totals[label] += len(MASKS)
        totals[label, "mismatch"] += len(old ^ allowed)
        totals[label, "feasible"] += len(allowed)
    assert (totals["Q5"], totals["Q5", "mismatch"]) == (336, 70)
    assert (totals["extra"], totals["extra", "feasible"]) == (160, 134)
    print("Q5 mismatches 70/336, additional feasible cases 134/160")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    check_totals()
    check_profiles()
