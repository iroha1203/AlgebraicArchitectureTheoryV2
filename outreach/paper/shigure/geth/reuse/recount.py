"""Reconstruct all summary cells and source/destination counts from archived rows."""
from collections import Counter
import csv
import gzip
import hashlib
import json

from check import COLUMNS, HERE, read, check_profiles, check_totals


def load(name, digest=None):
    data = gzip.decompress((HERE / (name + ".csv.gz")).read_bytes())
    if digest:
        assert hashlib.sha256(data).hexdigest() == digest
    return list(csv.DictReader(data.decode().splitlines()))


def recount():
    rows = load("ledger", "e9e16a5b353c92daf645b5852c7d43d18eeb27f5deb32da2fc54b1dce0342680")
    edges = load("edges", "9ee455ae1dfd9efc180097de62100d18410238cfb6a078673c6dbd31d3ed97b8")
    items = {r["id"]: r for r in rows}
    assert len(items) == len(rows) == 26719
    pairs = set()
    for r in rows:
        assert bool(r["providers"]) == (r["grade"] != "new")
        for src in filter(None, r["providers"].split("|")):
            p = items[src]
            assert p["kind"] == r["kind"] and int(p["q"]) < int(r["q"])
            if r["grade"] != "transformed":
                assert (p["key"], p["value"]) == (r["key"], r["value"])
            pairs.add((src, r["id"]))
    assert len(pairs) == len(edges) == 11361
    assert pairs == {(r["src"], r["dst"]) for r in edges}
    links = Counter((kind, src, dst, grade) for kind, src, dst, grade, _ in {
        (items[b]["kind"], items[a]["q"], items[b]["q"], items[b]["grade"], b)
        for a, b in pairs})
    for r in read("matrix.csv"):
        for grade in COLUMNS[:3]:
            assert links[r["kind"], r["source"], r["target"], grade] == int(r[grade])
    trials = load("responses")
    with gzip.open(HERE / "outputs.json.gz", "rt") as f:
        outputs = json.load(f)
    assert len({t["trial"] for t in trials}) == len(trials) == 5437
    assert {t["sha256"] for t in trials} == outputs.keys()
    for key, raw in outputs.items():
        assert hashlib.sha256(raw.encode()).hexdigest() == key
        assert json.loads(raw)["semantics"] == "archsig/0.6.0"
    for t in trials:
        assert items[t["id"]]["value"] == t["sha256"]
    assert {t["id"] for t in trials} == {k for k, r in items.items() if r["kind"] == "result"}
    counts = Counter()
    for r in rows:
        for scope in ("all", r["use"], "before9", "model_before9", "per_trial"):
            if scope.endswith("before9") and r["q"] == "9":
                continue
            if scope == "model_before9" and r["use"] != "model":
                continue
            if scope == "per_trial" and r["kind"] == "result":
                continue
            counts[scope, r["q"], r["kind"], r["grade"]] += 1
    for t in trials:
        counts["per_trial", t["trial"].split("/")[0], "result", items[t["id"]]["grade"]] += 1
    for r in read("summary.csv"):
        if r["q"] != "all":  # check_totals verifies sums across questions
            for grade in COLUMNS:
                assert int(r[grade]) == counts[r["scope"], r["q"], r["kind"], grade], r
    print(len(items), "items,", len(edges), "links,", len(trials), "trials,", len(outputs), "digests")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    recount()
    check_totals()
    check_profiles()
