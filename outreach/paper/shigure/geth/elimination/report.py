"""Verify the saved responses and emit the table used by chapter 7."""
import csv
import hashlib
import json
from pathlib import Path
from statistics import median
import sys

from models import audit, check, model


def result(folder, name="trials.csv"):
    with (folder / name).open() as f:
        trials = list(csv.DictReader(f))
    check(len(trials) == 120, len(trials))
    for n in (2, 8, 64):
        for target in (1, 2):
            d = hashlib.sha256()
            for body in model(n, target):
                d.update(body.encode() + b"\0")
            outputs = []
            for mode in ("local", "global"):
                raw = (folder / f"{n}-{target}-{mode}.json").read_bytes()
                outputs.append(audit(n, target, n if mode == "local" else 1, json.loads(raw)))
                for row in trials:
                    if (row["n"], row["target_g"], row["mode"]) == (str(n), str(target), mode):
                        check(row["input_sha256"] == d.hexdigest(), row)
                        check(row["output_sha256"] == hashlib.sha256(raw).hexdigest(), row)
            check(outputs[0] == outputs[1], n)

        for cache in ("on", "off"):
            for phase in ("first", "changed", "repeat") if cache == "on" else ("first", "changed"):
                for mode in ("local", "global"):
                    sample = [r for r in trials if (r["n"], r["mode"], r["cache"], r["phase"])
                              == (str(n), mode, cache, phase)]
                    check(sorted(r["trial"] for r in sample) == list("1234"), sample)
                    check(all(int(r["target_g"]) == (1 if phase == "first" else 2)
                              and int(r["rss_bytes"]) > 0 and int(r["ns"]) > 0
                              for r in sample), sample)
                    counts = {tuple(int(r[k]) for k in ("leaf_hits", "leaf_misses",
                              "merge_hits", "merge_misses", "rows")) for r in sample}
                    check(len(counts) == 1, sample)
                    hit, miss, mh, mm, rows = counts.pop()
                    k = n if mode == "local" else 1
                    if phase == "repeat":
                        check((hit, miss, mh, mm, rows) == (0,) * 5, sample)
                    else:
                        partial = mode == "local" and phase == "changed" and cache == "on"
                        check(hit + miss == k and mh + mm == k - 1, sample)
                        check(miss == (1 if partial else k) and rows == (2 if partial else 2*n),
                              sample)
                    ms = median(int(r["ns"]) for r in sample) / 1e6
                    mib = median(int(r["rss_bytes"]) for r in sample) / 2**20
                    peak = max(int(r["rss_bytes"]) for r in sample) / 2**20
                    yield [n, cache, phase, mode, miss, mm, rows, f"{ms:.2f}",
                           f"{mib:.2f}", f"{peak:.2f}"]


if __name__ == "__main__":
    w = csv.writer(sys.stdout, lineterminator="\n")
    w.writerow(["n", "cache", "phase", "mode", "leaf_misses", "merge_misses", "rows",
                "median_ms", "median_peak_mib", "max_peak_mib"])
    w.writerows(result(Path(sys.argv[1]), *sys.argv[2:]))
