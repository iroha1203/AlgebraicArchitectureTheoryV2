"""Replay eight scope queries and compare all permissions with Boolean enumeration.

Usage: python3 -B geth/check_scopes.py /path/to/archsig > scopes.csv
Uses archived observations only. No Geth checkout or current-source check.
"""
import csv
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from analyze import EDGE, HERE, SITES, archmap, require

BITS = tuple(product(range(2), repeat=3))
MASKS = [frozenset(k for k, v in zip("CGV", p) if v) for p in BITS]


def letters(items):
    return "".join(k for k in "CGV" if k in items) or "-"


def show(family):
    return " ".join(sorted(map(letters, family))) or "none"


def query(exe, folder, row, start):
    # Same schema and Law as the original experiment. Derive slots from the
    # archived variant label, not from a new static analysis.
    source = archmap(row, start).replace(
        "observed via static_analysis;",
        'proposed via static_analysis note "Archived variant in balances.csv";')
    source = source.replace(f"{row['variant']}.trace.log", f"balances.csv {row['variant']}")
    source = re.sub(r"= ([0-9]+)(?= |;)", r"= \1/1", source)
    (folder / "input.archmap").write_text(source)
    cmd = [exe, "solve", "--root", ".", "--schema", HERE / "withdrawal.atoms",
           "--law", HERE / "withdrawal.law", "--map", "input.archmap",
           "--snapshot", "pilot", "--change", "place", "--optimize", "scope",
           "--full-evidence", "--no-cache"]
    return json.loads(subprocess.check_output(cmd, cwd=folder))


def audit(exe, folder, row, out):
    name = row["variant"]
    p = tuple(int(k in name) for k in "CGV")
    d = int(row["gwei"]) * 10**9
    b = int(row["initial"])
    require(d > 0 and b == 7, row)
    result = query(exe, folder, row, p)
    cert = result["evidence"]["certificates"]["ariadne"]
    require(cert["verified"] and cert["algorithm"] == "ariadne_local_elimination", cert)
    require((cert["patch_count"], cert["eliminated_internal_vars"], cert["cokernel_dim"])
            == (2, 2, 2), cert)
    edges = cert["obstruction_hyperedges"]
    require(all(e["verified"] for e in edges), edges)
    supports = [frozenset(map(EDGE.get, e["support_edges"])) for e in edges]
    scopes = [frozenset(map(EDGE.get, s)) for s in cert["minimal_scopes"]]
    require(all(s <= set("CGV") for s in supports + scopes), cert)
    changes = []
    for candidate in result["candidates"]:
        payload = candidate["payload"]
        c, g, v, x, y = (Fraction(payload["param_assignments"][i]) for i in "cgvxy")
        require(payload["reevaluation_verified"] and (c, g, v) in BITS, payload)
        require((x, y) == (b + g*d, b + v*d) and x + c*d == y + c*d == b + d, payload)
        changes.append(frozenset(k for k, a, z in zip("CGV", p, (c, g, v)) if a != z))
    possible = []
    for mask in MASKS:
        ok = any(c + g == c + v == 1 and all(k in mask or a == z
                 for k, a, z in zip("CGV", p, (c, g, v))) for c, g, v in BITS)
        if ok:
            possible.append(mask)
        require(ok == all(mask & e for e in supports)
                and ok == any(s <= mask for s in scopes), (name, mask, cert))
    minimal = {m for m in possible if not any(n < m for n in possible)}
    require(minimal == set(scopes) == set(changes), (name, minimal, changes, cert))
    out.writerow([name, show(supports), show(scopes), show(changes), show(possible)])


def main():
    exe = Path(sys.argv[1]).resolve(strict=True)
    with (HERE / "results/balances.csv").open() as f:
        rows = [r for r in csv.DictReader(f) if (r["case"], r["recipient"]) == ("single", "a")]
    require(tuple(r["variant"] for r in rows) == SITES, rows)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["variant", "supports", "minimal", "actual_changes", "feasible_permissions"])
    for row in rows:
        with TemporaryDirectory() as folder:
            audit(exe, Path(folder), row, out)


if __name__ == "__main__":
    main()
