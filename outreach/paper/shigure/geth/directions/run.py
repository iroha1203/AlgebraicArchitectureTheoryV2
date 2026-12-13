"""Replay Q5, conservation and edit controls with the CLI. Python 3.11+."""
import csv
from fractions import Fraction
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MASKS = ("", "C", "G", "V", "CG", "CV", "GV", "CGV")
A = ((1, 1, 0), (1, 0, 1))


def rank(rows):
    a, b = [[Fraction(y) for y in row] for row in rows]
    if not any(a):
        return int(any(b))
    i = next(i for i, x in enumerate(a) if x)
    return 1 + any(x * b[i] != y * a[i] for x, y in zip(a, b))


def future(folder, row, mask):
    d, r, s = map(int, (row["d"], row["r"], row["s"]))
    start = [int(k in row["design"]) for k in "CGV"]
    fields = [*zip("cgv", start), ("d", d), ("entry", d * start[1])]
    values = " ".join(f"{k} = {v}/1;" for k, v in fields)
    (folder / "payment.archmap").write_text(f"""archmap Run using Credit {{
  origin t proposed via static_analysis note "Starting design and amount from profiles.csv";
  snapshot baseline by t {{
    subject sample: Payment {{ {values} }}
  }}
}}
""")
    params = "".join(f", u{k}: Q" for k in mask.lower())
    moves = "\n".join(f"    allow p.{k} = p.{k} + u{k};" if k.upper() in mask
                      else f"    fix p.{k};" for k in "cgv")
    (folder / "payment.law").write_text(f"""law Pay using Credit {{
  invariant required ok(p: Payment) {{ p.entry == p.d * p.g }}
  invariant optional next(p: Payment, r: Q, s: Q) {{
    p.d * p.c + p.entry == p.d * (1 + r) and
    p.d * (p.c + p.v) == p.d * (1 + s)
  }}
  change move(p: Payment, x: Q{params}) {{
    allow p.entry = p.entry + x;
{moves}
    fix p.d;
  }}
}}
""")
    return ["--snapshot", "baseline", "--change", "Pay.move", "--target", "Pay.ok",
            "--future-req", "Pay.next", "--req-dir", f"r={r}", "--req-dir", f"s={s}"]


def compare(row, mask, result):
    d, r, s = (int(row[k]) for k in ("d", "r", "s"))
    x, y = d*r, d*s
    # Reuse the three annihilators, then independently eliminate the columns.
    predicted = {"": x == y == 0, "C": x == y, "G": y == 0, "V": x == 0}.get(mask, True)
    restricted = [[d * v for k, v in zip("CGV", line) if k in mask] for line in A]
    possible = rank(restricted) == rank([restricted[0] + [x], restricted[1] + [y]])
    cert = result["evidence"]["certificates"]["future_req"]
    candidate, = cert["candidates"]
    lift, = candidate["requirement_lifts"]
    assert candidate["base_point_valid"] and lift["verified"] and cert["reevaluation"]["matched"]
    assert possible == predicted == lift["liftable"] == (row["bits"][MASKS.index(mask)] == "1")
    assert result["verdict"] == ("established" if possible else "refuted")
    assert result["exit_code"] == int(not possible)
    destinations = []
    for c, g, v in product(range(2), repeat=3):
        end = "".join(k for k, bit in zip("CGV", (c, g, v)) if bit)
        if not (set(end) ^ set(row["design"])) <= set(mask):
            continue
        if d*(c+g-1) == x and d*(c+v-1) == y:
            destinations.append(end or "-")
    return int("C" in mask or "GV" in mask), int(predicted), int(possible), int(lift["liftable"]), "|".join(destinations)


def run(exe, folder, out):
    records = []
    def call(name, *args, command="solve"):
        cmd = [command, "--root", ".", "--schema", name+".atoms", "--map", name+".archmap",
               "--law", name+".law", *args, "--full-evidence", "--no-cache"]
        proc = subprocess.run([exe, *cmd], cwd=folder, capture_output=True, timeout=15)
        response = json.loads(proc.stdout)
        assert proc.returncode == response["exit_code"] and response["semantics"] == "archsig/0.6.0"
        inputs = {str(p.name): sha256(p.read_bytes()).hexdigest() for p in folder.glob(name+".*")}
        records.append(dict(trial=len(records)+1, argv=cmd, inputs=inputs, stdout=proc.stdout.decode()))
        return response

    shutil.copy(HERE/"payment.atoms", folder)
    with (HERE.parent/"reuse/profiles.csv").open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 62
    with (out/"comparisons.csv").open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow("trial,profile,series,design,d,r,s,mask,old,image,rank,cli,binary".split(","))
        for i, row in enumerate(rows, 1):
            for mask in MASKS:
                result = call("payment", *future(folder, row, mask))
                writer.writerow([len(records), i, *[row[k] for k in ("series","design","d","r","s")],
                                 mask or "-", *compare(row, mask, result)])
    for stem in ("rank", "int", "read"):
        for suffix in ("atoms", "archmap", "law"):
            shutil.copy(HERE/f"{stem}.{suffix}", folder)
    shutil.copy(HERE.parent/"positions/observations.csv", folder)
    result = call("rank", "--snapshot", "initial", "--change", "RankTest.repair", "--optimize", "scope,cost")
    cons = result["evidence"]["certificates"]["repair_obs"]["conservation"]
    assert result["verdict"] == "established" and cons["complex_condition_verified"]
    with (out/"conservation.csv").open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["scope", "frozen", "reidentification", "classes", "dec"])
        masks = set()
        for item in cons["scopes"]:
            mask = "".join(k for k in "CGV" if any(e.endswith("_"+k.lower()) for e in item["allowed_edges"]))
            masks.add(mask)
            n = len(mask)
            parts = [item[k] for k in ("frozen_coord_count", "reidentification_reduction_dim",
                                       "isomorphism_class_diff_dim", "m_dec_dim")]
            assert item["field_identity_verified"] and parts == [3-n, int(n<3), 0, max(0, 2-n)]
            writer.writerow([mask or "-", *parts])
        assert masks == set(MASKS) and len(cons["scopes"]) == 8
    for i in range(7):
        result = call("int", "--snapshot", f"s{i}", "--change", "ProbeLaw.repair", "--optimize", "cost")
        assert result["verdict"] == "undetermined" and result["findings"][0]["code"] == "integer_inequality_out_of_scope"
    for goal, sufficient in (("possible", {"diff", "both"}), ("onefix", {"both"})):
        for projection in ("zero", "diff", "one", "other", "both"):
            targets = ["--target", "RankTest.possible"]
            if goal == "onefix":
                targets.extend(["--target", "RankTest.onefix"])
            result = call("read", "--snapshot", "initial", "--check-fibers",
                          "--expose", "RankTest." + projection, *targets, command="plan-obs")
            assert result["verdict"] == ("established" if projection in sufficient else "refuted")
    for ext in ("atoms", "law"):
        shutil.copy(HERE.parent / ("withdrawal." + ext), folder)
    for name, expected in (("input", [3, 3]), ("rational-input", [1, 2])):
        source = (HERE.parent / "results" / (name + ".archmap")).read_text()
        (folder/"withdrawal.archmap").write_text(source.replace(
            "observed via static_analysis;", 'proposed via static_analysis note "archived";'))
        result = call("withdrawal", "--snapshot", "pilot", "--change", "place", "--optimize", "scope")
        costs = sorted(int(c["payload"]["scope_cost"]) for c in result["candidates"])
        assert costs == expected, result
    archive = "".join(json.dumps(x, sort_keys=True)+"\n" for x in records)
    (out/"runs.jsonl.gz").write_bytes(gzip.compress(archive.encode(), mtime=0))
    print(len(records), "CLI calls checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    with TemporaryDirectory() as tmp:
        output = Path(sys.argv[2]).resolve()
        output.mkdir(exist_ok=True)
        run(Path(sys.argv[1]).resolve(strict=True), Path(tmp), output)
