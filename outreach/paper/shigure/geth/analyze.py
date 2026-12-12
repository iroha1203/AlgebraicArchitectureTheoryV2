"""Cross-check upstream tests, independent per-block traces and ArchSig answers."""
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from check_design import predict_scopes
from variants import BEACON, PROCESS, SITES, sources

HERE = Path(__file__).resolve().parent
# Independent transcription of the test stimuli, in Gwei per recipient.
CASES = {"before": (0, 0), "empty": (0, 0), "single": (42, 0), "repeat": (42, 0),
         "split": (12, 30), "reverse": (12, 30), "transfer": (42, 0)}
EDGE = {"shared.factor": "C", "built.local": "G", "checked.local": "V"}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def save_table(path, rows):
    with path.open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def upstream(work):
    results = []
    for variant in ("P", "H", *SITES):
        raw = (work / f"{variant}.upstream.log").read_text()
        matches = re.findall(r"^--- (PASS|FAIL): (\w+) ", raw, re.M)
        tests = {name: outcome for outcome, name in matches}
        require(len(matches) == len(tests) == (3 if variant == "P" else 4), variant)
        row = {"variant": variant}
        for name in ["TestEth2AssembleBlock", "TestT8n", "TestB11r", "TestWithdrawals"]:
            row[name] = tests.get(name, "NA")
        errors = re.findall(r"^\s+api_test.go:(\d+: .+)$", raw, re.M)
        row["first_error"] = errors[0] if errors else ""
        results.append(row)
    return results


def read_traces(work, variant):
    points, rows, outputs = [], {}, []
    for line in (work / f"{variant}.trace.log").read_text().splitlines():
        if line.startswith("POINT "):
            _, label, a, b = line.split()
            points.append((label, int(a), int(b)))
        if not line.startswith("ROW "):
            continue
        outputs.append(line)
        _, case, ts, gas, replaygas, ga, gb, va, vb, gr, vr, wr = line.split()
        require([p[0] for p in points] == ["G", "entry", "final", "V", "entry", "final"], line)
        require((int(ga), int(gb)) == points[2][1:] and (int(va), int(vb)) == points[5][1:], line)
        require((case, "a") not in rows and int(ts) == (9 if case == "before" else
                10 if case in ("single", "empty") else 11), line)
        require(int(gas) == int(replaygas) == (21000 if case == "transfer" else 0), line)
        require((wr == "-") == (case == "before"), line)
        for i, who in enumerate(("a", "b"), 1):
            start, xg, fg, replay, xv, fv = [p[i] for p in points]
            require(start == replay == (11 if who == "b" else 12 if case == "transfer" else 7), line)
            amount = CASES[case][i-1]
            expected = start + 10**9 * amount
            rows[case, who] = dict(variant=variant, case=case, recipient=who, time=ts,
                gwei=amount, initial=start, entry_g=xg, entry_v=xv, final_g=fg, final_v=fv,
                expected=expected, gas=gas, roots_equal=int(gr == vr), build_root=gr,
                replay_root=vr, withdrawals_root=wr)
        points.clear()
    plain = (work / f"{variant}.plain.log").read_text().splitlines()
    require(outputs == [s for s in plain if s.startswith("ROW ")] and
            len(outputs) == len(CASES) and len(rows) == 2 * len(CASES), variant)
    return rows


def source_slots(work, variant):
    locations = []
    for file, signature in [(BEACON, "func (beacon *Beacon) Finalize("),
                            (BEACON, "func (beacon *Beacon) FinalizeAndAssemble("),
                            (PROCESS, "func (p *StateProcessor) Process(")]:
        data = (work / variant / file).read_text()
        require(data == sources(work / "H", variant)[file], variant)
        start = data.index(signature)
        end = data.index("\n}", start)
        first, last = (data[:i].count("\n") + 1 for i in (start, end + 1))
        count = data[start:end].count(".AddBalance(w.Address, amount)")
        locations.append(f'{count} by code @ "{file}:{first}-{last}"')
    return locations


def archmap(row, slots):
    c, g, v = slots
    return f'''archmap Pilot using Credit {{
  origin code observed via static_analysis;
  origin run proposed via runtime_observation note "{row['variant']}.trace.log {row['case']} {row['recipient']}";
  origin fixture proposed via static_analysis note "probe_test.go recipient totals in CASES";
  snapshot sites by code {{
    subject shared: Posting {{ factor = {c}; }}
    subject built: Build {{ local = {g}; }}
    subject checked: Replay {{ local = {v}; }}
  }}
  snapshot pilot extends sites by run {{
    update shared {{ gwei = {row['gwei']} by fixture; }}
    update built {{ initial = {row['initial']}; entry = {row['entry_g']}; }}
    update checked {{ initial = {row['initial']}; entry = {row['entry_v']}; }}
  }}
}}
'''


def query(work, folder, variant, name, *args, law="withdrawal.law", snapshot="pilot"):
    exe = work / "tools/archsig/target/debug/archsig"
    cmd = [str(exe), *args, "--root", str(work / variant), "--schema", str(HERE/"withdrawal.atoms"),
           "--law", str(HERE/law), "--map", "input.archmap", "--snapshot", snapshot,
           "--full-evidence"]
    result = subprocess.run(cmd, cwd=folder, stdout=subprocess.PIPE, timeout=30)
    (folder / (name + ".json")).write_bytes(result.stdout)
    obj = json.loads(result.stdout)
    require(obj["semantics"] == "archsig/0.6.0" and obj["exit_code"] == result.returncode
            and obj["verdict"] in ("established", "refuted"), (folder, name, obj["summary"], obj["issues"]))
    return obj


def solve(work, folder, choice, key, traces):
    obj = query(work, folder, "S", choice, "solve", "--change", choice, "--optimize", "scope")
    cert = obj["evidence"]["certificates"]["ariadne"]
    require(cert["verified"] and cert["patch_count"] == cert["eliminated_internal_vars"] == 2, cert)
    def label(edges):
        return "".join(sorted(EDGE[x] for x in edges))
    predicted = predict_scopes()["CGV" if choice == "place" else "GV"]
    require(sorted(label(s) for s in cert["minimal_scopes"]) == predicted, cert)
    implemented = []
    for n, candidate in enumerate(obj["candidates"]):
        payload = candidate["payload"]
        variant = label(payload["edges"])
        actual = traces[variant][key]
        params = payload["param_assignments"]
        require(payload["reevaluation_verified"] and int(params["x"]) == actual["entry_g"]
                and int(params["y"]) == actual["entry_v"], payload)
        require(all(int(params.get(site.lower(), 0)) == int(site in variant) for site in "CGV"), params)
        checked = query(work, folder, "S", f"{choice}-{n}", "verify", "--on", f'{obj["handle"]}#{n}')
        require(checked["verdict"] == "established", checked["summary"])
        implemented.append(variant)
    require(sorted(implemented) == predicted, implemented)
    return {label(c["payload"]["edges"]): c["payload"] for c in obj["candidates"]}


def observation(work, out, traces, key):
    # Compare two known implementations. Supply measured entry values only
    # inside the alternatives, never in the common snapshot.
    a, b = [traces[v][key] for v in ("C", "GV")]
    for field in ("initial", "gwei", "final_g", "final_v", "build_root", "replay_root"):
        require(a[field] == b[field], (key, field))
    folder = work / "observations" / "-".join(key)
    folder.mkdir(parents=True, exist_ok=True)
    branches = []
    for row in (a, b):
        variant = row["variant"]
        factor = source_slots(work, variant)[0].split()[0]
        branches.append(f'    branch case_{variant.lower()} by run {{ built.entry = {row["entry_g"]}; '
                        f'checked.entry = {row["entry_v"]}; shared.factor = {factor}; }}')
    text = f'''archmap Probe using Credit {{
  origin run proposed via runtime_observation note "Paired Geth runs and loop counts C/GV {key[0]} {key[1]}";
  snapshot hidden by run {{
    subject shared: Posting {{ gwei = {a["gwei"]}; }}
    subject built: Build {{ initial = {a["initial"]}; }}
    subject checked: Replay {{ initial = {a["initial"]}; }}
  }}
  interpretation locations on hidden {{
{chr(10).join(branches)}
  }}
}}
'''
    (folder/"input.archmap").write_text(text)
    result = query(work, folder, "S", "obs", "plan-obs", "--interpretation", "locations",
                   "--target", "common", law="location.law", snapshot="hidden")
    require(result["verdict"] == "refuted", result["summary"])
    observed = [c["payload"]["observations"] for c in result["candidates"]]
    expected = [["shared.factor"]]
    if a["gwei"]:
        expected += [["built.entry"], ["checked.entry"]]
    require(sorted(observed) == sorted(expected), (key, observed))
    if key in (("single", "a"), ("empty", "a")):
        (out / (key[0]+".archmap")).write_text(text)
        (out / (key[0]+".json")).write_bytes((folder/"obs.json").read_bytes())


def main(work, out):
    out.mkdir(parents=True, exist_ok=True)
    tests = upstream(work)
    save_table(out / "upstream.csv", tests)
    fork = [line for line in (work/"fork.log").read_text().splitlines() if line.startswith("FORK ")]
    require(len(fork) == 9, fork)
    (out/"fork.txt").write_text("\n".join(fork)+"\n")
    traces = {v: read_traces(work, v) for v in SITES}
    all_rows, paired = [], []
    for v, rows in traces.items():
        slots = source_slots(work, v)
        for key, row in rows.items():
            folder = work / "cli" / v / "-".join(key)
            folder.mkdir(parents=True, exist_ok=True)
            (folder/"input.archmap").write_text(archmap(row, slots))
            result = query(work, folder, v, "verify", "verify")
            row["verify"] = result["verdict"]
            ok = row["final_g"] == row["final_v"] == row["expected"]
            require(ok == (row["verify"] == "established"), row)
            alternate = work / "ratios" / v / "-".join(key)
            alternate.mkdir(parents=True, exist_ok=True)
            (alternate/"input.archmap").write_text(
                re.sub(r"= ([0-9]+)(?= |;)", r"= \1/1", archmap(row, slots)))
            other = query(work, alternate, v, "verify", "verify")
            require(other["verdict"] == result["verdict"], row)
            if v == "S" and row["gwei"]:
                for choice in ("place", "frozen"):
                    first = solve(work, folder, choice, key, traces)
                    second = solve(work, alternate, choice, key, traces)
                    for variant, original in first.items():
                        rational = second[variant]
                        require(original["assignments"] == rational["assignments"], (key, variant))
                        paired.append(dict(case=key[0], recipient=key[1], change=choice, sites=variant,
                            integer_cost=original["scope_cost"], rational_cost=rational["scope_cost"],
                            integer_changed=" ".join(original["changed_scope"]),
                            rational_changed=" ".join(rational["changed_scope"])))
            all_rows.append(row)
        matches = all(r["verify"] == "established" for r in rows.values())
        test = next(t for t in tests if t["variant"] == v)
        require(matches == (test["TestWithdrawals"] == "PASS"), test)
        print(v, sum(r["verify"] == "established" for r in rows.values()), "/", len(rows))
    for key in traces["C"]:
        observation(work, out, traces, key)
    passing = [r["variant"] for r in tests if r["variant"] in SITES and r["TestWithdrawals"] == "PASS"]
    for permitted, predicted in predict_scopes().items():
        realized = [site for site in passing if set(site) <= set(permitted)]
        require(sorted(realized) == sorted(predicted), (permitted, realized))
    save_table(out/"balances.csv", all_rows)
    save_table(out/"literals.csv", paired)
    for name in ("input.archmap", "place.json", "frozen.json"):
        (out/("rational-"+name)).write_bytes((work/"ratios/S/single-a"/name).read_bytes())
    for name in ("input.archmap", "place.json", "frozen.json", "place-0.json", "place-1.json", "frozen-0.json", "verify.json"):
        source = work / "cli/S/single-a" / name
        (out/name).write_bytes(source.read_bytes())
    files = [HERE/name for name in ("location.law","withdrawal.law","withdrawal.atoms","probe_test.go","fork_test.go",
             "variants.py","probe.py","analyze.py","check_design.py")]
    hashes = {p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    for v in SITES:
        for filename in (BEACON, PROCESS):
            hashes[v+"/"+filename] = hashlib.sha256((work/v/filename).read_bytes()).hexdigest()
    (out/"inputs.json").write_text(json.dumps(hashes, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
