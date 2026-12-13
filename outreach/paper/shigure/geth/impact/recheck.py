"""Q9: compare scoped and complete ArchSig checks on archived Geth observations."""
import argparse
import csv
import gzip
from hashlib import sha256
import json
from pathlib import Path
import platform
import resource
import shutil
from statistics import median
import subprocess
import sys
from time import perf_counter_ns

GETH = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(GETH))
from analyze import CASES, require, save_table
from variants import BEACON, PROCESS, sources

SCENARIOS = {
    "same": ("S", "S"), "comment": ("S", "S"),
    "add_g": ("S", "G"), "add_v": ("S", "V"), "add_c": ("S", "C"),
    "recipient": ("S", "S"), "move": ("C", "GV"), "omit_v": ("C", "G"),
}
LAWS = {"Settlement.generated": "final_g", "Settlement.replayed": "final_v"}
SITES = {
    "c": (BEACON, "func (beacon *Beacon) Finalize("),
    "g": (BEACON, "func (beacon *Beacon) FinalizeAndAssemble("),
    "v": (PROCESS, "func (p *StateProcessor) Process("),
}
SNAPS = {f"test_{case}_{who}": (case, who) for case in CASES for who in "ab"}
KEYS = [(snap, law) for snap in SNAPS for law in LAWS]
FIELDS = ("gwei", "initial", "entry_g", "entry_v")
WORKSPACE = """workspace Recheck {
  root ".";
  schemas ["withdrawal.atoms"];
  laws ["withdrawal.law"];
  maps ["input.archmap"];
}
"""


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def prepare(folder, h, hashes, rows, variant, edit):
    """Materialize source and trace inputs only. Never put final balances into the map."""
    folder.mkdir()
    for name in ("withdrawal.atoms", "withdrawal.law"):
        shutil.copy(GETH / name, folder)
        require(digest(folder / name) == hashes[name], name)
    (folder / "archsig.workspace").write_text(WORKSPACE)
    for name, text in sources(h, variant).items():
        path = folder / name
        path.parent.mkdir(parents=True)
        path.write_text(text)
        require(digest(path) == hashes[f"{variant}/{name}"], (variant, name))
        if edit == "comment" and name == BEACON:
            path.write_text(text + "\n// Outside the two finalization functions.\n")
    oracle = {}
    for snap, (case, who) in SNAPS.items():
        if edit == "recipient" and case == "repeat":
            case = "split"
        row = rows[variant, case, who]
        amount = CASES[case][0 if who == "a" else 1]
        require(int(row["gwei"]) == amount, (variant, case, who))
        for key in FIELDS:
            (folder / f"{snap}_{key}.txt").write_text(row[key] + "\n")
        for law, field in LAWS.items():
            ok = int(row[field]) == int(row["initial"]) + 10**9 * amount
            oracle[snap, law] = "established" if ok else "refuted"
    return oracle


def observe(folder, old, changed):
    """Re-read just the stale anchors, including shifted Go functions."""
    facts = dict(old)
    names = list(SITES) + [f"{s}_{f}" for s in SNAPS for f in FIELDS]
    read = []
    for name in names:
        if name in old and old[name][1] not in changed:
            continue
        read.append(name)
        if name in SITES:
            path, signature = SITES[name]
            source = (folder / path).read_text()
            start = source.index(signature)
            stop = source.index("\n}", start) + 2
            left = source.count("\n", 0, start) + 1
            right = source.count("\n", 0, stop) + 1
            count = source[start:stop].count(".AddBalance(w.Address, amount)")
            facts[name] = (count, f"{path}:{left}-{right}")
        else:
            path = name + ".txt"
            facts[name] = (int((folder / path).read_text()), path + ":1-1")
    return facts, read


def archmap(facts):
    def value(name):
        n, anchor = facts[name]
        origin = "code" if name in SITES else "fixture" if name.endswith("_gwei") else "run"
        return f'{n}/1 by {origin} @ "{anchor}"'

    text = f'''archmap Pilot using Credit {{
  origin code observed via static_analysis;
  origin fixture proposed via static_analysis note "probe_test.go recipient totals";
  origin run proposed via runtime_observation note "Geth pilot balances.csv";
  snapshot sites by code {{
    subject shared: Posting {{ factor = {value("c")}; }}
    subject built: Build {{ local = {value("g")}; }}
    subject checked: Replay {{ local = {value("v")}; }}
  }}
'''
    for snap in SNAPS:
        initial = value(snap + "_initial")
        text += f'''  snapshot {snap} extends sites by run {{
    update shared {{ gwei = {value(snap + "_gwei")}; }}
    update built {{ initial = {initial}; entry = {value(snap + "_entry_g")}; }}
    update checked {{ initial = {initial}; entry = {value(snap + "_entry_v")}; }}
  }}
'''
    return text + "}\n"


def run(archsig, folder, mode, strategy):
    """One worker per trial so RUSAGE_CHILDREN is scoped to this trial."""
    log = []

    def cli(where, *args):
        argv = list(args)
        if args[0] != "lock":
            argv.append("--full-evidence")
            if mode == "plain":
                argv.append("--no-cache")
        p = subprocess.run([archsig, *argv], cwd=where, stdout=subprocess.PIPE,
                           check=False, timeout=30)
        response = json.loads(p.stdout)
        require(response["semantics"] == "archsig/0.6.0" and
                response["exit_code"] == p.returncode and p.returncode in (0, 1), response)
        log.append(dict(cwd=where.name, argv=argv, stdout=p.stdout.decode()))
        return response

    dest = folder / strategy
    start = perf_counter_ns()
    pending = set(KEYS)
    answers, old, changed = {}, {}, []
    impact_ns = None
    if strategy == "partial":
        prior = json.loads((folder / "before.json").read_text())
        answers, old = prior["answers"], prior["facts"]
        diff = cli(folder / "diff", "diff", "--impact")
        require(diff["verdict"] == "established", diff)
        cone = diff["evidence"]["certificates"]["invalidation_cone"]
        changed = cone["changed_anchors"]
        pending = {(s, law) for s, law in KEYS
                   if s in cone["impacted_snapshots"] and law in cone["affected_law_decls"]}
        impact_ns = perf_counter_ns() - start

    facts, read = observe(dest, old, changed)
    (dest / "input.archmap").write_text(archmap(facts))
    require(cli(dest, "lock")["verdict"] == "established", dest)
    for snap, law in sorted(pending):
        reply = cli(dest, "verify", "--locked", "--snapshot", snap, "--target", law)
        require(reply["proof_scope"]["source_freshness"] == "fresh", reply)
        require(reply["verdict"] in ("refuted", "established"), reply)
        answers[f"{snap}/{law}"] = reply["verdict"]
    elapsed = perf_counter_ns() - start
    rss_scale = 1 if sys.platform == "darwin" else 1024
    require((dest / "archsig.lock").read_text().count('anchor "') == len(facts), dest)
    result = dict(answers=answers, facts=facts, read=read, checked=sorted(pending),
                  calls=len(log),
                  impact_ns=impact_ns, elapsed_ns=elapsed,
                  cli_bytes=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * rss_scale,
                  worker_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * rss_scale)
    (folder / f"{strategy}.json").write_text(json.dumps(result))
    (folder / f"{strategy}.raw.json").write_text(json.dumps(log) + "\n")


def benchmark(archsig, h, out, repeats):
    hashes = json.loads((GETH / "results/inputs.json").read_text())
    with (GETH / "results/balances.csv").open() as inp:
        rows = {(r["variant"], r["case"], r["recipient"]): r for r in csv.DictReader(inp)}
    out.mkdir()
    inputs = {"os": platform.platform(), "python": platform.python_version(),
              "archsig": digest(archsig), "balances": digest(GETH / "results/balances.csv")}
    (out / "inputs.json").write_text(json.dumps(inputs, indent=2) + "\n")
    timings, verdicts, impacts = [], [], {}
    archive = dict(responses={}, runs={})

    def measure(strategy, trial):
        subprocess.run([sys.executable, "-B", __file__, "worker", archsig, folder, mode, strategy],
                       timeout=180, check=True)
        log = json.loads((folder / f"{strategy}.raw.json").read_text())
        for item in log:
            raw = item.pop("stdout")
            item["sha256"] = sha256(raw.encode()).hexdigest()
            archive["responses"][item["sha256"]] = raw
        archive["runs"][f"{edit}/{mode}/{trial}/{strategy}"] = log
        return json.loads((folder / f"{strategy}.json").read_text())

    for edit, (src, dst) in SCENARIOS.items():
        for mode in ("plain", "cache"):
            folder = out / f"{edit}-{mode}"
            folder.mkdir()
            oracle = prepare(folder / "before", h, hashes, rows, src, "")
            baseline = measure("before", 0)
            require(baseline["answers"] == {f"{s}/{l}": oracle[s, l] for s, l in KEYS}, edit)
            for name in ("diff", "partial", "full"):
                oracle = prepare(folder / name, h, hashes, rows, dst, edit)
            for name in ("input.archmap", "archsig.lock"):
                shutil.copy(folder / "before" / name, folder / "diff")
            for trial in range(repeats + 1):
                order = ("partial", "full") if trial % 2 == 0 else ("full", "partial")
                measured = {s: measure(s, trial) for s in order}
                part, full = measured["partial"], measured["full"]
                require(part["facts"] == full["facts"], (edit, "new map"))
                require(part["answers"] == full["answers"] ==
                        {f"{s}/{l}": oracle[s, l] for s, l in KEYS}, edit)
                if trial == 0 and mode == "plain":
                    raw = json.loads((folder / "partial.raw.json").read_text())
                    impacts[edit] = json.loads(raw[0]["stdout"])["evidence"]["certificates"]["invalidation_cone"]
                    for s, law in KEYS:
                        key = f"{s}/{law}"
                        verdicts.append(dict(edit=edit, snapshot=s, target=law,
                                             before=baseline["answers"][key],
                                             rechecked=int([s, law] in part["checked"]),
                                             partial=part["answers"][key],
                                             full=full["answers"][key], geth=oracle[s, law]))
                for strategy, r in measured.items():
                    timings.append(dict(edit=edit, mode=mode, trial=trial, strategy=strategy,
                                        source=sum(n in SITES for n in r["read"]),
                                        trace=sum(n not in SITES for n in r["read"]),
                                        targets=len(r["checked"]), calls=r["calls"],
                                        impact_ns=r["impact_ns"],
                                        elapsed_ns=r["elapsed_ns"], cli_bytes=r["cli_bytes"],
                                        worker_bytes=r["worker_bytes"]))
            print(edit, mode, len(part["checked"]), flush=True)
    save_table(out / "timings.csv", timings)
    save_table(out / "verdicts.csv", verdicts)
    (out / "cones.json").write_text(json.dumps(impacts, indent=2) + "\n")
    (out / "responses.json.gz").write_bytes(gzip.compress(json.dumps(archive).encode(), mtime=0))
    summarize(out)


def summarize(out):
    with (out / "timings.csv").open() as f:
        times = list(csv.DictReader(f))
    with (out / "verdicts.csv").open() as f:
        checks = list(csv.DictReader(f))
    summary = []
    for edit in SCENARIOS:
        judgments = [r for r in checks if r["edit"] == edit]
        require(len(judgments) == 28 and all(r["partial"] == r["full"] == r["geth"]
                and (r["rechecked"] == "1" or r["full"] == r["before"]) for r in judgments), edit)
        for mode in ("plain", "cache"):
            for strategy in ("partial", "full"):
                rows = [r for r in times if (r["edit"], r["mode"], r["strategy"]) ==
                        (edit, mode, strategy)]
                first, *rest = rows
                summary.append(dict(edit=edit, mode=mode, strategy=strategy,
                    changed=sum(r["before"] != r["full"] for r in judgments),
                    source=first["source"], trace=first["trace"], targets=first["targets"],
                    calls=first["calls"],
                    first_ms=round(int(first["elapsed_ns"]) / 1e6, 2),
                    median_ms=round(median(int(r["elapsed_ns"]) for r in rest) / 1e6, 2),
                    impact_ms=(round(median(int(r["impact_ns"]) for r in rest) / 1e6, 2)
                               if strategy == "partial" else None),
                    peak_mib=round(max(int(r["cli_bytes"]) for r in rows) / 2**20, 2),
                    worker_mib=round(max(int(r["worker_bytes"]) for r in rows) / 2**20, 2)))
    save_table(out / "summary.csv", summary)


if __name__ == "__main__":
    if sys.argv[1:2] == ["worker"]:
        run(Path(sys.argv[2]), Path(sys.argv[3]), *sys.argv[4:])
    elif sys.argv[1:2] == ["summary"]:
        summarize(Path(sys.argv[2]))
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("archsig", type=Path)
        parser.add_argument("H", type=Path, help="Pristine Geth with withdrawals")
        parser.add_argument("out", type=Path, help="New directory for workspaces and evidence")
        parser.add_argument("--repeats", type=int, default=3)
        args = parser.parse_args()
        require(args.repeats > 0, args.repeats)
        benchmark(args.archsig.resolve(), args.H.resolve(), args.out.resolve(), args.repeats)
