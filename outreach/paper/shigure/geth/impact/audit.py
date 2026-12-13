"""Check the archived Q9 responses, target selection and aggregates without ArchSig."""
import csv
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from recheck import GETH, KEYS, LAWS, SCENARIOS, SNAPS, digest, require, summarize


def audit(folder):
    def read(name):
        with (folder / name).open() as f:
            return list(csv.DictReader(f))

    require(digest(GETH / "results/balances.csv") ==
            json.loads((folder / "inputs.json").read_text())["balances"], "Geth observations")
    with (GETH / "results/balances.csv").open() as f:
        observed = {(r["variant"], r["case"], r["recipient"]): r for r in csv.DictReader(f)}

    def empirical(variant, pair, replace):
        snap, law = pair
        case, who = SNAPS[snap]
        if replace and case == "repeat":
            case = "split"
        row = observed[variant, case, who]
        expected = int(row["initial"]) + int(row["gwei"]) * 10**9
        return "established" if int(row[LAWS[law]]) == expected else "refuted"

    data = json.loads(gzip.decompress((folder / "responses.json.gz").read_bytes()))
    cones = json.loads((folder / "cones.json").read_text())
    verdicts = read("verdicts.csv")
    timings = read("timings.csv")
    logs = data["runs"]
    for key, stdout in data["responses"].items():
        require(sha256(stdout.encode()).hexdigest() == key, key)

    def replies(key):
        for item in logs[key]:
            yield item["argv"], json.loads(data["responses"][item["sha256"]])

    def verify(commands, expected):
        args, result = next(commands)
        require(args == ["lock"] and result["exit_code"] == 0, args)
        checked = {}
        for args, result in commands:
            require(args[0:3] == ["verify", "--locked", "--snapshot"]
                    and args[4] == "--target" and result["proof_scope"]["source_freshness"] == "fresh", args)
            checked[args[3], args[5]] = result["verdict"]
        require(set(checked) == expected, checked)
        return checked

    trials = {(r["edit"], r["mode"], r["trial"], r["strategy"]) for r in timings}
    repetitions = {int(r["trial"]) for r in timings}
    require(repetitions == set(range(len(repetitions))) and len(repetitions) > 1, repetitions)
    require(len(trials) == len(timings) == len(SCENARIOS) * 4 * len(repetitions), trials)
    require(len(verdicts) == len(SCENARIOS) * len(KEYS), "missing or duplicate row")
    for row in timings:
        edit, mode, trial, strategy = (row[k] for k in ("edit", "mode", "trial", "strategy"))
        key = f"{edit}/{mode}/{trial}/{strategy}"
        require(all(("--no-cache" in e["argv"]) == (mode == "plain")
                    for e in logs[key] if e["argv"][0] != "lock"), key)
        commands = replies(key)
        before = verify(replies(f"{edit}/{mode}/0/before"), set(KEYS))
        selected = set(KEYS)
        require(len(logs[key]) == int(row["calls"]), key)
        if strategy == "partial":
            args, diff = next(commands)
            cone = diff["evidence"]["certificates"]["invalidation_cone"]
            require(args[:2] == ["diff", "--impact"] and cone == cones[edit], key)
            selected = {(s, law) for s in SNAPS for law in LAWS
                        if s in cone["impacted_snapshots"] and law in cone["affected_law_decls"]}
            anchors = cone["changed_anchors"]
            require(int(row["source"]) == sum(".go:" in a for a in anchors)
                    and int(row["trace"]) == sum(".txt:" in a for a in anchors), key)
        else:
            require(row["source"] == "3" and row["trace"] == "56", key)
        require(len(selected) == int(row["targets"]), key)
        answers = before | verify(commands, selected)
        saved = {(r["snapshot"], r["target"]): r for r in verdicts if r["edit"] == edit}
        start, end = SCENARIOS[edit]
        for pair, answer in answers.items():
            r = saved[pair]
            require(answer == r[strategy] == r["geth"] and r["before"] == before[pair], r)
            require(before[pair] == empirical(start, pair, False)
                    and answer == empirical(end, pair, edit == "recipient"), r)
            if strategy == "partial":
                require(int(r["rechecked"]) == (pair in selected), r)
    with TemporaryDirectory() as tmp:
        for name in ("timings.csv", "verdicts.csv"):
            (Path(tmp) / name).write_bytes((folder / name).read_bytes())
        summarize(Path(tmp))
        require((Path(tmp) / "summary.csv").read_bytes() == (folder / "summary.csv").read_bytes(),
                "aggregate mismatch")
    print(f"{len(verdicts)} comparisons, {len(timings)} timing records, "
          f"{sum(map(len, logs.values()))} CLI calls checked")


if __name__ == "__main__":
    audit(Path(sys.argv[1]) if sys.argv[1:] else Path(__file__).parent)
