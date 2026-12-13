"""Observation experiments. Regenerate inputs, retain each raw CLI response, check independent oracles."""

import csv
import gzip
import hashlib
import re
import json
import subprocess
import sys
from collections import defaultdict
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
PROBES = HERE.parent / "probes" / "data"


def rows(path):
    with path.open(newline="") as f:
        return list(csv.DictReader(f))


def write(path, header, records):
    with path.open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(header.split())
        writer.writerows(records)


class Study:
    def __init__(self, exe, out):
        self.exe = exe
        self.out = out
        self.calls = []
        self.files = []

    def workspace(self, name, fields, laws, archmap):
        folder = self.out / name
        folder.mkdir()
        (folder / "archsig.workspace").write_text(
            'workspace Trial { root "."; schemas ["f.atoms"]; laws ["f.law"]; maps ["f.archmap"]; }\n'
        )
        (folder / "f.atoms").write_text(
            'schema S version 1 { entity Case "one case" {\n'
            + "".join(f'  {k}: {v} "{k}";\n' for k, v in fields.items())
            + "} }\n"
        )
        (folder / "f.law").write_text(laws + "\n")
        (folder / "f.archmap").write_text("archmap Cases using S {\n" + archmap + "\n}\n")
        return folder

    def call(self, folder, name, *args, limit=False):
        if args[0] != "lock":
            args += ("--no-cache", "--full-evidence")
        p = subprocess.run([self.exe, *args], cwd=folder, capture_output=True, timeout=60)
        path = folder / (name + ".json")
        path.write_bytes(p.stdout)
        if not p.stdout:
            raise RuntimeError((path, p.stderr))
        j = json.loads(p.stdout)
        assert j["semantics"] == "archsig/0.6.0" and j["exit_code"] == p.returncode
        if limit:
            assert j["verdict"] == "undetermined" and "stratum limit (128)" in j["summary"]
        else:
            assert j["verdict"] in ("established", "refuted"), (path, j["summary"])
        self.calls.append((path.relative_to(self.out), " ".join(args), p.returncode, j["verdict"]))
        return j

    def save(self, name, header, records):
        write(self.out / name, header, records)
        self.files.append(name)


def trace(study):
    traces = defaultdict(dict)
    for r in rows(DATA / "traces.csv"):
        w = "" if r["word"] == "empty" else r["word"]
        traces[r["version"]][w] = int(r["wei"])
    doc = [
        'origin o proposed via runtime_observation @ "traces.csv:2-46";',
        "snapshot begin by o { subject state: Case { balance = 7; } }",
    ]
    ops = {"T": "transfer", "W": "withdraw"}
    words = ["".join(w) for n in range(4) for w in product(ops, repeat=n)]
    for v in ("S", "C", "GV"):
        doc.append(f"trace sample{v} on Case observing Q by o {{")
        assert set(traces[v]) == set(words)
        for w in words:
            balance = traces[v][w]
            expected = 7 + w.count("T") * 5 + w.count("W") * (0 if v == "S" else 42 * 10**9)
            assert balance == expected
            doc.append(f"  [{', '.join(ops[x] for x in w)}] => {balance};")
        doc.append("}")
    d = study.workspace("trace", {"balance": "Q"}, "law L using S {}", "\n".join(doc))
    (d / "traces.csv").write_bytes((DATA / "traces.csv").read_bytes())
    report = []
    models = {}
    for a, b in [("S", "C"), ("C", "GV")]:
        j = study.call(d, a + b, "plan-obs", "--from-trace", "sample" + a,
                       "--compare", "sample" + b, "--max-state-dim", "2", "--check-minimality")
        cert = j["evidence"]["certificates"]["hankel_realization"]
        syn, cmp = cert["synthesis"], cert["comparison"]
        assert syn["table_entries_checked"] == len(words) and syn["reevaluation"]["matched"]
        assert syn["reconstructed_sorts"][0]["hankel_rank"] == 2
        assert cmp["reevaluation"]["matched"] and cmp["left_minimal"] and cmp["right_minimal"]
        assert cmp["left_minimality"][0]["state_dim"] == cmp["right_minimality"][0]["state_dim"] == 2
        models[a] = syn
        different = [w for w in words if traces[a][w] != traces[b][w]]
        assert cmp["isomorphic"] == (j["verdict"] == "established") == (not different)
        if different:
            sep = cmp["shortest_separating_word"]
            assert sep["path"] == ["withdraw"] and different[0] == "W"
            assert sep["left_value"] == [[str(traces[a]["W"])]]
            assert sep["right_value"] == [[str(traces[b]["W"])]]
        report.append([a, b, len(words), cmp["isomorphic"], different[0] if different else "",
                       traces[a]["W"], traces[b]["W"], j["verdict"]])
    study.save("comparison.csv", "left right words isomorphic separator left_W right_W verdict", report)

    # Test length four, excluded from the inference data. Apply C's predictions to GV too.
    holdout = []
    for r in rows(DATA / "holdout.csv"):
        v, w = r["version"], r["word"]
        model = models["C" if v == "GV" else v]
        sort, = model["reconstructed_sorts"]
        mats = {op["op"]: op["matrix"] for op in model["reconstructed_ops"]}
        vec = [int(x) for x, in sort["input_matrix"]]
        for letter in w:
            vec = [sum(int(a) * b for a, b in zip(row, vec, strict=True)) for row in mats[ops[letter]]]
        predicted = sum(int(a) * b for a, b in zip(sort["output_matrix"][0], vec, strict=True))
        assert predicted == int(r["wei"])
        holdout.append([v, w, predicted])
    assert len(holdout) == 48
    assert {(v, w) for v, w, _ in holdout} == {
        (v, "".join(w)) for v in traces for w in product(ops, repeat=4)
    }
    study.save("predictions.csv", "version word wei", holdout)


def linear(study):
    variants = [
        ("fixed", "c", ["c", "c"], [1, 1]),
        ("free", "cgv", ["c + b.g", "c + b.v"], [1, 1]),
        ("fixedConflict", "c", ["c", "c"], [1, 0]),
        ("freeChange", "cgv", ["c + b.g", "c + b.v"], [1, 0]),
        ("integerGeth", "cgv", ["c + b.g", "c + b.v"], [2, 1]),
        ("integerDouble", "c", ["c + b.c", "c + b.c"], [1, 1]),
        ("integerRing", "abcd", ["a + b.b", "b + b.c", "c + b.d", "d - b.a"], [1, 0, 0, 0]),
        ("integerEven", "abcd", ["a + b.b", "b + b.c", "c + b.d", "d - b.a"], [2, 0, 0, 0]),
    ]
    report = []
    for label, variables, equations, rhs in variants:
        z = label.startswith("integer")
        domain = "Z" if z else "Q"
        rules = [
            f"invariant required eq{i}(b: Case) {{ b.{eq} == {value} }}"
            for i, (eq, value) in enumerate(zip(equations, rhs, strict=True))
        ]
        params = ", ".join(f"v{x}: {domain}" for x in variables)
        allows = " ".join(f"allow b.{x} = v{x} cost 1;" for x in variables)
        change = f"change fit(b: Case, {params}) {{ {allows} }}"
        laws = "\n".join(["law Build using S {", rules[0], change, "}",
                          "law Replay using S {", *rules[1:], "}"])
        vals = " ".join(f"{x} = {0 if z else '0/1'};" for x in variables)
        d = study.workspace(
            label, dict.fromkeys(variables, domain), laws,
            'origin o specification via llm_candidate note "zero coefficients";\n'
            f"snapshot begin by o {{ subject start: Case {{ {vals} }} }}",
        )
        j = study.call(d, "solve", "solve", "--snapshot", "begin", "--change",
                       "Build.fit", "--rational-relax" if z else "--diagnose")
        cert = j["evidence"]["certificates"]
        row = [label, domain, " ".join(map(str, rhs)), j["verdict"]]
        solved = j["verdict"] == "established"
        if not z:
            pair, = cert["derived_tor1"]
            assert pair["verified"] and pair["common_solution_exists"] == solved
            assert solved == (variables == "cgv" or rhs[0] == rhs[1])
            assert pair["tor1_nonzero"] == (variables == "c" and solved)
            report.append(row + [pair["tor1_nonzero"], " ".join(pair["tor1_witness_polys"]), "", "", ""])
            continue
        relaxed = cert["rational_relaxation"]
        assert relaxed["verified"] and relaxed["solvable_over_q"]
        diagonal = modulus = ""
        if solved:
            snf = cert["snf"]
            assert snf["verified"]
            diagonal = " ".join(snf["smith_diagonals"])
            assert diagonal == {"integerGeth": "1 1", "integerEven": "1 1 1 2"}[label]
        else:
            witness = cert["integer_obstruction"]
            assert witness["all_reeval_verified"]
            check = witness["repair_check"]
            assert check["crt_agrees_with_snf"] and not check["snf_solvable"]
            obstruction, = check["prime_power_checks"]
            assert obstruction["residue_verified"] and not obstruction["solvable"]
            modulus = obstruction["modulus"]
            assert modulus == {"integerRing": "4", "integerDouble": "8"}[label]
        report.append(row + ["", "", relaxed["particular"], diagonal, modulus])
    study.save("linear.csv", "trial ring rhs verdict Tor1_nonzero witness Q_solution SNF obstruction_mod", report)


def bits(mask, prefix=""):
    return {f"{prefix}{key}{i}": int(bool(int(m) & b))
            for i, m in enumerate(mask) for key, b in zip("cgv", (1, 2, 4))}


def audit(study, label, records, readings, targets):
    """Test sufficiency after joining withheld switch settings to observed balances."""
    keys = tuple(next(iter(records.values())))
    laws = ["law L using S {"]
    for k, fields in readings.items():
        laws.append(f"expose {k}(x: Case) {{ reads " + ", ".join("x." + f for f in fields) + "; }")
    for group, (exprs, _) in targets.items():
        for i, expr in enumerate(exprs):
            laws.append(f"invariant required {group}{i}(x: Case) {{ {expr} }}")
    doc = ["origin o proposed via runtime_observation;", "snapshot allcases by o {"]
    table = []
    for k, record in records.items():
        assert tuple(record) == keys
        table.append((k, *record.values()))
        line = len(table) + 1
        vals = " ".join(f"{key} = {val};" for key, val in record.items())
        doc.append(f'subject row{line}: Case @ "observed.csv:{line}-{line}" {{ {vals} }}')
    d = study.workspace(label, dict.fromkeys(keys, "Z"), "\n".join(laws + ["}"]),
                        "\n".join(doc + ["}"]))
    write(d / "observed.csv", "label " + " ".join(keys), table)
    study.call(d, "lock", "lock")
    for reading, fields in readings.items():
        for goal, (exprs, oracle) in targets.items():
            cells = defaultdict(set)
            for k, record in records.items():
                cells[tuple(record[f] for f in fields)].add(oracle[k])
            splits = sum(len(group) > 1 for group in cells.values())
            args = [a for i in range(len(exprs)) for a in ("--target", f"L.{goal}{i}")]
            j = study.call(d, reading + goal, "plan-obs", "--check-fibers", "--snapshot",
                           "allcases", "--locked", "--expose", "L." + reading, *args)
            assert j["proof_scope"]["source_freshness"] == "fresh"
            assert not j["proof_scope"]["vacuously_true_empty_fiber"]
            assert (j["verdict"] == "established") == (splits == 0)
            if splits:
                assert any(x["code"] == "fiber_separation_counterexample" for x in j["findings"])
            yield (label, reading, goal, len(records), len(cells), splits, j["verdict"])


def history(study):
    datasets = defaultdict(lambda: defaultdict(list))
    for r in rows(PROBES / "history.csv"):
        key = (int(r["n"]), int(r["width"]), r["mode"])
        datasets[key][r["trace"]].append(r)
    assert len(datasets) == 6
    results = []
    for (n, width, mode), traces in datasets.items():
        records = {}
        answers = {}
        for k, steps in traces.items():
            assert [r["step"] for r in steps] == ["0", "1", "2"]
            record = {}
            for t, r in enumerate(steps):
                assert len(r["mask"]) == n
                record.update(bits(r["mask"], f"s{t}"))
                record[f"u{t}"] = int(r["u"])
                record[f"w{t}"] = int(r["w"])
            records[k] = record
            answers[k] = steps[-1]["seen"]
        exprs = [" or ".join(f"(x.s{t}c{i} + x.s{t}{s}{i} == 2)" for t in range(3))
                 for s in "gv" for i in range(n)]
        readings = {"sequence": [f"{p}{t}" for t in range(3) for p in "uw"],
                    "last": ["u2", "w2"]}
        results.extend(audit(study, f"n{n}w{width}{mode}", records,
                             readings, {"doubled": (exprs, answers)}))
    study.save("history.csv", "trial exposure goal traces readings split verdict", results)


def plan(study, label, states, queries, costs, formula, outputs, choices):
    """Ask for a tree inside one observed fiber. A raw switch/step bit costs 9."""
    hidden = tuple(states[0])
    fields = [*hidden, *queries]
    observe = " ".join(f"observe_cost x.{k} = {costs[k] if k in queries else 9};" for k in fields)
    read = ", ".join("x." + k for k in fields)
    allowed = " ".join(f"allow x.answer = {k};" for k in choices)
    rules = "\n".join([
        "law L using S {",
        f"expose fields(x: Case) {{ reads {read}; {observe} }}",
        f"invariant required correct(x: Case) {{ {formula} == x.answer }}",
        f"change guess(x: Case) {{ {allowed} }}", "}",
    ])
    doc = [
        'origin o specification via llm_candidate note "finite alternative scenarios";',
        "snapshot begin by o { subject state: Case { answer = 0; } }",
        "interpretation unknown on begin {",
    ]
    for i, state in enumerate(states):
        record = {**state, **{k: col[i] for k, col in queries.items()}}
        vals = " ".join(f"state.{k} = {v};" for k, v in record.items())
        doc.append(f"branch p{i} by o {{ {vals} }}")
    d = study.workspace(label, dict.fromkeys(fields + ["answer"], "Z"),
                        rules, "\n".join(doc + ["}"]))
    j = study.call(d, "plan", "plan-obs", "--interpretation", "unknown",
                   "--adaptive", "--change", "L.guess", limit=(label == "allGuesses"))
    if label == "allGuesses":
        return
    robust = j["evidence"]["certificates"]["robustness"]
    assert robust["pointwise"]["satisfied"] and not robust["common_candidate"]["satisfied"]
    tree = j["evidence"]["certificates"]["repair_obs"]["adaptive"]
    assert tree["tree_verified"] and tree["distinguishable"]
    assert tree["candidate_count"] == len(states)
    # A common answer fails here even if a verified observation tree exists.
    assert j["verdict"] == "refuted" and len(set(outputs)) > 1
    assert tree["query_count"] == len(fields)
    for state, i, answer in zip(states, range(len(states)), outputs, strict=True):
        node = tree["tree"]
        while node["kind"] != "leaf":
            key = node["query_id"].removeprefix("state.")
            value = state[key] if key in state else queries[key][i]
            assert int(node["query_cost"]) == costs.get(key, 9)
            node = node["children"][f"({value})"]
        accepted = [k for k, b in zip(choices, node["output"].split(";"), strict=True)
                    if b.endswith("=true")]
        assert accepted == [answer]
    # Compare the one-measurement alternatives with a direct partition test.
    sufficient = set()
    for key, column in queries.items():
        if len(set(zip(column, outputs))) == len(set(column)):
            sufficient.add(key)
    direct = {c["label"].removeprefix("state.") for c in j["candidates"] if "," not in c["label"]}
    assert direct.intersection(queries) == sufficient
    cost = int(tree["adaptive_optimal_cost"])
    assert (cost == 1) == any(costs[k] == 1 for k in sufficient)
    return sorted(sufficient), cost, tree["tree"]["query_id"].removeprefix("state.")


def placements(study):
    records = {}
    masks = {}
    for r in rows(PROBES / "observed.csv"):
        if r["n"] != "2" or r["mode"] in ("repaired", "adaptive"):
            continue
        k, mode = r["tag"], r["mode"]
        assert masks.setdefault(k, r["mask"]) == r["mask"]
        record = records.setdefault(k, bits(masks[k]))
        if mode == "binary":
            record["entry"] = int(r["x"])
        for s in "uw":
            record[mode + s] = int(r[s])
    assert len(set(masks.values())) == len(records) == 64
    first = ["binaryu", "binaryw"]
    readings = {"pair": first, "probe": [*first, "entry"]}
    costs = {"single": 1, "equal": 2, "repeat": 3}
    for mode in costs:
        readings[mode] = [*first, mode + "u", mode + "w"]
    counts = {k: tuple(r[f"c{i}"] + r[f"{s}{i}"] for i in range(2) for s in "gv")
              for k, r in records.items()}
    tests = [f"x.c{i} + x.{s}{i} == {j}" for i in range(2) for s in "gv" for j in (0, 2)]
    hidden = tuple(bits("00"))
    targets = {"counts": (tests, counts), "sites": ([f"x.{k} == 1" for k in hidden], masks)}
    study.save("placements.csv", "trial exposure goal cases readings split verdict",
               audit(study, "positions", records, readings, targets))
    cells = defaultdict(list)
    for k, r in records.items():
        cells[r["binaryu"], r["binaryw"]].append(k)
    plans = []
    for (u, w), tags in sorted(cells.items()):
        if len({counts[k] for k in tags}) == 1:
            continue
        states = [bits(masks[k]) for k in tags]
        queries = {m: [records[k][m + "u"] + 7 * records[k][m + "w"] for k in tags] for m in costs}
        outputs = [sum(3**i * v for i, v in enumerate(counts[k])) for k in tags]
        expr = " + ".join(f"{3**i} * (x.c{i//2} + x.{'gv'[i%2]}{i//2})" for i in range(4))
        # Restrict guesses using only the already observed pair, before inspecting any switches.
        if (u, w) == (1, 2):
            plan(study, "allGuesses", states, queries, costs, expr, outputs, range(81))
        choices = [a + 3*b + 9*c + 27*d for a, b, c, d in product(range(3), repeat=4)
                   if a + 2*c == u and b + 2*d == w]
        valid, cost, root = plan(study, f"amounts{u}{w}", states, queries, costs, expr, outputs, choices)
        assert valid == ["equal", "single"] and cost == 1 and root == "single"
        plans.append([u, w, len(tags), " ".join(valid), root, cost])
    assert len(plans) == 12 and sum(p[2] for p in plans) == 30
    study.save("amounts.csv", "u w cases sufficient selected cost", plans)


def clocks(study):
    def reading(x, a, m):
        return sum(i * j for i, j in zip(x, a)) % m

    def code(a):
        return "".join(map(str, a))

    # In reverse order test one obstructed fiber for each symmetry class.
    # The all-zero first test contains the entire (1,0,0), z=1 fiber.
    tests = [(7, (1, 2, 3), z) for z in range(7)]
    tests += [(3, (1, 0, 0), 1), (3, (1, 1, 0), 2), (3, (1, 1, 1), 1)]
    report = []
    for m, a, z in tests:
        q = 10 - m
        cell = [x for x in product(range(3), repeat=3) if reading(x, a, m) == z]
        states = [{f"b{i}d{j}": (v >> j) & 1 for i, v in enumerate(x) for j in range(2)}
                  for x in cell]
        outputs = [sum(y != 1 for y in x) for x in cell]
        expr = "3 - x.b0d0 - x.b1d0 - x.b2d0"
        partitions = defaultdict(list)
        for b in product(range(q), repeat=3):
            values = [reading(x, b, q) for x in cell]
            partitions[tuple(values.index(v) for v in values)].append(b)
        successful = []
        # Batch candidates to stay under the number-of-indices limit. The question
        # in EACH fiber is whether a SINGLE second reading suffices.
        classes = list(partitions.values())
        for i in range(0, len(classes), 6):
            batch = {"dial" + code(group[0]): group for group in classes[i:i + 6]}
            queries = {k: [reading(x, group[0], q) for x in cell] for k, group in batch.items()}
            valid, _, _ = plan(study, f"clock{m}_{code(a)}_{z}_{i}", states, queries,
                               dict.fromkeys(queries, 1), expr, outputs, range(4))
            successful.extend(code(b) for k in valid for b in batch[k])
        assert len(successful) == (0 if m == 3 else 18 if z == 6 else 2)
        report.append([m, code(a), z, len(cell), q, len(classes), len(successful),
                       " ".join(sorted(successful))])
    study.save("clocks.csv", "first buttons reading states second partitions count options", report)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replay(exe, out):
    out.mkdir()
    study = Study(exe, out)
    print("ArchSig SHA-256", digest(exe.read_bytes()))
    for task in (trace, linear, placements, clocks, history):
        task(study)
        print("checked", task.__name__, flush=True)
    study.save("calls.csv", "response arguments exit verdict", study.calls)
    # Public artifact: original stdout, one JSON document per call, in calls.csv order.
    manifest = {}
    raw = []
    for key, *_ in study.calls:
        path = out / key
        for f in sorted(path.parent.iterdir()):
            if f.is_file():
                manifest[f.relative_to(out)] = digest(f.read_bytes())
        data = path.read_bytes()
        assert len(data.splitlines()) == 1
        assert not re.search(rb"/(Users|home|private|tmp|var|opt)/|[A-Za-z]:\\\\", data)
        raw.append(data)
    study.save("sha256.csv", "file sha256", sorted(manifest.items()))
    archive = out / "responses.jsonl.gz"
    archive.write_bytes(gzip.compress(b"".join(raw), compresslevel=9, mtime=0))
    for name in study.files:
        assert (out / name).read_bytes() == (DATA / name).read_bytes(), name
    assert gzip.decompress((DATA / archive.name).read_bytes()) == b"".join(raw)
    print("CLI responses", len(raw))


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 3:
        raise SystemExit("python3 -B run.py ARCHSIG NEW_DIRECTORY (assertions required)")
    replay(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]).resolve())
