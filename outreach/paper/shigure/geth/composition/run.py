"""ArchSig v0.6.0 composition experiments. Run without -O (assertions are checks)."""
import csv
import gzip
import hashlib
import re
import json
from itertools import combinations, product
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "results"


def save(path, rows):
    with path.open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def snapshot(fields, name="base"):
    return f"  snapshot {name} by scenario {{ subject item: Record {{ {fields} }} }}"


class Study:
    """Isolate inputs, preserve one command and raw response per trial."""
    def __init__(self, exe, root):
        self.exe = exe.resolve(strict=True)
        self.root = root
        root.mkdir(parents=True)
        self.runs = []
        (root / "binary.sha256").write_text(hashlib.sha256(self.exe.read_bytes()).hexdigest() + "\n")

    def inputs(self, name, fields, law, snapshots):
        self.directory = self.root / name
        self.directory.mkdir()
        files = {
            "archsig.workspace": 'workspace Study { root "."; schemas ["s.atoms"]; '
                                 'laws ["s.law"]; maps ["s.archmap"]; }',
            "s.atoms": 'schema Trial version 1 {\n  entity Record "Composition test" {\n'
                       + fields + '\n  }\n}',
            "s.law": f'law Model using Trial {{\n{law}\n}}',
            "s.archmap": 'archmap Input using Trial {\n'
                         '  origin scenario specification via llm_candidate note '
                         '"Finite test input, see run.py";\n' + snapshots + '\n}',
        }
        digest = hashlib.sha256()
        for file, content in sorted(files.items()):
            data = (content + "\n").encode()
            (self.directory / file).write_bytes(data)
            digest.update(data)
        self.digest = digest.hexdigest()

    def run(self, tag, expected, *args):
        cmd = [*args, "--full-evidence"]
        p = subprocess.run([self.exe, *cmd], cwd=self.directory, capture_output=True, timeout=30)
        prefix = self.directory / tag
        prefix.with_suffix(".json").write_bytes(p.stdout)
        j = json.loads(p.stdout)
        self.runs.append(dict(trial=f"{self.directory.name}/{tag}", input_sha256=self.digest,
                              argv=json.dumps(cmd), expected=expected, actual=j["verdict"],
                              exit=p.returncode, handle=j["handle"],
                              output_sha256=hashlib.sha256(p.stdout).hexdigest()))
        assert j["semantics"] == "archsig/0.6.0"
        assert j["verdict"] == expected and p.returncode == int(expected == "refuted"), (
            prefix, args, j["summary"], j["issues"], p.stderr)
        return j


def verdict(ok):
    return "established" if ok else "refuted"


def read_balances():
    with (DATA / "balances.csv").open() as f:
        return {(r["case"], r["variant"]): r for r in csv.DictReader(f) if r["recipient"] == "a"}


def proposals(table, case, count):
    """Third party independently rehearses generation with the same two options."""
    options = []
    for route in ("g", "v", "g")[:count]:
        reports = []
        for variant in ("GV", "C"):
            row = table[case, variant]
            factor = int("C" in variant)
            entry = int(row["entry_" + route])
            total = int(row["final_" + route])
            amount = int(row["gwei"]) * 10**9
            assert int(row["initial"]) == 7 and amount == (42 * 10**9 if case == "single" else 0)
            assert entry == 7 + (1 - factor) * amount and total == entry + factor * amount
            reports.append(dict(total=total, factor=factor, entry=entry))
        options.append(reports)
    return list(product(*options))


def agree(reports):
    return len({r["factor"] for r in reports}) == 1


def minimal_reads(rows):
    # Independent of the CLI. Does every set of indistinguishable reports agree on feasibility?
    sufficient = []
    for size in range(2 * len(rows[0]) + 1):
        for subset in combinations(range(2 * len(rows[0])), size):
            if any(t <= set(subset) for t in sufficient):
                continue
            answers = {}
            for reports in rows:
                values = [r[k] for r in reports for k in ("factor", "entry")]
                key = tuple(r["total"] for r in reports) + tuple(values[i] for i in subset)
                if answers.setdefault(key, agree(reports)) != agree(reports):
                    break
            else:
                sufficient.append(frozenset(subset))
    return set(sufficient)


READINGS = """
  view entry(c: Z, p: Record): Z = p.initial + (1 - c) * p.gwei * 1000000000;
  view balance(c: Z, p: Record): Z = entry(c,p) + c * p.gwei * 1000000000;"""
AMOUNTS = """    initial: Z "Wei after transactions";
    gwei: Z "Withdrawal to this recipient in Gwei";"""


def select_reports(study, label, count, amounts, rows):
    # One reviewer has access to all submitted reports. The factors are independent.
    names = "abc"[:count]
    fields = [f'    {x}: Z "Proposed common factor from team {x}";' for x in names]
    final = ", ".join(f"balance(p.{x},p)" for x in names)
    options = "\n".join(f"    optional_reads p.{x} cost 1;\n"
                        f"    optional_reads entry(p.{x},p) cost 1;" for x in names)
    equality = " and ".join(f"p.a == p.{x}" for x in names[1:])
    params = ", ".join(f"s{x}: Bool" for x in names)
    updates = "\n".join(f"    allow p.{x} = if s{x} then 1 else 0;" for x in names)
    law = READINGS + f"""
  expose reports(p: Record) {{
    reads {final};
{options}
  }}
  invariant required agree(p: Record) {{ {equality} }}
  change choose(p: Record, {params}) {{
{updates}
  }}"""
    study.inputs(label + "_reports", "\n".join([AMOUNTS, *fields]), law,
                 snapshot(amounts + "".join(f" {x} = 1;" for x in names)))
    result = study.run("choose", "established", "compose", "--visibility", "--snapshot", "base",
                       "--expose", "reports", "--change", "choose")
    detail = result["evidence"]["certificates"]["visibility_detail"]
    assert not detail["initial_locally_visible"] and detail["reevaluation"]["matched"]
    expected = minimal_reads(rows)
    for sets in (detail["minimal_completions"], [c["payload"]["candidates"] for c in result["candidates"]]):
        assert {frozenset(int(c.split("::opt_")[1]) for c in choice) for choice in sets} == expected
    return "|".join("".join(map(str, sorted(s))) for s in sorted(expected, key=sorted))


def shared_test(study, label, count, amounts, extra, sufficient):
    # Independent choice in each patch. Compare exactly the same expression on both sides.
    teams = ["generation", "replay", "audit"][:count]
    readings = ["balance(p.factor,p)"]
    if extra:
        readings.append("p.factor" if extra == "factor" else "entry(p.factor,p)")
    expose = "\n".join(f"""  expose {name}(p: Record) {{
    reads {", ".join(readings)};
    optional_reads p.factor cost 1;
    optional_reads entry(p.factor,p) cost 1;
  }}""" for name in teams)
    law = READINGS + "\n" + expose + """
  invariant required once(p: Record) { balance(p.factor,p) == p.initial + p.gwei * 1000000000 }
  change choose(p: Record, x: Bool) { allow p.factor = if x then 1 else 0; }"""
    study.inputs(label + "_shared", AMOUNTS + '\n    factor: Z "Common loops";', law,
                 snapshot(amounts + " factor = 1;"))
    j = study.run("compare", verdict(sufficient), "compose", "--visibility", "--snapshot", "base",
                  "--expose", ",".join(teams), "--change", "choose")
    detail = j["evidence"]["certificates"]["visibility_detail"]
    assert detail["initial_shared_faithful"] == sufficient
    if not sufficient:
        assert not detail["completion_exists"]
        cx = detail["false_match_counterexample"]
        assert cx["verified"] and cx["mismatched_coord"] == "item_factor"
        assert {cx["left_value"], cx["right_value"]} == {"0", "1"}
    return j["verdict"]


def assembly(study, label, rows, extra):
    # A snapshot projects a measured local proposal to the announced fields.
    keys = ["total"] + ([extra] if extra else [])
    fields = [f'    {key}: Z "{key}";' for key in keys]
    law = "  correspondence same(a: Record -> b: Record) { map a.block -> b.block; }"
    snapshots = []
    for i in range(len(rows[0])):
        for choice in (0, 1):
            r = next(rs[i] for rs in rows if rs[i]["factor"] == choice)
            values = " ".join(f"{key} = {r[key]};" for key in keys)
            snapshots.append(snapshot("block = 1; " + values, f"team{i}p{choice}"))
    study.inputs(label + "_assembly", "\n".join(['    block: Z "Test block id";', *fields]),
                 law, "\n".join(snapshots))
    false_matches = 0
    for rs in rows:
        ids = [f"team{i}p{r['factor']}" for i, r in enumerate(rs)]
        same = len({tuple(r[k] for k in keys) for r in rs}) == 1
        j = study.run("join" + "".join(str(r["factor"]) for r in rs), verdict(same),
                      "compose", "--assemble", "--snapshots", ",".join(ids), "--correspondence", "same")
        if j["verdict"] == "established":
            false_matches += not agree(rs)
        else:
            assert not agree(rs) and j["findings"][0]["code"] == "cech_overlap_conflict"
    return false_matches


def visibility(study, table):
    results = []
    for case, count in product(("single", "empty"), (2, 3)):
        label = f"q6_{case}_{count}"
        rows = proposals(table, case, count)
        row = table[case, "C"]
        amounts = f"initial = {row['initial']}; gwei = {row['gwei']};"
        minima = select_reports(study, label, count, amounts, rows)
        for extra in ("", "factor", "entry"):
            name = label + "_" + (extra or "total")
            false_matches = assembly(study, name, rows, extra)
            status = shared_test(study, name, count, amounts, extra, false_matches == 0)
            results.append(dict(case=case, teams=count, extra=extra or "-", combinations=len(rows),
                                false_matches=false_matches, visibility=status, minimal_report_sets=minima))
    save(study.root / "visibility.csv", results)


SITES = """    c: Q "Common";
    g: Q "Generation";
    v: Q "Replay";"""
ADD = """
  change add_c(p: Record) { allow p.c = 1; }
  change add_g(p: Record) { allow p.g = 1; }
  change add_v(p: Record) { allow p.v = 1; }"""
ZERO = snapshot("c = 0/1; g = 0/1; v = 0/1;")


def branch(study, sites, target=None):
    args = ["solve", "--snapshot", "base", "--change", "add_" + sites]
    if target:
        args += ["--target", target]
    j = study.run("solve_" + sites, "established", *args)
    # In the cubic example the unchanged point is also a solution.
    candidates = [c for c in j["candidates"] if set(c["payload"]["changed_scope"]) ==
                  {f"item.{site}" for site in sites}]
    c, = candidates
    assert c["payload"]["reevaluation_verified"]
    assert {a["field"] for a in c["payload"]["assignments"]} == set(sites)
    assert all(a["value"] == dict(kind="q", num="1", den="1") for a in c["payload"]["assignments"])
    return f"{j['handle']}#{c['index']}"


def merge(study, table):
    law = """  invariant required build(p: Record) { p.c + p.g == 1 }
  invariant required replay(p: Record) { p.c + p.v == 1 }
  change add_gv(p: Record) { allow p.g = 1; allow p.v = 1; }"""
    study.inputs("q7_two", SITES, law + ADD, ZERO)
    for site in "gv":
        study.run("both_" + site, "refuted", "solve", "--snapshot", "base", "--change", "add_" + site)
    handles = dict(c=branch(study, "c"), gv=branch(study, "gv"),
                   g=branch(study, "g", "build"), v=branch(study, "v", "replay"))
    results = []
    with (HERE.parent / "transitions/data/runs.csv").open() as f:
        geth = {r["trial"]: r for r in csv.DictReader(f) if r["gwei"] == "42"}
    for first, second in (("c", "gv"), ("g", "v"), ("c", "g")):
        trial = f"{first}+{second}".upper()
        merged = (first + second).upper()
        counts = [sum(k in merged for k in ("C", site)) for site in "GV"]
        j = study.run(first + "_" + second, verdict(counts == [1, 1]), "compose", "--merge",
                      handles[first], handles[second])
        assert j["proof_scope"]["reevaluation_verified"]
        if counts != [1, 1]:
            broken = {name for name, n in zip(("Model.build", "Model.replay"), counts) if n != 1}
            assert [f["code"] for f in j["findings"]] == ["merged_invariant_violated"] * len(broken)
            assert {f["title"].split(":")[0] for f in j["findings"]} == broken
        else:
            updates = j["candidates"][0]["payload"]["assignments"]
            assert {a["field"] for a in updates} == {"g", "v"}
            assert all(a["value"] == dict(kind="q", num="1", den="1") for a in updates)
        row = table["single", merged]
        delta = [int(row["final_" + site]) - int(row["initial"]) for site in "gv"]
        assert delta == [int(row["gwei"]) * 10**9 * n for n in counts]
        executed = geth[trial]
        assert delta == [int(executed[site + "_wei"]) - 7 for site in ("build", "replay")]
        assert (executed["TestWithdrawals"] == "PASS") == (j["verdict"] == "established")
        results.append(dict(trial=trial, merged=merged, build=counts[0], replay=counts[1],
                            build_wei=delta[0], replay_wei=delta[1], verdict=j["verdict"]))
    save(study.root / "merge.csv", results)

    # A separate cubic, not the affine withdrawal equations.
    study.inputs("q7_cubic", SITES, "  invariant required cubic(p: Record) { p.c * p.g * p.v == 0 }" + ADD, ZERO)
    handles = {k: branch(study, k) for k in "cgv"}
    for left, right in combinations(handles, 2):
        study.run(left + right, "established", "compose", "--merge", handles[left], handles[right])
    j = study.run("triple", "refuted", "compose", "--merge", *handles.values())
    lift = j["evidence"]["certificates"]["shigure_outcome"]["multi_lift"]["triple_lift"]
    assert len(lift["pair_results"]) == 3
    assert all(pair["verified"] and pair["b_vector"] == ["0"] for pair in lift["pair_results"])
    t, = lift["triple_results"]
    assert t["all_pairs_liftable"] and t["r3_verified"] and not t["triple_lift_exists"]
    cube = list(product((0, 1), repeat=3))
    third = sum((-1)**(3-x-y-z)*x*y*z for x, y, z in cube)
    assert t["r_w_vector"] == t["quotient_certificate"] == [str(third)] == ["1"]
    return lift


def shortest(width, allowance):
    """All eight placements, any order and repetitions allowed, no depth cutoff."""
    reached = {(1, 0, 0)}
    steps = 0
    while (0, 1, 1) not in reached:
        new = set()
        for q in product((0, 1), repeat=3):
            c, g, v = q
            if (c + g != 1) + (c + v != 1) > allowance:
                continue
            if any(sum(a != b for a, b in zip(p, q)) <= width for p in reached):
                new.add(q)
        if new <= reached:
            return None
        reached |= new
        steps += 1
    return steps


def migration(study):
    rows = []
    for allowance, width in product((0, 1), (1, 2, 3)):
        guard = ("(p.c + p.g - 1) * (p.c + p.v - 1) == 0" if allowance
                 else "p.c + p.g == 1 and p.c + p.v == 1")
        law = """  operation move(p: Record) { p.c' = 0; p.g' = 1; p.v' = 1; }
  operation cg(p: Record) { p.c' = 0; p.g' = 1; }
  operation cv(p: Record) { p.c' = 0; p.v' = 1; }
  operation gen(p: Record) { p.g' = 1; }
  operation clear(p: Record) { p.c' = 0; }
  operation rep(p: Record) { p.v' = 1; }
  correspondence same(a: Record -> b: Record) { map a.c -> b.c; map a.g -> b.g; map a.v -> b.v; }
  migration rollout(p: Record) {
    max_concurrent_changes %d;
    phase old resource 1 when p.c == 1 and p.g == 0 and p.v == 0;
    phase staged resource 1 when %s;
    phase later resource 1 when %s;
    phase final resource 1 when p.c == 0 and p.g == 1 and p.v == 1;
    step hop from old to final via move changes [p.c, p.g, p.v] cost 1 width 3;
    step cg_now from old to later via cg changes [p.c, p.g] cost 1 width 2;
    step cv_next from staged to final via cv changes [p.c, p.v] cost 1 width 2;
    step add_g from old to staged via gen changes [p.g] cost 1 width 1;
    step del_c from staged to later via clear changes [p.c] cost 1 width 1;
    step add_v from later to final via rep changes [p.v] cost 1 width 1;
  }""" % (width, guard, guard)
        study.inputs(f"q8_steps_{allowance}_{width}", SITES, law, snapshot("c = 1/1; g = 0/1; v = 0/1;"))
        optimum = shortest(width, allowance)
        j = study.run("rollout", verdict(optimum is not None), "compose", "--migrate", "rollout",
                      "--max-steps", "4", "--snapshot", "base", "--correspondence", "same")
        paths = []
        if optimum is not None:
            assert j["candidates"]
            graph = j["candidates"][0]["payload"]["migration_plan"]["state_graph"]
            assert graph["reeval_verified"] and int(graph["min_total_cost"]) == optimum
            assert j["evidence"]["reevaluation"]["all_candidates_valid"]
            for path in j["evidence"]["certificates"]["protocol"]["path"]["valid_paths"]:
                steps = path["steps"]
                assert path["reevaluation"]["matched"] and len(steps) >= optimum
                states = [tuple(int(q[k]) for k in "cgv") for q in path["step_states"]]
                assert states[0] == (1, 0, 0) and states[-1] == (0, 1, 1)
                for prev, q in zip(states, states[1:]):
                    c, g, v = q
                    assert (c + g != 1) + (c + v != 1) <= allowance
                    assert sum(x != y for x, y in zip(prev, q)) <= width
                if len(steps) == optimum:
                    paths.append(" ".join(steps))
            assert " ".join(graph["witness_path_edges"]) in paths
        else:
            assert not j["candidates"] and any(f["code"] == "migrate_protocol_refuted" for f in j["findings"])
        rows.append(dict(allowance=allowance, width=width, verdict=j["verdict"],
                         shortest=optimum or "-", witnesses="|".join(sorted(set(paths))) or "-"))
    save(study.root / "migration.csv", rows)


def activation(study):
    # nil, non-nil empty, one item. Test possible returned shapes individually.
    shapes = [(0, 0), (1, 0), (1, 1)]
    rows = []
    for line in (DATA / "fork.txt").read_text().splitlines():
        _, delta, case, status, present_nil, length, *_ = line.split()
        before = int(delta) < 0
        operation = ("when p.size == 0 { p.present' = p.present; }" if before
                     else "{ p.present' = 1; }")
        present, size = shapes[int(case)]
        outputs = []
        for i, (flag, count) in enumerate(shapes):
            law = f"""  operation call(p: Record) {operation}
  correspondence same(a: Record -> b: Record) {{ map a.size -> b.size; }}
  migration invoke(p: Record) {{
    max_concurrent_changes 1;
    phase request resource 1 when p.present == {present} and p.size == {size};
    phase response resource 1 when p.present == {flag} and p.size == {count};
    step invoke_once from request to response via call changes [p.present] cost 1 width 1;
  }}"""
            study.inputs(f"q8_time_{delta}_{case}_{i}", '    present: Q "Non-nil";\n    size: Q "List length";',
                         law, snapshot(f"present = {present}/1; size = {size}/1;"))
            allowed = (not before or not size) and (flag, count) == (present if before else 1, size)
            j = study.run("invoke", verdict(allowed), "compose", "--migrate", "invoke",
                          "--max-steps", "4", "--snapshot", "base", "--correspondence", "same")
            if j["verdict"] == "established":
                outputs.append(i)
        assert status in ("VALID", "error")
        observed = [] if status == "error" else [shapes.index((int(present_nil == "false"), int(length)))]
        assert observed == outputs
        rows.append(dict(offset=delta, input=case, model=outputs[0] if outputs else "-",
                         geth=observed[0] if observed else "error"))
    assert {(r["offset"], r["input"]) for r in rows} == set(product(("-1", "0", "1"), ("0", "1", "2")))
    save(study.root / "activation.csv", rows)


def archive(study):
    inputs = {}
    responses = []
    for run in study.runs:
        prefix = study.root / run["trial"]
        name = prefix.parent.name
        if name not in inputs:
            inputs[name] = {file: (prefix.parent / file).read_text() for file in
                            ("archsig.workspace", "s.archmap", "s.atoms", "s.law")}
        line = prefix.with_suffix(".json").read_bytes()
        assert len(line.splitlines()) == 1 and line.endswith(b"\n")
        responses.append(line)
    files = {"inputs.json.gz": json.dumps(inputs, sort_keys=True, indent=2).encode(),
             "responses.jsonl.gz": b"".join(responses)}
    for name, data in files.items():
        assert not re.search(rb"/(Users|private|home|tmp|var|opt)/|[A-Za-z]:\\", data)
        (study.root / name).write_bytes(gzip.compress(data, compresslevel=9, mtime=0))


def main(exe, output):
    study = Study(Path(exe), Path(output))
    table = read_balances()
    visibility(study, table)
    triple = merge(study, table)
    migration(study)
    activation(study)
    assert len(study.runs) == len({r["trial"] for r in study.runs}) == 137
    save(study.root / "runs.csv", study.runs)
    archive(study)
    (study.root / "triple.json").write_text(json.dumps(triple, indent=2) + "\n")
    print(f"{len(study.runs)} calls checked")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 3:
        sys.exit("Use python3 -B run.py ARCHSIG NEW_OUTPUT_DIR without -O")
    main(*sys.argv[1:])
