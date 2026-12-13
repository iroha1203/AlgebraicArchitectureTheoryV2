"""Rebuild the publication tables in a fresh work directory, without modifying H or P."""
import csv
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from variants import BEACON, PROCESS, SITES, sources

ROOT = Path(sys.argv[1]).resolve()
WORK = Path(sys.argv[2]).resolve()
DATA = WORK / "data"
H = ROOT / "H"
GWEI = 10**9


def table(name, columns, rows):
    with (DATA / name).open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(columns.split())
        writer.writerows(rows)


def install(version):
    dest = WORK / version
    shutil.copytree(ROOT / version, dest)
    test = (HERE / "transition_test.go").read_text()
    if version == "H":
        # P has no withdrawal argument. Both versions still build at t=9,10,11.
        test = test.replace("// INSERT_WITHDRAWAL", """if amount > 0 {
                    bg.AddWithdrawal(&types.Withdrawal{Address: account, Amount: uint64(amount)})
                }""")
    (dest / "core/transition_test.go").write_text(test)
    return dest


def run_test(dest, test, package, log, **env):
    run = subprocess.run(["go", "test", "-count=1", "-v", "-timeout", "90s",
                          "-run", "^" + test + "$", package],
                         cwd=dest, text=True, env={**os.environ, **env},
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (WORK / log).write_text(run.stdout)
    if run.returncode == 0 and "--- PASS: " + test in run.stdout:
        return run.stdout, "PASS"
    if run.returncode == 1 and "--- FAIL: " + test in run.stdout:
        return run.stdout, "FAIL"
    raise ValueError(f"unexpected output: {log}\n{run.stdout}")


def transition(version, mode, blocks):
    log = f"{version}-{mode}.log"
    out, result = run_test(WORK / ("P" if version == "P" else "H"),
                           "TestShigureTransition", "./core", log, SHIGURE_DIR=str(blocks),
                           SHIGURE_MODE=mode, SHIGURE_VERSION=version)
    assert result == "PASS", out
    return [json.loads(line[7:]) for line in out.splitlines() if line.startswith("RESULT ")]


def mixed():
    blocks = WORK / "mixed"
    blocks.mkdir()
    versions = ("P", "H")
    built = {}
    for version in versions:
        for tag, name, ts, balance, root in transition(version, "build", blocks):
            assert tag == "build" and int(name.split("-")[1]) == ts
            built[name] = (balance, root)
    assert len(built) == 8
    rows = []
    for version in versions:
        seen = set()
        for tag, name, status, reason, balance, root in transition(version, "read", blocks):
            assert tag == "read"
            seen.add(name)
            producer, ts, amount = Path(name).stem.split("-")
            expected = "ok"
            if producer != version and int(ts) >= 10:
                expected = "header" if producer == "P" else "decode"
            assert status == expected, (name, version, status, reason)
            if status == "ok":
                assert (balance, root) == built[name]
            else:
                assert balance is None and root is None
            digest = hashlib.sha256((blocks / name).read_bytes()).hexdigest()
            rows.append((producer, version, ts, amount, digest, *built[name], status, reason,
                         balance, root))
        assert seen == set(built)
    table("mixed.csv", "producer receiver time gwei sha256 build_wei build_root stage error replay_wei replay_root", rows)


def git(*args):
    # Only the two production files belong to this local repository.
    env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"}
    for who in ("AUTHOR", "COMMITTER"):
        env.update({f"GIT_{who}_NAME": "Experiment", f"GIT_{who}_EMAIL": "test@example.org",
                    f"GIT_{who}_DATE": "2023-01-01T00:00:00+0000"})
    return subprocess.check_output(["git", *args], cwd=WORK / "H", env=env, text=True).strip()


def factors(variant):
    return tuple(int(site in variant) + int(site + "2" in variant) for site in "CGV")


def edit(variant):
    files = sources(H, variant)
    for site, factor in zip("CGV", factors(variant)):
        if factor == 2:
            # Double only already-installed loops, leaving the transaction balance unchanged.
            name = PROCESS if site == "V" else BEACON
            assert files[name].count("big.NewInt(params.GWei)") == 1
            files[name] = files[name].replace("big.NewInt(params.GWei)", "big.NewInt(2 * params.GWei)")
    for name, source in files.items():
        (WORK / "H" / name).write_text(source)


def branches():
    git("init", "-q", "-b", "S")
    for variant in ("S", "C", "GV", "G", "V"):
        if variant != "S":
            git("switch", "-q", "-c", variant, "S")
        edit(variant)
        git("add", BEACON, PROCESS)
        git("commit", "-qm", variant)


def measure(name, variant):
    blocks = WORK / name
    blocks.mkdir()
    rows = transition(name, "pair", blocks)
    (WORK / (name + ".diff")).write_text(git("diff", "S", "--", BEACON, PROCESS) + "\n")
    c, g, v = factors(variant)
    upstream, status = run_test(WORK / "H", "TestWithdrawals", "./eth/catalyst", name + "-upstream.log")
    error = ""
    if status == "FAIL":
        match = re.search(r"api_test.go:\d+: (invalid payload|failed to process withdrawal 0)", upstream)
        assert match, upstream
        error = match.group(0)
    assert (status == "PASS") == (c+g == c+v == 1), (name, upstream)
    for amount in (0, 42):
        block = f"{name}-10-{amount}.rlp"
        (ts, build, built_root), = (r[2:] for r in rows if r[:2] == ["build", block])
        (stage, reason, replay, replay_root), = (r[2:] for r in rows if r[:2] == ["read", block])
        d = amount * GWEI
        assert ts == 10 and (build, replay) == (7 + (c+g)*d, 7 + (c+v)*d)
        assert (built_root == replay_root) == (build == replay)
        assert stage == ("ok" if built_root == replay_root else "state")
        assert stage == "ok" or reason.startswith("invalid merkle root")
        fits = [int((build, replay) == (7 + x*d, 7 + y*d)) for x, y in ((1, 1), (2, 1), (2, 2))]
        yield (name, c, g, v, amount, build, replay, built_root, replay_root, stage, *fits, status, error)
    print(name, status, error, flush=True)


def experiments():
    branches()
    rows = []
    for variant in ("S", "C", "G", "V", "GV"):
        git("switch", "-q", variant)
        rows.extend(measure(variant, variant))
    merges = []
    for left, right, result in (("C", "GV", "CGV"), ("G", "V", "GV"), ("C", "G", "CG")):
        name = left + "+" + right
        git("switch", "-q", "-c", "merge-" + name, left)
        assert git("merge-base", left, right) == git("rev-parse", "S")
        message = git("merge", "--no-ff", "-m", name, right)
        (WORK / (name + ".log")).write_text(message + "\n")
        assert not git("ls-files", "-u")
        parents = [git("rev-parse", branch) for branch in (left, right)]
        assert git("show", "-s", "--format=%P") == " ".join(parents)
        for path, contents in sources(H, result).items():
            assert (WORK / "H" / path).read_text() == contents
        merges.append((name, git("rev-parse", "S"), *parents, git("rev-parse", "HEAD"), 0, result))
        rows.extend(measure(name, result))
    for variant in ("CG", "CV", "CGV", "C2", "G2V", "G2V2"):
        edit(variant)
        rows.extend(measure(variant, variant))
    table("merges.csv", "trial ancestor left right merged conflicts result", merges)
    columns = ("trial c g v gwei build_wei replay_wei build_root replay_root validation "
               "fits11 fits21 fits22 TestWithdrawals first_error")
    table("runs.csv", columns, rows)
    # Decide reachability twice: expectation by enumerating bits, observation by final balances.
    binary = [dict(zip(columns.split(), row, strict=True)) for row in rows if row[0] in SITES]
    assert len(binary) == 16
    reach = []
    for start, scope, target, amount in itertools.product(("C", "GV"), SITES, ("21", "22"), (0, 42)):
        x, y = map(int, target)
        allowed = [name for name in SITES if all(s in scope or (s in name) == (s in start) for s in "CGV")]
        expected = set()
        for name in allowed:
            c, g, v = factors(name)
            if not amount or (c+g, c+v) == (x, y):
                expected.add(name)
        observed = {r["trial"] for r in binary if r["trial"] in allowed and r["gwei"] == amount
                    and r["fits" + target]}
        assert observed == expected
        reach.append((start, scope, target, amount, int(bool(expected)), int(bool(observed)),
                      "|".join(sorted(observed))))
    table("reach.csv", "start allowed target gwei expected measured endpoints", reach)


if __name__ == "__main__":
    WORK.mkdir()
    DATA.mkdir()
    install("P")
    install("H")
    mixed()
    experiments()
