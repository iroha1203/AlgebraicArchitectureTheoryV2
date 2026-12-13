"""Measure child wall time and peak RSS for matched ArchSig runs (POSIX)."""
from contextlib import chdir
import csv
import hashlib
import json
import os
from pathlib import Path
import signal
import sys
from tempfile import TemporaryDirectory
import time

from models import audit, check, model

COMMAND = ["solve", "--root", ".", "--schema", "test.atoms", "--law", "test.law",
           "--map", "test.archmap", "--snapshot", "pilot", "--change", "place",
           "--optimize", "scope", "--full-evidence"]
ORDER = [("local", "on"), ("global", "on"), ("global", "off"), ("local", "off")]


def timeout(*_):
    raise TimeoutError()


def measure(exe, mode, cache):
    command = [exe, *COMMAND] + (["--no-cache"] if cache == "off" else [])
    env = dict(os.environ, PAPER_MODE=mode)
    with open("out", "wb") as out, open("err", "wb") as err:
        fd = [(os.POSIX_SPAWN_DUP2, out.fileno(), 1), (os.POSIX_SPAWN_DUP2, err.fileno(), 2)]
        start = time.perf_counter_ns()
        pid = os.posix_spawn(exe, command, env, file_actions=fd)
        signal.alarm(120)
        try:
            _, status, usage = os.wait4(pid, 0)
        except TimeoutError:
            os.kill(pid, signal.SIGKILL)
            os.waitpid(pid, 0)
            raise
        finally:
            signal.alarm(0)
        ns = time.perf_counter_ns() - start
    raw = Path("out").read_bytes()
    stats = Path("err").read_text().split()
    check(status == 0 and usage.ru_maxrss > 0, (stats, raw[:500]))
    rss = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    return ns, rss, raw, stats


def trial(exe, output, n, target, mode, cache, phase, original):
    digest = hashlib.sha256()
    for name, body in zip(["test.atoms", "test.law", "test.archmap"], model(n, target)):
        Path(name).write_bytes(body.encode())
        digest.update(body.encode() + b"\0")
    ns, rss, raw, stats = measure(exe, mode, cache)
    patches = n if mode == "local" else 1
    answers = audit(n, target, patches, json.loads(raw))
    key = f"{n}-{target}-{mode}.json"
    if original or not (output / key).exists():
        (output / key).write_bytes(raw)
    else:
        check(raw == (output / key).read_bytes(), key)
    if original:
        check(not stats, stats)
        return answers, None
    if phase == "repeat":
        check(not stats and any(Path(".archsig/cache").glob("*.json")), stats)
        counts = [0] * 5
    else:
        check(len(stats) == 6 and stats[0] == "paper", stats)
        counts = list(map(int, stats[1:]))
        hit, miss, mh, mm, rows = counts
        check(hit + miss == patches and mh + mm == patches - 1, stats)
        partial = cache == "on" and phase == "changed" and mode == "local"
        check(rows == (2 if partial else 2 * n) and miss == (1 if partial else patches), stats)
        if not partial:
            check(mh == 0, stats)
    return answers, [digest.hexdigest(), hashlib.sha256(raw).hexdigest(), *counts, ns, rss]


def main(stock, instrumented, output):
    signal.signal(signal.SIGALRM, timeout)
    output.mkdir()
    with (output / "trials.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["n", "trial", "mode", "cache", "phase", "target_g",
                         "input_sha256", "output_sha256", "leaf_hits", "leaf_misses",
                         "merge_hits", "merge_misses", "rows", "ns", "rss_bytes"])
        for n in (2, 8, 64):
            # Reference outputs and warm-up of both binaries.
            baseline = {}
            with TemporaryDirectory() as work, chdir(work):
                for t in (1, 2):
                    baseline[t], _ = trial(stock, output, n, t, "local", "off", "", True)
                for t in (1, 2):
                    sol, _ = trial(instrumented, output, n, t, "global", "off", "", False)
                    check(sol == baseline[t], (n, t))
            for i in range(4):
                for mode, cache in ORDER[i:] + ORDER[:i]:
                    with TemporaryDirectory() as work, chdir(work):
                        phases = [("first", 1), ("changed", 2)]
                        if cache == "on":
                            phases.append(("repeat", 2))
                        for phase, target in phases:
                            sol, record = trial(instrumented, output, n, target, mode,
                                                cache, phase, False)
                            check(sol == baseline[target], (n, target, mode))
                            writer.writerow([n, i + 1, mode, cache, phase, target, *record])
                            f.flush()


if __name__ == "__main__":
    main(*(Path(p).resolve() for p in sys.argv[1:]))
