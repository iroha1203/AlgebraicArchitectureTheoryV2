"""Recreate each experiment in an empty directory and retain the CLI inputs and results."""

import csv
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data"


class Study:
    def __init__(self, executable, output):
        self.exe = executable
        self.root = output
        self.results = []

    def call(self, folder, label, *args):
        p = subprocess.run(
            [self.exe, *args], check=False, cwd=folder, timeout=60, capture_output=True
        )
        path = folder / (label + ".json")
        path.write_bytes(p.stdout)
        if not p.stdout:
            raise RuntimeError((path, p.stderr))
        r = json.loads(p.stdout)
        assert r["semantics"] == "archsig/0.6.0" and r["exit_code"] == p.returncode, (
            path
        )
        assert r["verdict"] in ("established", "refuted"), (path, r["summary"])
        if "--check-fibers" in args:
            if r["verdict"] == "refuted":
                assert any(
                    f["code"] == "fiber_separation_counterexample"
                    for f in r["findings"]
                )
            else:
                assert not r["proof_scope"]["vacuously_true_empty_fiber"]
        self.results.append(
            [str(path.relative_to(self.root)), " ".join(args), r["verdict"]]
        )
        return r

    def compare(self, actual, name):
        with actual.open(newline="") as a, (DATA / name).open(newline="") as b:
            assert list(csv.reader(a)) == list(csv.reader(b)), name


def replay(exe, root):
    from audio import render
    from motion import carousel, hinge, twins
    from observations import box, cards, clocks, dials
    from repairs import bells, diagnosis, flags, mixers, shadows

    study = Study(exe, root)
    print("ArchSig SHA256", hashlib.sha256(exe.read_bytes()).hexdigest())
    for experiment in (
        cards,
        dials,
        clocks,
        box,
        shadows,
        bells,
        flags,
        mixers,
        diagnosis,
        hinge,
        twins,
        carousel,
    ):
        folder = root / experiment.__name__
        if (HERE / folder.name).is_dir():
            shutil.copytree(HERE / folder.name, folder)
        else:
            folder.mkdir()
        experiment(study, folder)
        print("checked", folder.name, flush=True)
    render(root / "mixers")
    with (root / "results.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["response", "arguments", "verdict"])
        writer.writerows(study.results)
    assert (root / "results.csv").read_bytes() == (DATA / "results.csv").read_bytes()
    print(len(study.results), "CLI results match")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) not in (2, 3):
        raise SystemExit("python3 run.py ARCHSIG [NEW_DIRECTORY] (assertions required)")
    binary = Path(sys.argv[1]).resolve(strict=True)
    if len(sys.argv) == 3:
        target = Path(sys.argv[2]).resolve()
        target.mkdir()
        replay(binary, target)
    else:
        with TemporaryDirectory() as temp:
            replay(binary, Path(temp))
