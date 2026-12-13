"""Collect Geth traces in an isolated copy, using the pilot variant generator."""

import csv
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from variants import sources


def measure(base, out):
    out.mkdir()
    with (out / "traces.csv").open("w", newline="") as f, (out / "holdout.csv").open("w", newline="") as g:
        writer = csv.writer(f, lineterminator="\n")
        holdout = csv.writer(g, lineterminator="\n")
        for stream in (writer, holdout):
            stream.writerow(["version", "word", "wei"])
        for name in ("S", "C", "GV"):
            copy = out / name
            shutil.copytree(base, copy)
            for path, code in sources(base, name).items():
                (copy / path).write_text(code)
            shutil.copy(HERE / "trace_test.go", copy / "core")
            log = out / (name + ".log")
            with log.open("w") as stream:
                subprocess.run(
                    ["go", "test", "-count=1", "-timeout=60s", "-v",
                     "-run", "^TestShigureTrace$", "./core"],
                    cwd=copy, stdout=stream, stderr=subprocess.STDOUT, timeout=180, check=True,
                )
            for line in log.read_text().splitlines():
                if line.startswith("ROW "):
                    _, word, balance = line.split()
                    (holdout if len(word) == 4 else writer).writerow([name, word, balance])


if __name__ == "__main__":
    measure(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]).resolve())
