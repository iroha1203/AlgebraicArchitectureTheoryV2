"""Run paired tests with and without balance reads, using disposable copies."""
import subprocess
import sys
from pathlib import Path
from shutil import copyfile, copytree

from variants import SITES, sources

work = Path(sys.argv[1]).resolve()
for sites in SITES:
    folder = work / "probe" / sites
    copytree(work / "H", folder)
    copyfile(Path(__file__).with_name("probe_test.go"), folder / "core/probe_test.go")
    runs = []
    for trace in (False, True):
        for file, data in sources(work / "H", sites, trace).items():
            (folder / file).write_text(data)
        log = work / (sites + (".trace.log" if trace else ".plain.log"))
        with log.open("w") as output:
            subprocess.run(["go", "test", "-count=1", "-timeout", "60s", "-v",
                            "-run", "^TestShigurePilot$", "./core"], cwd=folder,
                           stdout=output, stderr=subprocess.STDOUT, timeout=180, check=True)
        lines = log.read_text().splitlines()
        rows = [line for line in lines if line.startswith("ROW ")]
        if len(rows) != 7 or sum(line.startswith("POINT ") for line in lines) != 42 * trace:
            raise ValueError(log)
        runs.append(rows)
    if runs[0] != runs[1]:
        raise ValueError(f"instrumentation changed outputs for {sites}")
    print(sites, len(rows), "paired", flush=True)
