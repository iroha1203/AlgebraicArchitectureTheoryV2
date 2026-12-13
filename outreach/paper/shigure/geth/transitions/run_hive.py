"""Run the pinned Hive generation and balance functions in a clean Geth H copy."""
import csv
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys

HIVE = "e2595c839552ef340940f82de36096e6f36225f9"
SOURCE = "simulators/ethereum/engine/suites/withdrawals/tests.go"
root, hive, work = map(lambda arg: Path(arg).resolve(), sys.argv[1:])
src = subprocess.check_output(["git", "-C", hive, "show", f"{HIVE}:{SOURCE}"])
if hashlib.sha256(src).hexdigest() != "675a0e3aabf7d17cb54eab77c951a8484c2b7c7604d557dcc68aa8ab36f67ba7":
    raise ValueError("wrong Hive source")
src = src.decode()


def section(start, stop):
    return src[src.index(start):src.index(stop)]


shutil.copytree(root / "H", work)
test = Path(__file__).with_name("hive_test.go").read_text()
test += section("func WeiAmount(", "// Get a list of all addresses")
# Only the embedded simulator-specific test metadata is removed.
test += section("type WithdrawalsBaseSpec struct", "// Get the per-block timestamp").replace("\ttest.Spec\n", "")
test += section("func (ws *WithdrawalsBaseSpec) GetWithdrawableAccountCount()",
                "func (ws *WithdrawalsBaseSpec) GetTransactionCountPerPayload()")
(work / "eth/catalyst/shigure_hive_test.go").write_text(test)
out = subprocess.run(["go", "test", "-v", "-count=1", "-timeout", "90s",
                      "-run", "^TestShigureHive$", "./eth/catalyst"],
                     cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
(work / "hive.log").write_text(out.stdout)
out.check_returncode()
rows = [line.split()[1:] for line in out.stdout.splitlines() if line.startswith("EXT ")]
assert len(rows) == 10 and len(set(tuple(row[:2]) for row in rows)) == 10
assert all(row[1:] == other[1:] for row, other in zip(rows[:5], rows[5:], strict=True))
reasons = [line for line in out.stdout.splitlines() if line.startswith("REASON ")]
assert len(reasons) == 2 and all("invalid withdrawalsHash:" in reason for reason in reasons)
(work / "hive-reasons.txt").write_text("\n".join(reasons) + "\n")
with (work / "hive.csv").open("w", newline="") as file:
    table = csv.writer(file, lineterminator="\n")
    table.writerow("path case items ForkchoiceUpdatedV2 NewPayloadV2 expected_a expected_b measured_a measured_b".split())
    table.writerows(rows)
