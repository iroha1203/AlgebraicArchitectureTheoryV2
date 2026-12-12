"""Prepare isolated copies. Never mutate the input checkout."""
from pathlib import Path
from shutil import copytree
import sys
from variants import sources, BEACON, PROCESS

base = Path(sys.argv[1]).resolve()
root = Path(sys.argv[2]).resolve()
generated = sources(base, 'CGV')
for name, flags in [(BEACON, [1, 2]), (PROCESS, [4])]:
    loop = 'for _, w := range withdrawals {'
    assert generated[name].count(loop) == len(flags)
    for flag in flags:
        generated[name] = generated[name].replace(loop, 'for pos, w := range withdrawals {\n'
            f'\t\tif types.ProbeMask[pos] & {flag} == 0 {{ continue }}', 1)


test=Path(__file__).with_name("position_test.go").read_text()
for name in ["control", "switches"]:
    tree = root/name
    copytree(base, tree)
    if name=="switches":
        for path, content in generated.items():
            (tree/path).write_text(content)
        (tree/"core/types/position_probe.go").write_text("package types\n\nvar ProbeMask [16]byte\n")
        code=test
    else:
        code=test.replace("types.ProbeMask[i] = bit - '0'", "_ = i")
        assert "ProbeMask" not in code
    (tree/"core/position_test.go").write_text(code)
