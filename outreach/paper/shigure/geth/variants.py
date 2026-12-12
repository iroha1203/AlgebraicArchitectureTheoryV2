"""Create isolated Geth source copies for every subset of the three sites."""
import argparse
from pathlib import Path
from shutil import copytree

BEACON = "consensus/beacon/consensus.go"
PROCESS = "core/state_processor.go"
SITES = ("S", "C", "G", "V", "GV", "CG", "CV", "CGV")


def insert(source, anchor, extra):
    if source.count(anchor) != 1:
        raise ValueError(f"unexpected source at {anchor!r}")
    return source.replace(anchor, extra + anchor)


def marker(label, db):
    return (f'\tprintln("POINT", "{label}", '
            f'{db}.GetBalance(common.Address{{0xaa}}).String(), '
            f'{db}.GetBalance(common.Address{{0xbb}}).String())\n')


def sources(base, sites, trace=False):
    beacon = (base / BEACON).read_text()
    process = (base / PROCESS).read_text()
    start = beacon.index("\t// Withdrawals processing.")
    end = beacon.index("\t// The block reward", start)
    loop = beacon[start:end]
    if loop.count("state.AddBalance(") != 1:
        raise ValueError("unexpected credit implementation")
    entry = marker("entry", "state") if trace else ""
    final = marker("final", "state") if trace else ""
    beacon = beacon[:start] + entry + (loop if "C" in sites else "") + final + beacon[end:]
    beacon = insert(beacon, "\tbeacon.Finalize(chain, header, state, txs, uncles, withdrawals)",
                    (marker("G", "state") if trace else "") + (loop if "G" in sites else ""))
    process = insert(process, "\tp.engine.Finalize(p.bc, header, statedb,",
                     (marker("V", "statedb") if trace else "") +
                     (loop.replace("state.AddBalance(", "statedb.AddBalance(") if "V" in sites else ""))
    return {BEACON: beacon, PROCESS: process}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="temporary directory containing pristine H")
    args = parser.parse_args()
    for sites in SITES:
        base = args.work / "H"
        path = args.work / sites
        copytree(base, path)
        for name, source in sources(base, sites).items():
            (path / name).write_text(source)
