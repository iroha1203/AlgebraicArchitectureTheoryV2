"""Check the EIP-4895 pilot's predictions without executing Geth or ArchSig."""

import argparse
import itertools
import json
from pathlib import Path


def credits(withdrawals):
    """Expected wei per recipient after transactions, for the supplied Gwei list."""
    result = {}
    for w in withdrawals:
        address = w["address"].lower().removeprefix("0x")
        amount = int(w["amount"], 0)
        if not 0 < amount < 2**64:
            raise ValueError("outside the study's positive uint64 amount domain")
        result[address] = result.get(address, 0) + 10**9 * amount
    return result


def check_fixture(directory):
    def read(name):
        return json.loads((directory / (name + ".json")).read_text())

    if read("txs") != []:
        raise ValueError("fixture 26 must have no transactions")
    delta = credits(read("env")["withdrawals"])
    if list(delta.values()) != [42_000_000_000]:
        raise ValueError("unexpected fixture 26 withdrawal total")
    address, = delta
    before = int(read("alloc")[address]["balance"], 0)
    after = int(read("exp")["alloc"]["0x" + address]["balance"], 0)
    if before + delta[address] != after:
        raise ValueError("fixture 26 expected balance disagrees with EIP-4895")
    return delta


def predict_scopes():
    # Evaluate all binary code placements for a nonzero withdrawal.
    # A permission set can leave an allowed site unused.
    sites = "CGV"
    subsets = [frozenset(s) for n in range(4) for s in itertools.combinations(sites, n)]
    solutions = []
    for selected in subsets:
        c, g, v = (int(site in selected) for site in sites)
        if c + g == 1 and c + v == 1:
            solutions.append(selected)
    rows = {}
    for allowed in subsets:
        rows["".join(sorted(allowed)) or "-"] = [
            "".join(sorted(s)) for s in solutions if s <= allowed
        ]
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture26", type=Path, help="Geth cmd/evm/testdata/26 directory")
    args = parser.parse_args()
    print(json.dumps({
        "fixture26_delta_wei": check_fixture(args.fixture26),
        "binary_placements_by_permission": predict_scopes(),
    }, indent=2))
