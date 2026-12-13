"""Join binary predictions to Geth endpoints, collapsing repeated profiles."""
import csv
from pathlib import Path

HERE = Path(__file__).resolve().parent


def compare():
    with (HERE.parent / "transitions/data/reach.csv").open() as f:
        actual = {}
        for row in csv.DictReader(f):
            key = row["start"], row["allowed"], row["target"], int(row["gwei"]) * 10**9
            assert key not in actual, key
            actual[key] = set(filter(None, row["endpoints"].split("|")))
            assert int(row["measured"]) == bool(actual[key]), key
    assert len(actual) == 64
    matched = set()
    with (HERE / "comparisons.csv").open() as f:
        for row in csv.DictReader(f):
            mask = row["mask"].replace("-", "S")
            target = "".join(str(1 + int(row[k])) for k in ("r", "s"))
            key = row["design"], mask, target, int(row["d"])
            if key in actual:
                prediction = set(filter(None, row["binary"].replace("-", "S").split("|")))
                assert prediction == actual[key], (key, prediction, actual[key])
                matched.add(key)
    assert actual.keys() - matched == {k for k in actual if k[2:] == ("21", 0)}
    print(f"{len(matched)} matching sets of endpoints, {len(actual) - len(matched)} outside profiles")


if __name__ == "__main__":
    compare()
