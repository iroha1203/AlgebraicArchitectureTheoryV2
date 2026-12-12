"""同じ観測に複数の答えが残る組数を、Geth とリズムで比較する。"""
import csv
from collections import defaultdict
from itertools import product
from pathlib import Path


def compare(samples):
    """各行は (観測値, 必要な判断, 元の状態)。観測値の種類を分母とする。"""
    groups = defaultdict(lambda: (set(), set()))
    for observation, decision, state in samples:
        decisions, states = groups[observation]
        decisions.add(decision)
        states.add(state)
    return (
        len(groups),
        sum(len(decisions) > 1 for decisions, _ in groups.values()),
        sum(len(states) > 1 for _, states in groups.values()),
    )


def geth(base):
    data = Path(__file__).parent / "geth" / "positions" / "data"
    with (data / "outcomes.csv").open() as f:
        states = {r["tag"]: r["before"] for r in csv.DictReader(f) if r["n"] == "2"}
    with (data / "observed.csv").open() as f:
        rows = [r for r in csv.DictReader(f) if r["n"] == "2" and int(r["base"]) == base]
    assert len(rows) == len(states) == len({r["tag"] for r in rows}) == 64
    assert set(states.values()) == {a + b for a, b in product("01234567", repeat=2)}

    def edit(code):
        # 観測に基づく予測表とは独立に、元の配置から C と GV への変更数を比較する。
        p = int(code)
        target = min((1, 6), key=lambda t: (p ^ t).bit_count())
        return tuple(int(bool(target & bit)) - int(bool(p & bit)) for bit in (1, 2, 4))

    for r in rows:
        state = states[r["tag"]]
        yield (int(r["g"]), int(r["v"])), tuple(map(edit, state)), state


def rhythm(offset):
    def count(x, *lags):
        return sum(all(x[(i + j) % 8] for j in lags) for i in range(8))

    def pairs(x):
        return tuple(count(x, 0, d) for d in range(8))

    original = pairs(tuple(map(int, "11100100")))
    for x in product((0, 1), repeat=8):
        if pairs(x) == original:
            yield count(x, 0, 1, offset), count(x, 0, 1, 2) > 0, x


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("検算には Python の assert が必要です")
    print("対象・条件 / 状態数 / 観測値の種類 / 判断が割れる組 / 元の状態が複数ある組")
    for name, samples, expected in [
        ("Geth 1,2", geth(2), (64, 37, 12, 19)),
        ("Geth 1,3", geth(3), (64, 49, 0, 13)),
        ("リズム d=4", rhythm(4), (16, 1, 1, 1)),
        ("リズム d=3", rhythm(3), (16, 2, 0, 2)),
    ]:
        rows = list(samples)
        result = (len(rows), *compare(rows))
        print(name, *result)
        assert result == expected, (name, result, expected)
