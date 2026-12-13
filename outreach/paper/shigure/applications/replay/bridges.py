"""Finite cross-checks for the paper proofs. No ArchSig, Geth or Lean execution."""

import csv
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")


def reading(weights, state):
    return sum(a * x for a, x in zip(weights, state, strict=True))


def clock_fibers(modulus, weights, states):
    fibers = defaultdict(list)
    for x in states:
        fibers[reading(weights, x) % modulus].append(x)
    return fibers


def faults(x):
    return tuple(i for i, value in enumerate(x) if value != 1)


def clocks():
    checked = 0
    for n in range(1, 4):
        states = list(product(range(3), repeat=n))
        optimum = 2 * 3 ** (n - 1)
        for m in range(2, 3**n + 1):
            winners = 0
            for weights in product(range(m), repeat=n):
                checked += 1
                fibers = clock_fibers(m, weights, states)
                if any(len({len(faults(x)) for x in f}) > 1 for f in fibers.values()):
                    continue
                winners += 1
                assert all(len({faults(x) for x in f}) == 1 for f in fibers.values())
                assert max(map(len, fibers.values())) <= 2
                if m == optimum:
                    h = m // 2
                    assert weights.count(h) == 1
                    for j in range(n - 1):
                        assert (
                            sum(
                                a % 3**j == 0 and a % 3 ** (j + 1) != 0 for a in weights
                            )
                            == 1
                        )
            assert bool(winners) == (m >= (3**n if m % 2 else optimum))
            if m == optimum:
                d = n - 1
                assert winners == factorial(n) * 4**d * 3 ** (d * (d - 1) // 2)
                print("minimum clock: buttons, marks, designs", n, m, winners)
    print("fixed designs checked", checked)


def policies():
    states = list(product(range(3), repeat=3))
    for first, second in [(7, 3), (3, 7)]:
        counts = Counter()
        # A second test must avoid all differences between conflicting answers.
        tests = list(product(range(second), repeat=3))
        separates = {
            d: {b for b in tests if reading(b, d) % second}
            for d in product(range(-2, 3), repeat=3)
        }
        for a in product(range(first), repeat=3):
            local = []
            for group in clock_fibers(first, a, states).values():
                allowed = set(tests)
                positions = set(tests)
                for x, y in combinations(group, 2):
                    d = tuple(i - j for i, j in zip(x, y, strict=True))
                    if faults(x) != faults(y):
                        positions &= separates[d]
                    if len(faults(x)) != len(faults(y)):
                        allowed &= separates[d]
                local.append((len(allowed), len(positions)))
            steps = prod(c for c, _ in local)
            assert prod(p for _, p in local) == 0
            good = first == 7 and sorted(min(i, first - i) for i in a) == [1, 2, 3]
            assert steps == (1152 if good else 0)
            if steps:
                assert sorted(c for c, _ in local) == [2] * 6 + [18]
            counts[steps] += 1
        assert sum(c * t for c, t in counts.items()) == (55296 if first == 7 else 0)
        print("policies per first test", first, second, dict(counts))


def span(vectors):
    space = {0}
    for u in vectors:
        space |= {u ^ x for x in space}
    return space


def moves():
    # All 3 x 4 binary matrices, including redundant rows.
    vectors = range(16)
    for rows in product(vectors, repeat=3):
        kernel = {x for x in vectors if all((x & r).bit_count() % 2 == 0 for r in rows)}
        minimal = {
            x
            for x in kernel
            if x and not any(y and y != x and x & y == y for y in kernel)
        }
        for width in range(5):
            generated = span(u for u in minimal if u.bit_count() <= width)
            reached = {0}
            while True:
                more = {
                    y
                    for y in kernel
                    if any((x ^ y).bit_count() <= width for x in reached)
                }
                if more == reached:
                    break
                reached = more
            assert generated == reached
            # Check all one-bit observations by direct comparison of answers.
            for mask in vectors:
                same = {x for x in kernel if (x & mask).bit_count() % 2 == 0}
                sufficient = all(
                    (x in reached) == (y in reached)
                    for x, y in combinations(kernel, 2)
                    if (mask & (x ^ y)).bit_count() % 2 == 0
                )
                assert sufficient == (same <= generated)
    print("binary matrices x widths", 16**3, 5)


def agreements():
    for a in range(-3, 4):
        x = [a, 1 - a, -a, a, 1 - a, a - 1, a, 1 - a]
        for bit in (1, 2, 4):
            sums = [x[i] + x[i ^ bit] for i in range(8) if not i & bit]
            assert sums == ([0, 1, 1, 0] if bit == 2 else [1, 0, 0, 1])
        assert x[2] + x[5] == -1
    # Four rational mixers. Choose the first source zero to test consistency.
    for outputs in product(range(-2, 3), repeat=4):
        source = 0
        for target in outputs:
            source = target - source
        defect = reading((1, -1, 1, -1), outputs)
        assert source == -defect
        if defect:
            for i in range(4):
                corrected = list(outputs)
                corrected[i] -= (-1) ** i * defect
                value = 0
                for y in corrected:
                    value = y - value
                assert value == 0
        else:
            x = list(outputs)
            for i in range(3):
                x[3] += (-1) ** i * -x[i]
                x[i] = 0
                assert reading((1, -1, 1, -1), x) == 0
            assert not any(x)
    print("photograph samples, mixer orders", 7, 5**4)


def multiply(p, q):
    result = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            result[i + j] += a * b
    return result


def orders():
    # Use y = 2t to keep x = sqrt(1-4t^2)-1 and d = 2x integral.
    x = [0, 0]
    for j in range(2, 13):
        residual = multiply(x, x)[j] + (4 if j == 2 else 0)
        assert residual % 2 == 0
        x.append(-residual // 2)
        d = [2 * a for a in x]
        for side in (
            [1] + x[1:],
            [-1] + [a - b for a, b in zip(x[1:], d[1:], strict=True)],
        ):
            eq = multiply(side, side)
            eq[0] -= 1
            eq[2] += 4
            assert not any(eq[: j + 1])
    for y in product(range(-2, 3), repeat=3):
        power = [1]
        for n in range(1, 13):
            power = multiply(power, [0, 1, *y])
            assert not any(power[:n]) and power[n] == 1
    print("rod coefficients x through order 12", x)


def walks():
    edges = [(i, j) for i, j in combinations(range(8), 2) if (i ^ j).bit_count() == 1]
    cuts = {
        sum(1 << k for k, (i, j) in enumerate(edges) if ((u >> i) ^ (u >> j)) & 1)
        for u in range(256)
    }
    # All edge sets of even degree are parities of closed walks on a connected graph.
    cycles = [
        s
        for s in range(1 << 12)
        if all(
            sum((s >> k) & 1 for k, pair in enumerate(edges) if v in pair) % 2 == 0
            for v in range(8)
        )
    ]
    signatures = {
        tuple((s & c).bit_count() % 2 for c in cycles) for s in range(1 << 12)
    }
    assert len(cuts) == 128 and len(cycles) == len(signatures) == 32
    assert all(not (u & c).bit_count() % 2 for u in cuts for c in cycles)
    print("cube sign patterns, distinct tests", 1 << 12, len(signatures))


def withdrawals():
    for n in range(1, 5):
        # Correct configurations, one bit for each GV choice.
        for amounts in combinations_with_replacement(range(1, 2**n + 1), n):
            if sum(amounts) <= 2**n - 1:
                sums = {reading(amounts, mask) for mask in product(range(2), repeat=n)}
                if len(sums) == 2**n:
                    assert amounts == tuple(2**j for j in range(n))
        weights = tuple(2**j for j in range(n))
        assert (
            len({reading(weights, mask) for mask in product(range(2), repeat=n)})
            == 2**n
        )
        full = (1 << (2 * n)) - 1
        answers = set()
        for mask in range(full + 1):
            # Insert and remove G or V from C at precisely the selected pairs.
            seen = 0
            for i in range(n):
                for route in range(2):
                    j = 2 * i + route
                    g = int(bool(mask & (1 << j)) and route == 0)
                    v = int(bool(mask & (1 << j)) and route == 1)
                    for step in [(1, g, v), (1, 0, 0)]:
                        for path in range(2):
                            if step[0] + step[path + 1] == 2:
                                seen |= 1 << (2 * i + path)
            assert seen == mask
            answers.add(
                tuple((seen | (full ^ (1 << j))).bit_count() for j in range(2 * n))
            )
        assert len(answers) == 4**n
        print("history states", n, len(answers))
    for n in range(1, 4):
        for weights in product(range(1, n + 1), repeat=n):
            unique = len(set(weights)) == n
            for switches in product(range(2), repeat=3 * n):
                pairs = [(0, 0)]
                for j, value in enumerate(switches):
                    amount = (1 - 2 * value) * weights[j // 3]
                    pairs.append(((j % 3 != 2) * amount, (j % 3 != 1) * amount))
                if unique:
                    assert len(set(pairs)) == 1 + 3 * n
                elif all(switches[j] == int(j % 3 == 0) for j in range(3 * n)):
                    assert len(set(pairs)) < 1 + 3 * n
        best = (3**n - 1) // 2
        valid = []
        for weights in combinations_with_replacement(range(1, best + 1), n):
            if sum(weights) > best:
                continue
            fibers = defaultdict(set)
            for x in product(range(3), repeat=n):
                fibers[reading(weights, x)].add(tuple(v == 2 for v in x))
            if all(len(f) == 1 for f in fibers.values()):
                valid.append(weights)
        assert valid == [tuple(3**j for j in range(n))]
        print("unrestricted optimal amounts", valid[0])


def archived_pairs():
    """Regroup archived two-item measurements. Edges are constructed, not measured."""
    folder = Path(__file__).resolve().parents[2] / "geth" / "positions" / "data"

    def read(name):
        with (folder / name).open(encoding="utf-8", newline="") as stream:
            return [row for row in csv.DictReader(stream) if row["n"] == "2"]

    masks = {row["tag"]: tuple(map(int, row["before"])) for row in read("outcomes.csv")}
    assert len(masks) == 64 and set(masks.values()) == set(product(range(8), repeat=2))
    measured = read("observed.csv")
    assert len(measured) == 320

    # probe.py uses 1, 2, 4 for C, G, V.
    def double_flags(mask):
        return tuple(bool(x & 1 and x & route) for x in mask for route in (2, 4))

    for base in (1, 2, 3, 6, 7):
        values = {
            masks[r["tag"]]: (int(r["g"]), int(r["v"]))
            for r in measured
            if int(r["base"]) == base
        }
        assert len(values) == 64
        bounded, free = defaultdict(set), defaultdict(set)
        for dst, pair in values.items():
            free[pair].add(double_flags(dst))
            for src, previous in values.items():
                if sum((x ^ y).bit_count() for x, y in zip(src, dst, strict=True)) <= 1:
                    delta = tuple(x - y for x, y in zip(pair, previous, strict=True))
                    bounded[src, delta].add(dst)
        assert sum(map(len, bounded.values())) == 448
        conflicts = sum(
            len({double_flags(x) for x in group}) > 1 for group in bounded.values()
        )
        count = (
            len(bounded),
            sum(len(g) > 1 for g in bounded.values()),
            conflicts,
            len(free),
            sum(len(g) > 1 for g in free.values()),
        )
        assert count == {1: (352, 96, 78, 19, 10), 2: (448, 0, 0, 37, 12)}.get(
            base, (448, 0, 0, 49, 0)
        )
        print("archived pairs", base, *count)


if __name__ == "__main__":
    clocks()
    policies()
    moves()
    agreements()
    orders()
    walks()
    withdrawals()
    archived_pairs()
