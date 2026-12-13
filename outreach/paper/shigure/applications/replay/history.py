"""Check Theorem 10.10 on pairs of three-item histories. Run with Python >= 3.11."""

import csv
import sys
from collections import defaultdict, deque
from itertools import combinations, combinations_with_replacement, product


def counts(version):
    # Each octal digit is one item with switches C=1, G=2, V=4.
    masks = [int(c) for c in f"{version:03o}"]
    return tuple((m & 1) + bool(m & route) for route in (2, 4) for m in masks)


VERSIONS = range(8**3)
COUNTS = [counts(x) for x in VERSIONS]
DOUBLE = [sum(1 << i for i, c in enumerate(row) if c == 2) for row in COUNTS]


def distinguish(amounts, width):
    """Independent reachability check with no bound on the length of the histories.

    A pair is reachable only if both histories read identically and their unions
    of double credits so far are equal. Stop at the first unequal union.
    """
    readings = [
        (sum(a * c for a, c in zip(amounts, row[:3], strict=True)),
         sum(a * c for a, c in zip(amounts, row[3:], strict=True)))
        for row in COUNTS
    ]
    successors = [defaultdict(list) for _ in VERSIONS]
    flips = [d for d in VERSIONS if d.bit_count() <= width]
    for p in VERSIONS:
        for d in flips:
            successors[p][readings[p ^ d]].append(p ^ d)

    start = (0o111, 0o111, 0)
    todo = deque([start])
    previous = {start: None}
    while todo:
        state = todo.popleft()
        left, right, flags = state
        for reading, options in successors[left].items():
            for x in options:
                for y in successors[right].get(reading, ()):
                    if (flags | DOUBLE[x]) != (flags | DOUBLE[y]):
                        pair = [(x, y)]
                        while state is not None:
                            pair.append(state[:2])
                            state = previous[state]
                        return tuple(
                            " ".join(f"{v:03o}" for v in path)
                            for path in zip(*reversed(pair), strict=True)
                        )
                    candidate = (x, y, flags | DOUBLE[x])
                    if candidate not in previous:
                        previous[candidate] = state
                        todo.append(candidate)
    return None


def relation(amounts, width):
    for b in product(range(-2, 3), repeat=len(amounts)):
        if 0 < sum(map(abs, b)) <= 2 * width:
            if not sum(x * y for x, y in zip(amounts, b, strict=True)):
                return b
    return None


def replay(path, amounts, width):
    """Decode a printed witness independently, item by item."""
    steps = path.split()
    assert steps[0] == "111"
    readings, events = [], set()
    previous = steps[0]
    for version in steps:
        assert (int(previous, 8) ^ int(version, 8)).bit_count() <= width
        previous = version
        pair = [0, 0]
        for i, (value, digit) in enumerate(zip(amounts, version, strict=True)):
            for route, mask in enumerate((3, 5)):
                multiplicity = (int(digit) & mask).bit_count()
                pair[route] += multiplicity * value
                if multiplicity == 2:
                    events.add((i, route))
        readings.append(pair)
    return readings, events


def check_construction(n, p):
    assert n < p <= 2 * n and all(p % i for i in range(2, p))
    amounts = [3 * (2 * p * i + i * i % p) + 1 for i in range(n)]
    # A relation with <= 4 terms must have 1 vs 1, 2 vs 2, 1 vs 2 or 1 vs 3.
    sums = [sum(pair) for pair in combinations_with_replacement(amounts, 2)]
    assert len(sums) == len(set(sums))
    singles = set(amounts)
    assert len(singles) == n and singles.isdisjoint(sums)
    assert singles.isdisjoint(sum(t) for t in combinations_with_replacement(amounts, 3))
    return sum(amounts)


def main():
    # Equal amounts already fail for width 1. Order items by increasing amount.
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["width", "a1", "a2", "a3", "total", "sufficient", "relation", "left", "right"])
    for width, cap, size, best in [
        (1, 6, 1, (1, 2, 3)), (2, 12, 23, (1, 3, 8)), (3, 13, 31, (1, 3, 9))
    ]:
        candidates = [a for a in combinations(range(1, cap + 1), 3) if sum(a) <= cap]
        assert len(candidates) == size
        feasible = []
        for a in candidates:
            witness = distinguish(a, width)
            b = relation(a, width)
            assert (witness is None) == (b is None), (width, a, witness, b)
            if witness:
                left, right = (replay(path, a, width) for path in witness)
                assert left[0] == right[0] and left[1] != right[1]
            else:
                feasible.append(a)
            out.writerow([width, *a, sum(a), int(not b), " ".join(map(str, b or ())),
                          *(witness or ("", ""))])
        assert feasible == [best], feasible
    assert check_construction(16, 17) == 12661


if __name__ == "__main__":
    main()
