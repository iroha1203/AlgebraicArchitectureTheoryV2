"""Independent finite checks for §§8.3, 8.6 and 9.5. Python 3.11+, stdlib only."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O")


def factors(limit, divisor=1):
    """Products of cyclic groups with successive orders dividing the next."""
    yield ()
    for d in range(max(divisor, 2), limit + 1, divisor):
        for more in factors(limit // d, d):
            yield (d, *more)


def designs(moduli, n):
    """Generate all designs distinguishing fault positions, up to signs and order."""
    group = list(product(*(range(d) for d in moduli)))
    index = {x: i for i, x in enumerate(group)}
    shifts = []
    weights = []
    # Center steps to -1,0,1. Sign reversal and permutation preserve the task.
    # A zero button or two equal up to sign give an invisible fault.
    for a in group:
        opposite = tuple(-x % d for x, d in zip(a, moduli, strict=True))
        if a >= opposite and any(a):
            weights.append(a)
            shifts.append([
                (index[tuple((x + y) % d for x, y, d in zip(point, a, moduli, strict=True))],
                 index[tuple((x - y) % d for x, y, d in zip(point, a, moduli, strict=True))])
                for point in group
            ])

    def search(start, left, readings, chosen):
        if not left:
            yield chosen
            return
        for j in range(start, len(shifts) - left + 1):
            new = {}
            for point, mask in readings.items():
                fault = mask | (1 << left)
                u, v = shifts[j][point]
                if (u in readings or v in readings or new.setdefault(u, fault) != fault
                        or new.setdefault(v, fault) != fault):
                    break
            else:
                yield from search(j + 1, left - 1, readings | new, (*chosen, weights[j]))

    yield from search(0, n, {0: 0}, ())


def equality(moduli, r, design):
    """Check basis and quotient directly, representing a coset by its double."""
    def twice(a):
        return tuple(2 * x % d for x, d in zip(a, moduli, strict=True))

    half = [a for a in design if not any(twice(a))]
    other = [twice(a) for a in design if any(twice(a))]
    assert len(half) == r
    for columns, radix in [(half, 2), (other, 3)]:
        values = {
            tuple(sum(c[i] * x for c, x in zip(columns, vec, strict=True)) % d
                  for i, d in enumerate(moduli))
            for vec in product(range(radix), repeat=len(columns))
        }
        assert len(values) == radix**len(columns)


def clocks():
    for n in range(1, 5):
        for r in range(n + 1):
            target = 2**r * 3 ** (n - r)
            cases = [m for m in factors(target) if sum(d % 2 == 0 for d in m) == r]
            count = 0
            for m in cases:
                for design in designs(m, n):
                    assert prod(m) == target
                    equality(m, r, design)
                    count += 1
            assert count > 0
            print("buttons, rank, groups, minimum, designs", n, r, len(cases), target, count)


def amounts(n, total):
    if n == 1:
        yield (total,)
    else:
        for x in range(total + 1):
            for rest in amounts(n - 1, total - x):
                yield (x, *rest)


def reading(a, row):
    return tuple(sum(w * k for w, k in zip(a, path, strict=True))
                 for path in zip(*row, strict=True))


def adaptive():
    pairs = {(c + g, c + v) for c, g, v in product(range(2), repeat=3)}
    for n, bound in [(2, 1), (3, 1), (4, 3)]:
        families = defaultdict(list)
        for row in product(sorted(pairs), repeat=n):
            families[reading([2**i for i in range(n)], row)].append(row)
        costs = {}
        fixed = None
        witness = None
        for total in range(bound + 1):
            trials = list(amounts(n, total))
            possible = []
            for key, rows in families.items():
                # Each row of count pairs corresponds to a different edit.
                possible.append({a for a in trials
                                 if len({reading(a, row) for row in rows}) == len(rows)})
                if total == bound - 1 and not possible[-1]:
                    witness = key
            common = set.intersection(*possible)
            if common:
                fixed = min(common)
                assert total == bound
            for key, ok in zip(families, possible, strict=True):
                if ok:
                    costs.setdefault(key, total)
        assert fixed and len(costs) == len(families) and max(costs.values()) == bound
        print("items, readings, costs, fixed, witness", n, len(families),
              sorted(Counter(costs.values()).items()), fixed, witness)


def det(rows):
    if not rows:
        return 1
    return sum((-1)**j * v * det([r[:j] + r[j + 1:] for r in rows[1:]])
               for j, v in enumerate(rows[0]))


def integers():
    geth = [[1, 1, 0], [1, 0, 1]]
    minors = [det([[geth[i][j] for j in cols] for i in rows])
              for k in (1, 2) for rows in combinations(range(2), k)
              for cols in combinations(range(3), k)]
    assert set(minors) == {-1, 0, 1}
    mix = [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [-1, 0, 0, 1]]
    assert det(mix) == 2 and det([row[:3] for row in mix[:3]]) == 1
    integral = 0
    for y in product(range(-2, 3), repeat=4):
        nums = []
        for col in range(4):
            nums.append(det([row[:col] + [value] + row[col + 1:]
                             for row, value in zip(mix, y, strict=True)]))
        ok = all(x % 2 == 0 for x in nums)
        assert ok == (sum(y) % 2 == 0)
        integral += ok
    print("Geth minors, mixer integral orders, all orders", minors, integral, 5**4)


if __name__ == "__main__":
    clocks()
    adaptive()
    integers()
