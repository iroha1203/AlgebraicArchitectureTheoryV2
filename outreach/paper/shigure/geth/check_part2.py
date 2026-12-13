"""Check the paper's additional comparisons using the released tables only."""
from collections import Counter
import csv
from itertools import product
from statistics import median

from analyze import CASES, HERE, SITES, require


def read(path):
    with (HERE / path).open() as f:
        return list(csv.DictReader(f))


def balances():
    rows = read("results/balances.csv")
    data = {(r["variant"], r["case"], r["recipient"]): r for r in rows}
    require(len(rows) == len(data) == 112, len(data))
    for name, case, to in product(SITES, CASES, "ab"):
        r = data[name, case, to]
        b = int(r["initial"])
        d = CASES[case]["ab".index(to)] * 10**9
        require(int(r["gwei"])*10**9 == d and int(r["expected"]) == b+d, r)
        for edge in "gv":
            x, y = int(r["entry_"+edge]), int(r["final_"+edge])
            require(x-b == (edge.upper() in name)*d and y-x == ("C" in name)*d, r)
        if case == "split":
            other = data[name, "reverse", to]
            for key in ["gwei", "initial", "entry_g", "entry_v", "final_g", "final_v"]:
                require(r[key] == other[key], (name, to, key))
            require(r["withdrawals_root"] != other["withdrawals_root"], name)
    print("112 rows, 448 interval residuals zero, 16 recipient pairs, 8 root changes")
    samples = [data[name, "single", "a"] for name in SITES]
    fields = ["c", "entry_g", "entry_v", "final_g", "final_v"]
    attrs = [dict(r, c=int("C" in r["variant"])) for r in samples]
    sufficient = []
    for pick in product(range(2), repeat=len(fields)):
        mask = {k for k, bit in zip(fields, pick) if bit}
        values = {}
        for r in attrs:
            obs = tuple(r[k] for k in sorted(mask))
            ok = r["final_g"] == r["expected"] == r["final_v"]
            if values.setdefault(obs, ok) != ok:
                break
        else:
            sufficient.append(mask)
    minimal = [sorted(m) for m in sufficient if not any(n < m for n in sufficient)]
    print("minimal readouts", minimal)
    require({tuple(m) for m in minimal} == {
        ("final_g", "final_v"), ("c", "entry_g", "entry_v"),
        ("c", "entry_v", "final_g"), ("c", "entry_g", "final_v"),
        ("entry_g", "entry_v", "final_g"), ("entry_g", "entry_v", "final_v")
    }, minimal)


def outcomes():
    rows = read("positions/data/outcomes.csv")
    example = "ac7b6a5620ee"
    require([r["tag"] for r in rows if r["n"] == "16" and r["repeat_same_root"] == "1"
             and r["mix_same_root"] == "0"] == [example], example)
    for n in (2, 16):
        part = [r for r in rows if int(r["n"]) == n]
        require(len({r["before"] for r in part}) == len(part) == {2: 64, 16: 72}[n], n)
        print(n, Counter(int(r["changes"]) for r in part))
        for mode in ("mix", "tx", "repeat", "cancel"):
            wrong = 0
            for r in part:
                wrong += int(r[mode+"_same_root"]) * (1-int(r[mode+"_before"]))
                require(r[mode+"_after"] == "1", r)
                if r["tag"] != example:
                    continue
                inc = [0, 0]
                groups = [[0]*4 for _ in range(2)]
                for i, p in enumerate(map(int, r["before"])):
                    a = {"mix": 17+i*i+2*i, "tx": 17+i*i+2*i,
                         "repeat": 8+i%4, "cancel": 37*int(i == 0)}[mode]
                    for j, flag in enumerate((2, 4)):
                        excess = (p & 1) + int(bool(p & flag)) - 1
                        inc[j] += a * excess
                        groups[j][i % 4] += excess
                print("example", mode, "predicted excess", inc)
                if mode == "repeat":
                    print("excess counts by amount", groups)
            print(mode, "matches", sum(int(r[mode+"_before"]) for r in part),
                  "equal roots but wrong", wrong)


def timings():
    for file in ("timings", "replication"):
        rows = read("positions/data/"+file+".csv")
        for k in (1, 2, 4, 8, 16):
            sample = [r for r in rows if int(r["k"]) == k]
            require(len(sample) == 10 and all(int(r["peak_gwei"]) == (3**(16//k)-1)//2
                                               for r in sample), sample)
            ms = [int(r["ns"])/10**6 for r in sample]
            print(file, k, *(f"{x:.2f}" for x in (min(ms), median(ms), max(ms))))


if __name__ == "__main__":
    balances()
    outcomes()
    timings()
