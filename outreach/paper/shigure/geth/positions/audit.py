"""Recompute without ArchSig or Go, using the published observations and result tables."""
import csv
from collections import defaultdict
from itertools import product
from pathlib import Path
from statistics import median

root = Path(__file__).resolve().parent / "data"

def rows(name):
    with (root / (name + ".csv")).open() as stream:
        return list(csv.DictReader(stream))

def cost(s):
    return len(s) - s.count("0")

def pairs(p):
    c, g, v = (int(bool(int(p) & mask)) for mask in (1, 2, 4))
    return c + g, c + v

def direct(p):
    def difference(target):
        return "".join("0" if not ((int(p) ^ target) & bit) else "+" if target & bit else "-"
                       for bit in (1, 2, 4))
    choices = [difference(target) for target in range(8) if pairs(target) == (1, 1)]
    assert cost(choices[0]) != cost(choices[1])
    return min(choices, key=cost)

def check():
    table = {int(r["y"]): r["delta"] for r in rows("edits")}
    assert len(set(table.values())) == len(table) == 7
    for p in range(8):
        a, b = pairs(p)
        assert table[a + 2*b] == direct(p)
    cases = {r["tag"]: r for r in rows("outcomes")}
    assert len(cases) == 136
    assert {r["before"] for r in cases.values() if r["n"]=="2"} == {
        x + y for x, y in product("01234567", repeat=2)}
    observations = rows("observed")
    assert len(observations) == 464
    for r in observations:
        mask = cases[r["tag"]]["before"]
        assert len(mask) == int(r["n"])
        for index, field in enumerate(("g","v")):
            assert sum(pairs(p)[index] * int(r["base"])**i
                       for i, p in enumerate(mask)) == int(r[field])
    for item in rows("collisions"):
        groups = defaultdict(set)
        for r in observations:
            if r["base"] != item["base"] or r["n"] != "2":
                continue
            a, b = int(r["g"]), int(r["v"])
            key = (a, b) if item["readout"] == "pair" else a + 2*b
            groups[key].add(tuple(map(direct, cases[r["tag"]]["before"])))
        assert len(groups) == int(item["values"])
        assert sum(len(g) > 1 for g in groups.values()) == int(item["ambiguous"])
    for r in cases.values():
        changes = 0
        for before, after in zip(r["before"],r["after"],strict=True):
            assert pairs(after) == (1,1)
            n = (int(before)^int(after)).bit_count()
            assert n == cost(direct(before))
            changes += n
        assert changes == int(r["changes"])
    for n in (2,16):
        which = [r for r in cases.values() if int(r["n"])==n]
        hits = [sum(int(r[key]) for r in which for key in r if key.endswith(suffix))
                for suffix in ["_before","_after"]]
        assert hits == ([28,256] if n==2 else [26,288])
        print("positions, placements, before, after:", n, len(which), *hits)
    for series in ["timings", "replication"]:
        if not (root/(series+".csv")).exists():
            continue
        times = rows(series)
        assert len(times)==50
        t={}
        for k in [1,2,4,8,16]:
            subset = [r for r in times if int(r["k"])==k]
            assert len(subset)==10
            assert all(int(r["total_blocks"])==72*k and int(r["peak_gwei"])==(3**(16//k)-1)//2
                       for r in subset)
            t[k]=median([int(r["ns"]) for r in subset])/1e6
        print(series,"ms", t, "ratio", t[16]/t[1])
    if (root/"after.csv").exists():
        refs={r["key"]:r for r in rows("original")}
        for phase in ["before","after"]:
            actual=rows(phase)
            assert len(actual)==len(set(r['key'] for r in actual))==544
            for r in actual:
                record=cases[r["key"][:12]]
                mode=r["key"][12:]
                ref=refs[record["n"]+mode]
                good=all(v==ref[key] for key,v in r.items() if key!="key")
                assert good==bool(int(record[mode+"_"+phase]))
        print("1,088 block outputs compared to 8 references")
    print("OK")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    check()
