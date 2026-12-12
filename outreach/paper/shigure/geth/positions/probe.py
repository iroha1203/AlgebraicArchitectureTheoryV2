"""Run controlled Geth fixtures. Mask codes 1=C, 2=G, 4=V. No network."""
import csv
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
out = ROOT / "data"
out.mkdir(exist_ok=True)
GWEI = 10**9
def save(name, rows):
    with (out/name).open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=rows[0], lineterminator="\n")
        w.writeheader()
        w.writerows(rows)

def read(name):
    with (out/name).open() as f:
        return list(csv.DictReader(f))

def setups():
    two = [str(i) + str(j) for i in range(8) for j in range(8)]
    many = [str(i)*16 for i in range(8)]
    for i in range(64):
        seed = hashlib.sha256(f"shigure-position-{i}".encode()).digest()
        many.append("".join(str(v%8) for v in seed[:16]))
    assert len(set(many)) == 72
    return two+many

def execute(binary, jobs, name):
    assert len(jobs)==len(set(jobs))
    command = [str(binary.resolve()), "-test.run", "^TestPosition$", "-test.v", "-test.timeout=180s"]
    env = dict(os.environ, GOMAXPROCS="2", PROBE=" ".join(":".join(job) for job in jobs))
    log = out / f"{name}.log"
    with log.open("w") as fd:
        subprocess.run(command, env=env, stdout=fd, stderr=subprocess.STDOUT, check=True, timeout=190)
    rows = {}
    for line in log.read_text().splitlines():
        if line.startswith("ROW "):
            _, key, ts, gas, used, ga, gb, va, vb, rg, rv, wr = line.split()
            assert key not in rows and ts=="11" and gas==used and wr.startswith("0x")
            rows[key] = dict(key=key, gas=gas, ga=ga, gb=gb, va=va, vb=vb, rg=rg, rv=rv, wr=wr)
    assert set(rows)=={label for label, _, _ in jobs} and len(jobs)==len(rows)
    save(name+".csv", list(rows.values()))
    return rows

def probe(binary):
    # Opaque identifiers only. The predictor receives neither the key nor this key table.
    ids = list(enumerate(setups()))
    jobs, observations, labels = [], [], []
    for index, mask in ids:
        n=len(mask)
        tag=hashlib.sha256(f"row-{index}".encode()).hexdigest()[:12]
        labels.append(dict(tag=tag,mask=mask))
        for base in ([1,2,3,6,7] if n==2 else [3,7]):
            jobs.append((tag+'b'+str(base),mask,str(base)))
    raw=execute(binary, jobs, "probe")
    for label, mask, base in jobs:
        r=raw[label]
        assert r["gas"]=="0" and r["gb"]==r["vb"]=="11"
        g,v=[divmod(int(r[k])-7,GWEI) for k in ["ga","va"]]
        assert g[1]==v[1]==0 and min(g[0],v[0])>=0
        observations.append(dict(tag=label[:-2],n=len(mask),base=base,g=g[0],v=v[0]))
    save("hidden.csv", labels)
    save("observed.csv", observations)
    print(len(raw), "Geth calibration blocks")

if __name__=="__main__":
    probe(Path(sys.argv[1]))
