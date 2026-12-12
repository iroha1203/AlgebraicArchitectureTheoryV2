import sys
import json
import os
import subprocess
import statistics
import time
from pathlib import Path
from probe import save, read, out, GWEI
from predict import digits

def prepare(tree):
    src=tree/"core/position_test.go"
    text=src.read_text()
    key='switch mode {'
    assert text.count(key)==1
    text=text.replace(key,'''switch {
            case mode[0]=='k':
                var count, part int
                if _, err:=fmt.Sscanf(mode, "k%dp%d",&count,&part); err!=nil { t.Fatal(err) }
                width:=16/count
                amount=0
                if i/width==part {
                    amount=1
                    for j:=0;j<i%width;j++ { amount*=3 }
                }
''')
    text=text.replace('case "mix", "tx":','case mode=="mix" || mode=="tx":')
    text=text.replace('case "repeat":','case mode=="repeat":').replace('case "cancel":','case mode=="cancel":')
    text=text.replace('fmt.Println("ITEM", tc.name, i, w.Index, w.Address.Hex(), w.Amount)','')
    assert 'fmt.Println("ITEM"' not in text
    src.write_text(text)
    subprocess.run(["gofmt","-w",str(src)],check=True)

def trial(exe,k,masks,expected):
    keys=[(f"{t}p{i}",mask,f"k{k}p{i}") for t,mask in masks.items() for i in range(k)]
    env=dict(os.environ, GOMAXPROCS="2",PROBE=" ".join(":".join(fields) for fields in keys))
    args=[exe,"-test.run","^TestPosition$","-test.timeout=90s"]
    t0=time.perf_counter_ns()
    result=subprocess.run(args,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,check=True,timeout=100)
    elapsed=time.perf_counter_ns()-t0
    rows={}
    for line in result.stdout.decode().splitlines():
        if not line.startswith('ROW '):continue
        _, key, ts, gas, used, ga, gb, va, vb, rg,rv,wr=line.split()
        assert key not in rows and ts=="11" and gas==used=="0" and gb==vb=="11"
        g,gr=divmod(int(ga)-7,GWEI)
        v,vr=divmod(int(va)-7,GWEI)
        assert gr==vr==0
        rows[key]=''.join(str(x+2*y) for x,y in zip(digits(16//k,g,3),digits(16//k,v,3)))
    assert len(rows)==len(keys)
    for t in masks:
        assert ''.join(rows[f"{t}p{i}"] for i in range(k))==expected[t]
    return elapsed, result.stdout

def run(exe):
    masks={r['tag']:r['mask'] for r in read("hidden.csv") if len(r["mask"])==16}
    expected={r['tag']:r['digits'] for r in read("predictions.csv")}
    assert len(masks)==72
    sizes=[1,2,4,8,16]
    for k in sizes:
        elapsed,raw=trial(exe,k,masks,expected)
        (out/f"batch-{k}.log").write_bytes(raw)
    rows=[]
    for i in range(10):
        order=sizes[i%5:]+sizes[:i%5]
        if i>=5: order.reverse()
        for k in order:
            ns,raw=trial(exe,k,masks,expected)
            assert raw.splitlines()[:-1]==(out/f"batch-{k}.log").read_bytes().splitlines()[:-1]
            rows.append(dict(run=i,order=order.index(k),k=k,total_blocks=k*len(masks),
                             peak_gwei=(3**(16//k)-1)//2,ns=ns))
        print("round",i,flush=True)
        save("timings.csv",rows)
    for k in sizes:
        durations=[r["ns"]/1e6 for r in rows if r["k"]==k]
        print(k,min(durations),statistics.median(durations),max(durations))

if __name__=="__main__":
    if sys.argv[1]=="prepare": prepare(Path(sys.argv[2]).resolve())
    else: run(Path(sys.argv[1]).resolve())
