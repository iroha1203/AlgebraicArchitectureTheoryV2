"""Reveal placement after prediction, apply signed toggles, and rerun both paths."""
from collections import defaultdict, Counter
from pathlib import Path
from itertools import product
import hashlib
import json
import sys
from probe import execute, save, read, out

def delta(p,q):
    return "".join("0" if (p&k)==(q&k) else "+" if q&k else "-" for k in (1,2,4))

def distance(s):
    return len(s)-s.count("0")

def apply(p, edit):
    # Enforce binary preconditions, then compare to the entire concrete solution set.
    values=[int(bool(p&k))+{"0":0,"+":1,"-":-1}[e] for k,e in zip([1,2,4],edit)]
    assert len(edit)==3 and set(values)<={0,1}
    q=sum(x*k for x,k in zip(values,[1,2,4]))
    valid=[v for v in range(8) if int(bool(v&1))+int(bool(v&2))==1
                                and int(bool(v&1))+int(bool(v&4))==1]
    assert valid==[1,6]
    assert q in valid and edit==delta(p,q)
    assert all(distance(edit)<distance(delta(p,v)) for v in valid if q!=v)
    return str(q)

def compare(control, changed):
    return all(control[k]==changed[k] for k in ["gas","ga","gb","va","vb","rg","rv","wr"])

def run(original, injected):
    assert hashlib.sha256((out/"predictions.csv").read_bytes()).hexdigest()==(out/"predictions.sha256").read_text().split()[0]
    labels={r["tag"]:r["mask"] for r in read("hidden.csv")}
    pred={r["tag"]:r["edits"].split() for r in read("predictions.csv")}
    assert set(labels)==set(pred) and len(pred)==136
    targets={}
    for tag,mask in labels.items():
        targets[tag]="".join(apply(int(p),e) for p,e in zip(mask,pred[tag],strict=True))
    observations=read("observed.csv")
    # Check the forward model on every executed probe independently of the inversion.
    for r in observations:
        mask=labels[r["tag"]]
        for field,k in [("g",2),("v",4)]:
            expected=sum((bool(int(p)&1)+bool(int(p)&k))*int(r["base"])**j
                         for j,p in enumerate(mask))
            assert int(r[field])==expected
    modes=["mix","tx","repeat","cancel"]
    references=execute(original, [(str(n)+m,"1"*n,m) for n in (2,16) for m in modes],"original")
    for row in references.values():
        assert row["rg"]==row["rv"] and row["ga"]==row["va"] and row["gb"]==row["vb"]
    emitted={}
    for name,states in [("before",labels),("after",targets)]:
        emitted[name]=execute(injected,[(t+m,p,m) for t,p in states.items() for m in modes],name)
    table=[]
    for t,mask in labels.items():
        n=len(mask)
        row=dict(tag=t,n=n,before=mask,after=targets[t],changes=sum(map(distance,pred[t])))
        for mode in modes:
            ref=references[str(n)+mode]
            before=emitted["before"][t+mode]
            after=emitted["after"][t+mode]
            assert compare(ref,after),(mode,t,ref,after)
            assert before["wr"]==ref["wr"]
            row[mode+"_before"]=int(compare(ref,before))
            row[mode+"_same_root"]=int(before["rg"]==before["rv"])
            row[mode+"_after"]=int(compare(ref,after))
        table.append(row)
    save("outcomes.csv",table)
    summary={}
    for n in (2,16):
        part=[r for r in table if r["n"]==n]
        summary[n]=dict(cases=len(part),edits=sum(r["changes"] for r in part),
            edit_histogram=dict(sorted(Counter(r["changes"] for r in part).items())),
            targets=len(set(r['after'] for r in part)),
            **{m:dict(before=sum(r[m+"_before"] for r in part),
                      after=sum(r[m+"_after"] for r in part),
                      equal_root_wrong=sum(r[m+"_same_root"] and not r[m+"_before"] for r in part))
               for m in modes})
    collisions=[]
    for base in (1,2,3,6,7):
        for readout in ("pair","weighted"):
            fibers=defaultdict(list)
            for r in observations:
                if r["n"]=="2" and int(r["base"])==base:
                    g,v=int(r["g"]),int(r["v"])
                    fibers[(g,v) if readout=="pair" else g+2*v].append(r["tag"])
            split=[f for f in fibers.values() if len({tuple(pred[t]) for t in f})>1]
            assert bool(split)==(base<(3 if readout=="pair" else 7))
            collisions.append(dict(base=base,readout=readout,values=len(fibers),ambiguous=len(split),
                 affected=sum(map(len,split)),example=" ".join(labels[t] for t in split[0]) if split else ""))
    save("collisions.csv",collisions)
    print(json.dumps(summary,indent=2))
    (out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")

if __name__=="__main__":
    run(*map(Path,sys.argv[1:]))
