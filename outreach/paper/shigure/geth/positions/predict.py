"""Only normalized external measurements enter solve or lookup. No placement key."""
from itertools import product
from pathlib import Path
import hashlib
import json
import subprocess
import sys
from probe import ROOT, out, read, save

def digits(n, amount, radix):
    result=[]
    for _ in range(n):
        amount, digit=divmod(amount,radix)
        result.append(digit)
    assert amount==0
    return result

def solve(exe, observed_digits):
    # Neutral signature inputs are measurements of the test tool's initial edit buffer.
    assert observed_digits==set(range(7))
    lines = ["archmap Run using Probe {", "  origin t observed via runtime_observation;"]
    with (ROOT/"observations.csv").open("w") as f:
        for i in sorted(observed_digits):
            f.write(f"{i},Keep,Keep,Keep\n")
            lines.extend([f'  snapshot s{i} by t {{',
                f'    subject sample: Trace @ "observations.csv:{i+1}-{i+1}" {{',
                f'      y = {i}; c = Edit.Keep; g = Edit.Keep; v = Edit.Keep;',
                '    }','  }'])
    (ROOT/"probe.archmap").write_text("\n".join(lines+["}",""]))

    def query(file,*args, required=True):
        run=subprocess.run([exe,*args],cwd=ROOT,capture_output=True,timeout=15)
        obj=json.loads(run.stdout)
        (out/file).write_bytes(run.stdout)
        assert obj['semantics']=='archsig/0.6.0' and obj['exit_code']==run.returncode
        if required:
            assert obj['verdict']=='established', obj['summary']
        return obj
    query("lock.json","lock")
    cmd=["solve","--locked","--no-cache","--change","ProbeLaw.repair","--max-candidates","27"]
    control=query("optimization.json",*cmd,"--snapshot","s0","--optimize","cost",required=False)
    print("optimization control",control["verdict"],control["summary"][:94])
    lookup={}
    rows=[]
    for y in sorted(observed_digits):
        obj=query(f"solve_{y}.json",*cmd,"--snapshot",f"s{y}")
        scope=obj["proof_scope"]
        assert scope['source_freshness']=='fresh' and scope['reevaluation_verified']
        assert scope['backends_used']==['finite_repair'] and not scope['bounded']
        choices={}
        for x in obj["candidates"]:
            payload=x["payload"]
            assert payload['reevaluation_verified']
            vals={k["field"]:k["value"]["path"].split(".")[-1] for k in payload["assignments"]}
            edit=tuple({"Keep":0,"Add":1,"Drop":-1}[vals[k]] for k in "cgv")
            assert sum(map(abs,edit))==int(x["cost"])
            choices[edit]=x["index"]
        # Test completeness independently. Select only after the comparison.
        assert set(choices)=={(c,g,v) for c,g,v in product(range(-1,2),repeat=3)
                              if y+3*c+g+2*v==3}
        assert len(choices)==len(obj["candidates"])
        minimum=min(int(x["cost"]) for x in obj["candidates"])
        idx,=[x["index"] for x in obj["candidates"] if int(x["cost"])==minimum]
        best,=[key for key,value in choices.items() if value==idx]
        query(f"verify_{y}.json","verify","--locked","--on",obj["handle"]+"#"+str(idx))
        lookup[y]="".join({0:"0",1:"+",-1:"-"}[e] for e in best)
        rows.append(dict(y=y,candidates=len(choices),cost=minimum,delta=lookup[y],index=idx))
    save("edits.csv",rows)
    return lookup

def main(exe):
    cases={}
    for r in read("observed.csv"):
        n,base,g,v=map(int,[r["n"],r["base"],r["g"],r["v"]])
        if base==3:
            # Process each balance before combining. No carry within an individual path.
            cases[r["tag"]]=[x+2*y for x,y in zip(digits(n,g,3), digits(n,v,3))]
    lookup=solve(exe,{d for seq in cases.values() for d in seq})
    pred=[]
    for tag,seq in cases.items():
        pred.append(dict(tag=tag,digits="".join(map(str,seq)),edits=" ".join(lookup[d] for d in seq)))
    save("predictions.csv",pred)
    # Compare a second, independent run containing only the weighted total as input.
    for r in read("observed.csv"):
        if r["base"]=="7":
            total=int(r["g"])+2*int(r["v"])
            assert digits(int(r["n"]),total,7)==cases[r["tag"]]
    digest=hashlib.sha256((out/"predictions.csv").read_bytes()).hexdigest()
    (out/"predictions.sha256").write_text(digest+"  predictions.csv\n")
    print(len(pred), "fixed predictions", digest)

if __name__=="__main__":
    main(Path(sys.argv[1]).resolve())
