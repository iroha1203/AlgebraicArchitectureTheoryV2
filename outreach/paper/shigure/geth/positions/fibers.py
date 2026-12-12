"""Post-hoc observation audits. Only here do we reveal the switches to plan-obs."""
import subprocess
import json
import sys
from pathlib import Path
from probe import read, out, save

def audit(exe):
    root=out/"fibers"
    root.mkdir(exist_ok=True)
    (root/"archsig.workspace").write_text('workspace Study { root "."; schemas ["f.atoms"]; laws ["f.law"]; maps ["f.archmap"]; }\n')
    terms=[s+str(i) for i in [0,1] for s in "cgv"]
    fields=["built","replayed","weighted"]+terms
    (root/"f.atoms").write_text('schema Evidence version 1 { entity Test "Two positions" {\n'+
         "".join(f'  {key}: Z "{key}";\n' for key in fields)+'} }\n')
    law=['law Audit using Evidence {',
         '  expose pair(x: Test) { reads x.built, x.replayed; }',
         '  expose scalar(x: Test) { reads x.weighted; }']
    goals={'counts':[],'sites':[],'pass':[]}
    def add(group,name,body):
        law.append(f"  invariant required {name}(x: Test) {{ {body} }}")
        goals[group].append("Audit."+name)
    for key in terms:
        add('sites','present'+key,'x.'+key+' == 1')
    for i in range(2):
        for site in "gv":
            for k in range(3):
                add('pass' if k==1 else 'counts',f"n{i}{site}{k}",f"x.c{i} + x.{site}{i} == {k}")
    (root/"f.law").write_text("\n".join(law+['}'])+"\n")
    hidden={r["tag"]:r["mask"] for r in read("hidden.csv")}
    doc=["archmap Tests using Evidence {",'  origin t observed via runtime_observation;']
    obs=["tag,"+",".join(fields)]
    for base in [1,2,3,6,7]:
        doc.append(f"  snapshot s{base} by t {{")
        for r in read("observed.csv"):
            if int(r["base"])!=base or int(r["n"])!=2:
                continue
            g,v=int(r['g']),int(r['v'])
            tag=r["tag"]
            vector=[g,v,g+2*v]+[int(bool(int(p)&mask)) for p in hidden[tag] for mask in (1,2,4)]
            obs.append(tag+','+','.join(map(str,vector)))
            fields_text=' '.join(f"{f} = {z};" for f,z in zip(fields,vector,strict=True))
            doc.append(f'    subject test{tag}: Test @ "observed.csv:{len(obs)}-{len(obs)}" {{ {fields_text} }}')
        doc.append("  }")
    (root/"observed.csv").write_text("\n".join(obs)+"\n")
    (root/"f.archmap").write_text("\n".join(doc+['}'])+"\n")
    def run(file,*args):
        p=subprocess.run([exe,*args],cwd=root,capture_output=True,timeout=30)
        (root/file).write_bytes(p.stdout)
        j=json.loads(p.stdout)
        assert p.returncode in [0,1],j['summary']
        return j
    run("lock.json","lock")
    rows=[]
    for b in [1,2,3,6,7]:
        for form in ['pair','scalar']:
            for kind,targets in goals.items():
                j=run(f"{b}_{form}_{kind}.json","plan-obs","--check-fibers","--locked","--no-cache",
                      "--snapshot",f"s{b}","--expose","Audit."+form,
                      *(a for t in targets for a in ["--target",t]))
                assert j['verdict'] in ['established','refuted']
                if kind!='pass':
                    assert (j['verdict']=='established')==(kind=='counts' and b>=(3 if form=='pair' else 7)),j['summary']
                rows.append(dict(base=b,reading=form,goal=kind,result=j['verdict'],findings=len(j['findings'])))
    save("fibers.csv",rows)

if __name__=="__main__":
    audit(Path(sys.argv[1]).resolve())
