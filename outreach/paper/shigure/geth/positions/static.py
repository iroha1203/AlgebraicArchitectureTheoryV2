"""Two source-level spot checks with no runtime masking. Recompile and compare."""
import difflib
import hashlib
from pathlib import Path
import subprocess
import sys
import shutil
import re
import platform
from probe import execute, out, read, save
from variants import sources, BEACON, PROCESS

base, work = (Path(a).resolve() for a in sys.argv[1:])
control=work/"control"
tree=work/"static"
shutil.copytree(control,tree)
helper=tree/"eth/catalyst/api_test.go"
old=helper.read_text()
needle='ListenAddr:  "0.0.0.0:0",'
assert old.count(needle)==1
helper.write_text(old.replace(needle,'ListenAddr: "", NoDial: true,'))
templates=sources(base,'CGV')
pred={r["tag"]:r["edits"].split() for r in read("predictions.csv")}
allrows=read("outcomes.csv")
targets=[next(r for r in allrows if r['n']=='16' and len(set(r['before']))>1 and r['changes']=='16'),
         next(r for r in allrows if r['n']=='16' and r['before'].startswith("16") and int(r['changes'])>0)]
evidence=out/"static"
evidence.mkdir(exist_ok=True)

def render(mask):
    files={}
    for path,flags in [(BEACON,[1,2]),(PROCESS,[4])]:
        text=templates[path]
        anchor="for _, w := range withdrawals {"
        for flag in flags:
            skip=" && ".join("pos != "+str(i) for i,p in enumerate(mask) if int(p)&flag) or "true"
            allow="for pos, w := range withdrawals {\n\t\tif "+skip+" { continue }"
            text=text.replace(anchor, allow, 1)
        files[path]=text
    return files

def build(package,exe):
    subprocess.run(["go","test","-c","-o",str(exe),package],cwd=tree,check=True,timeout=180)
    if platform.system()=="Darwin":
        subprocess.run(["codesign","--force","-s","-",str(exe)],check=True)

reports=[]
for r in targets:
    t=r['tag']
    generated=render(r['before'])
    # Once the plan has been fixed, insert/delete the individual guards at the three sites.
    revised={}
    for path,slots in [(BEACON,[0,1]),(PROCESS,[2])]:
        lines=generated[path].splitlines(keepends=True)
        indexes=[i for i,l in enumerate(lines) if l.startswith('\t\tif pos != ')]
        assert len(indexes)==len(slots)
        for row,site in zip(indexes,slots):
            current=set(map(int,re.findall(r'pos != (\d+)',lines[row])))
            for i,d in enumerate(pred[t]):
                if d[site]=='+':
                    assert i not in current
                    current.add(i)
                if d[site]=='-':
                    current.remove(i)
            assert current
            lines[row]='\t\tif '+' && '.join('pos != '+str(i) for i in sorted(current))+' { continue }\n'
        revised[path]=''.join(lines)
    assert revised==render(r['after'])
    (evidence/(t+'.patch')).write_text(''.join(''.join(difflib.unified_diff(generated[f].splitlines(True),revised[f].splitlines(True),'a/'+f,'b/'+f)) for f in generated))
    for phase,src in [('before',generated),('after',revised)]:
        prefix=t+'_'+phase
        for path,text in src.items():
            (tree/path).write_text(text)
        digest=[hashlib.sha256(src[f].encode()).hexdigest() for f in (BEACON,PROCESS)]
        core=work/(prefix+'.core.test')
        build("./core",core)
        jobs=[(t+m,'0'*16,m) for m in ['mix','tx','repeat','cancel']]
        if phase=='before':
            jobs.append((t+"b3","0"*16,"3"))
        actual=execute(core,jobs,"static/"+prefix)
        expected={item['key']:item for f in [phase,"probe"] for item in read(f+".csv")}
        for k,v in actual.items():
            assert v==expected[k], (v,expected[k])
        api=work/(prefix+'.api.test')
        build("./eth/catalyst",api)
        run=subprocess.run([api,"-test.run","^TestWithdrawals$","-test.v"],cwd=tree/"eth/catalyst",
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=60)
        relevant=[x for x in run.stdout.splitlines() if "TestWithdrawals" in x or "api_test.go:" in x]
        (evidence/(prefix+".txt")).write_text("\n".join(relevant)+"\n")
        verdict,=re.findall(r'--- (PASS|FAIL): TestWithdrawals ',run.stdout)
        assert run.returncode==int(verdict=="FAIL")
        if phase=="after": assert verdict=="PASS"
        reports.append(dict(tag=t,phase=phase,core_cases=len(jobs),TestWithdrawals=verdict,beacon=digest[0],process=digest[1]))
        print(t,phase,len(jobs),verdict,flush=True)
save("static/results.csv",reports)
