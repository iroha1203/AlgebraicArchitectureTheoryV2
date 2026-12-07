from pathlib import Path
import subprocess,json,hashlib
ROOT=Path.cwd();OUT=ROOT/'.tmp/shigure-p3-session-handoff-20261207';m=json.loads((OUT/'manifest.json').read_text())
def run(wt,*a):return subprocess.check_output(['git','-C',str(wt),*a],text=True).strip()
result={}
for label,x in m['worktrees'].items():
 wt=Path(x['path']);assert run(wt,'rev-parse','HEAD')==x['original_head'];assert run(wt,'branch','--show-current')==x['original_branch']
 for rel in x['dirty_source_files']:
  p=wt/rel
  if p.exists():
   expected=next(f['sha256'] for f in m['files'] if f['archive']=='worktrees/'+label+'/'+rel)
   assert hashlib.sha256(p.read_bytes()).hexdigest()==expected
 run(wt,'switch','-c',x['backup_branch'])
 files=x['dirty_source_files']
 if files:run(wt,'add','--',*files)
 run(wt,'commit','-m','WIP: preserve SHIGURE P3 Phase 2 '+label+' session handoff (not completion)')
 commit=run(wt,'rev-parse','HEAD');status=run(wt,'status','--short','--untracked-files=all');assert not status,status
 result[label]={**x,'saved_commit':commit,'working_tree_clean':True}
 print(label,commit,x['backup_branch'],flush=True)
(OUT/'saved-worktrees.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
