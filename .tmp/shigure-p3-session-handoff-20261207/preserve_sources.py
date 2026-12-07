from pathlib import Path
import subprocess,json,hashlib,tarfile,os,datetime,fcntl
ROOT=Path.cwd();OUT=ROOT/'.tmp/shigure-p3-session-handoff-20261207'
WTS={'m1':Path('/private/tmp/aat-p3-6701-m1'),'can2':Path('/private/tmp/aat-p3-6708-can2'),'cond2':Path('/private/tmp/aat-p3-6709-cond2-finite'),'d3':Path('/private/tmp/aat-p3-6710-d3')}
EXTERNAL=['aat-p3-m1-native-first-overlay','aat-p3-d3-conditional-overlay','aat-p3-m1-native-terminal','aat-p3-m1-named-data-iso','aat-p3-m1-raw-original-entry','aat-p3-can2-full-object','aat-p3-can2-path-laws','aat-p3-can2-original-nonidentity-examples','aat-p3-cond2-finite-free','aat-p3-cond2-context-terminal','aat-p3-d3-polynomial-final']
EXCLUDE={'.olean','.ilean','.o','.c','.so','.dylib','.a','.pyc'}
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def git(p,*args):return subprocess.check_output(['git','-C',str(p),*args])
manifest={'created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'purpose':'Current restart WIP preservation only; not completion evidence. Phase 2 resumes. No pre-restart WIP reuse.','main':'4ab366f0a4460136591ac3d54f6e55cefe897aab','worktrees':{},'files':[],'symlinks':[],'excluded':'Build caches/artifacts, .git, binary generated files. Original worktrees/overlays retained. No .lake walk.'}
entries={}
def add_file(p,arc):
 if p.is_symlink():manifest['symlinks'].append({'source':str(p),'archive':arc,'target':os.readlink(p)});return
 if not p.is_file() or p.suffix in EXCLUDE:return
 assert arc not in entries;entries[arc]=p
 manifest['files'].append({'source':str(p),'archive':arc,'sha256':digest(p),'bytes':p.stat().st_size})
with open('/private/tmp/aat-p3-lean.lock','a') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 for label,wt in WTS.items():
  st=git(wt,'status','--porcelain=v1','-z','--untracked-files=all');(OUT/(label+'-status-before.z')).write_bytes(st)
  dirty=set()
  for line in git(wt,'diff','--name-only','-z','HEAD').split(b'\0')+git(wt,'ls-files','--others','--exclude-standard','-z').split(b'\0'):
   if line:dirty.add(line.decode())
  for scratch in wt.glob('Scratch*'):
   if scratch.is_dir():dirty.update(str(f.relative_to(wt)) for f in scratch.rglob('*') if f.is_file() and not f.is_symlink() and f.suffix not in EXCLUDE)
  files=[]
  for rel in sorted(dirty):
   p=wt/rel
   if p.exists() and p.is_file() and p.suffix not in EXCLUDE:add_file(p,'worktrees/'+label+'/'+rel);files.append(rel)
  (OUT/(label+'-diff-before.patch')).write_bytes(git(wt,'diff','--binary','HEAD'))
  manifest['worktrees'][label]={'path':str(wt),'original_branch':git(wt,'branch','--show-current').decode().strip(),'original_head':git(wt,'rev-parse','HEAD').decode().strip(),'dirty_source_files':files,'backup_branch':'codex/p3-handoff-20261207-'+label}
 for name in EXTERNAL:
  base=Path('/private/tmp')/name
  for p in sorted(base.rglob('*')):
   if any(x in ('.git','.lake','__pycache__') for x in p.relative_to(base).parts):continue
   add_file(p,'external/'+name+'/'+str(p.relative_to(base)))
 for pattern in ['aat-p3-m1-*','aat-p3-can2-*','aat-p3-cond2-*','aat-p3-d3-*','aat-p3-6867-*','aat-p3-6684-*']:
  for p in sorted(Path('/private/tmp').glob(pattern)):
   if p.is_file() and p.suffix not in ('.gz','.zip','.olean','.ilean'):
    arc='external-root/'+p.name
    if arc not in entries:add_file(p,arc)
 with tarfile.open(OUT/'sources.tar.gz','w:gz') as tar:
  for arc,p in sorted(entries.items()):
   tar.add(p,arcname=arc,recursive=False)
   assert digest(p)==next(x['sha256'] for x in manifest['files'] if x['archive']==arc), 'source changed during snapshot: '+str(p)
 evidence=ROOT/'.tmp/shigure-p3-restart'
 with tarfile.open(OUT/'evidence.tar.gz','w:gz') as tar:
  for p in sorted(evidence.rglob('*')):
   if p.is_file() and not p.is_symlink() and p.suffix not in EXCLUDE and '__pycache__' not in p.parts:
    arc='shigure-p3-restart/'+str(p.relative_to(evidence));tar.add(p,arcname=arc,recursive=False);manifest['files'].append({'source':str(p),'archive':arc,'sha256':digest(p),'bytes':p.stat().st_size})
 manifest['archives']={n:{'sha256':digest(OUT/n),'bytes':(OUT/n).stat().st_size} for n in ['sources.tar.gz','evidence.tar.gz']}
 (OUT/'manifest.json').write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+'\n')
 print(json.dumps({'files':len(manifest['files']),'archives':manifest['archives'],'worktrees':manifest['worktrees']},ensure_ascii=False))
