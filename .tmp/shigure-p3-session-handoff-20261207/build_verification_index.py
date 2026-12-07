from pathlib import Path
import json,hashlib
ROOT=Path.cwd();OUT=ROOT/'.tmp/shigure-p3-session-handoff-20261207';rdir=ROOT/'.tmp/shigure-p3-restart';manifest=json.loads((OUT/'manifest.json').read_text());sources={}
for f in manifest['files']:
 if f['archive'].endswith('.lean') and not f['archive'].startswith('shigure-p3-restart/'):
  sources.setdefault(f['sha256'],[]).append({'path':f['source'],'archive':f['archive']})
receipts=[]
for f in rdir.rglob('*.json'):
 try:m=json.loads(f.read_text())
 except (ValueError,UnicodeError):continue
 if not isinstance(m,dict) or not all(k in m for k in ('sha256','exit','seconds','target')):continue
 sha=m['sha256'];matches=sources.get(sha,[])
 if not matches:continue
 opts=m.get('extra_options',[]);normal=not opts
 status='accepted leaf evidence' if m['exit']==0 and m['seconds']<=30 and m.get('source_unchanged',False) and normal else 'unaccepted or diagnostic'
 receipts.append({'receipt':str(f),'archive':'shigure-p3-restart/'+str(f.relative_to(rdir)),'log':str(f.with_suffix('.log')),'sha256':sha,'target':m['target'],'cwd':m.get('cwd'),'seconds':m['seconds'],'exit':m['exit'],'extra_options':opts,'status':status,'source_matches':matches,'scope':'Leaf kernel/performance only, not formal review or PRD completion. Dependency/source recheck required before promotion.'})
(OUT/'verification-index.json').write_text(json.dumps(receipts,ensure_ascii=False,indent=2)+'\n');print('receipts matched to preserved source',len(receipts),'normal accepted',sum(r['status']=='accepted leaf evidence' for r in receipts))
