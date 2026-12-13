"""Compare two published classes of rhythms. The CLI receives individual beats and two sensors."""
import csv
import hashlib
import json
import subprocess
import sys
from tempfile import TemporaryDirectory
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
A = (0, 1, 2, 4, 6, 9)
B = (0, 1, 2, 4, 9, 14)
C = (0, 1, 3, 5, 7, 8)


def orbit(x, n, signs=(1, -1)):
    return {tuple(sorted((s*i+t) % n for i in x)) for s in signs for t in range(n)}


def pairs(x, n):
    return tuple(sum((i+d) % n in x for i in x) for d in range(n))


def candidates(n, reps):
    # Distance zero fixes the number of beats, so no other cardinality can occur.
    profile = pairs(reps[0], n)
    xs = {x for x in combinations(range(n), profile[0]) if pairs(x, n) == profile}
    assert xs == set.union(*(orbit(x, n) for x in reps))
    assert len({min(orbit(x, n)) for x in xs}) == len(reps)
    print(n, 'strings:', len(xs), 'rotation classes:', len({min(orbit(x, n, (1,))) for x in xs}),
          'dihedral classes:', len(reps))
    return sorted(xs)


def sensor(x, n, d):
    return sum((i+1) % n in x and (i+d) % n in x for i in x)


def analyse(xs, n, d):
    groups = {}
    for x in xs:
        groups.setdefault(sensor(x, n, d), []).append(x)
    result = []
    for value, g in sorted(groups.items()):
        runs = {int(sensor(x, n, 2) > 0) for x in g}
        classes = {min(orbit(x, n)) for x in g}
        result.append((n, d, value, len(g), len(classes), '/'.join(map(str, sorted(runs)))))
    return result


def prepare(xs, root):
    fields = [f'b{i}' for i in range(16)] + ['t3', 't7']
    (root/'archsig.workspace').write_text('workspace Study { root "."; schemas ["r.atoms"]; laws ["r.law"]; maps ["r.archmap"]; }\n')
    (root/'r.atoms').write_text('schema Evidence version 1 { entity Row "Rhythm" {\n' +
        ''.join(f'  {f}: Z "{f}";\n' for f in fields) + '} }\n')
    run = ' or '.join('('+' and '.join(f'x.b{(i+j)%16} == 1' for j in range(3))+')' for i in range(16))
    (root/'r.law').write_text('law Audit using Evidence {\n  expose early(x: Row) { reads x.t3; }\n' +
        '  expose late(x: Row) { reads x.t7; }\n  invariant required hasRun(x: Row) { '+run+' }\n}\n')
    doc = ['archmap Samples using Evidence {', '  origin t observed via runtime_observation;', '  snapshot allRows by t {']
    with (root/'observed.csv').open('w', newline='') as out:
        w = csv.writer(out, lineterminator='\n')
        w.writerow(fields)
        for j,x in enumerate(xs,2):
            values = [int(i in x) for i in range(16)] + [sensor(x,16,d) for d in (3,7)]
            w.writerow(values)
            body = ' '.join(f'{f} = {v};' for f,v in zip(fields,values,strict=True))
            doc.append(f'    subject sample{j}: Row @ "observed.csv:{j}-{j}" {{ {body} }}')
    (root/'r.archmap').write_text('\n'.join(doc+['  }','}'])+'\n')


def verify(root, exe):
    print('ArchSig SHA-256', hashlib.sha256(exe.read_bytes()).hexdigest())
    def run(*args):
        p = subprocess.run([exe,*args],cwd=root,capture_output=True,timeout=45)
        r = json.loads(p.stdout)
        assert r['semantics']=='archsig/0.6.0' and r['exit_code']==p.returncode
        return r
    assert run('lock')['verdict']=='established'
    for name,expected in [('early','refuted'),('late','established')]:
        r=run('plan-obs','--check-fibers','--locked','--no-cache','--snapshot','allRows',
              '--expose','Audit.'+name,'--target','Audit.hasRun')
        if name == 'early':
            assert any(f['code'] == 'fiber_separation_counterexample' for f in r['findings'])
        else:
            assert not r['proof_scope']['vacuously_true_empty_fiber']
        print(name, r['verdict'],r['summary'])
        assert r['verdict']==expected


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    small=candidates(8,[(0,1,3,4),(2,5,6,7)])
    full=candidates(16,[A,B,C])
    assert len(small)==16 and len(full)==64
    rows = []
    for n, xs in [(8, small), (16, full)]:
        for d in range(2, n):
            rows.extend(analyse(xs, n, d))
    with (HERE / 'rhythm.csv').open(encoding='utf-8', newline='') as stream:
        stored = csv.reader(stream)
        assert next(stored) == ['period','d','reading','strings','dihedral_classes','has_run']
        assert list(stored) == [list(map(str, row)) for row in rows]
    print('rhythm.csv matches enumeration')
    assert {x for x in full if sensor(x,16,7)==0}==orbit(A,16)|orbit(B,16)
    assert {x for x in full if sensor(x,16,7)==1}==orbit(C,16)
    assert all(sensor(x,16,7)==1-int(sensor(x,16,2)>0) for x in full)
    if len(sys.argv) > 1:
        with TemporaryDirectory() as tmp:
            prepare(full, Path(tmp))
            verify(Path(tmp), Path(sys.argv[1]).resolve())
