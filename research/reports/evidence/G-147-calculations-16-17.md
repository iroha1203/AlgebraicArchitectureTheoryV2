# G-147　第16・17回の有限検算

[本編の索引](../G-147-aat-asymptotic-cost-and-arithmetic-batch-gap.md#allchecks) ・ [第17回](#check17) ・ [第16回](#check16) ・ [第17回の独立四組](G-147-cycle-17.md#fourtests)

[有限計算で支持された予想] 本編から検算と全ての標準出力をまとめて移した。各 Python コードを個別に標準入力から `python3 -I -B -` で実行する。標準ライブラリだけで動く。一般の証明には使わない。

<a id="check17"></a>
## 第17回の有限検算（§§38–42）

<details>
<summary>共通役の分割、最小面での群生成、実在する列の重み</summary>

```python
from itertools import combinations
from math import gcd

def layer(n,q):
    if n==1:
        yield (q,)
    else:
        for u in range(q+1):
            for a in layer(n-1,q-u):
                yield (u,)+a

def stats(split):
    n=4+int(split)
    def slack(a):
        return a+((a[0]+a[1]-a[-1],) if split else ())
    def member(a):
        return min(slack(a))>=0 and all((v+sum(a[3:]))%3==0 for v in a[:3])
    def fits(a,b):
        return all(i<=j for i,j in zip(slack(a),slack(b)))
    def support(x):
        return frozenset(i for i,t in enumerate(slack(x)) if t)
    atoms=[]
    count=0
    for t in range(1,(n-1)*(6 if split else 3)+1):
        for a in layer(n,t):
            if member(a):
                count+=1
                if not any(fits(b,a) for b in atoms):
                    atoms.append(a)
    rays=[a for a in atoms if not any(support(b)<support(a) for b in atoms)]
    assert len(rays)==4+2*split
    faces={frozenset()}
    for a in rays: faces|={f|support(a) for f in faces}
    def det(A):
        if not A: return 1
        return sum((-1)**j*b*det([r[:j]+r[j+1:] for r in A[1:]])
                   for j,b in enumerate(A[0]) if b)
    def divisor(rows):
        for r in range(min(n,len(rows)),0,-1):
            g=0
            for I in combinations(rows,r):
                for J in combinations(range(n),r):
                    g=gcd(g,det([[a[j] for j in J] for a in I]))
            if g:return r,g
        return 0,1
    d=max(map(sum,rays))
    u=d
    for a in atoms:
        if sum(a)<=d:continue
        for w in range(d,sum(a)+1):
            v=[b for b in atoms if support(b)<=support(a) and sum(b)<=w]
            if divisor(v)==divisor(v+[a]):break
        u=max(u,w)
    print(n,count,len(faces)-1,'D J B',d,u,max(map(sum,atoms)))
    print('non-rays',[(a,sum(a)) for a in atoms if a not in rays])
stats(False)
stats(True)
```

```text
4 40 15 D J B 3 5 7
non-rays [((1, 1, 1, 2), 5), ((2, 2, 2, 1), 7)]
5 3554 39 D J B 6 6 7
non-rays [((1, 1, 1, 0, 2), 5), ((1, 1, 1, 1, 1), 5), ((1, 1, 1, 2, 0), 5), ((0, 3, 0, 1, 2), 6), ((0, 3, 0, 2, 1), 6), ((3, 0, 0, 1, 2), 6), ((3, 0, 0, 2, 1), 6), ((2, 2, 2, 0, 1), 7), ((2, 2, 2, 1, 0), 7)]
```

```python
from itertools import combinations
from fractions import Fraction as F
from functools import lru_cache

def trial(roles,w,test,witness):
    n=len(roles)
    U=(1<<n)-1
    cols=[]
    for k in range(1,w+1):
        for a in combinations(range(n),k):
            if test(tuple(roles[i] for i in a)): cols.append(a)
    pos,sgn=witness(cols)
    assert set(pos)==set(cols) and min(pos.values())>0
    assert set(sgn)<=set(pos) and all(type(v)==int for v in sgn.values())
    for a in (pos,sgn):
        assert all(sum(v for c,v in a.items() if i in c)==1 for i in range(n))
    masks=[sum(1<<i for i in a) for a in cols]
    def can(rest):
        if not rest:return True
        t=rest & -rest
        return any(can(rest^c) for c in masks if c&t and rest&c==c)
    can=lru_cache(None)(can)
    print('ids width columns',n,w,len(cols),'weights',sorted(set(map(str,pos.values()))))
    print('integral',can(U),'after one',sum(can(U^c) for c in masks),
          'still covering',sum(all(any(a&c==0 and a>>i&1 for a in masks)
                              for i in range(n) if not c>>i&1) for c in masks))

def parity(a):
    v=[a.count(i)%2 for i in range(10)]
    return (all(v[j]==v[j-j%3] for j in range(9)) and
            (sum(v[0:9:3])+v[9])%2==0)

def certify(C):
    pos={c:(F(1,81) if 27 in c else F(2,9) if len(c)==2 else F(1,108)) for c in C}
    sgn={}
    for h in range(3):
        sgn[(9*h,9*h+3,9*h+6,27)]=1 if h<2 else -1
        for j in range(9*h,9*h+9,3):
            if h<2:sgn[(j+1,j+2)]=1
            else:sgn[(j,j+1)]=sgn[(j,j+2)]=1
    return pos,sgn

def small(a):
    x,y,z=(a.count(i) for i in range(3))
    return 2*x<=2*y+z and y<=x+z and z<=2*x+y
def check(C):
    a=[(1,2),(1,3),(0,1),(0,2,3),(0,1,2),(0,1,3)]
    return (dict(zip(a,[F(t,10) for t in (3,3,2,6,1,1)])),
            dict(zip(a,[1,0,1,1,-1,0])))

trial([i//3 for i in range(27)]+[9],4,parity,certify)
trial([0,1,2,2],3,small,check)

def mixed(a):
    w=(2,1,2,1,2,1)
    if any(a.count(i)%u for i,u in enumerate(w)):return False
    x,y,z,t,c,b=(a.count(i)//u%2 for i,u in enumerate(w))
    return x==y and z==t and (x+z+c+b)%2==0

def proof(C):
    pos={}
    for a in C:
        if 24 in a: u=F(1,45 if a[0]>=18 else 135)
        elif len(a)==2:u=F(2,9)
        elif a[0]<9<=a[-1]:u=F(2,27)
        else:u=F(4,45)
        pos[a]=u
    sgn={(0,1,6,24):1,(9,10,15,24):1,(18,19,24):-1,
         (2,3,4,5):1,(7,8):1,(11,12,13,14):1,(16,17):1,
         (18,19,20,21):1,(18,19,22,23):1}
    return pos,sgn
trial([0]*6+[1]*3+[2]*6+[3]*3+[4]*6+[5],4,mixed,proof)
```

```text
ids width columns 28 4 432 weights ['1/108', '1/81', '2/9']
integral False after one 0 still covering 432
ids width columns 4 3 6 weights ['1/10', '1/5', '3/10', '3/5']
integral False after one 0 still covering 0
ids width columns 25 4 165 weights ['1/135', '1/45', '2/27', '2/9', '4/45']
integral False after one 0 still covering 165
```

</details>

<details>
<summary>予約数ごとの全テストと、誘導球・最小修正数の直接比較</summary>

```python
from itertools import combinations_with_replacement, product
from fractions import Fraction



def configs(N,limit):
    for k in range(1,limit+1):
        for t in combinations_with_replacement(range(N),k):
            yield tuple(t.count(i) for i in range(N))

def solve(x,base,modes):
    capacity=sum(a*b for a,b in zip(x,base))
    q=sum(x)
    avail=4*q-capacity
    rows=[1]
    for amount,opts in zip(x,modes):
        for _ in range(amount):
            rows.append(0)
            for j in range(len(rows)-1,0,-1):
                for v in opts:
                    rows[j]|=rows[j-1]<<v
    for t in range(q,-1,-1):
        if rows[t] & ((1<<(1+capacity))-1) & (-1<<max(4*t-avail,0)):
            return q-t

def check(name,base,modes,legal,limit):
    worst=Fraction(0)
    first=None
    n=0
    for x in configs(len(base),limit):
        if not legal(x):continue
        n+=1
        d=solve(x,base,modes)
        rate=Fraction(d,6*sum(x)+12*d)
        if rate>worst: worst=rate
        if d and not first:first=x,d,rate
    print(name,n,'first',first,'worst',worst)

def ledger(x):
    a,b,c=x
    return (a+c)%4==(b+c)%4==0

def shared(x):
    return all(t%4==x[0]%4 and t%2==0 for t in x)

for mode in ((0,1,2,4),(0,1,2,3,4),(0,1,3,4)):
    check('A B C '+str(mode),(1,1,1),[(0,4)]*2+[mode],ledger,16)
check('four',(1,1,1,2),[(0,4)]*4,shared,16)
```

```text
A B C (0, 1, 2, 4) 64 first ((3, 3, 1), 1, Fraction(1, 54)) worst 1/54
A B C (0, 1, 2, 3, 4) 64 first None worst 0
A B C (0, 1, 3, 4) 64 first None worst 0
four 84 first ((2, 2, 2, 2), 1, Fraction(1, 60)) worst 1/60
```

```python
from itertools import product

def can(pattern, limits, menu):
    accepted=[menu[i] for i in pattern]
    for t in product(*accepted):
        if sum(t)<=limits[0] and 4*len(t)-sum(t)<=limits[1]:
            return True
    return False

def solve(roles,quota,menu,mark):
    n=len(roles)
    paths=[(3,1)]*(n-1)+[(9,mark)]
    colors=[]
    adj=[]
    edges=[]
    def node(c,targets=()):
        w=len(adj)
        colors.append(c)
        adj.append(set(targets))
        for v in adj[w]:adj[v].add(w)
        return w
    def constraint(c,targets):
        edges.append(sum(1<<j for j in targets))
        node(c,targets)
    marks=[]
    for i,(size,m) in zip(roles,paths):
        v=[node(('x',i,j==m)) for j in range(1,size+1)]
        marks.append(v[m-1])
        for j in range(1,size):
            constraint(('pair',),v[j-1:j+1])
    capacity=sum(quota[i] for i in roles)
    bad=[]
    for k in sorted(range(1,1<<n),key=int.bit_count):
        if any(k&a==a for a in bad):continue
        chosen=[j for j in range(n) if k>>j&1]
        if not can([roles[j] for j in chosen],(capacity,4*n-capacity),menu):
            bad.append(k)
            constraint(('pool',),[marks[j] for j in chosen])
    assert bad==[(1<<n)-1]
    def cost(remaining):
        if not remaining:return 0
        a=min(remaining,key=int.bit_count)
        solutions=[]
        while a:
            i=a&-a
            a-=i
            solutions.append(1+cost([u for u in remaining if not u&i]))
        return min(solutions)
    # Only one extra star linking disjoint paths. All induced balls are trees.
    assert sum(map(len,adj))==2*(len(adj)-1)
    def ball(i,p,r):
        c=colors[i]
        return (c,tuple(sorted(ball(j,i,r-1) for j in adj[i] if j!=p)) if r else ())
    result=[sorted(ball(i,-1,r) for i in range(len(adj))) for r in (2,3,4)]
    return sum(t[0] for t in paths),len(edges),cost(edges),result

for x,v,m in [((3,3,1),(1,1,1),[(0,4),(0,4),(0,1,2,4)]),
              ((2,2,2,2),(1,1,1,2),[(0,4)]*4)]:
    roles=[i for i,k in enumerate(x) for _ in range(k)]
    n,edges,a,balls=solve(roles,v,m,4)
    _,_,b,other=solve(roles,v,m,5)
    print(x,n,edges,a,b,[i==j for i,j in zip(balls,other)])
```

```text
(3, 3, 1) 27 21 10 11 [True, True, False]
(2, 2, 2, 2) 30 23 11 12 [True, True, False]
```

</details>

<details>
<summary>登録、構成の選択、全原票の割当てと監査</summary>

```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from fractions import Fraction as Q
from math import gcd, prod, lcm, comb

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def bounds(T,A):
    n=len(T)
    J=tuple(range(n))
    assert all(T[i][i]>0 and not any(T[i][i+1:]) for i in J)
    det=prod(T[i][i] for i in J)
    norm=[gcd(*r) for r in T]
    extra=[gcd(*(dot(a,c) for c in zip(*T))) for a in A]
    assert min(norm+extra)>0
    def minor(I,B):
        if not I:return 1
        r=A[I[0]]
        return sum((-1)**i*r[j]*minor(I[1:],B[:i]+B[i+1:])
                   for i,j in enumerate(B) if r[j])
    minor=lru_cache(None)(minor)
    rays=set()
    delta=trials=0
    for k in range(min(len(A),n-1)+1):
        for I in combinations(range(len(A)),k):
            for B in combinations(J,k+1):
                trials+=1
                c=[0]*n
                for i,j in enumerate(B):
                    c[j]=(-1)**i*minor(I,B[:i]+B[i+1:])
                w=det*abs(sum(c))
                g=prod(norm[j] for j in J if j not in B)*prod(extra[i] for i in I)
                assert w%g==0
                delta=max(delta,w//g)
                if sum(c)<0:c=[-v for v in c]
                if not w or min(c)<0 or any(dot(a,c)<0 for a in A):continue
                v=[]
                for i in J:
                    v.append(Q(c[i]-dot(T[i],v),T[i][i]))
                scale=lcm(*(a.denominator for a in v))
                d=gcd(*(int(a*scale) for a in v))
                assert all(u*scale%d==0 for u in c)
                rays.add(tuple(u*scale//d for u in c))
    assert rays and all(any(dot(a,r)>0 for r in rays) for a in tuple(A)+tuple(T0(n)))
    D=max(map(sum,rays))
    h=D
    while 2**(2*(h+1-D))*D**D<=delta**D:h+=1
    print('bases rays D Delta H',trials,len(rays),D,delta,h)
    return D,delta,h

def T0(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def member(T,x):
    v=[]
    for t,r in zip(x,T):
        u,b=divmod(t-dot(r,v),r[len(v)])
        if b:return False
        v.append(u)
    return True

def sig(A,x):
    return x+tuple(dot(a,x) for a in A)

def inventories(T,A,w):
    for k in range(1,w+1):
        for I in combinations_with_replacement(range(len(T)),k):
            x=tuple(I.count(i) for i in range(len(T)))
            y=sig(A,x)
            if min(y)>=0 and member(T,x):yield I,y

def atoms(T,A,w):
    rows=[]
    seen=set()
    def splits(I):
        for mask in range(1,1<<(len(I)-1)):
            u=tuple(r for j,r in enumerate(I) if mask>>j&1)
            if u in seen and tuple(r for j,r in enumerate(I) if not mask>>j&1) in seen:
                return True
        return False
    for I,y in inventories(T,A,w):
        if not splits(I):rows.append((I,y))
        seen.add(I)
    print('candidates feasible irreducible',comb(len(T)+w,w)-1,len(seen),len(rows))
    return rows

def split(T,A,rows,ids):
    queues=[[] for _ in T]
    for j,r in enumerate(ids):queues[r].append(j)
    x=tuple(map(len,queues))
    y=sig(A,x)
    assert min(y)>=0 and member(T,x)
    out=[]
    for I,u in rows:
        m=min(j//i for i,j in zip(u,y) if i)
        if m:
            for _ in range(m):out.append([queues[i].pop() for i in I])
            y=tuple(j-m*i for i,j in zip(u,y))
    assert tuple(map(len,queues))==y[:len(T)]
    return out,[j for row in queues for j in row]

def pack(a):
    assert all(0<=u<=8 for u in a) and sum(a)<=8
    return sum(u<<(8*i) for i,u in enumerate(a))

def qualify(rows,b,opts):
    assert all(1<=sum(v)<=8 and 1<=len(o)<=4 and
               all(len(c)==len(v)<=8 and sum(c)==sum(v) for c in o)
               for v,o in zip(b,opts))
    P=[[pack(c) for c in o] for o in opts]
    supply=list(map(pack,b))
    def totals(I):
        if not I:return ((0,0),)
        return tuple(sorted((t+p,c+u*4**(len(I)-1)) for t,c in totals(I[:-1])
                            for u,p in enumerate(P[I[-1]])))
    totals=lru_cache(None)(totals)
    def match(I):
        need=sum(supply[i] for i in I)
        j=len(I)//2
        L=totals(I[:j])
        R=totals(I[j:])
        p=0
        for r,c in reversed(R):
            while p<len(L) and L[p][0]+r<need:p+=1
            if p==len(L):break
            if L[p][0]+r==need:return L[p][1]+c*4**j
        return None
    return {I:match(I) for I,_ in rows}

# Six reserve classes and six request classes, in priority order.
T=T0(12)
for i in (7,8,9):
    T[i][6]=1
    T[i][i]=2
A=[tuple([int(j<=i) for j in range(6)]+[-int(j<=i) for j in range(6)]) for i in range(6)]
assert bounds(T,A)==(4,16,8)
rows=atoms(T,A,8)
b=[(1,)*8]*12

def options(i,fixed):
    def transfer(*moves):
        c=[1]*8
        for k,t in moves:
            c[2*k]+=t
            c[2*k+1]-=t
        return tuple(c)
    if 6<=i<=9:
        k=0 if i==6 and not fixed else 1
        return [transfer((k,t),(2,s)) for t in (-1,1) for s in (-1,1)]
    return [transfer(),transfer((2,1)),transfer((2,-1)),transfer((3,1))]

for fixed in (False,True):
    opts=[options(i,fixed) for i in range(12)]
    plan=qualify(rows,b,opts)
    bad=[I for I,c in plan.items() if c is None]
    def verify(I):
        code=plan[I]
        assert 0<=code<4**len(I)
        selected=[opts[i][(code//4**j)%4] for j,i in enumerate(I)]
        return tuple(map(sum,zip(*selected)))==tuple(map(sum,zip(*(b[i] for i in I))))
    assert all(verify(I) for I,c in plan.items() if c is not None)
    print('fixed',fixed,'misses',len(bad),'sizes',sorted(set(map(len,bad))))
    if bad:print('first',bad[0])
    assert bool(bad)!=fixed

def run(ids):
    groups,rest=split(T,A,rows,ids)
    assert not rest and sorted(j for g in groups for j in g)==list(range(len(ids)))
    def valid(g):
        v=[ids[j] for j in g]
        x=tuple(v.count(i) for i in range(12))
        return min(sig(A,x))>=0 and member(T,x)
    assert all(valid(g) and verify(tuple(ids[j] for j in g)) for g in groups)
    assert all(valid([j for g in groups[t::3] for j in g]) for t in range(3))
    print('IDs groups largest',len(ids),len(groups),max(map(len,groups)))

run([0,1,2,3,6,7,8,9])
ids=[i for i in range(12) for _ in range(342 if i in (0,1,6,7,8,9) else 340)]
ids.extend([0,1,0,1])
assert len(ids)==4096
run(ids)

def estimate(lengths):
    # On a path, the radius-three test at a candidate only asks for
    # its two neighbours' internal degrees in the incidence graph.
    a=n=target=0
    for m in lengths:
        deg=[1]+[2]*(m-2)+[1]
        a+=sum(deg[i-1]==deg[i+1]==1 for i in range(1,m-1))
        n+=len(deg)
        target+=m//2
    cost=len(lengths)-a+n//3
    assert cost==target
    print('sites short edits',n,a,cost)

estimate([3*(1+j%3) for j in range(len(ids))])
estimate([9]*len(ids))

# Additional controls with no congruences, and a split role.
A=[(2,2,-1),(-2,1,1),(0,-1,1)]
assert bounds(T0(3),A)==(3,9,5)
z=atoms(T0(3),A,6)
pool=[(1,2),(2,1),(1,2)]
menus=[[(0,3),(t,3-t)] for t in (3,1,3)]
print('no congruence',[I for I,c in qualify(z,pool,menus).items() if c is None])
for n in (4,5):
    s=n-3
    T=T0(n)
    for j in range(s,n):
        T[j][j]=3
        T[j][:s]=[-1]*s
    A=[] if n==4 else [(0,-1,1,1,0)]
    assert bounds(T,A)==((3,27,7) if n==4 else (6,54,15))

# The two triples of normalized counts can pair with two copies of t.
T=[[2,0,0,0,0],[1,2,0,0,0],[0,0,2,0,0],[0,0,1,2,0],[1,0,1,0,2]]
assert bounds(T,[])==(4,16,8)
z=atoms(T,[],4)
g,r=split(T,[],z,[0,0,1,2,2,3,4,4])
print('greedy width 4',g,r)
assert len(r)==6 and all(member(T,x) for x in [(2,1,0,0,1),(0,0,2,1,1)])
```

```text
bases rays D Delta H 31824 27 4 16 8
candidates feasible irreducible 125969 16137 51
fixed False misses 14 sizes [8]
first (0, 0, 0, 0, 6, 7, 8, 9)
fixed True misses 0 sizes []
IDs groups largest 8 1 8
IDs groups largest 4096 1364 4
sites short edits 24573 1366 10921
sites short edits 36864 0 16384
bases rays D Delta H 15 4 3 9 5
candidates feasible irreducible 83 16 5
no congruence [(0, 1, 2, 2)]
bases rays D Delta H 4 4 3 27 7
bases rays D Delta H 15 6 6 54 15
bases rays D Delta H 5 5 4 16 8
candidates feasible irreducible 125 13 7
greedy width 4 [[7, 6]] [0, 1, 2, 3, 4, 5]
```

</details>

<details>
<summary>宣言に長さを含めた場合と、個体に展開した場合</summary>

```python
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement

def costs(n,p):
    # Counts of edits on adjacent sites, tracking whether the mark is edited.
    f={(True,False):0}
    for i in range(n):
        g={}
        for (last,hit),v in f.items():
            for fix in (0,1):
                if last or fix:
                    k=(fix,hit or (i==p and fix))
                    g[k]=min(g.get(k,n+1),v+fix)
        f=g
    return min(f.values()),min(v for (_,hit),v in f.items() if hit)

def balls(n,p,r):
    path=''.join(('x' if i!=p else 'm')+'-' for i in range(n))[:-1]
    def view(j):
        a=path[max(0,j-r):j][::-1]
        b=path[j+1:j+1+r]
        visible=n if 'm' in a+path[j]+b else 0
        return visible,path[j],min(a,b),max(a,b)
    return Counter(view(j) for j in range(len(path)))

def counts(n,p):
    a,b=costs(n,p)
    assert a==n//2 and b-a==(n%2 and p%2==0)
    return a,b-a

def brute(r):
    types=[(n,p) for n in range(3,10) for p in range((n+1)//2)]
    views={i:balls(*i,r) for i in types}
    vals={i:counts(*i) for i in types}
    for q in range(1,4):
        buckets={}
        for t in combinations_with_replacement(types,q):
            key=frozenset(sum((views[i] for i in t),Counter()).items())
            y,z=map(sum,zip(*(vals[i] for i in t)))
            N=sum(i[0] for i in t)
            buckets.setdefault(key,[]).append((y,z,N))
        for cap in range(q+1):
            worst=Fraction(0)
            for data in buckets.values():
                s=[Fraction(y+max(0,z-cap),2*N) for y,z,N in data]
                worst=max(worst,max(s)-min(s))
            expected=Fraction(q-cap,6*q+4*r*(q-cap)) if 2*r+3<=9 else 0
            assert expected==worst
        print('R q shapes',r,q,len(buckets))
for r in range(5):brute(r)
for r in range(25):
    n=2*r+3
    assert balls(n,r,r)==balls(n,r+1,r)
    assert balls(n,r,r+1)!=balls(n,r+1,r+1)
    assert counts(n,r)[1]!=counts(n,r+1)[1]
    for size in range(3,n):
        data={}
        for j in range((size+1)//2):
            key=frozenset(balls(size,j,r).items())
            before=data.setdefault(key,counts(size,j))
            assert before==counts(size,j)
print('first hidden lengths',list(range(3,52,2)))
for q in (7,8):
    print('first accepted R',q,next(r for r in range(25) if 6*q+4*r>=100))
```

```text
R q shapes 0 1 7
R q shapes 0 2 28
R q shapes 0 3 84
R q shapes 1 1 14
R q shapes 1 2 105
R q shapes 1 3 560
R q shapes 2 1 19
R q shapes 2 2 190
R q shapes 2 3 1330
R q shapes 3 1 22
R q shapes 3 2 253
R q shapes 3 3 2024
R q shapes 4 1 23
R q shapes 4 2 276
R q shapes 4 3 2300
first hidden lengths [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51]
first accepted R 7 15
first accepted R 8 13
```

```python
from fractions import Fraction as F
from itertools import product
from math import comb,prod

# This tests the construction at J < H, not a failure at H.
x=(2,2,1)
def image(v):
    return tuple(6*sum(v)+s*a for a in v for s in (-1,1))
X=image(x)
cand=[v for v in product(range(5),repeat=3)
      if 0<sum(v)<=4 and all((t+v[2])%3==0 for t in v[:2])]
cols=list(map(image,cand))
assert all(0<u<v for c in cols for u,v in zip(c,X))
weights={(1,1,2):F(1,4),(3,0,0):F(7,12),(0,3,0):F(7,12),(0,0,3):F(1,6)}
def dot(a,b):
    return sum(t*u for t,u in zip(a,b))
assert set(cand)==set(weights)
assert all(dot([weights[v] for v in cand],t)==x[i] for i,t in enumerate(zip(*cand)))
assert 2*min(map(sum,cols))>sum(X)>max(map(sum,cols))
print('rows column sizes',sum(X),list(map(sum,cols)))
num=0
for i,n in enumerate(X):
    total=0
    for y,v in zip(cols,cand):
        m=prod(comb(a,b) for a,b in zip(X,y))
        degree=prod(comb(a-(i==j),b-(i==j)) for j,(a,b) in enumerate(zip(X,y)))
        total+=weights[v]*degree/m
        if i==0:num+=m
    assert total==1
print('all actual columns',num)
def packet(v):
    return frozenset((j,h) for j,count in enumerate(image(v)) for h in range(count))

one=packet((1,1,2))
two=packet((0,0,3))
values={one:2,two:-1}
for j,n in enumerate(X):
    for h in range(1,n):
        t=(j,h)
        z=1-sum(v for p,v in values.items() if t in p)
        if not z:continue
        if t in one:
            # Adjust two columns differing only in the choice of t or (j,0).
            omit=(one-{t})|{(j,n-1)}
            take=(omit-{(j,0)})|{t}
        else:
            omit=one
            take=(one-{(j,0)})|{t}
        assert take-omit=={t} and omit-take=={(j,0)}
        for p,v in [(take,z),(omit,-z)]:values[p]=values.get(p,0)+v
for p in values:
    assert tuple(sum(n==j for n,_ in p) for j in range(len(X))) in cols
assert all(sum(v for p,v in values.items() if (j,h) in p)==1
           for j,n in enumerate(X) for h in range(n))
print('nonzero signed coefficients',sum(v!=0 for v in values.values()))
```

```text
rows column sizes 180 [108, 108, 144, 108]
all actual columns 558207881238825601983473724258267161538081792000
nonzero signed coefficients 74
```

</details>

[有限計算で支持された予想] [独立四組の追加検算と全出力](G-147-cycle-17.md#fourtests)。

<a id="check16"></a>
## 第16回の有限検算（§§34–37）

<details>
<summary>事前判別、五日の最小例と九日までの対照表</summary>

```python
from itertools import combinations,product
from math import gcd
from fractions import Fraction as F

def det(A):
    if not A:return 1
    return sum((-1)**i*a*det([r[:i]+r[i+1:] for r in A[1:]])
               for i,a in enumerate(A[0]) if a)

def inspect(A,n,reward):
    values=[]
    R=set()
    for B in combinations(range(len(A)),len(n)):
        T=[A[j] for j in B]
        v=det(T)
        if not v:continue
        z=[det(T[:j]+[n]+T[j+1:]) for j in range(len(T))]
        values.append(abs(v))
        if any(s*v<0 for s in z):continue
        x=[F(0)]*len(A)
        for j,s in zip(B,z):x[j]=F(s,v)
        R.add((tuple(x),abs(v)//gcd(*z,v)))
    D=max(d for _,d in R)
    M=max(values)//gcd(*values)
    def h(t):return t+((M**t//t**t).bit_length()-1)//2
    print("bases,gcd,vertices,ray heights,Delta,H",
          len(values),gcd(*values),len(R),sorted(d for _,d in R),M,h(D))
    for w in reward:
        v=max(sum(s*t for s,t in zip(x,w)) for x,d in R)
        print("max fraction saved,optimal ray heights",v,sorted(d for x,d in R
              if sum(s*t for s,t in zip(x,w))==v))

A=((3,2,3),(3,3,2),(2,1,1),(1,3,1),(1,1,3))
B=tuple(x+(8-sum(x),) for x in A+((0,0,0),))
w=tuple(map(sum,A))
inspect(A+((1,0,0),(0,1,0),(0,0,1)),(1,1,1),[w+(0,0,0),(1,)*5+(0,)*3])
inspect(B,(1,1,1,37),[(0,)*6])
N=25
# Keep the maximum count for each exact use of the three resources.
dp={(0,0,0):0}
for c in A:
    for u in tuple(dp):
        v=u
        while True:
            x=tuple(a+b for a,b in zip(v,c))
            if max(x)>N:break
            dp[x]=max(dp.get(x,-1),dp[v]+1)
            v=x
fees=[0]
count=[0]
for q in range(1,N+1):
    t=[(sum(x),n) for x,n in dp.items() if max(x)<=q]
    fees.append(q*sum(w)-max(u for u,_ in t))
    count.append(q*len(A)-max(n for _,n in t))
for f in (fees,count):
    print("fee",f[1:13])
    print("strict minima",[q for q in range(1,N+1) if all(f[q]<f[i]+f[q-i] for i in range(1,q))])
    print("day 10 direct,split",f[10],min(f[i]+f[10-i] for i in range(1,10)))

# Direct four-coordinate check with exactly five times q columns.
ok={}
for q in range(1,18):
    for z in product(*(range(1+q//max(c)) for c in A)):
        x=z+(5*q-sum(z),)
        if min(x)>=0 and all(sum(u*v for u,v in zip(row,x))==a*q
                             for row,a in zip(zip(*B),(1,1,1,37))):
            ok[q]=x
            break
    assert (q in ok)==((q,)*3 in dp)
print("slots",list(ok),"at 10",ok[10])
print("generators",[j for j in ok if not any(j-r in ok for r in ok)])
add={0}
for q in range(1,366):
    if any(q-t in add for t in (6,7,10)):add.add(q)
assert all(((q,)*3 in dp)==(q in add) for q in range(1,N+1))
print("gaps 1-365",[q for q in range(1,366) if q not in add])

# Separate unit-cost checks after the preregistered discriminator.
for d in (4,6,8):
    cols=((2,0,1,0),(0,2,1,0),(0,0,1,d))
    inspect(cols+tuple(tuple(int(i==j) for i in range(4)) for j in range(4)),
            (1,1,1,1),[(1,1,1,0,0,0,0)])
    unit=[0]
    for q in range(1,366):
        # Given a third count, try every first count, then maximize the second.
        saved=max(x+z+min(q-x-z,q//2) for z in range(q//d+1)
                  for x in range(q//2+1))
        unit.append(3*q-saved)
        assert unit[-1]==2*q+int(q<d and q%2==1)
    strict=[q for q in range(1,366)
            if all(unit[q]<unit[j]+unit[q-j] for j in range(1,q))]
    assert strict==[1,2,d+1]
    print('unit d, strict days, last direct and split',d,strict,unit[d+1],
          min(unit[j]+unit[d+1-j] for j in range(1,d+1)))
```

```text
bases,gcd,vertices,ray heights,Delta,H 54 1 12 [1, 2, 3, 3, 3, 3, 4, 5, 5, 6, 7, 7] 14 10
max fraction saved,optimal ray heights 3 [6, 7, 7]
max fraction saved,optimal ray heights 2/3 [6]
bases,gcd,vertices,ray heights,Delta,H 14 8 3 [6, 7, 7] 14 10
max fraction saved,optimal ray heights 0 [6, 7, 7]
fee [30, 56, 82, 110, 136, 162, 189, 218, 244, 270, 298, 324]
strict minima [1, 2, 3, 4, 5, 6, 7, 10]
day 10 direct,split 270 271
fee [5, 9, 14, 18, 22, 26, 31, 35, 40, 44, 48, 52]
strict minima [1, 2, 5, 6]
day 10 direct,split 44 44
slots [6, 7, 10, 12, 13, 14, 16, 17] at 10 (1, 1, 1, 1, 1, 45)
generators [6, 7, 10]
gaps 1-365 [1, 2, 3, 4, 5, 8, 9, 11, 15]
bases,gcd,vertices,ray heights,Delta,H 20 1 9 [1, 2, 2, 2, 4, 4, 4, 4, 4] 16 8
max fraction saved,optimal ray heights 1 [2, 4, 4]
unit d, strict days, last direct and split 4 [1, 2, 5] 10 11
bases,gcd,vertices,ray heights,Delta,H 20 1 9 [1, 2, 2, 2, 6, 6, 6, 6, 6] 24 12
max fraction saved,optimal ray heights 1 [2, 6, 6]
unit d, strict days, last direct and split 6 [1, 2, 7] 14 15
bases,gcd,vertices,ray heights,Delta,H 20 1 9 [1, 2, 2, 2, 8, 8, 8, 8, 8] 32 16
max fraction saved,optimal ray heights 1 [2, 8, 8]
unit d, strict days, last direct and split 8 [1, 2, 9] 18 19
```

```python
from itertools import combinations,product
from math import gcd
from fractions import Fraction as F

def det(A):
    if not A:return 1
    return sum((-1)**i*a*det([r[:i]+r[i+1:] for r in A[1:]])
               for i,a in enumerate(A[0]) if a)

def inspect(A,n,reward):
    values=[]
    R=set()
    for B in combinations(range(len(A)),len(n)):
        T=[A[j] for j in B]
        v=det(T)
        if not v:continue
        z=[det(T[:j]+[n]+T[j+1:]) for j in range(len(T))]
        values.append(abs(v))
        if any(s*v<0 for s in z):continue
        x=[F(0)]*len(A)
        for j,s in zip(B,z):x[j]=F(s,v)
        R.add((tuple(x),abs(v)//gcd(*z,v)))
    D=max(d for _,d in R)
    M=max(values)//gcd(*values)
    def h(t):return t+((M**t//t**t).bit_length()-1)//2
    print("bases,gcd,vertices,ray heights,Delta,H",
          len(values),gcd(*values),len(R),sorted(d for _,d in R),M,h(D))
    for w in reward:
        v=max(sum(s*t for s,t in zip(x,w)) for x,d in R)
        print("max fraction saved,optimal ray heights",v,sorted(d for x,d in R
              if sum(s*t for s,t in zip(x,w))==v))

A=((2,1,2),(2,2,1),(1,0,0),(0,2,0),(0,0,2))
B=tuple(x+(8-sum(x),) for x in A+((0,0,0),))
w=tuple(map(sum,A))
inspect(A+((1,0,0),(0,1,0),(0,0,1)),(1,1,1),[w+(0,0,0)])
inspect(B,(1,1,1,37),[(0,)*6])
for q in range(1,7):
    best=(0,None)
    for x in product(*(range(1+q//max(c)) for c in A)):
        t=x+(5*q-sum(x),)
        v=tuple(sum(p*r for p,r in zip(row,t)) for row in zip(*B))
        if max(v[:3])<=q and sum(v[:3])>best[0]:best=(sum(v[:3]),t)
    print(q, sum(w)*q-best[0],best[1] if best[0]==3*q else None)

count=0
for t in range(1,17):
    for j in range(t+1,t+17):
        n,D=2*t,2*j+1
        delta=2**(n-1)*D
        def h(m):return m+((delta**m//m**m).bit_length()-1)//2
        H=h(D)
        assert H==t*D+j and H-h(D-1)==t
        assert all((H-a*D)%(D-1) for a in range(H//D+1))
        count+=1
print("family tests",count)
```

```text
bases,gcd,vertices,ray heights,Delta,H 38 1 12 [1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 4, 4] 8 6
max fraction saved,optimal ray heights 3 [2, 4, 4]
bases,gcd,vertices,ray heights,Delta,H 14 8 3 [2, 4, 4] 10 6
max fraction saved,optimal ray heights 0 [2, 4, 4]
1 14 None
2 24 (0, 0, 2, 1, 1, 6)
3 37 None
4 48 (0, 0, 4, 2, 2, 12)
5 60 (1, 1, 1, 1, 1, 20)
6 72 (0, 0, 6, 3, 3, 18)
family tests 256
```

```python
from math import gcd
from fractions import Fraction as F
from itertools import combinations, permutations, product

def det(rows):
    def inversions(p):
        return sum(x>y for i,x in enumerate(p) for y in p[i+1:])
    return sum((-1)**inversions(p)*rows[0][p[0]]*rows[1][p[1]]
               *rows[2][p[2]]*rows[3][p[3]] for p in permutations(range(4)))

tables=[((3,2,3),(3,3,2),(2,1,1),(1,3,1),(1,1,3)),
        ((2,1,2),(3,3,2),(2,4,2),(1,1,3),(0,2,1))]
b=(1,1,1,37)
N=35
all_ok=[]
for U in tables:
    V=[c+(8-sum(c),) for c in U+((0,0,0),)]
    rays=set()
    ds=[]
    for I in combinations(range(len(V)),4):
        T=[V[i] for i in I]
        d=det(T)
        if not d:continue
        ds.append(abs(d))
        x=[F(0)]*6
        for j,i in enumerate(I):
            x[i]=F(det(T[:j]+[b]+T[j+1:]),d)
        if min(x)>=0:rays.add(tuple(x))
    print("minors, gcd, max",len(ds),gcd(*ds),max(ds))
    print("extremes",sorted(tuple(str(y) for y in x) for x in rays))
    dp={(0,0,0):0}
    for u in U:
        old=list(dp.items())
        for x,n in old:
            z=x
            for j in range(1,N+1):
                z=tuple(a+c for a,c in zip(z,u))
                if max(z)>N:break
                dp[z]=min(dp.get(z,10*N),n+j)
    ok={q for q in range(N+1) if dp.get((q,)*3,10*N)<=q*5}
    print("ok",sorted(ok))
    gen=[q for q in sorted(ok) if q and all(q-t not in ok for t in ok if 0<t<q)]
    print("generators in window",gen)
    add={0}
    for q in range(1,366):
        if any(q-t in add for t in gen):add.add(q)
    assert ok=={q for q in add if q<=N}
    assert set(range(30,366))<=add
    all_ok.append(add)
print("differ",sorted(all_ok[0]^all_ok[1]))

def fee(q):
    a=min(i for i in range(q+1) if 2*i+2*(i//2)>=q)
    return 5*q-(q-a)
assert all(fee(q+6)==fee(q)+26 for q in range(360))
print("unit fee", [fee(q) for q in range(1,13)])
print("strict", [q for q in range(1,366) if all(fee(i)+fee(q-i)>fee(q) for i in range(1,q))])

# Independent change of basis on both tables and their common demand.
def convert(v):
    a,b,c,d=v
    t,r=divmod(sum(v),8)
    assert not r
    return (t+a,2*t-a+b,2*t-b+c,3*t-c)
assert convert(b)==(6,10,10,14)
for U in tables:
    V=tuple(u+(8-sum(u),) for u in U+((0,0,0),))
    W=tuple(map(convert,V))
    assert all(min(w)>=0 and max(w)<=4 and sum(w)==8 for w in W)
    assert all(det(T)==det(list(map(convert,T))) for T in combinations(V+(b,),4))
    print("balanced",W)
```

```text
minors, gcd, max 14 8 112
extremes [('0', '0', '1/3', '1/6', '1/6', '13/3'), ('0', '2/7', '0', '0', '1/7', '32/7'), ('2/7', '0', '0', '1/7', '0', '32/7')]
ok [0, 6, 7, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
generators in window [6, 7, 10]
minors, gcd, max 15 8 112
extremes [('0', '2/7', '0', '1/7', '0', '32/7'), ('1/3', '0', '1/6', '0', '0', '9/2'), ('2/7', '1/7', '0', '0', '1/7', '31/7')]
ok [0, 6, 7, 12, 13, 14, 18, 19, 20, 21, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35]
generators in window [6, 7]
differ [10, 16, 17, 22, 23, 29]
unit fee [5, 9, 14, 18, 22, 26, 31, 35, 40, 44, 48, 52]
strict [1, 2, 5, 6]
balanced ((4, 1, 3, 0), (4, 2, 1, 1), (3, 1, 2, 2), (2, 4, 0, 2), (2, 2, 4, 0), (1, 2, 2, 3))
balanced ((3, 1, 3, 1), (4, 2, 1, 1), (3, 4, 0, 1), (2, 2, 4, 0), (1, 4, 1, 2), (1, 2, 2, 3))
```

</details>

<details>
<summary>階数12と、十五日から二十四日の下限</summary>

```python
from itertools import combinations
from math import gcd
from collections import Counter

A=((3,2,3),(3,3,2),(2,1,1),(1,3,1),(1,1,3))
edges=[(i,i) for i in range(5)]+[(i,(i+1)%5) for i in range(5)]+[(1,0),(2,1),(3,2)]
def col(a,i,j):
    c=a+tuple(int(t==i) for t in range(1,5))+tuple(int(t==j) for t in range(1,5))
    return c+(8-sum(c),)

V=[col(a,max(i-2,0),0) for i,a in enumerate(A)]
V.extend(col((0,0,0),i,j) for i,j in edges)
b=(1,)*11+(29,)
assert all(sum(c)==8 and min(c)>=0 for c in V)
# Solve a complete basis by fraction-free elimination.
def solve(I):
    M=[list(r) for r in zip(*(V[i] for i in I),b)]
    h=1
    for j in range(12):
        i=next((i for i in range(j,12) if M[i][j]),None)
        if i is None:return 0,None
        M[j],M[i]=M[i],M[j]
        v=M[j][j]
        for i in range(j+1,12):
            for k in range(j+1,13):
                M[i][k]=(M[i][k]*v-M[i][j]*M[j][k])//h
        h=v
    d=abs(h)
    y=[0]*18
    for i in reversed(range(12)):
        u=d*M[i][12]-sum(y[I[j]]*M[i][j] for j in range(i+1,12))
        z,t=divmod(u,M[i][i])
        assert not t
        if z<0:return d,None
        y[I[i]]=z
    f=gcd(*y,d)
    return d,(d//f,tuple(t//f for t in y))

ds=Counter();rays=set()
for I in combinations(range(18),12):
    d,p=solve(I)
    ds[d]+=1
    if p is not None:rays.add(p)
print("all minors",sum(ds.values()),sorted(ds.items()),"gcd",gcd(*ds))
print("ray heights",sorted(Counter(d for d,x in rays).items()))
assert all(any(x[i] for d,x in rays) for i in range(18))
assert all(tuple(sum(t*s for t,s in zip(x,r)) for r in zip(*V))==
           tuple(d*t for t in b) for d,x in rays)
for q,p in [(6,(0,0,2,1,1)),(7,(2,0,0,1,0)),(10,(1,1,1,1,1))]:
    u,v=p[3:]
    z={(0,0):q-sum(p),(0,1):u+v,(1,1):q-u-v,(1,2):v,(2,2):q-v,(3,3):q,(4,4):q}
    y=p+tuple(z.get(e,0) for e in edges)
    assert min(y)>=0 and sum(y)==5*q
    assert all(sum(t*s for t,s in zip(y,r))==q*j for r,j in zip(zip(*V),b))
    print(q,y)
```

```text
all minors 18564 [(0, 13769), (8, 1076), (16, 206), (24, 34), (32, 681), (40, 198), (56, 1502), (64, 138), (72, 34), (80, 110), (96, 272), (112, 544)] gcd 8
ray heights [(6, 12), (7, 22)]
6 (0, 0, 2, 1, 1, 2, 4, 5, 6, 6, 2, 1, 0, 0, 0, 0, 0, 0)
7 (2, 0, 0, 1, 0, 4, 6, 7, 7, 7, 1, 0, 0, 0, 0, 0, 0, 0)
10 (1, 1, 1, 1, 1, 5, 8, 9, 10, 10, 2, 1, 0, 0, 0, 0, 0, 0)
```

```python
from itertools import combinations,product
from math import gcd
from fractions import Fraction as F

def det(A):
    if not A:return 1
    return sum((-1)**i*a*det([r[:i]+r[i+1:] for r in A[1:]])
               for i,a in enumerate(A[0]) if a)

def inspect(A,n,reward):
    values=[]
    R=set()
    for B in combinations(range(len(A)),len(n)):
        T=[A[j] for j in B]
        v=det(T)
        if not v:continue
        z=[det(T[:j]+[n]+T[j+1:]) for j in range(len(T))]
        values.append(abs(v))
        if any(s*v<0 for s in z):continue
        x=[F(0)]*len(A)
        for j,s in zip(B,z):x[j]=F(s,v)
        R.add((tuple(x),abs(v)//gcd(*z,v)))
    D=max(d for _,d in R)
    M=max(values)//gcd(*values)
    def h(t):return t+((M**t//t**t).bit_length()-1)//2
    print("bases,gcd,vertices,ray heights,Delta,H",
          len(values),gcd(*values),len(R),sorted(d for _,d in R),M,h(D))
    for w in reward:
        v=max(sum(s*t for s,t in zip(x,w)) for x,d in R)
        print("max fraction saved,optimal ray heights",v,sorted(d for x,d in R
              if sum(s*t for s,t in zip(x,w))==v))

for a in (5,6,7,8):
    h=a-1 if a<8 else 5
    X=((a,a-1,a),(a,a,a-1),(a,a-1,a-1),(h,h,h),(0,2,0),(0,0,2))
    V=((a-1,8-a,0,1),(a-2,10-a,0,0),(a-1,8-a,1,0),(h,6-h,1,1),
       (2,2,3,1),(2,2,1,3),(0,6,1,1))
    print("a",a)
    inspect(X+((1,0,0),(0,1,0),(0,0,1)),(1,1,1),[tuple(map(sum,X))+(0,)*3])
    inspect(V,(1,29,5,5),[(0,)*7])
    ok={0}
    for R in range(1,366):
        if any(R-b in ok for b in (h,2*a,3*a)):ok.add(R)
        if R>3*a and all(R-i in ok for i in range(h)):break
    assert R<365
    P={(0,0,0)}
    for x in X:
        for t in list(P):
            while max(t)<=R:
                P.add(t)
                t=tuple(i+j for i,j in zip(t,x))
    f=[q*sum(map(sum,X))-max(sum(z) for z in P if max(z)<=q) for q in range(R+1)]
    strict=[q for q in range(1,R+1) if all(f[i]+f[q-i]>f[q] for i in range(1,q))]
    print("cost strict in window",R,strict)
    q=3*a
    assert max(strict)==q
    print("cost direct and split",f[q],min(f[j]+f[q-j] for j in range(1,q)))
    for q in (h,2*a,3*a):
        x={h:(0,0,0,1,0,0),2*a:(2,0,0,0,1,0),3*a:(1,1,1,0,1,1)}[q]
        p=x+(5*q-sum(x),)
        assert all(sum(z*w for z,w in zip(row,p))==q*y for row,y in zip(zip(*V),(1,29,5,5)))
        assert all(sum(z*w for z,w in zip(row,x))==q for row in zip(*X))
```

```text
a 5
bases,gcd,vertices,ray heights,Delta,H 61 1 13 [1, 2, 2, 2, 4, 5, 5, 5, 10, 10, 10, 10, 10] 20 15
max fraction saved,optimal ray heights 3 [4, 10, 10, 10]
bases,gcd,vertices,ray heights,Delta,H 30 8 4 [4, 10, 10, 10] 20 15
max fraction saved,optimal ray heights 0 [4, 10, 10, 10]
cost strict in window 25 [1, 2, 4, 5, 6, 10, 11, 15]
cost direct and split 810 811
a 6
bases,gcd,vertices,ray heights,Delta,H 61 1 13 [1, 2, 2, 2, 5, 6, 6, 6, 12, 12, 12, 12, 12] 24 18
max fraction saved,optimal ray heights 3 [5, 12, 12, 12]
bases,gcd,vertices,ray heights,Delta,H 30 8 4 [5, 12, 12, 12] 24 18
max fraction saved,optimal ray heights 0 [5, 12, 12, 12]
cost strict in window 36 [1, 2, 5, 6, 7, 12, 13, 18]
cost direct and split 1188 1189
a 7
bases,gcd,vertices,ray heights,Delta,H 61 1 13 [1, 2, 2, 2, 6, 7, 7, 7, 14, 14, 14, 14, 14] 28 21
max fraction saved,optimal ray heights 3 [6, 14, 14, 14]
bases,gcd,vertices,ray heights,Delta,H 30 8 4 [6, 14, 14, 14] 28 21
max fraction saved,optimal ray heights 0 [6, 14, 14, 14]
cost strict in window 49 [1, 2, 6, 7, 8, 14, 15, 21]
cost direct and split 1638 1639
a 8
bases,gcd,vertices,ray heights,Delta,H 61 1 13 [1, 2, 2, 2, 5, 8, 8, 8, 16, 16, 16, 16, 16] 32 24
max fraction saved,optimal ray heights 3 [5, 16, 16, 16]
bases,gcd,vertices,ray heights,Delta,H 30 8 4 [5, 16, 16, 16] 32 24
max fraction saved,optimal ray heights 0 [5, 16, 16, 16]
cost strict in window 48 [1, 2, 5, 8, 9, 16, 17, 24]
cost direct and split 2016 2017
```

</details>

<details>
<summary>短い零和と二つの証明の壁</summary>

```python
from math import gcd,lcm
from itertools import product
from fractions import Fraction
def short(m,n):
 V=list(product(range(m),range(n)))
 N=len(V)
 neg=[(-a%m)*n+(-b%n) for a,b in V]
 W=[n//lcm(m//gcd(a,m),n//gcd(b,n)) for a,b in V]
 add=[[((a+c)%m)*n+(b+d)%n for a,b in V] for c,d in V]
 count=[0];mx=[0,()]
 def go(first,A,cost,x):
  count[0]+=1
  if count[0]>1200000:raise ValueError('cap')
  if cost>mx[0]:mx[:]=[cost,x]
  for i in range(first,N):
   if A[neg[i]]+W[i]<=n:continue
   B=A[:]
   for j,t in enumerate(A):
    v=t+W[i];q=add[i][j]
    if v<B[q]:B[q]=v
   go(i,B,cost+W[i],x+(V[i],))
 go(1,[0]+[n+1]*(N-1),0,())
 print((m,n),count[0],mx,'bound',3*n-1-2*n//m)
 assert mx[0]<=3*n-1-2*n//m
for Q in ((2,2),(2,4),(3,3),(4,4)):short(*Q)
tests=0
for e in range(2,65):
 for m in range(2,65):
  Z=2-Fraction(1,m);u=1-Fraction(1,m)
  for v in [1,Fraction(e,2),e]:
   a=Z*(min(1,Fraction(v,e))-Fraction(1,e))+u*min(Fraction(1,2),Fraction(v,e))
   assert 4**a.numerator<=Fraction(m*v)**a.denominator,(e,m,v,a)
   tests+=1
print('endpoint comparisons',tests)
```

```text
(2, 2) 8 [3, ((0, 1), (1, 0), (1, 1))] bound 3
(2, 4) 120 [7, ((0, 1), (0, 1), (0, 1), (1, 0), (1, 2))] bound 7
(3, 3) 305 [6, ((0, 1), (0, 1), (1, 0), (1, 0), (1, 1), (1, 1))] bound 6
(4, 4) 9248 [9, ((0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (1, 0), (1, 1), (1, 1), (1, 1))] bound 9
endpoint comparisons 11907
```

```python
from itertools import product
from fractions import Fraction as F
from math import lcm,gcd
for n in (2,4):
    V=list(product(range(n),range(2),range(2)))
    w=[n//lcm(n//gcd(i,n),1+j,1+k) for i,j,k in V]
    op=[[((i+x)%n)*4+2*(j^y)+(k^z) for i,j,k in V] for x,y,z in V]
    inv=[r.index(0) for r in op]
    stats=[0,0,0]
    def gen(i,A,t,c):
        stats[0]+=1
        stats[1]=max(stats[1],c)
        if t==0:stats[2]=max(stats[2],c)
        for j in range(i,len(V)):
            if A[inv[j]]+w[j]<=n:continue
            R=A[:]
            for z,k in enumerate(A):
                u=op[j][z]
                R[u]=min(R[u],k+w[j])
            gen(j,R,op[j][t],c+w[j])
    gen(1,[0]+[n+1]*(len(V)-1),0,0)
    assert stats[1]<=4*n-1
    print("n, short-free, maxima times n (all and total zero)",n,*stats)
for e in range(7,132,2):
    for v in (F(1),F(e,3),F(e)):
        x=2*min(1,v/e)+2*min(F(1,3),v/e)-F(2,e)-1
        assert F(4)**x.numerator<=v**x.denominator
for p,e in ((2,3),(3,2)):
    r=8
    seq=list(product((0,1),repeat=r))[1:]*(p-1)
    if p==3:seq.pop()
    assert all(sum(a)%p==0 for a in zip(*seq))
    assert max(seq.count(t) for t in set(seq))<p
    # On 0/1 vectors, a zero sum of length at most p has
    # exactly p terms, all identical.
    cost=F(len(seq),p*(p+1)*e)
    assert 4**cost.numerator>(p**(r-1))**cost.denominator
    print("p, r, length, necessary excess divided by e at least",p,r,len(seq),cost)
```

```text
n, short-free, maxima times n (all and total zero) 2 128 7 7
n, short-free, maxima times n (all and total zero) 4 8912 15 14
p, r, length, necessary excess divided by e at least 2 8 255 85/6
p, r, length, necessary excess divided by e at least 3 8 509 509/24
```

```python
from itertools import product,combinations
from fractions import Fraction as F
from math import gcd,lcm
def transpose(A):return tuple(zip(*A))
def mv(A,b):return tuple(sum(x*y for x,y in zip(row,b)) for row in A)
def inverse(A):
 n=len(A)
 A=[[F(x) for x in a]+[F(i==j) for j in range(n)] for i,a in enumerate(A)]
 d=1
 for i in range(n):
  j=next((j for j in range(i,n) if A[j][i]),None)
  if j is None:return 0,None
  if i!=j:A[i],A[j]=A[j],A[i];d=-d
  u=A[i][i];d*=u;A[i]=[x/u for x in A[i]]
  for j in range(n):
   if j!=i and A[j][i]:A[j]=[a-A[j][i]*b for a,b in zip(A[j],A[i])]
 return int(d),tuple(tuple(t[n:]) for t in A)
def norm(v):
 m=lcm(*(x.denominator for x in v));w=[int(x*m) for x in v];g=gcd(*w)
 return tuple(x//g for x in w)
def delta(N):
 return max(abs(inverse([a[:-1] for a in V])[0]) for V in combinations(N,5))
V=[tuple(map(int,f'{x:05b}1')) for x in [0,7,9,17,18,20,27,29]]
h=(2,1,1,1,2,3)
# Enumerate simplices by nonzero minors. Their facet inequalities are rows of V^{-1};
# those valid for all columns are facets of hull, all attained this way.
T=[];G=set();stats=[]
for I in combinations(range(8),6):
 A=transpose([V[i] for i in I]);d,R=inverse(A)
 if not d:continue
 T.append(R)
 N=set(map(norm,R))
 G.update(v for v in N if min(mv(V,v))>=0)
 t=mv(R,h)
 if min(t)>=0:stats.append((I,abs(d),min(t),delta(N)))
# Don't use global G to test any split. Check that no vertex can be stripped
# as every split with total height three necessarily has a height-one split.
split=[v for v in V if any(min(mv(R,tuple(a-b for a,b in zip(h,v))))>=0 for R in T)]
print('simplex',len(T),'facets',len(G),'Gh',sorted(mv(G,h)),'Deltas',delta(G),stats,'split',split)
assert not split and len(stats)==6 and all(B[1:]==(3,F(1,3),81) for B in stats)
for v in V:
 rows=[r for r in G if sum(x*y for x,y in zip(v,r))==0]
 scale=max(abs(inverse([a[:-1] for a in z])[0]) for z in combinations(rows,5))
 print('vertex',v,'scale',scale)
 assert scale==27
L=[set(),set(V)]
for q in range(2,6):
 layer={x+(q,) for x in product(range(q+1),repeat=5) if min(mv(G,x+(q,)))>=0}
 sums={tuple(a+b for a,b in zip(x,y))for t in range(1,q//2+1) for x in L[t] for y in L[q-t]}
 print(q,len(layer),len(layer-sums))
 assert q<=3 or not layer-sums
 L.append(layer)
```

```text
simplex 12 facets 7 Gh [1, 1, 1, 2, 2, 2, 2] Deltas 27 [((0, 1, 2, 3, 4, 7), 3, Fraction(1, 3), 81), ((0, 1, 2, 3, 5, 6), 3, Fraction(1, 3), 81), ((0, 1, 3, 4, 6, 7), 3, Fraction(1, 3), 81), ((0, 1, 3, 5, 6, 7), 3, Fraction(1, 3), 81), ((1, 2, 3, 4, 5, 6), 3, Fraction(1, 3), 81), ((1, 2, 3, 4, 5, 7), 3, Fraction(1, 3), 81)] split []
vertex (0, 0, 0, 0, 0, 1) scale 27
vertex (0, 0, 1, 1, 1, 1) scale 27
vertex (0, 1, 0, 0, 1, 1) scale 27
vertex (1, 0, 0, 0, 1, 1) scale 27
vertex (1, 0, 0, 1, 0, 1) scale 27
vertex (1, 0, 1, 0, 0, 1) scale 27
vertex (1, 1, 0, 1, 1, 1) scale 27
vertex (1, 1, 1, 0, 1, 1) scale 27
2 35 2
3 114 3
4 304 0
5 700 0
```

</details>

<details>
<summary>日数の生成、余りの判定、状態の列挙、使用列の境界</summary>

```python
from math import gcd,comb
from itertools import combinations, product

def largest_gap(A):
    m=min(A)
    if m==1:return -1
    days={0}
    for j in range(1,100):
        if any(j-a in days for a in A):days.add(j)
        if all(j-i in days for i in range(m)):return j-m
    raise ValueError(A)

for g in range(1,8):
    rows=[]
    for size in range(1,8):
        for A in combinations(range(1,8),size):
            if gcd(*A)!=g:continue
            extra=[tuple(i for i in range(1,d+1) if i%p)
                   for p,d in [(2,9),(3,6),(5,5),(7,7)] if g%p==0]
            for B in product(*extra):
                assert gcd(*A,*B)==1
                rows.append((largest_gap(A+B),A,B))
    r=max(rows)
    print("g, choices, max with example",g,len(rows),r)
    if g==1:print("over ten",sorted((A,x) for x,A,B in rows if x>10))

for delta in (8,9,14):
    for r in (4,6,12):
        u=next(l for l in range(1,30) if comb(l+r,r)*delta**2<4**l)
        assert 4*(u+1)>u+1+r
        print("Delta,r,max extra",delta,r,u-1)
```

```text
g, choices, max with example 1 116 (29, (6, 7), ())
over ten [((3, 6, 7), 11), ((3, 7), 11), ((4, 5), 11), ((4, 7), 17), ((5, 6), 19), ((5, 7), 23), ((6, 7), 29)]
g, choices, max with example 2 25 (11, (4, 6), (9,))
g, choices, max with example 3 8 (7, (3, 6), (5,))
g, choices, max with example 4 5 (23, (4,), (9,))
g, choices, max with example 5 4 (11, (5,), (4,))
g, choices, max with example 6 20 (19, (6,), (5, 5))
g, choices, max with example 7 6 (29, (7,), (6,))
Delta,r,max extra 8 4 7
Delta,r,max extra 8 6 9
Delta,r,max extra 8 12 15
Delta,r,max extra 9 4 7
Delta,r,max extra 9 6 9
Delta,r,max extra 9 12 15
Delta,r,max extra 14 4 8
Delta,r,max extra 14 6 10
Delta,r,max extra 14 12 16
```

```python
from array import array
from bisect import bisect_left
from itertools import combinations,combinations_with_replacement,product
from math import comb,gcd

def det(A):
    T=list(map(list,A))
    s=h=1
    for j in range(len(T)):
        i=next((i for i in range(j,len(T)) if T[i][j]),None)
        if i is None:return 0
        if i!=j:T[j],T[i]=T[i],T[j];s=-s
        v=T[j][j]
        for i in range(j+1,len(T)):
            for k in range(j+1,len(T)):
                T[i][k]=(T[i][k]*v-T[i][j]*T[j][k])//h
        h=v
    return s*h

def sub(u,v,a=1):
    return tuple(x-a*y for x,y in zip(u,v))

# One level of the search over upper digits. Combinations of up to 10.
def pack(V,b):
    N=len(V); lim=tuple(10*d//4 for d in b)
    def encode(x):
        c=0
        for a,u in zip(x,lim):
            assert 0<=a<=u
            c=c*(1+u)+a
        assert c<2**39
        return c
    def size(i,k):return comb(N-i+k,k)
    def gen(i,k,x,id):
        yield (encode(x)<<24)+id
        if k:
            id+=1
            for j in range(i,N):
                y=sub(x,V[j],-1)
                if all(a<=d for a,d in zip(y,lim)):yield from gen(j,k-1,y,id)
                id+=size(j,k-1)
    def recover(id):
        i=0;y=[0]*N
        for k in range(10,0,-1):
            if id==0:break
            id-=1
            while id>=size(i,k-1):
                id-=size(i,k-1);i+=1
            y[i]+=1
        assert id==0
        return y
    # The test uses Python sorting. Heapsort in a fixed array also works.
    table=array("Q",sorted(gen(0,10,(0,)*len(b),0)))
    def query(x):
        word=encode(x)<<24
        i=bisect_left(table,word)
        if i<len(table) and table[i]<word+2**24:return recover(table[i]%(2**24))
    return len(table),query

def check(V,b):
    r=len(b);N=len(V)
    minors={I:det([V[i] for i in I]) for I in combinations(range(N),r)}
    G=gcd(*minors.values())
    I=next(I for I,d in minors.items() if d//G%2)
    J=sorted(set(range(N))-set(I))
    U=[V[i] for i in I]
    inv=pow(minors[I]//G,-1,4)
    def coords(x):
        s=[det(U[:i]+[x]+U[i+1:]) for i in range(r)]
        assert all(a%G==0 for a in s)
        return tuple((a//G)*inv%4 for a in s)
    c=coords(b)
    T=[coords(V[j]) for j in J]
    count,lookup=pack(V,b)
    probes=extra=0
    def solve(q):
        nonlocal probes,extra
        for p in product(range(4),repeat=len(J)):
            z=[0]*N
            for j,v in zip(J,p):z[j]=v
            for i,u,row in zip(I,c,zip(*T) if J else [()]*r):
                z[i]=(q*u-sum(x*y for x,y in zip(p,row)))%4
            f=5*q-sum(z)
            assert f%4==0
            if f<0:continue
            w=tuple(q*d-sum(y*t for y,t in zip(z,col)) for d,col in zip(b,zip(*V)))
            assert all(x%4==0 for x in w)
            if min(w)<0:continue
            w=tuple(x//4 for x in w)
            a=max(0,f//4-10)
            for h in combinations_with_replacement(range(N),a):
                u=w
                for i in h:u=sub(u,V[i])
                if min(u)<0:continue
                probes+=1;extra+=int(a>0)
                y=lookup(u)
                if y is None:continue
                for i in h:y[i]+=1
                ans=tuple(k+4*e for k,e in zip(z,y))
                assert sum(ans)==5*q
                assert all(sum(t*s for t,s in zip(ans,row))==q*d for row,d in zip(zip(*V),b))
                return ans
    S=[q for q in range(1,11) if solve(q)]
    print("r,N,gcd,records,probes,extra,days",r,N,G,count,probes,extra,S)
    return S

A=((3,2,3),(3,3,2),(2,1,1),(1,3,1),(1,1,3))
B=((2,1,2),(3,3,2),(2,4,2),(1,1,3),(0,2,1))
for R,days in [(A,[6,7,10]),(B,[6,7])]:
    V=[c+(8-sum(c),) for c in R+((0,0,0),)]
    assert check(V,(1,1,1,37))==days

edges=[(i,i) for i in range(5)]+[(i,(i+1)%5) for i in range(5)]+[(1,0),(2,1),(3,2)]
def col(a,i,j):
    c=a+tuple(int(t==i) for t in range(1,5))+tuple(int(t==j) for t in range(1,5))
    return c+(8-sum(c),)
V=[col(a,max(i-2,0),0) for i,a in enumerate(A)]
V.extend(col((0,0,0),i,j) for i,j in edges)
assert check(V,(1,)*11+(29,))==[6,7,10]
assert check([(8,)],(40,))==list(range(1,11))
print("packed",12*(1+100/12),112**12<2**39*12**12,comb(28,10),8*comb(28,10))
print("additional probes",comb(23,6)*18+comb(19,2)**2+18**2)
```

```text
r,N,gcd,records,probes,extra,days 4 6 8 21 9 3 [6, 7, 10]
r,N,gcd,records,probes,extra,days 4 6 8 31 14 5 [6, 7]
r,N,gcd,records,probes,extra,days 12 18 8 65933 608 0 [6, 7, 10]
r,N,gcd,records,probes,extra,days 1 1 8 11 10 2 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
packed 112.0 True 13123110 104984880
additional probes 1846611
```

```python
from itertools import combinations
from math import comb,gcd
from collections import Counter

def plus(x,y):return tuple(i+j for i,j in zip(x,y))
def neg(x):return tuple(-t for t in x)
def scale(M,I):
    # A basis inverse times M, scaled by the absolute determinant.
    r=len(I); A=list(map(list,zip(*M)))
    h=1
    for i,j in enumerate(I):
        k=next((k for k in range(i,r) if A[k][j]),None)
        if k is None:return None
        A[i],A[k]=A[k],A[i]
        u=A[i][j]
        for l in range(r):
            if i!=l:
                m=A[l][j]
                A[l]=[(x*u-m*y)//h for x,y in zip(A[l],A[i])]
        h=u
    if h<0:A=[neg(row) for row in A]
    return abs(h),A

def states(V,b):
    M=V+[neg(b)]
    n=len(M);r=len(b);Z=(0,)*r
    out=set()
    ds=Counter()
    for I in combinations(range(n),r):
        T=scale(M,I)
        if T is None:continue
        d,A=T
        ds[d]+=1
        assert all(A[i][j]==d*(i==l) for i in range(r) for l,j in enumerate(I))
        positive=[next(x for x in row if x)>0 for row in A]
        s=Z
        H=set()
        for j in range(n):
            if j in I:continue
            k=next((i for i,l in enumerate(I) if l<j and A[i][j]),None)
            if k is not None and A[k][j]>0:s=plus(s,M[j])
            H.add(tuple(row[j]%d for row in A))
        H.discard(Z)
        G={Z};todo=[Z]
        while todo:
            p=todo.pop()
            for a in H:
                y=tuple((x+u)%d for x,u in zip(p,a))
                if y not in G:G.add(y);todo.append(y)
        for p in G:
            lam=[d if not u and not z else u for u,z in zip(p,positive)]
            u=tuple(sum(w*t for w,t in zip(lam,row)) for row in zip(*(M[i] for i in I)))
            assert all(t%d==0 for t in u)
            a=plus(s,tuple(t//d for t in u))
            assert a not in out
            out.add(a)
    assert Z in out and len(out)==sum(k*v for k,v in ds.items())//gcd(*ds)
    return out

def walk(V,b,H):
    K=states(V,b)
    steps=[neg(v) for v in V]+[b]
    lim=[v+sum(r) for v,r in zip(b,zip(*V))]
    def enc(x):
        t=0
        for z,h in zip(x,lim):
            assert -h<=z<=h
            t=t*(2*h+1)+h+z
        assert t<1<<60
        return t
    Z=enc((0,)*len(b)); keys=sorted(map(enc,K)); pos={v:j for j,v in enumerate(keys)}
    arcs=[[] for _ in K]
    for step in steps:
        t=enc(step)-Z
        for j,u in enumerate(keys):
            if u+t in pos:arcs[j].append(pos[u+t])
    seen={pos[Z]}; hit={0}
    for t in range(1,6*H+1):
        seen={k for j in seen for k in arcs[j]}
        if pos[Z] in seen:
            assert t%6==0
            hit.add(t//6)
    print("r,N,states,edges,first successes",len(b),len(V),len(K),sum(map(len,arcs)),sorted(hit)[:12])
    return hit

def check(V,b,gen,H=70):
    S={0}
    for q in range(1,H+1):
        if any(q-t in S for t in gen):S.add(q)
    assert walk(V,b,H)==S

for R,gen in [(((3,2,3),(3,3,2),(2,1,1),(1,3,1),(1,1,3)),[6,7,10]),
              (((2,1,2),(3,3,2),(2,4,2),(1,1,3),(0,2,1)),[6,7])]:
    check([c+(8-sum(c),) for c in R+((0,0,0),)],(1,1,1,37),gen,365)

for a in range(3,9):
    h=a-1 if a<8 else 5
    V=[(a-1,8-a,0,1),(a-2,10-a,0,0),(a-1,8-a,1,0),(h,6-h,1,1),
       (2,2,3,1),(2,2,1,3),(0,6,1,1)]
    check(V,(1,29,5,5),[h,2*a,3*a],365)

V=[(1,1,1,5),(5,1,1,1),(1,5,1,1),(1,1,5,1)]
check(V,(7,7,7,19),[2],21)
for delta in (14,20,24,28,32):
    print("Delta, maximum and rank",delta,max((delta*(comb(18,r)+5*comb(17,r-1)),r) for r in range(1,13)))
assert 380**12<12**12*2**60



A=((3,2,3),(3,3,2),(2,1,1),(1,3,1),(1,1,3))
edges=[(i,i) for i in range(5)]+[(i,(i+1)%5) for i in range(5)]+[(1,0),(2,1),(3,2)]
def col(a,i,j):
    c=a+tuple(int(t==i) for t in range(1,5))+tuple(int(t==j) for t in range(1,5))
    return c+(8-sum(c),)

V=[col(a,max(i-2,0),0) for i,a in enumerate(A)]
V.extend(col((0,0,0),i,j) for i,j in edges)
b=(1,)*11+(29,)
assert all(sum(c)==8 and min(c)>=0 for c in V)

check(V,b,[6,7,10],21)
```

```text
r,N,states,edges,first successes 4 6 458 1374 [0, 6, 7, 10, 12, 13, 14, 16, 17, 18, 19, 20]
r,N,states,edges,first successes 4 6 518 1554 [0, 6, 7, 12, 13, 14, 18, 19, 20, 21, 24, 25]
r,N,states,edges,first successes 4 7 554 2216 [0, 2, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15]
r,N,states,edges,first successes 4 7 790 3160 [0, 3, 6, 8, 9, 11, 12, 14, 15, 16, 17, 18]
r,N,states,edges,first successes 4 7 1026 4104 [0, 4, 8, 10, 12, 14, 15, 16, 18, 19, 20, 22]
r,N,states,edges,first successes 4 7 1262 5048 [0, 5, 10, 12, 15, 17, 18, 20, 22, 23, 24, 25]
r,N,states,edges,first successes 4 7 1498 5992 [0, 6, 12, 14, 18, 20, 21, 24, 26, 27, 28, 30]
r,N,states,edges,first successes 4 7 1504 6016 [0, 5, 10, 15, 16, 20, 21, 24, 25, 26, 29, 30]
r,N,states,edges,first successes 4 4 12 12 [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20]
Delta, maximum and rank 14 (2382380, 9)
Delta, maximum and rank 20 (3403400, 9)
Delta, maximum and rank 24 (4084080, 9)
Delta, maximum and rank 28 (4764760, 9)
Delta, maximum and rank 32 (5445440, 9)
r,N,states,edges,first successes 12 18 94124 658868 [0, 6, 7, 10, 12, 13, 14, 16, 17, 18, 19, 20]
```

```python
from math import gcd,comb
from itertools import combinations, combinations_with_replacement,product
from fractions import Fraction as F
def rank(M):
    A=[list(map(F,v))for v in M]
    k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:continue
        A[i],A[k]=A[k],A[i]
        for i in range(k+1,len(A)):
            w=A[i][j]/A[k][j]
            if w:A[i]=[x-w*y for x,y in zip(A[i],A[k])]
        k+=1
    return k
def det(A):
    if len(A)==1:return A[0][0]
    return sum((-1)**j*v*det([x[:j]+x[j+1:] for x in A[1:]])
               for j,v in enumerate(A[0]) if v)
def test(V,b):
    N=len(V);r=len(b);ds=[];R=set()
    for I in combinations(range(N),r):
        T=[V[i] for i in I]
        d=det(T)
        if not d:continue
        ds.append(abs(d))
        a=[det(T[:i]+[b]+T[i+1:])for i in range(r)]
        if any(t*d<0 for t in a):continue
        g=gcd(*a,d);x=[0]*N
        for i,j in zip(I,a):x[i]=abs(j)//g
        R.add((abs(d)//g,tuple(x)))
    facets=[i for i in range(N) if any(x[i]==0 for k,x in R)
            and rank([x for k,x in R if x[i]==0])==N-r]
    print("r,N,gcd,Delta",r,N,gcd(*ds),max(ds)//gcd(*ds))
    print("rays and facets",sorted(k for k,x in R),facets)
    print("first",min(R))
    assert all(any(x[i] for k,x in R)for i in range(N))
    return R
T=((0,0,1,1,0,1,0,0),(0,3,1,1,3,0,1,1),(4,1,0,5,4,3,7,0),(4,4,6,1,1,4,0,7))
V=list(zip(*T)); b=(1,10,14,15)
def total(I):return tuple(sum(row[i] for i in I)for row in T)
R=test(V,b)
ones=total(range(8))
print("ones",ones,"representations",sum(total(I)==ones for I in combinations_with_replacement(range(8),8)))
print("first days",[sum(total(I)==tuple(q*x for x in b) for I in combinations_with_replacement(range(8),5*q))for q in (1,2,3)])
C=[[(2,3,2),(7,0,0)],[(4,1,2),(7,0,0)],[(5,0,2),(5,2,0)],
   [(1,5,1),(7,0,0)],[(0,7,0),(7,0,0),(0,6,1)]]
V=[tuple(int(i==j)for j in range(5))+tuple(v[:2]) for i,G in enumerate(C) for v in G]
b=(1,1,1,1,1,24,5)
R=test(V,b)
def total2(c):
    return tuple(sum(z*x for z,x in zip(c,row)) for row in zip(*V))
options=[[p for p in product(range(len(G)+1),repeat=len(G))if sum(p)==len(G)]for G in C]
ans=[sum(z,())for z in product(*options) if total2(sum(z,()))==total2((1,)*11)]
print("representations",ans)
for q in range(1,14):
    S={(0,0)}
    for G in C:
        E=set()
        for n in product(range(q+1),repeat=len(G)-1):
            if sum(n)>q:continue
            w=n+(q-sum(n),)
            E.add(tuple(sum(i*j for i,j in zip(r,w))for r in list(zip(*G))[:2]))
        S={(x+a,y+b0)for x,y in S for a,b0 in E}
    assert ((24*q,5*q) in S)==(q>=7)
print("first interval 7 to 13")
for d in (8,9,14,20,24,28,32):
    def extra(r):return max(l for l in range(25) if 4**l<=d*d*comb(r+l,r))
    print("Delta, cost, slots",d,extra(6),max(min(18-r,extra(r)) for r in range(1,13)))
```

```text
r,N,gcd,Delta 4 8 8 15
rays and facets [3, 3, 3, 3, 3, 6, 6, 6, 6, 10, 10, 10, 10, 14, 14] [0, 1, 2, 3, 4, 5, 6, 7]
first (3, (0, 1, 0, 0, 8, 3, 0, 3))
ones (3, 10, 24, 27) representations 1
first days [0, 6, 18]
r,N,gcd,Delta 7 11 1 14
rays and facets [7, 7, 9, 9, 11, 12, 14] [1, 3, 5, 6, 8, 10]
first (7, (6, 1, 7, 0, 7, 0, 2, 5, 0, 7, 0))
representations [(1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1)]
first interval 7 to 13
Delta, cost, slots 8 9 10
Delta, cost, slots 9 9 10
Delta, cost, slots 14 10 11
Delta, cost, slots 20 11 11
Delta, cost, slots 24 11 11
Delta, cost, slots 28 11 11
Delta, cost, slots 32 12 12
```

</details>

<details>
<summary>各場所の指数が初めて異なる日</summary>

```python
from itertools import combinations,product
def lines(p,t):
    q=p**(t+1)
    return {(1,y) for y in range(q) if (1+y*y)%p}|{(y,1) for y in range(0,q,p)}
for p in (2,3,5,7,11):
    sizes=[len(lines(p,t)) for t in range(3)]
    assert sizes==[sizes[0]*p**t for t in range(3)]
    print("p and lines at levels 0,1,2",p,sizes)
def days(V,b,N):
    S=1;answer={0}
    for j in range(1,N+1):
        T=0
        for w in V:T|=S<<w
        S=T
        if (S>>(b*j))&1:answer.add(j)
    return answer
def blocks(A,K):
    V={2*x for x in A}
    for n in range(min(len(A),K)+1):
        V.update(map(sum,combinations(A,n)))
    return V
for L in (2,3,5,7,11,20,31):
    b=9*L+1; H=b*(L+1)
    N=2*L+3
    results=[]
    for n in (1,2):
        A=[1]+[2*L]*(5-n)+[3*L]*n+[H]
        ordinary={sum(v) for v in product([0]+A,repeat=2)}
        assert ordinary==blocks(A,2)
        ok=days(ordinary,b,N)
        assert min(ok-{0})==L+1
        profiles={}
        for p in (2,3,5,7,11):
            alpha=[None]*(N+1)
            for t in range(3):
                K=len(lines(p,t))
                acc=days(blocks(A,K),b,N)
                for j in acc:
                    if alpha[j] is None:alpha[j]=t
            assert None not in alpha
            profiles[p]=alpha
        results.append((ok,profiles))
    (u,P),(v,Q)=results
    assert u==v and all(P[p][:L]==Q[p][:L] for p in P)
    assert (P[2][L],Q[2][L])==(2,1)
    print("L,first unit,exponents at L",L,min(u-{0}),[(p,P[p][L],Q[p][L]) for p in P])

# The target can exceed every individual weight.
from math import gcd
for L in (2,4,5,7,8,11,13):
    D=2*L+1
    b=9*L+1; H=b*(L+1)
    assert gcd(D,H)==1
    for n in (1,2):
        A=[1]+[2*L]*(5-n)+[3*L]*n+[H]
        A1=[D*w for w in A[:-1]]+[H]
        assert max(A1)<D*b
        for K in (2,4,5,7):
            before=days(blocks(A,K),b,L)
            after=days(blocks(A1,K),D*b,L+1)
            assert before==after-{L+1} and L+1 in after
    print("below target",L,D*b,H)
```

```text
p and lines at levels 0,1,2 2 [2, 4, 8]
p and lines at levels 0,1,2 3 [4, 12, 36]
p and lines at levels 0,1,2 5 [4, 20, 100]
p and lines at levels 0,1,2 7 [8, 56, 392]
p and lines at levels 0,1,2 11 [12, 132, 1452]
L,first unit,exponents at L 2 3 [(2, 2, 1), (3, 1, 0), (5, 1, 0), (7, 0, 0), (11, 0, 0)]
L,first unit,exponents at L 3 4 [(2, 2, 1), (3, 1, 0), (5, 1, 0), (7, 0, 0), (11, 0, 0)]
L,first unit,exponents at L 5 6 [(2, 2, 1), (3, 1, 0), (5, 1, 0), (7, 0, 0), (11, 0, 0)]
L,first unit,exponents at L 7 8 [(2, 2, 1), (3, 1, 0), (5, 1, 0), (7, 0, 0), (11, 0, 0)]
L,first unit,exponents at L 11 12 [(2, 2, 1), (3, 1, 0), (5, 1, 0), (7, 0, 0), (11, 0, 0)]
L,first unit,exponents at L 20 21 [(2, 2, 1), (3, 1, 0), (5, 1, 0), (7, 0, 0), (11, 0, 0)]
L,first unit,exponents at L 31 32 [(2, 2, 1), (3, 1, 0), (5, 1, 0), (7, 0, 0), (11, 0, 0)]
below target 2 95 57
below target 4 333 185
below target 5 506 276
below target 7 960 512
below target 8 1241 657
below target 11 2300 1200
below target 13 3186 1652
```

</details>

<details>
<summary>独立反証1　任意の高さと三行までの核</summary>

```python
# Python 3.10+. No reads, writes, network or third-party libraries.
# Run: python3 -I -B - < r16attack.py
# Deterministic. In all four searches the tests use only exact integers.
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd, lcm, prod
from random import Random

@lru_cache(65536)
def h(t,delta):
    # floor((t/2)*log_2(delta/t)) from the binary length of floor((delta/t)^t).
    assert 1 <= t <= delta
    return t+((delta**t//t**t).bit_length()-1)//2

def dot(a,b):return sum(i*j for i,j in zip(a,b))

def tiny():
    # K is the triangle inequalities, so all coordinates are nonnegative.
    G=((1,1,-1),(1,-1,1),(-1,1,1)); k=(1,1,3)
    def cross(u,v):return tuple(u[(j+1)%3]*v[(j+2)%3]-u[(j+2)%3]*v[(j+1)%3] for j in range(3))
    rays=set();minors=[]
    for u,v in combinations(G,2):
        p=cross(u,v); minors.append(abs(dot(k,p)))
        p=tuple(z//gcd(*p) for z in p)
        if min(dot(row,p) for row in G)<0:p=tuple(-z for z in p)
        assert min(dot(row,p) for row in G)==0
        rays.add(p)
    delta=max(minors);D=max(dot(k,p) for p in rays)
    by_grade=[[] for _ in range(6)]
    for x in product(range(6),repeat=3):
        if dot(k,x)<=5 and all(dot(g,x)>=0 for g in G):by_grade[dot(k,x)].append(x)
    print('A. G, k, rays, minors =', G,k,sorted(rays),minors)
    print('   slices 0..5 =',by_grade)
    for c in ((0,0,0),(0,0,1)):
        inf=float('inf');f=[min((dot(c,x) for x in S),default=inf) for S in by_grade]
        assert min(dot(c,p) for p in rays)==0  # rho = 0
        m=next(j for j in range(1,6) if f[j]==0);L=max(D,h(m,delta))
        rhs=min(f[j]+f[5-j] for j in range(1,L+1))
        assert (D,delta,m,L,h(D,delta))==(4,8,2,4,6) and f[5]<rhs
        print('   c, f, D, delta, m, L, h(D), rhs(5) =',c,f,D,delta,m,L,h(D,delta),rhs)

    # Take the product with u>=0, grade k4=k+u and cost c4=k4+z+2u.
    # The old minors reappear, and the added one is |det G|=4. All grades
    # feasible, rho=1, unique cheapest ray (1,1,0,0), m=2. The recurrence
    # still fails with a finite RHS and strictly positive cost off the origin.
    assert abs(dot(G[0],cross(G[1],G[2])))==4
    f4=[min(q+2*u+z for u in range(q+1) for x,y,z in by_grade[q-u]) for q in range(6)]
    rhs4=min(f4[j]+f4[5-j] for j in range(1,L+1))
    assert f4==[0,3,2,5,4,6] and rhs4==7
    print('   product with u>=0, k4=k+u, c4=k4+z+2u, f4 and rhs(5) =',f4,rhs4)

# In dimensions <=2 every nonray atom has grade <=D. In dimension 2,
# write x=alpha*r+beta*s in the half-open parallelogram of primitive rays.
# Its N lattice points have distinct first (and second) coefficients i/N,
# 0<=i<N, by primitivity of the opposite ray. The sets below alpha and
# beta (inclusive) intersect only in 0,x. Thus N*(alpha+beta)+2<=N+2.
# This proves that the first failure above is in minimal dimension.

# Parity family. Lattice y_1=...=y_d mod 2, Gx=y with y_1=x_1,
# y_j=x_1+2*x_j, k=sum w_i*y_i/2. Primitive rays 2e_i, sole nonray
# atom 1^d. Delta=2^(d-2)*max w_i. Test both c=0 and a cost exposing
# each different ray weight. An atom at q is an obstruction exactly when
# there is no ray-only representation of that grade of cost <= its cost.
def parity():
    counts=Counter();best=None
    for d,b in [(3,16),(4,12),(5,9),(6,8),(7,7),(8,6)]:
        for w in combinations_with_replacement(range(1,b+1),d):
            q,t=divmod(sum(w),2)
            if t or gcd(q,*w[1:])!=1:continue
            counts['cones']+=1;D=w[-1];delta=D<<(d-2)
            assert q<=h(D,delta)
            if q==h(D,delta):counts['equal_floor']+=1
            for m0 in (None,*sorted(set(w))):
                m=w[0] if m0 is None else m0
                L=max(D,h(m,delta));counts['costs']+=1
                if q<=L:continue
                # Cost sum y_i except the cheapest coordinate, or identically zero.
                val=0 if m0 is None else d-1
                f=[0]+[val+1]*q
                for i in range(1,q+1):
                    f[i]=min((f[i-a]+(0 if m0 is None or a==m else 2) for a in w if a<=i),default=val+1)
                if f[q]>val:
                    counts['fail_1']+=1
                    if m0 is None:counts['zero_cost_fail_1']+=1
                    x=(d,q,delta,w,m0 is not None,m)
                    if best is None or x<best:best=x
    print('B. parity =',dict(counts),'smallest (d,q,delta,w,c!=0,m) =',best)
    # d odd, w=(2,2d,...,2d). Every ray has even grade. First odd grade is q.
    # Also test the exact equality family w=(2,...,2) in large odd dimension.
    for d in (3,5,17,127,1025):
        D=2*d;delta=D<<(d-2);q=1+d*(d-1);L=max(D,h(2,delta))
        assert q%2==1 and q>L and h(2,2<<(d-2))==d
        # delta/D=2^(d-2), so h(D)=d^2 without huge powers.
        assert q<=d*d
        print('   extremes (d,L,q,h(D),equal-weight tight grade) =',(d,L,q,d*d,d))

# Uniform certificate for (2). Suppose x=sum_i lambda_i*r_i with primitive
# rays r_i, and delta >= h_i*k(r_i) where h_i are positive integers. Then
# k(x)/D <= sum_i lambda_i min(1,T/h_i), T=delta/D >=1. Subtract
# 1+log_2(T)/2. On intervals between knots 1,h_i this is convex, and
# after the last knot it is decreasing. Suffices to check knots. A lower
# bound on log_2(g) with 8 binary fractional digits makes the test stricter.
# Each weighted term below is v_i*min(g,h_i)/den with v_i nonnegative.
@lru_cache(None)
def lower(g):return 512+(g**256).bit_length()-1

def uniform(terms,den):
    return all(512*sum(min(g,h)*v for v,h in terms)<=den*lower(g)
               for g in {1,*(h for v,h in terms)})

# All simplicial cones whose square matrix G of facet rows has |det|=N
# up to LIMIT, in every dimension. The image of M is L=G Z^d. Atoms in
# L intersect the orthant are minimal zero-sum sequences in Z^d/L.
# Each coordinate class has order n_i. The ray n_i*e_i gives multiplier
# h_i=N/n_i by Cramer's rule. One term per symbol, lambda_i=1/n_i.
# Collapsing equal classes does not affect the upper bound. A zero symbol
# is a ray. Additional rows can only increase delta.
def groups(N,lo=1):
    for a in range(lo if lo>1 else 2,N+1,lo):
        yield (a,)
        for tail in groups(N//a,a):yield (a,)+tail

def group_check(G):
    els=list(product(*(range(n) for n in G)));idx={v:i for i,v in enumerate(els)};N=len(els)
    neg=[idx[tuple(-x%n for x,n in zip(v,G))] for v in els]
    add=[[idx[tuple((x+y)%n for x,y,n in zip(u,v,G))] for u in els] for v in els]
    mult=[N//lcm(*(n//gcd(n,x) for n,x in zip(G,v))) for v in els]
    @lru_cache(None)
    def good(p):return uniform(tuple((1,h) for h in p),N)
    cnt=0;node=0
    def visit(seq,sums,total):
        nonlocal cnt,node
        node+=1;lo=seq[-1] if seq else 1;z=neg[total]
        # The sum of a zero-sum-free sequence is attained only by the whole
        # sequence, so adjoining its inverse closes a minimal zero-sum.
        if z>=lo:
            cnt+=1
            assert good(tuple(sorted(mult[i] for i in seq+(z,)))),(G,seq,z)
        for j in range(lo,N):
            if neg[j] in sums:continue
            row=add[j];visit(seq+(j,),sums|{row[x] for x in sums},row[total])
    visit((),{0},0)
    return cnt,node

def simple(N):
    ans=[group_check(G) for G in groups(N)]
    print('C. all finite abelian groups of orders 2..%d, groups/minimal sequences/free prefixes ='%N,
          len(ans),sum(t[0] for t in ans),sum(t[1] for t in ans),flush=True)

# Rank-one kernels A*x=B*y, x,y>=0. Work on M=ker_Z(A,-B),
# with gcd(A,B)=1. Lattice coordinates make this an ordinary full
# dimensional pointed cone. Restrict to full-support atoms. If the current
# partial sum is <=0, add a positive term, else subtract a negative term.
# All pre-final partial sums of an atom are distinct in [1-max B,max A].
# Therefore sum x<=max B, sum y<=max A. A proper common subset sum is
# exactly a decomposition. Every transportation plan of amounts A_i*x_i
# to B_j*y_j gives a ray expansion: the flow f on (i,j) has coefficient
# lambda=f*gcd(A_i,B_j)/(A_i*B_j), with multiplier h=gcd(A_i,B_j).
@lru_cache(1800)
def table(a,lim):
    T={}
    def rec(i,rem,counts,s,bits):
        if i==len(a):T.setdefault(s,[]).append((counts,bits));return
        u=a[i];x=bits
        for j in range(1,rem+2+i-len(a)):
            x|=x<<u;rec(i+1,rem-j,counts+(j,),s+u*j,x)
    rec(0,lim,(),0,1)
    return T

def plans(A,B,X,Y):
    H=lcm(*A)*lcm(*B)
    for L in permutations(range(len(A))):
        for R in permutations(range(len(B))):
            li=ri=0;z={};la=L[li];rb=R[ri];p=A[la]*X[la];q=B[rb]*Y[rb]
            while True:
                t=min(p,q);u=A[la];v=B[rb];g=gcd(u,v)
                z[g]=z.get(g,0)+t*(H//(u*v));p-=t;q-=t
                if not p:
                    li+=1
                    if li==len(A):break
                    la=L[li];p=A[la]*X[la]
                if not q:ri+=1;rb=R[ri];q=B[rb]*Y[rb]
            if uniform(tuple((v,g) for g,v in z.items()),H):return True
    return False

def rank_one(N,P,Q):
    cnt=Counter()
    for C in combinations(range(1,N+1),P+Q):
        if gcd(*C)>1:continue
        for A in combinations(C,P):
            if P==Q and A[0]!=C[0]:continue
            B=tuple(i for i in C if i not in A)
            cnt['sets']+=1;left=table(A,max(B));right=table(B,max(A))
            for s in left.keys() & right.keys():
                for X,x in left[s]:
                    for Y,y in right[s]:
                        cnt['solutions']+=1
                        if (x&y).bit_count()!=2:continue
                        cnt['atoms']+=1
                        assert plans(A,B,X,Y),(A,B,X,Y)
    print('D. full-support only, (max coefficient, positives, negatives) =',(N,P,Q),dict(cnt),flush=True)
    table.cache_clear()

# Rank 2/3 kernels, B stored by columns. The primitive lattice M=ker_Z B
# has rank d=n-r. For each (r+1)-subset J the cofactor vector z, divided
# by the gcd of maximal minors of B, gives one determinant |k.z| used
# in delta. This follows by choosing a unimodular kernel basis completion.
# Each sign-definite z gives a ray v with delta >= gcd(z)*k(v), and every
# primitive extremal ray occurs by extending its support to rank r.
def det(A):
    if len(A)==2:
        (a,b),(c,d)=A; return a*d-b*c
    (a,b,c),(d,e,f),(g,h,i)=A;return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def circuits(B):
    n=len(B);r=len(B[0]);m={J:det(tuple(B[i] for i in J)) for J in combinations(range(n),r)}
    index=gcd(*m.values());rays={};cofs=[]
    if not index:return {},[]
    for J in combinations(range(n),r+1):
        z=[0]*n
        for i,j in enumerate(J):z[j]=(-1 if i&1 else 1)*m[J[:i]+J[i+1:]]//index
        g=gcd(*z)
        if not g:continue
        cofs.append(tuple(z))
        if min(z)<0 and max(z)>0:continue
        v=tuple(abs(a)//g for a in z);rays[v]=max(rays.get(v,0),g)
    return rays,cofs

def tri(rs,dim):
    if not dim:return [()]
    if len(rs)<dim:return []
    v=rs[0];children={};ans=[]
    for j,a in enumerate(v):
        if not a:continue
        left=tuple(x for x in rs if not x[j])
        if left not in children or a<v[children[left]]:children[left]=j
    for left,j in children.items():
        for T in tri(left,dim-1):ans.append(((v,j),)+T)
    return ans

def points(T,mu):
    n=len(T[0][0]);z=(0,)*n
    def rec(i,x,e,terms):
        if i==len(T):
            if any(x) and all(not a%e for a in x):yield tuple(a//e for a in x),terms
            return
        v,j=T[i];f=v[j];den=e*f
        for a in range((-x[j])%e,den,e):
            if a:
                y=tuple(f*r+a*s for r,s in zip(x,v));yield from rec(i+1,y,den,terms+((a,den,mu[v]),))
            else:yield from rec(i+1,x,e,terms)
    return rec(0,z,1,())

# The recursive simplices in tri cover the cone. Subtract a maximal
# nonnegative multiple of v, then recurse on the face with coordinate j
# equal to zero. Lower-dimensional terminal cones can be discarded by
# density. points enumerates each half-open parallelepiped: coordinate j
# is fixed at this step, so try all coefficients <1 making it integral.
# Every nonray atom is inside at least one such parallelepiped.

def cert(t):
    den=lcm(*(b*h for a,b,h in t));I=[(a*(den//(b*h)),h) for a,b,h in t]
    return uniform(I,den)

def alternative(x,mu):
    def rec(y,den,t):
        if not any(y):return cert(t)
        for v,h0 in mu.items():
            if any(a and not b for a,b in zip(v,y)):continue
            j=next(i for i,a in enumerate(v) if a)
            for i,b in enumerate(v):
                if b and y[i]*v[j]<y[j]*b:j=i
            a,b=y[j],v[j];z=tuple(u*b-w*a for u,w in zip(y,v))
            if rec(z,b*den,t+((a,b*den,h0),)):return True
        return False
    return rec(x,1,())

def prices(atoms,rays,cofs,w,C):
    # Primitive grade obtained by dividing by gcd(atom grades): the
    # full-dimensional semigroup spans the lattice as an abelian group.
    raw=[dot(w,x) for x in atoms];a=gcd(*raw);grades=[b//a for b in raw]
    D=max(grades[:len(rays)]);Q=max(grades);C['grades']+=1
    if Q<=D:return
    C['Q>D']+=1
    delta=max(abs(dot(w,z)) for z in cofs)//a
    assert Q<=h(D,delta)
    n=len(w);short=atoms[grades.index(min(grades[:len(rays)]))]
    for c in ((0,)*n,tuple(int(t==0) for t in short),tuple((j*j+1)%5 for j in range(n))):
        A=sorted((g,dot(c,x)) for x,g in zip(atoms,grades))
        m,b=A[0]
        for p,v in A:
            if v*m<b*p:m,b=p,v
        L=max(D,h(m,delta));C['costs']+=1
        if Q<=L:continue
        inf=float('inf');f=[0]+[inf]*Q
        for j in range(1,Q+1):
            f[j]=min((v+f[j-p] for p,v in A if p<=j),default=inf)
            if j>L and f[j]<min(f[p]+f[j-p] for p in range(1,L+1)):
                C['fail_1']+=1
                if not any(c):C['zero_fail_1']+=1
                break

def run(B,C):
    n,r=len(B),len(B[0]);d=n-r;mu,cofs=circuits(B);C['cases']+=1
    if not mu or any(not any(c) for c in zip(*mu)):return
    C['valid']+=1;Ts=tri(tuple(sorted(mu,key=lambda p:(max(p),sum(p),p))),d)
    size=sum(prod(v[j] for v,j in T) for T in Ts)
    assert size>0
    if size>3000:C['budget']+=1;return
    C['tested']+=1;C['simplicial' if d==len(mu) else 'nonsimplicial']+=1
    cand={}
    for T in Ts:
        for x,t in points(T,mu):cand[x]=t
    atoms=list(mu);C['rays']+=len(atoms);C['candidates']+=len(cand)
    for x in sorted(cand,key=sum):
        # Kernel points decompose iff dominated coordinatewise by a smaller atom.
        if any(all(a<=b for a,b in zip(y,x)) for y in atoms):continue
        atoms.append(x);C['nonray']+=1
        if cert(cand[x]):continue
        C['alternative']+=1
        assert alternative(x,mu),(B,x,cand[x])
    if len(atoms)>len(mu):
        prices(atoms,mu,cofs,(1,)*n,C)
        prices(atoms,mu,cofs,tuple(1+(3*i+2)%5 for i in range(n)),C)

def kernels():
    total=Counter()
    cases=[(2,3,2,1500),(2,4,2,1000),(2,5,3,2300),(3,5,2,1300),
           (2,6,2,1200),(3,6,1,1700),(2,4,5,1200),(3,4,3,500)]
    for idx,(r,d,a,N) in enumerate(cases):
        seed=160021+idx;R=Random(seed)
        V=tuple(x for x in product(range(-a,a+1),repeat=r) if any(x));C=Counter()
        for _ in range(N):run(tuple(R.sample(V,r+d)),C)
        total+=C
        print('E. seed,r,d,box,N,valid,skipped,tested,nonray =',seed,r,d,a,N,
              C['valid'],C['budget'],C['tested'],C['nonray'],flush=True)
    print('   kernel totals =',dict(total))

if __name__=='__main__':
    tiny();parity();simple(28)
    for case in [(23,2,2),(14,2,3),(11,2,4),(12,3,3),(11,3,4)]:rank_one(*case)
    kernels();print('All uniform upper bounds for (2) passed within the stated ranges.')
```

```text
A. G, k, rays, minors = ((1, 1, -1), (1, -1, 1), (-1, 1, 1)) (1, 1, 3) [(0, 1, 1), (1, 0, 1), (1, 1, 0)] [8, 8, 4]
   slices 0..5 = [[(0, 0, 0)], [], [(1, 1, 0)], [], [(0, 1, 1), (1, 0, 1), (2, 2, 0)], [(1, 1, 1)]]
   c, f, D, delta, m, L, h(D), rhs(5) = (0, 0, 0) [0, inf, 0, inf, 0, 0] 4 8 2 4 6 inf
   c, f, D, delta, m, L, h(D), rhs(5) = (0, 0, 1) [0, inf, 0, inf, 0, 1] 4 8 2 4 6 inf
   product with u>=0, k4=k+u, c4=k4+z+2u, f4 and rhs(5) = [0, 3, 2, 5, 4, 6] 7
B. parity = {'cones': 3802, 'costs': 17344, 'equal_floor': 20, 'fail_1': 821, 'zero_cost_fail_1': 353} smallest (d,q,delta,w,c!=0,m) = (3, 5, 8, (2, 4, 4), False, 2)
   extremes (d,L,q,h(D),equal-weight tight grade) = (3, 6, 7, 9, 3)
   extremes (d,L,q,h(D),equal-weight tight grade) = (5, 10, 21, 25, 5)
   extremes (d,L,q,h(D),equal-weight tight grade) = (17, 34, 273, 289, 17)
   extremes (d,L,q,h(D),equal-weight tight grade) = (127, 254, 16003, 16129, 127)
   extremes (d,L,q,h(D),equal-weight tight grade) = (1025, 2050, 1049601, 1050625, 1025)
C. all finite abelian groups of orders 2..28, groups/minimal sequences/free prefixes = 44 641515 2819699
D. full-support only, (max coefficient, positives, negatives) = (23, 2, 2) {'sets': 25467, 'solutions': 1658279, 'atoms': 90996}
D. full-support only, (max coefficient, positives, negatives) = (14, 2, 3) {'sets': 19810, 'solutions': 1708283, 'atoms': 12630}
D. full-support only, (max coefficient, positives, negatives) = (11, 2, 4) {'sets': 6930, 'solutions': 492095, 'atoms': 125}
D. full-support only, (max coefficient, positives, negatives) = (12, 3, 3) {'sets': 9230, 'solutions': 1833369, 'atoms': 586}
D. full-support only, (max coefficient, positives, negatives) = (11, 3, 4) {'sets': 11550, 'solutions': 3165047, 'atoms': 4}
E. seed,r,d,box,N,valid,skipped,tested,nonray = 160021 2 3 2 1500 1020 0 1020 988
E. seed,r,d,box,N,valid,skipped,tested,nonray = 160022 2 4 2 1000 823 0 823 1951
E. seed,r,d,box,N,valid,skipped,tested,nonray = 160023 2 5 3 2300 2060 229 1831 31863
E. seed,r,d,box,N,valid,skipped,tested,nonray = 160024 3 5 2 1300 946 101 845 14963
E. seed,r,d,box,N,valid,skipped,tested,nonray = 160025 2 6 2 1200 1157 0 1157 12510
E. seed,r,d,box,N,valid,skipped,tested,nonray = 160026 3 6 1 1700 1475 0 1475 3602
E. seed,r,d,box,N,valid,skipped,tested,nonray = 160027 2 4 5 1200 963 306 657 10171
E. seed,r,d,box,N,valid,skipped,tested,nonray = 160028 3 4 3 500 304 89 215 3612
   kernel totals = {'cases': 10700, 'valid': 8748, 'tested': 8023, 'nonsimplicial': 6181, 'rays': 67219, 'candidates': 424564, 'nonray': 79660, 'grades': 13118, 'simplicial': 1842, 'Q>D': 164, 'costs': 492, 'fail_1': 43, 'zero_fail_1': 16, 'budget': 725, 'alternative': 18}
All uniform upper bounds for (2) passed within the stated ranges.
```

</details>

<details>
<summary>独立反証2　受理作業量と件数</summary>

```python
"""Independent finite checks. Standard Python, no files, imports or network beyond the stdlib.
Run with   timeout 300s python3 -I -B - < r16work.py
C and U below are tuples of *columns*. G and H are retained values, not cancellation costs.
Splitting is tested in homogeneous coordinates including the slack columns.
"""
from itertools import combinations,product,permutations
from math import gcd
def det(M):
 if len(M)==3:
  (a,b,c),(d,e,f),(g,h,i)=M
  return a*(e*i-f*h)+b*(f*g-d*i)+c*(d*h-e*g)
 if len(M)==2:return M[0][0]*M[1][1]-M[0][1]*M[1][0]
 if len(M)==1:return M[0][0]
 if not M:return 1
 return sum((1-2*(j&1))*a*det([r[:j]+r[j+1:] for r in M[1:]]) for j,a in enumerate(M[0]) if a)
def params(C):
 r=len(C[0]);n=len(C);R=range(r)
 A=C+tuple(tuple(int(i==j) for i in R) for j in R)
 D=M=0; V=[]
 for J in combinations(range(n+r),r):
  B=tuple(A[j] for j in J);d=det(B)
  if not d:continue
  M=max(M,abs(d))
  C1=[det(B[:i]+((1,)*r,)+B[i+1:]) for i in R]
  if min(v*d for v in C1)<0:continue
  g=gcd(*C1);D=max(D,abs(d)//g)
  V.append((abs(d),sum(abs(c) for j,c in zip(J,C1) if j<n),sum(abs(c) for j,c in zip(J,C1) if j>=n)))
 return D,M,V
def opt(C,Q):
 r=len(C[0]);X={(0,)*r:0}
 for v in C:
  for x,k in tuple(X.items()):
   c=min((Q-b)//a for a,b in zip(v,x) if a)
   for t in range(1,c+1):
    y=tuple(b+t*a for a,b in zip(v,x));X[y]=max(X.get(y,0),k+t)
 G=[0]*(Q+1);H=G.copy()
 for x,k in X.items():
  q=max(x);G[q]=max(G[q],sum(x));H[q]=max(H[q],k)
 for q in range(1,Q+1):
  G[q]=max(G[q],G[q-1]);H[q]=max(H[q],H[q-1])
 return G,H
def h(t,M):
 q=t
 while (1<<(2*(q+1-t)))*t**t<=M**t:q+=1
 return q
def tests(C,Q):
 D,M,V=params(C)
 if D>=Q:return
 G,H=opt(C,Q)
 for unit,A in enumerate((G,H)):
  m=next(q for q in range(1,D+1) if all(q*(n if unit else len(C[0])*d-sl)<=d*A[q] for d,n,sl in V))
  L=max(D,h(m,M))
  if m==1:continue
  for q in range(L+1,Q+1):
   if A[q]>max(A[j]+A[q-j] for j in range(1,q)):
    yield unit,q,D,M,m,A[:q+1]

def examples():
 # Binary ordinary example and axis benchmark for r=6,n=24.
 triangle=((1,1,0),(1,0,1),(0,1,1))
 assert params(triangle)[:2]==(2,2)
 assert opt(triangle,6)[1]==[0,1,3,4,6,7,9]
 axis=(2,3,5,7,8,1)
 C=tuple(tuple(a if i==j else 0 for i in range(6)) for j,a in enumerate(axis))
 assert params(C)[:2]==(840,1680)
 assert next(t for t in range(1,841) if all(t%a==0 for a in axis))==840
 assert h(840,1680)==1260
 print("ordinary triangle, diagonal 2,3,5,7,8,1 and duplicates OK")
 # Examples violating the proposed L=max(D,h(m)) for weighted cancellations only.
 ex=[
 (((0,2),(0,3),(6,0),(2,2)),7,6,18,2,[0,0,4,4,8,8,12,13]),
 (((1,0,2),(2,0,2),(2,4,0),(0,2,0)),5,4,8,2,[0,0,6,6,12,13]),
 (tuple(zip((2,2,1,0,0),(1,1,1,2,0),(2,1,0,0,2))),5,4,8,2,[0,2,6,8,12,15]),
 (tuple(zip((3,3,3,1,0),(2,2,3,3,0),(3,2,2,1,2))),10,7,14,6,[0,0,2,8,10,14,18,21,23,26,30])]
 for C,q,d,delta,m,target in ex:
  U=tuple(C)
  G,H=opt(U,q)
  assert (0,q,d,delta,m,G) in list(tests(U,q))
  assert G==target, (U,G)
  print("columns",U,"q D Delta m L1 L2",q,d,delta,m,max(d,h(m,delta)),h(d,delta),"G",G,"H",H)
 # Adding identity blocks preserves D and Delta. A full q-day use of all
 # resources extends by q independent copies in each new coordinate.
 for r in (4,5,6):
  C=tuple(v+(0,)*(r-3) for v in ex[-1][0])+tuple(tuple(int(i==j) for i in range(r)) for j in range(3,r))
  assert params(C)[:2]==(7,14)
 print("identity extensions to r=4,5,6 OK",flush=True)

from itertools import combinations_with_replacement
from collections import defaultdict,Counter
from math import gcd
def pcheck(A,B):
 t=sum(A)
 V=[gcd(a,b) for a in A for b in B]
 for u in set(V)|{1}:
  z=sum(min(u,d) for d in V)-t
  assert (z<=0 or 4**z<=u**t),(A,B,u,z)
 if sum(V)<=t:return
 Z=Counter(A+tuple(-b for b in B))
 options=[]
 for a,k in Z.items():
  options.append(tuple(combinations_with_replacement(range(9-abs(a)),k)))
 op=qgt=0; vals=[]
 for X in product(*options):
  op+=1
  Ar=tuple((a+s,s) for a,L in zip(Z,X) if a>0 for s in L)
  Br=tuple((s,s-b) for b,L in zip(Z,X) if b<0 for s in L)
  q=t+sum(map(sum,X));Q=0
  if any((a*b-c*d)//gcd(a-c,b-d)>=q for a,c in Ar for d,b in Br):continue
  qgt+=1
  assert q>=7
  S=tuple(sorted(set(Ar+Br)));K=tuple(v for v in S if sum(v)>1);Y=tuple(v for v in S if sum(v)==1)
  assert len(K)>=3
  for n in range(len(Y)+1):
   for H in combinations(Y,n):
    U=K+H
    G,J=opt(U,q)
    for unit,E in enumerate((G,J)):
     z=sum(1 if unit else sum(v) for v in Ar+Br if v in U)
     if z==E[q] and all(z>E[i]+E[q-i] for i in range(1,q)):
      if unit or (len(U)<=3 and any(res[0]==unit and res[1]==q for res in tests(U,q))):vals.append((unit,U,q,z))
 assert not vals,vals[:2]
 print("two-row gcd exception",A,B,"shifts / above D",op,qgt)
def psearch(K):
 X=defaultdict(list)
 for k in range(1,K+1):
  for A in combinations_with_replacement(range(1,K+1),k):
   m=1
   for a in A:m|=m<<a
   X[sum(A)].append((A,m-1))
 ct=0
 for t,V in X.items():
  for i,(A,m) in enumerate(V):
   for B,n in V[i:]:
    if len(A)>max(B) or len(B)>max(A):continue
    if m&n!=1<<t:continue
    ct+=1
    pcheck(A,B)
 assert ct==586
 print('two-row primitive pairs',K,ct,flush=True)

# Small q with D<q and Delta<=q. Repeated copies of a column are actual
# occurrences, including slack. If rows are dependent we take an independent
# subset. If <=r+1 distinct columns remain, the cone dimension is <=2.
# A column using q-1 in a row forces all other columns to be binary.
# The contrary gives a 2x2 determinant >q or a tight 2x2 projected vertex
# with both coefficients 1/q. This is why the distinguished column suffices.
from itertools import combinations,product
from functools import lru_cache
from math import gcd
from time import perf_counter
def run(q,r):
 T=perf_counter();n0=n1=n2=n3=0
 vec=list(product(range(q),repeat=r))
 vec.sort(key=lambda u:(sum(u),u))

 rest=tuple(v for v in vec if sum(v)>=2 and max(v)<=q-2)
 nxt=tuple(v for v in reversed(rest))
 singles=vec[1:r+1]

 @lru_cache(100000)
 def det(C):
  if len(C)==1:return C[0][0]
  C1=tuple(v[1:] for v in C)
  return sum((-1 if j%2 else 1)*v[0]*det(C1[:j]+C1[j+1:]) for j,v in enumerate(C) if v[0])
 @lru_cache(100000)
 def chk(B):
  d=det(B)
  if not d:return 0
  if abs(d)>q:return 2
  if abs(d)<q:return 1
  C=[det(B[:i]+((1,)*r,)+B[i+1:]) for i in range(r)]
  return 1+int(min(x*d for x in C)>=0 and gcd(*C)==1)
 def witness(V):
  nonlocal n2,n3
  S=tuple(sorted(set(V)))
  if len(S)<r+2:return
  rank=0
  for B in combinations(S,r):
   m=chk(B)
   if m==2:return
   rank|=m
  if not rank:return
  n2+=1
  for k in range(2,r):
   for I in combinations(range(r),k):
    R=tuple(sorted({tuple(v[i] for i in I) for v in S}))
    if any(abs(det(B))>q for B in combinations(R,k)):return
  n3+=1
  if n3<=2:print('candidate',V,flush=True)
 def weight(e,v):
  return sum(z*(e+1)**i for i,z in enumerate(v))
 def masks(e):
  A={};F={}
  for v in vec:
   if max(v)>e: A[v]=0,0;continue
   A[v]=(weight(e,v),sum(1<<weight(e,x) for x in product(*(range(e+1-y) for y in v))))
  for v in product(range(q+1),repeat=r):
   vv=tuple(min(e,x) for x in v)
   if vv not in F:F[vv]=sum(1<<weight(e,x) for x in product(*(range(e-y,e+1) for y in vv)))
   F[v]=F[vv]
  return A,F
 M1,F1=masks(1)
 if q==4:M2,F2=masks(2)
 else:M2=M1;F2={v:0 for v in F1}
 G1=1<<weight(1,(1,)*r);G2=1<<weight(2,(2,)*r) if q==4 else 0
 @lru_cache(None)
 def compat(rem):
  C=[]
  for j,v in enumerate(nxt):
   if all(a<=b for a,b in zip(v,rem)):
    C.append((j,v,tuple(b-a for a,b in zip(v,rem)),*M1[v],*M2[v]))
  return C[::-1]
 def walk(i,V,rem,m1,m2):
  nonlocal n0,n1
  n0+=1
  if not (m1&F1[rem] or m2&F2[rem]):
   n1+=1
   witness(V+tuple(u for u,k in zip(singles,reversed(rem)) if k))
  for j,v,t,a,b,c,d in compat(rem):
   if j<i:break
   z=m1|((m1&b)<<a)
   if z&G1:continue
   y=m2|((m2&d)<<c)
   if y&G2:continue
   walk(j,V+(v,),t,z,y)
 walk(0,(),(q,)*r,1,1)
 for a in range(1,r+1):
  for tail in combinations(range(r-a+q-2),q-2):
   # sorted tail q-2,...,0 with cuts
   b=tuple(sum(c<i for c in tail) for i in range(r-a+q-2) if i not in tail)
   u=(q-1,)*a+b
   rem=tuple(q-z for z in u)
   if q==4:
    old=nxt;nxt=tuple(v for v in nxt if max(v)==1);compat.cache_clear()
   walk(0,(u,),rem,1,1)
   if q==4:nxt=old;compat.cache_clear()
 assert n3==0
 print('small q,r prefix states, nonsplit, no full minor witness, survivors',q,r,n0,n1,n2,n3,flush=True)

# At q=5, m>=2 forces Delta<=15 for any violation of (1).
# Enumerate all possible supports up to permutation of the three rows.

def affine(S):
 rank=False
 for B in combinations(S,len(S[0])):
  t=det(B)
  if not t:continue
  rank=True
  if abs(t)>15:return False
  if abs(t)<5:continue
  C=[det(B[:i]+((1,)*len(B),)+B[i+1:]) for i in range(len(B))]
  if min(x*t for x in C)>=0 and abs(t)//gcd(*C)>4:return False
 return rank
def incidence(r):
 q=5;T=range(r);vec=list(product(range(q),repeat=r))
 L=[v for v in vec if sum(v)>1];singles=tuple(tuple(int(i==j) for i in T) for j in T)
 @lru_cache(None)
 def compat(rem):
  return [(j,v,tuple(b-a for a,b in zip(v,rem))) for j,v in enumerate(L) if all(a<=b for a,b in zip(v,rem))][::-1]
 def masks(e):
  def code(v):return sum(z*(e+1)**i for i,z in enumerate(v))
  A={};F={}
  for v in vec:
   if max(v)>e:A[v]=0,0;continue
   A[v]=code(v),sum(1<<code(x) for x in product(*(range(e+1-y) for y in v)))
  for rem in product(range(6),repeat=r):
   F[rem]=sum(1<<code(x) for x in product(*(range(max(0,e-y),e+1) for y in rem)))
  return A,F,1<<code((e,)*r)
 M1,F1,G1=masks(1);M2,F2,G2=masks(2)
 P=tuple(permutations(range(r)))
 def canon(S):return min(tuple(sorted(tuple(v[i] for i in p) for v in S)) for p in P)
 cnt=[0]*5; sets=set()
 def walk(i,V,rem,m1,m2):
  cnt[0]+=1
  if not(m1&F1[rem] or m2&F2[rem]):
   cnt[1]+=1
   W=V+tuple(u for u,k in zip(singles,rem) for _ in range(k))
   S=tuple(sorted(set(W)))
   if len(S)>=r+2 and affine(S):
    cnt[2]+=1
    if canon(W)==tuple(sorted(W)):
     cnt[3]+=1
     sets.add(tuple(sorted(W)))
  for j,v,t in compat(rem):
   if j<i:break
   a,b=M1[v];c,d=M2[v]
   z=m1|((m1&b)<<a)
   if z&G1:continue
   y=m2|((m2&d)<<c)
   if y&G2:continue
   walk(j,V+(v,),t,z,y)
 walk(0,(),(q,)*r,1,1)
 print('inc',r,cnt,len(sets))
 passed=[]
 for W in sorted(sets):
  base=tuple(sorted({v for v in W if sum(v)>1}))
  D,M,V=params(base)
  if M<=15 and D<=4:
   passed.append(W)

 print('passed',r,len(passed),min((len(set(v for v in W if sum(v)>1)) for W in passed),default=99))
 return passed

def check5():
 assert not incidence(1)
 assert not incidence(2)
 passed=incidence(3)
 assert len(passed)==21
 hits=set()
 for W in passed:
  base=tuple(sorted({v for v in W if sum(v)>1}))
  units=tuple(sorted({v for v in W if sum(v)==1}))
  # Real unit columns and slack of that kind cannot coexist at an optimum.
  # Adding columns unused at q cannot make a split already found disappear.
  for k in range(len(units)+1):
   for V in combinations(units,k):
    U=base+V
    G,H=opt(U,5)
    z=sum(1 for v in W if v in U)
    if z>H[1]+H[4] and z>H[2]+H[3]:
     # For this candidate H(4)=5. Since m=2 is necessary (Delta>=8),
     # a larger registration would require H(2)>=3. Then H(4)>=6.
     assert z==6 and H[2]==2 and H[4]==5 and params(U)[1]>=8
  # Include every possible unused column when the total number is <=4.
  for k in range(5-len(base)):
   for V in combinations([v for v in product(range(5),repeat=3) if any(v) and v not in base],k):
    U=base+V
    for R in tests(U,5):
     if R[1]==5:
      assert len(U)==4 and R[0]==0 and max(map(max,U))==4
      hits.add(U)
 assert len(hits)==3
 print("q=5, r=3, n<=4 exceptions",sorted(hits))
if __name__=='__main__':
 examples()
 psearch(8)
 for r in range(1,7):run(3,r)
 for r in range(1,5):run(4,r)
 check5()
 print("all checks passed")
```

```text
ordinary triangle, diagonal 2,3,5,7,8,1 and duplicates OK
columns ((0, 2), (0, 3), (6, 0), (2, 2)) q D Delta m L1 L2 7 6 18 2 6 10 G [0, 0, 4, 4, 8, 8, 12, 13] H [0, 0, 1, 1, 2, 2, 4, 4]
columns ((1, 0, 2), (2, 0, 2), (2, 4, 0), (0, 2, 0)) q D Delta m L1 L2 5 4 8 2 4 6 G [0, 0, 6, 6, 12, 13] H [0, 0, 2, 2, 4, 4]
columns ((2, 1, 2), (2, 1, 1), (1, 1, 0), (0, 2, 0), (0, 0, 2)) q D Delta m L1 L2 5 4 8 2 4 6 G [0, 2, 6, 8, 12, 15] H [0, 1, 3, 4, 6, 7]
columns ((3, 2, 3), (3, 2, 2), (3, 3, 2), (1, 3, 1), (0, 0, 2)) q D Delta m L1 L2 10 7 14 6 9 10 G [0, 0, 2, 8, 10, 14, 18, 21, 23, 26, 30] H [0, 0, 1, 2, 2, 3, 4, 4, 5, 6, 6]
identity extensions to r=4,5,6 OK
two-row gcd exception (1, 6) (2, 2, 3) shifts / above D 4032 1108
two-row gcd exception (2, 6) (1, 3, 4) shifts / above D 5040 0
two-row gcd exception (1, 8) (2, 3, 4) shifts / above D 1680 0
two-row gcd exception (1, 8) (2, 2, 2, 3) shifts / above D 4032 31
two-row gcd exception (1, 1, 8) (3, 3, 4) shifts / above D 3780 0
two-row gcd exception (3, 8) (1, 4, 6) shifts / above D 720 0
two-row gcd exception (6, 6) (1, 3, 4, 4) shifts / above D 4320 515
two-row gcd exception (6, 6) (2, 2, 3, 5) shifts / above D 4032 0
two-row gcd exception (1, 6, 6) (2, 3, 8) shifts / above D 2016 4
two-row gcd exception (2, 6, 6) (3, 4, 7) shifts / above D 2520 0
two-row gcd exception (3, 5, 8) (4, 6, 6) shifts / above D 720 0
two-row gcd exception (1, 8, 8) (3, 3, 4, 7) shifts / above D 1680 0
two-row gcd exception (6, 6, 6) (2, 3, 5, 8) shifts / above D 1680 0
two-row gcd exception (6, 6, 6) (3, 4, 4, 7) shifts / above D 1800 0
two-row gcd exception (3, 8, 8) (1, 6, 6, 6) shifts / above D 480 5
two-row gcd exception (3, 5, 8, 8) (6, 6, 6, 6) shifts / above D 360 0
two-row primitive pairs 8 586
small q,r prefix states, nonsplit, no full minor witness, survivors 3 1 2 0 0 0
small q,r prefix states, nonsplit, no full minor witness, survivors 3 2 4 0 0 0
small q,r prefix states, nonsplit, no full minor witness, survivors 3 3 62 3 0 0
small q,r prefix states, nonsplit, no full minor witness, survivors 3 4 860 92 0 0
small q,r prefix states, nonsplit, no full minor witness, survivors 3 5 30938 3883 0 0
small q,r prefix states, nonsplit, no full minor witness, survivors 3 6 1883167 299177 0 0
small q,r prefix states, nonsplit, no full minor witness, survivors 4 1 2 0 0 0
small q,r prefix states, nonsplit, no full minor witness, survivors 4 2 20 2 0 0
small q,r prefix states, nonsplit, no full minor witness, survivors 4 3 1452 323 0 0
small q,r prefix states, nonsplit, no full minor witness, survivors 4 4 209495 79305 0 0
inc 1 [3, 0, 0, 0, 0] 0
passed 1 0 99
inc 2 [151, 52, 0, 0, 0] 0
passed 2 0 99
inc 3 [39050, 17043, 111, 21, 0] 21
passed 3 21 3
q=5, r=3, n<=4 exceptions [((1, 0, 2), (2, 0, 2), (2, 4, 0), (0, 1, 0)), ((1, 0, 2), (2, 0, 2), (2, 4, 0), (0, 2, 0)), ((1, 0, 2), (2, 0, 2), (2, 4, 0), (2, 2, 2))]
all checks passed
```

</details>

<details>
<summary>独立反証3　四種類以下の枠と四次元までの錐</summary>

```python
"""Exact certificates.  Standard library only.  Run as python3 -I -B - < r16slot.py.

(A) For any homogeneous configuration of rank <= 4 with basis indices <=14,
    a minimum-support nonnegative integer representation has nullity <=3.
    The same holds at any rank for basis indices <=4.
(B) For any closed bounded full-dimensional rational polytope with integral
    inequalities, dimension <=3, all maximal minors of its row normals <=K<=14
    and largest vertex denominator D<=7, a relatively interior indecomposable
    lattice element in its homogenized cone has q <= max(D, floor(3*K/4)).
Padding by independent columns in (A) and unit intervals in (B) is harmless.
(C) Also excludes q=5, K=7, D<=4 in (B), used for the first failure.
(D) In rank two with demand height 5 and determinant bound 14 every atom
    has degree at most D. The geometric application even has width <=8.
No assertion is made here about arbitrary higher-dimensional cones.
"""
from itertools import product, permutations, combinations
from collections import defaultdict, Counter
from functools import lru_cache
from math import gcd

def determinant(M):
    if len(M) == 1:
        return M[0][0]
    return sum((-1)**j * v * determinant([x[:j]+x[j+1:] for x in M[1:]])
               for j, v in enumerate(M[0]))

def examples():
    cases=[(((2,2,1,0,0,0),(0,0,1,3,1,1),(1,0,0,1,3,1),(5,6,6,4,4,6)),
            (1,5,5,29), (1,1,1,1,1,20), 5, 8, [2,4,4], [2,5])]
    for R,T,free in ((3,2,False),(5,4,False),(7,6,False),(7,6,True)):
        A=(R,R,T,0,0)+((2,) if free else ())
        B=(1,0,0,3,1)+((1,) if free else ())
        C=tuple(8-a-b for a,b in zip(A,B))
        q=R+T//2
        cases.append(((A,B,C),(2,5,33),(1,1,1,1,5*q-4)+((0,) if free else ()),
                      q,2*R,([1] if free else [])+[T,R,R],
                      [1] if free else [2,3] if R==3 else [T,R,q]))
    for A,b,x,q,K,degs,gens in cases:
        V=list(zip(*A)); r=len(A)
        assert sum(b)==40 and all(min(v)>=0 and sum(v)==8 for v in V)
        T={}; H=[]
        for S in combinations(range(len(V)),r):
            M=[V[i] for i in S]
            u=determinant(M)
            if not u:continue
            H.append(abs(u))
            w=[determinant(M[:i]+[b]+M[i+1:]) for i in range(r)]
            if all(t*u>=0 for t in w):
                k=abs(u)//gcd(*w,u)
                a=[0]*len(V)
                for i,v in zip(S,w):a[i]=v*k//u
                T[tuple(a)]=k
        assert max(H)==gcd(*H)*K and sorted(T.values())==degs
        assert all(any(w[i]>0 for w in T) for i in range(len(V)))
        assert gcd(*degs,q)==1
        def valid(w,t):
            return all(sum(i*j for i,j in zip(w,row))==t*d for row,d in zip(A,b))
        assert valid(x,q) and not any(valid(w,t) for t in range(1,q)
                     for w in product(*(range(i+1) for i in x)))
        # All realizations are parameterized by three entries of common parity
        # plus an optional free coordinate, with nonnegative remaining slack.
        possible={0}
        minimal=[]
        for d in range(1,366):
            if any(d-k in possible for k in (*degs,q)):
                if not any(d-k in possible for k in minimal): minimal.append(d)
                possible.add(d)
        assert minimal==gens
        print('example', 'q', q, 'K', K, 'vertices', degs, 'minimal degrees', minimal)

@lru_cache(None)
def hnf(k):
    """Upper triangular 3x3 bases up to right unimodular transforms.
    E = {p mod k: p B = 0 mod k} determines B Z^3 uniquely."""
    out=[]
    for a in range(1,k+1):
        if k%a:continue
        for b in range(1,k//a+1):
            if k%(a*b):continue
            c=k//(a*b)
            for i,j,l in product(range(a),range(a),range(b)):
                U=(a,i,j,0,b,l,0,0,c)
                E=tuple((r,s,t) for r in range(0,k,k//a)
                      for s in range((-r*i//b)%(k//b),k,k//b)
                      for t in range(((-r*j-s*l)//c)%(k//c),k,k//c))
                assert len(E)==k and all((r*a)%k==(r*i+s*b)%k==(r*j+s*l+t*c)%k==0
                    for r,s,t in E)
                out.append((U,E))
    assert len(set(E for U,E in out))==len(out)
    return tuple(out)

def groups(k,r):
    # The order-k basis quotient lies in (Z/k)^4 with sum of coordinates 0.
    # Its projection deleting the last coordinate has order k, so is an E.
    assert r==4
    seen=set()
    for _,E in hnf(k):
        F=tuple((u,v,w,(-u-v-w)%k) for u,v,w in E)
        if F in seen:continue
        for p in permutations(range(4)):
            seen.add(tuple(sorted(tuple(t[i] for i in p) for t in F)))
        yield F
def matrix(F,r,k):
    return [(z,t) for z in F[1:] for t in product(*((x,x-k) if x else (0,-k,k) for x in z)) if sum(t)==k]
@lru_cache(None)
def options(n,r):
    # any proper subset checked before; nontrivial on all extra points
    return sorted((t for t in product(range(-1,n+r),repeat=n) if 0 not in t and sum(t)<=r),key=lambda t:sum(map(abs,t)))
def search(k,r):
  R=range(r)
  I2=list(combinations(R,2))
  I3=list(combinations(R,3))
  K2=k*k;K3=K2*k
  cnt=Counter()
  for F in groups(k,r):
    # Index the finite quotient and tabulate addition.
    ID={v:i for i,v in enumerate(F)}
    A=matrix(F,r,k)
    # B contains all possible extra columns in barycentric coordinates times k.
    # A zero residue would already allow the change m=1 on a single column.
    B=[t for z,t in A]; N=len(B)
    Z=[ID[z] for z,t in A]
    Add=[[ID[tuple((x+y)%k for x,y in zip(u,v))] for v in F] for u in F]
    Mul=[[ID[tuple(i*x%k for x in u)] for u in F] for i in range(-1,8)]
    @lru_cache(None)
    def rel(Z):
      out=[]
      for t in options(len(Z),r):
        x=0
        for a,b in zip(t,Z):x=Add[x][Mul[a+1][b]]
        if not x:out.append(t)
      return out
    Ok=[[] for _ in range(N)]
    # If m_i >= -1 and sum(m_i Y_i) is divisible by k and <= k componentwise,
    # add m to the extra counts and subtract sum(m_i Y_i)/k from basis counts.
    # This gives another representation of the all-ones total.  It is forbidden.
    valid=[i for i in range(N) if all(any(t*x>k for x in B[i]) for (t,) in rel((Z[i],)))]
    for i,j in combinations(valid,2):
      x,y=B[i],B[j]
      if any(abs(x[a]*y[b]-x[b]*y[a])>K2 for a,b in I2):continue
      if any(all(m*a+n*b<=k for a,b in zip(x,y)) for m,n in rel((Z[i],Z[j]))):continue
      Ok[i].append(j)
    M=[set(G) for G in Ok]
    for i in valid:
      x=B[i]
      for j in Ok[i]:
        y=B[j]
        S=M[i]&M[j]
        T=[]
        for l in S:
          z=B[l]
          if any(all(m*a+n*b+o*c<=k for a,b,c in zip(x,y,z)) for m,n,o in rel((Z[i],Z[j],Z[l]))):continue
          if any(abs(x[a]*(y[b]*z[c]-y[c]*z[b])+x[b]*(y[c]*z[a]-y[a]*z[c])+x[c]*(y[a]*z[b]-y[b]*z[a]))>K3 for a,b,c in I3):continue
          T.append(l)
        cnt['triples']+=len(T)
        T=set(T)
        for l in T:
          z=B[l]
          for h in T&M[l]:
            w=B[h]
            cnt['quad']+=1
            if any(all(m*a+n*b+o*c+p*d<=k for a,b,c,d in zip(x,y,z,w)) for m,n,o,p in rel((Z[i],Z[j],Z[l],Z[h]))):continue
            if any(all(m*a+n*b+o*c<=k for a,b,c in zip(v,z,w)) for v,ii in ((x,i),(y,j)) for m,n,o in rel((Z[ii],Z[l],Z[h]))):continue
            cnt['remaining']+=1
            # Every four columns are a basis of index <= k or have determinant 0.
            assert abs(determinant([x,y,z,w]))>k**4
            cnt['eliminated']+=1
  return cnt

def groups4(k):
    # A group of order at most 4 is cyclic, or elementary 2 of order 4.
    Z=tuple(product(range(k),repeat=4))
    S={tuple(sorted(tuple((t*a)%k for a in v) for t in range(k))) for v in Z if gcd(*v,k)==1}
    if k==4:
      for v,w in combinations(tuple(product([0,2],repeat=4))[1:],2):
        S.add(tuple(sorted(((0,0,0,0),v,w,tuple(a^b for a,b in zip(v,w))))))
    while S:
      T=S.pop()
      for p in permutations(range(4)):
        for s in product((1,-1),repeat=4):
          S.discard(tuple(sorted(tuple(v[i]*j%k for i,j in zip(p,s)) for v in T)))
      yield T
def short_vector_blockers(k,F):
  """If all nonzero v in M Z^4 intersect [-1,1]^4 were blocked, each
  would need a row p M/k with |p v|>k. Every minor of the selected p/k
  must be <=1 in absolute value after adjoining normalized unit rows."""
  z=(0,0,0,0)
  def dot(a,b):return sum(i*j for i,j in zip(a,b))
  V=[v for v in product((-1,0,1),repeat=4) if v>z and all(not dot(v,p)%k for p in F)]
  if any(sum(map(abs,v))==1 for v in V):return False
  P=[p for f in F for p in product(*((x,x-k) if x else (-k,0,k) for x in f)) if p>z]
  M=[{p for p in P if abs(dot(v,p))>k} for v in V]
  def rec(L,S):
    if not L:return True
    for p in min(L,key=len):
      if not all(abs(determinant([tuple(h[i] for i in J) for h in Q+(p,)]))<=k**(d+1)
                 for d in range(1,4) for Q in combinations(S,d) for J in combinations(range(4),d+1)):continue
      r=rec([l for l in L if p not in l],S+[p])
      if r:return r
    return False
  return rec(M,[])

@lru_cache(None)
def reps(k):
    """A largest absolute determinant triple B. Every other row is p B/k,
    p in [-k,k]^3 with residue in E. Quotient by permutations and sign changes
    of the three selected rows. Signs of all actual constraints are free."""
    seen=set()
    out=[]
    for B,E in hnf(k):
        if E in seen:continue
        a,i,j,_,b,l,_,_,c=B
        for p in permutations(range(3)):
            for e,f in product([1,-1],repeat=2):
                seen.add(tuple(sorted((x[p[0]],e*x[p[1]]%k,f*x[p[2]]%k) for x in E)))
        S=[]
        for xyz in E:
            for R,L,T in product(*((x,x-k) if x else (0,-k,k) for x in xyz)):
                if (R,L,T)>(0,0,0):
                    S.append((R,L,T,R*a//k,(R*i+L*b)//k,(R*j+L*l+T*c)//k))
        out.append((B,S))
    return tuple(out)
@lru_cache(None)
def lines(q):
  units=[i for i in range(1,q) if gcd(i,q)==1]
  d={}
  for a,b,c in product(range(q),repeat=3):
    if (a,b,c) in d or gcd(a,b,c,q)>1:continue
    for t in units:
      d[(a*t%q,b*t%q,c*t%q)]=((a,b,c),t)
  return d
@lru_cache(None)
def nonunits(q):
    A=defaultdict(list)
    for P,t in lines(q).values():
      if t!=1:continue
      x,y,z=P
      for m in range(1,q):
        if gcd(q,m)!=1:A[(x*m%q,y*m%q,z*m%q)].append((P,m))
    return A
def witnesses(B,q,Q):
    """For (A,q) enumerate w=q z - m A up to sign with |B w|_infty <= Q.
    The residue A is u times a primitive line representative v.  If w=t v
    modulo q, m=-t/u modulo q.  Norm <= q precludes every blocker by
    integrality.  For other witnesses search for simultaneous blockers."""
    a,i,j,_,b,l,_,_,c=B
    W={v:[] for v,t in lines(q).values() if t==1}
    G=lines(q); U=nonunits(q)
    for z in range(Q//c+1):
      for y in range(-((Q+l*z)//b),(Q-l*z)//b+1):
        if (z,y)<(0,0):continue
        for x in range(-((Q+i*y+j*z)//a),(Q-i*y-j*z)//a+1):
          if (z,y,x)<=(0,0,0):continue
          P=(x%q,y%q,z%q)
          norm=abs(a*x+i*y+j*z)+abs(b*y+l*z)+abs(c*z)
          for v,t in ((G[P],) if P in G else U.get(P,())):
            if norm<=q:W.pop(v,None)
            elif v in W:W[v].append((norm,x,y,z,t))
    return W
def assess(B,S,q,k,D):
  """First discard cases by determinant compatibility alone.  A true blocker
  H=(h,c) has s=h A + c q >0 and h w outside [-ms,(q-m)s].  Its smallest
  positive lift is also a blocker.  A failing witness proves a decomposition."""
  W=witnesses(B,q,min(q+3,2*q)); BIG=None
  N=len(S)
  us=[(u,pow(u,-1,q)) for u in range(1,q//2+1) if gcd(u,q)==1]
  K2=k*k; K3=K2*k
  @lru_cache(None)
  def pair(i):
    x,y,z=S[i][:3]
    return sum(1<<j for j,(a,b,c,_,_,_) in enumerate(S) if max(abs(y*c-z*b),abs(z*a-x*c),abs(x*b-y*a))<=K2)
  @lru_cache(None)
  def triple(i,j):
    x,y,z=S[i][:3];a,b,c=S[j][:3]
    u,v,w=y*c-z*b,z*a-x*c,x*b-y*a
    return sum(1<<h for h,(d,e,f,_,_,_) in enumerate(S) if abs(d*u+e*v+f*w)<=K3)
  def rec(M,A,allow):
    if not M:return True
    z=min(M,key=int.bit_count)
    while z:
      bit=z&-z; z^=bit;i=bit.bit_length()-1
      P=allow & pair(i)
      for j in A:P&=triple(i,j)
      L=[g&P for g in M if not g&bit]
      if 0 not in L and rec(L,A+[i],P):return True
      allow^=bit
    return False
  for v,L in W.items():
    a,b,c=v
    L.sort()
    if L and L[0][0]<=q:continue
    G={u:[] for u,w in us}
    for d,x,y,z,t in L:
      cand=[(r,h) for r,(_,_,_,i,j,l) in enumerate(S) if abs(h:=i*x+j*y+l*z)>q]
      if not cand:
        G.clear();break
      for u,f in us:
        if u not in G:continue
        m=(-t*f)%q
        mask=0
        for r,h in cand:
          i,j,l=S[r][3:]
          H=(i*a+j*b+l*c)*u
          s=(H-1)%q+1;sm=(-H-1)%q+1
          if (not -m*s<=h<=(q-m)*s) or (not -m*sm<=-h<=(q-m)*sm):
            mask|=1<<r
        if not mask:del G[u]
        else:
          G[u].append(mask)
          if len(G[u])<=5 and not rec(G[u],[],(1<<N)-1):del G[u]
      if not G:break
    for u,L1 in G.items():
      if rec(L1,[],(1<<N)-1):
        A=(a*u,b*u,c*u)
        if hard(A,L,pow(u,-1,q),q,D,k,S,pair,triple):
          if BIG is None: BIG=witnesses(B,q,2*q)
          if not hard(A,BIG[v],pow(u,-1,q),q,D,k,S,pair,triple): continue
          yield v,u,L
def hard(A,L,f,q,D,k,S,pair,triple):
  """Sufficient sign and slack lifts for facets.  |h w| <= 6q, so no s>5q
  can block.  For s>=6 only keep the first possible lift for each sign,
  since tests involving sums only involve rows of individual slack <=4.
  A facet touches a vertex of degree d<=D, so gcd(h) divides d c."""
  X,Y,Z=A
  cand=[]
  for r,(_,_,_,i,j,l) in enumerate(S):
    for a,b,c in ((i,j,l),(-i,-j,-l)):
      H=a*X+b*Y+c*Z
      s=(H-1)%q+1
      while s<=5*q:
        if gcd(a,b,c)<=D*gcd(a,b,c,(s-H)//q):
          cand.append((a,b,c,(s-H)//q,s,r))
          if s>=6:break
        s+=q
  groups=[]
  for _,x,y,z,t in L:
    m=(-t*f)%q
    G=[j for j,(a,b,c,h,s,r) in enumerate(cand) if not -m*s<=a*x+b*y+c*z<=(q-m)*s]
    if not G:return False
    groups.append(G)
  @lru_cache(None)
  def poor(i,j,h):
    # Nonnegative sum H=(u,d) of selected inequalities. If G=gcd(u), every
    # vertex (y,t) has H(y,t)>= t*d mod G. If H(A,q)/q lies strictly below
    # all these ratios, (A,q) cannot be a nonnegative combination of rays.
    a,b,c,d,s,_=cand[i]
    e,f,g,w,t,_=cand[j]
    a+=e;b+=f;c+=g;d+=w;s+=t
    if h>=0:
      e,f,g,w,t,_=cand[h]
      a+=e;b+=f;c+=g;d+=w;s+=t
    K=gcd(a,b,c)
    return K>D and all(q*(u*d%K)>u*s for u in range(1,D+1))
  def rec(M,A,P):
    if not M:return True
    for i in min(M,key=len):
      a,b,c,d,s,r=cand[i]
      if s<=4:
        found=False
        for j in A:
          if cand[j][4]+s>5:continue
          if poor(i,j,-1) or poor(i,i,j) or poor(i,j,j) or any(poor(i,j,w) for w in A if cand[w][4]+s+cand[j][4]<=5):
            found=True;break
        if found:continue
      Q=P&pair(r)
      for j in A:Q&=triple(r,cand[j][-1])
      out=[]
      for G in M:
        if i in G:continue
        X=[j for j in G if Q>>cand[j][-1]&1]
        if not X:break
        out.append(X)
      else:
        if rec(out,A+[i],Q):return True
    return False
  return rec(groups,[],(1<<len(S))-1)

def rank2(k,p):
  # Positions 0..k with both extremes used. Demand coordinate p, height 5.
  # Reflection permits p<=5*k/2. Terms are v=5*x-p. Delay all zero
  # terms until the end. The running sum stays in [1-p,5*k-p], so
  # (running sum, length mod 5) has at most 5*k states. Repetition
  # except for the final return proves a proper split.
  # Embedding exact balances in bits, with residue of length modulo five.
  O=1<<(25*k*k+1)
  seen=Counter()
  def rec(w,a,b,D,T):
    n=len(w);d=5*sum(w)-n*p
    if n and not d:
      z=(-n)%5; q=(n+z)//5
      if D<q:
        # Exact atom check including z zero terms.
        R=[set() for i in range(n+z+1)]
        R[0]={0}
        for x in w+(p//5,)*z:
          for t in range(n+z,0,-1):R[t].update(h+x for h in R[t-1])
        assert any(j*p in R[5*j] for j in range(1,q)),(k,p,D,q,w,z)
      seen[q]+=1
    if n>=5*k or T[0]&O:return
    pos=d<=0
    # descending positives and ascending negatives, starting with both extremes
    for x in ((k,) if n==0 else (0,) if n==1 else range(b,p//5,-1) if pos else range(a,(p+4)//5)):
      v=5*x-p
      E=max([D]+[abs(x-y)//gcd(abs(x-y),v) for y in w if (5*y-p)*v<0])
      if E>=k:continue
      S=(T[0]|O,)+T[1:]
      U=tuple(T[i]|(S[i-1]<<v if v>0 else S[i-1]>>-v) for i in range(5))
      rec(w+(x,),a if pos else x,x if pos else b,E,U)
  rec((),0,k,1,(0,)*5)
  return seen

if __name__=='__main__':
    examples()
    for k in range(2,15):
        for p in range(1,5*k//2+1):
            rank2(k,p)
    print("Rank two with demand height 5 complete",flush=True)
    number=0
    for k in range(1,5):
        for F in groups4(k):
            number+=1
            assert not short_vector_blockers(k,F)
    print("Any rank with determinant bound <=4, cases",number,flush=True)
    count=Counter()
    for k in range(1,15):
        count.update(search(k,4))
    assert count['remaining']==count['eliminated']==1 and number==25
    print('Minimum support test complete',count,flush=True)
    total=0
    for q in range(2,21):
        n=0
        for k in range(1,15):
            D=min(7,k,q-1)
            if (4*q<=3*k and (q,k)!=(5,7)) or q>=3*D:continue
            for U,S in reps(k):
                n+=1
                for v,u,L in assess(U,S,q,k,D):
                    raise AssertionError((q,k,D,U,v,u))
        total+=n
        print('q',q,'basis classes',n,'unresolved 0',flush=True)
    assert total==2436
    print('Certified',total,'basis-degree cases')
```

```text
example q 5 K 8 vertices [2, 4, 4] minimal degrees [2, 5]
example q 4 K 6 vertices [2, 3, 3] minimal degrees [2, 3]
example q 7 K 10 vertices [4, 5, 5] minimal degrees [4, 5, 7]
example q 10 K 14 vertices [6, 7, 7] minimal degrees [6, 7, 10]
example q 10 K 14 vertices [1, 6, 7, 7] minimal degrees [1]
Rank two with demand height 5 complete
Any rank with determinant bound <=4, cases 25
Minimum support test complete Counter({'quad': 327746, 'triples': 192038, 'remaining': 1, 'eliminated': 1})
q 2 basis classes 4 unresolved 0
q 3 basis classes 6 unresolved 0
q 4 basis classes 20 unresolved 0
q 5 basis classes 40 unresolved 0
q 6 basis classes 37 unresolved 0
q 7 basis classes 75 unresolved 0
q 8 basis classes 98 unresolved 0
q 9 basis classes 106 unresolved 0
q 10 basis classes 170 unresolved 0
q 11 basis classes 203 unresolved 0
q 12 basis classes 194 unresolved 0
q 13 basis classes 194 unresolved 0
q 14 basis classes 194 unresolved 0
q 15 basis classes 189 unresolved 0
q 16 basis classes 189 unresolved 0
q 17 basis classes 189 unresolved 0
q 18 basis classes 176 unresolved 0
q 19 basis classes 176 unresolved 0
q 20 basis classes 176 unresolved 0
Certified 2436 basis-degree cases
```

</details>
