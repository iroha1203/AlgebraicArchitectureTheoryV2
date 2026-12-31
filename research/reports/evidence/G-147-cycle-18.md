<a id="calc18"></a>
# G-147　第18回の検算と独立反証

[本編の判定](../G-147-aat-asymptotic-cost-and-arithmetic-batch-gap.md#press18) ・ [事前の判別入力](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626#issuecomment-8248830784)

[有限計算で支持された予想] 一つずつ標準入力に渡し `python3 -I -B -` で実行。Python の標準ライブラリだけを使う。各コードの下はその標準出力。記号、位置の数え方、候補の呼称は各コードの中で定める。一般の予想を有限検算で証明したとはしない。

[誤差と分割](#cells18) ・ [共同圧縮](#cover18) ・ [実機と再読](#pipeline18) ・ [位置の符号化](#widths18) ・ [半径比較](#radii18) ・ 独立反証 [読解](#balls18)、[保管](#storage18)、[高さ](#cuts18)

<a id="cells18"></a>
## 許される費用の差と分割

[有限計算で支持された予想] 下方閉族の費用差、二つに分けたときの閾値、そのまま計算した場合の最悪値。後半の trit bits は未確定にできる場所以外を三進で残す場合の上限で、直径2以上に対する最小値とは限らない。

<details>
<summary>入力、コードと標準出力</summary>

```python
from itertools import product

def ideals(q):
    ans=[1]
    for a in range(1,1<<q):
        need=sum(1<<(a^(1<<i)) for i in range(q) if a>>i&1)
        ans.extend([x|(1<<a) for x in ans if x&need==need])
    return [[i for i in range(1<<q) if x>>i&1] for x in ans]

for q in range(1,5):
    # The symmetric difference of two patterns of sensitivity has to lie
    # in the selected names which are central in one state but not the other.
    fs=ideals(q)
    for F in fs:
        vals=[min((z&~u).bit_count() for u in F) for z in range(1<<q)]
        d=q-max(map(int.bit_count,F))
        assert d==max(vals)
        for a in range(q+1):
            v=max(abs(p-r) for z,p in enumerate(vals) for y,r in enumerate(vals)
                  if (z^y).bit_count()<=a)
            assert v==min(a,d)
    print('individuals,downsets',q,len(fs))

def table(M,points):
    ts=list(range(M+1))
    L=0
    for q,d in points:
        if q>M:continue
        for u in range(q+1):
            s=(3*q+6*u)//50
            if s>=min(u,d):continue
            for m in range(u,M-q+u+1):
                ts[m]=min(ts[m],s)
            L=max(L,M-q+u-s)
    assert L==max(m-t for m,t in enumerate(ts))
    return L,ts

# Exhaust all pairs of inventories and all subadditive shortages.
tests=0
for q1 in range(1,11):
    for q2 in range(1,11):
        for d1,d2 in product(range(q1+1),range(q2+1)):
            pair=[(q1,d1),(q2,d2)]
            small=table(22,pair)
            for d in range(d1+d2+1):
                assert small==table(22,pair+[(q1+q2,d)])
                tests+=1
print('pairs with aggregate',tests)

# Actual 12-role menu can miss one if the first demand is odd;
# here and for the four-role case all smaller requests are feasible.
for q0 in (4,7,8):
    M=4096
    L,ts=table(M,[(q0,1)])
    print('q L and t-values',q0,L,[(m,ts[m]) for m in sorted({0,1,L,M})])
    assert max(m if ts[m]==0 else 0 for m in range(M+1))==L

def alternatives(q,start):
    # Every proper subset fits, so only the all-sensitive leaf can fail.
    return int(start==q)

for q in (4,7,8):
    calls=0
    for u in range(q+1):
        n=3*q+6*u
        for k in range(u+1):
            if max(alternatives(q,p+u-k)-alternatives(q,p)
                   for p in range(q-u+k+1))*50<=n:
                calls=max(calls,k)
                break
    print('q,one request',q,calls)
```

```text
individuals,downsets 1 2
individuals,downsets 2 5
individuals,downsets 3 19
individuals,downsets 4 167
pairs with aggregate 32825
q L and t-values 4 4096 [(0, 0), (1, 0), (4096, 0)]
q L and t-values 7 4093 [(0, 0), (1, 0), (4093, 0), (4096, 4096)]
q L and t-values 8 4092 [(0, 0), (1, 0), (4092, 0), (4096, 4096)]
q,one request 4 4
q,one request 7 4
q,one request 8 4
```

```python
from math import comb
def log(n):
    return (n-1).bit_length()
def value(M,q,d):
    out=[]
    for u in range(q+1):
        t=(3*q+6*u)//50
        if t<min(u,d):
            out.append((M-q+u-t,u-t,u,t))
    return max(out,default=(0,0,0,0))
for q,d in ((4,1),(7,1),(8,1),(9,9),(43,43),(32,3),(32,32)):
    r,w,u,t=value(4096,q,d)
    print('q d',q,d,'reads,one,u,t',r,w,u,t,'trit bits',log(3**r))
for q in (7,8):
    m=4096-q+4
    print('unknown archive',m,'bits',log(3**m))
    for v in (0,2048,m):
        b=log(3**(m-v))
        print('reads',v,'extra bits',b)
print('min',min(value(4096,q,(3*q)//44+1) for q in range(9,44)))
print('fixed length 43',max(comb(4096,i) for i in range(1,44)).bit_length())
```

```text
q d 4 1 reads,one,u,t 4096 4 4 0 trit bits 6493
q d 7 1 reads,one,u,t 4093 4 4 0 trit bits 6488
q d 8 1 reads,one,u,t 4092 4 4 0 trit bits 6486
q d 9 9 reads,one,u,t 4095 8 9 1 trit bits 6491
q d 43 43 reads,one,u,t 4089 36 43 7 trit bits 6481
q d 32 3 reads,one,u,t 4070 6 8 2 trit bits 6451
q d 32 32 reads,one,u,t 4091 27 32 5 trit bits 6485
unknown archive 4093 bits 6488
reads 0 extra bits 6488
reads 2048 extra bits 3242
reads 4093 extra bits 0
unknown archive 4092 bits 6486
reads 0 extra bits 6486
reads 2048 extra bits 3240
reads 4092 extra bits 0
min (4054, 1, 3, 2)
fixed length 43 341
```

</details>

<a id="cover18"></a>
## 三状態をまとめて扱う

[有限計算で支持された予想] 三元の中心の構成と全ての像、指定した32件での費用幅。続く検算では長さ8での固定長の違いを調べる。

<details>
<summary>入力、コードと標準出力</summary>

```python
from itertools import product,combinations
from math import comb

def space(d):
    return list(product(range(3),repeat=d))

def plus(x,y):
    return tuple((a+b)%3 for a,b in zip(x,y))

def neg(x):
    return tuple((-a)%3 for a in x)

def reps(P):
    return [x for x in sorted(P) if x<neg(x)]

def verify(d,B,C):
    m=len(B)
    Z=(0,)*d
    available={Z}
    for r in B:
        available|={plus(t,v) for t in available for v in (r,neg(r))}
    assert len(available)==3**d
    moves=set(B)|set(map(neg,B))|{Z}
    reached={plus(c,t) for c in C for t in moves}
    assert reached==available
    lower=(3**m+2*m)//(2*m+1)
    upper=len(C)*3**(m-d)
    assert lower<=upper and (lower-1).bit_length()==(upper-1).bit_length()
    print('length rank images centers',m,d,len(reached),len(C))
    print('states',lower,upper,'bits',(upper-1).bit_length(),
          'per-position',(3**(m-2)-1).bit_length())

for d in (3,4):
    verify(d,reps(space(d)),[(0,)*d])

P=space(4)
D=[t for t in P if t.count(0)==3]
Y=[P[i] for i in (8,15,16,24,25,26,27,28,41,50,57,58,65,74)]
X=[P[i] for i in (1,14,17,30,33,37,47)]
X=set(X)|set(map(neg,X))|{(0,)*4}
for Z in (X,Y):
    assert {plus(c,a) for a in Z for c in D}==set(P)
    assert {plus(c,neg(a)) for a in Z for c in D}==set(P)
W={a+(0,0) for a in X}
for t in reps(space(2)):
    W|={a+t for a in Y}|{neg(a+t) for a in Y}
assert len(W)==127 and W==set(map(neg,W))
B=reps(W)
B.append(next(x for x in reps(space(6)) if x not in W))
verify(6,B,[c+(0,0) for c in D])

# Fix a query of 32 modules. Evaluate the cost from the number of
# unambiguous and ambiguous marks that can be left unchanged at no extra cost.
for m in (13,40,64):
    gap=[0]*(m+1)
    worst=0
    for u in range(1,min(32,m)+1):
        n=96+6*u
        base=32+3*u
        def cost(needed):return base+max(needed-29,0)
        for h in range(m+1):
            d=min(h,u)
            spread=max(cost(t+d)-cost(t) for t in range(33-d))
            gap[h]|=int(spread*50>n)
        for reads in range(u+1):
            # The unknowns can independently switch. All others are known.
            if max(cost(t+u-reads)-cost(t) for t in range(33-u+reads))*50<=n:
                worst=max(worst,reads)
                break
    assert gap==[int(h>=3) for h in range(m+1)]
    print('m,first incompatible,reads',m,gap.index(1),worst)
```

```text
length rank images centers 13 3 27 1
states 59049 59049 bits 16 per-position 18
length rank images centers 40 4 81 1
states 150094635296999121 150094635296999121 bits 58 per-position 61
length rank images centers 64 6 729 8
states 26617704033275290578743016196 37681029577969958679372829512 bits 95 per-position 99
m,first incompatible,reads 13 3 6
m,first incompatible,reads 40 3 6
m,first incompatible,reads 64 3 6
```

```python
from collections import Counter
from itertools import product

P=list(product(range(3),repeat=4))
H=[P[i] for i in (4,10,15,41,31,27,51,37)]
E=[P[i] for i in (0,1,3,9,27,80)]
X=list(product(range(3),repeat=8))
def image(x):
    return tuple(sum(t*v[j] for t,v in zip(x,H))%3 for j in range(4))
assert set(map(image,X))==set(P)
assert {image((a,b,0,c,0,0,d,0)) for a,b,c,d in P}==set(P)
centres=[x for x in X if image(x) in E]
assert len(centres)==486
counts=Counter()
for c in centres:
    counts[c]+=1
    for i in range(8):
        for a in (1,2):
            t=c[:i]+((c[i]+a)%3,)+c[i+1:]
            counts[t]+=1
assert set(counts)==set(X)
print('8 trits, centres, covering multiplicities',len(centres),sorted(Counter(counts.values()).items()))
for m in range(3,9):
    cap=max(9,1+2*m)
    lo=(3**m-1)//cap+1
    hi={6:78,7:216,8:486}.get(m,3**(m-2))
    print('length, volume lower bits, constructed bits, separate bits',m,
          (lo-1).bit_length(),(hi-1).bit_length(),(3**(m-2)-1).bit_length())
```

```text
8 trits, centres, covering multiplicities 486 [(1, 4860), (2, 1701)]
length, volume lower bits, constructed bits, separate bits 3 2 2 2
length, volume lower bits, constructed bits, separate bits 4 4 4 4
length, volume lower bits, constructed bits, separate bits 5 5 5 5
length, volume lower bits, constructed bits, separate bits 6 6 7 7
length, volume lower bits, constructed bits, separate bits 7 8 8 8
length, volume lower bits, constructed bits, separate bits 8 9 9 10
```

</details>

<a id="pipeline18"></a>
## 単体の費用、実機構成と再読

[有限計算で支持された予想] 次数からの復元、4,096部品での保存量、十二役の八件、指定名による依頼と復号、八位置の強制。

<details>
<summary>入力、コードと標準出力</summary>

```python
# Direct finite checks for complete-join and archived reports, on identical
# sets of named candidates. No graph library or distance oracle is used.
from itertools import combinations, product
from math import comb
from random import Random
from collections import Counter

M=4096
def tc(n):return (n-1).bit_length()
def pairs(n):return tuple(combinations(range(n),2))

def summarize(n,edges):
    E=tuple((1<<i)|(1<<j) for i,j in edges)
    best,union=n+1,0
    for x in range(1<<n):
        w=x.bit_count()
        if w>best or not all(x&y for y in E):continue
        if w<best:best,union=w,x
        else:union|=x
    return best,(1<<n)-1-union

def degrees(n,E):
    d=[0]*n
    for i,j in E:
        d[i]+=1
        d[j]+=1
    return d

def three(d):
    # input is a full per-name degree list
    n=len(d)
    if max(d)<n-1:return [n//2]
    a=sorted(u-1 for u in d)[:-1]
    if min(a)==n-2:return [n-1]
    p=max(j for j in range(n) if 2*sum(a[:j])<=sum(a))
    return [n-p+j for j in range(3)]

base=[(i,8) for i in range(8)]
forms=[
 [(i,j) for i,j in pairs(8) if i//4==j//4],
 [(i,j) for i,j in pairs(8) if (i-j)%8 in (1,4,7)],
 [(i,j) for i,j in pairs(8) if (i^j).bit_count()==1]]
for E in forms:
    d=degrees(9,base+E)
    assert d==[4]*8+[8]
    c,z=summarize(9,base+E)
    assert c in three(d) and z>>8==0
    print('common degrees, candidates, cost, sensitive',d,three(d),c,z)
# Exhaust all labelled six-vertex graphs, with a new common vertex.
hist=Counter()
for mask in range(1<<len(pairs(6))):
    E=[(i,6) for i in range(6)]+[e for k,e in enumerate(pairs(6)) if mask>>k&1]
    d=degrees(7,E)
    c,z=summarize(7,E)
    assert [a for a in three(d) if a%3==c%3]==[c]
    hist[c]+=1
print('6 plus common, baseline histogram',sorted(hist.items()))
masks=set()
for S in combinations(range(9),4):
    E=[(i,j) for i,j in pairs(9) if i in S or j in S]
    c,z=summarize(9,E)
    assert (len(E),c,z.bit_count())==(26,4,5)
    masks.add(z)
assert len(masks)==126 and all(i&j and i&~j and j&~i for i,j in combinations(masks,2))
print('c-only alternatives, pairs',len(masks),comb(len(masks),2))
for a,m,s in [(3,4096,7),(3,4056,2),(3,M,0),(126,4092,0),(126,M,7)]:
    B=sum(comb(m,j)*(a-1)**j for j in range(s+1))
    floor=tc((a**m+B-1)//B)
    assert B<<floor>=a**m>B<<(floor-1)
    print('alphabet length diameter bits-lower',a,m,s,floor)

# Any one of the eight records can be omitted in the first failing packet
# of the twelve-role platform. Compute all possible consumption vectors,
# not just a pairwise parity test.
I=[0,1,2,3,6,7,8,9]
def feasible(skip,version):
    R={(0,)*8}
    for j,i in enumerate(I):
        if skip>>j&1:continue
        def moves(P):
            row=[1]*8
            for a,b in P:
                row[2*a]+=b
                row[2*a+1]-=b
            return tuple(row)
        if i>=6:
            p=int(i>6 or version==1)
            opts=[moves([(p,a),(2,b)]) for a,b in product((-1,1),repeat=2)]
        else:opts=[moves(P) for P in ([],[(2,1)],[(2,-1)],[(3,1)])]
        R={tuple(x+y for x,y in zip(v,w)) for v in R for w in opts}
        R={v for v in R if max(v)<=8}
    return bool(R)
F=[[mask for mask in range(256) if feasible(255^mask,v)] for v in range(2)]
assert F==[list(range(255)),list(range(256))]
print('two versions, feasible test subsets',list(map(len,F)))
# On the same eight slots, use three and nine sites, marks on an end
# or in the middle triple. Independently reconstruct forced cover costs.
def path(n,central):
    lab=list(range(n))
    if n==9:lab[4],lab[central+3]=lab[central+3],lab[4]
    E=list(zip(lab,lab[1:]))
    return summarize(n,E)
P=[path(9,i) for i in range(3)]
Q=path(3,0)
assert Q==(1,5)
for i,(c,z) in enumerate(P):assert c==4 and (z>>3)&7==1<<i
def answer(f,marks,secret):
    L=[P[i] for i in secret]+[Q]*4
    z=sum(((u>>j)&1)<<k for k,((c,u),j) in enumerate(zip(L,marks+(0,)*4)))
    return sum(c for c,_ in L)+min((z&~f0).bit_count() for f0 in f)
triples=list(product(range(3),repeat=4))
for f in F:
    H=Counter()
    for mark in triples:
        row=[answer(f,tuple(3+i for i in mark),w) for w in triples]
        H.update(row)
        assert len(set(row))==1+int(len(f)==255)
    print('48 sites, cost histogram',sorted(H.items()))
def record(state,r):
    m=len(state)
    active=m if m<=4092 else 0
    t=max(0,active-r)
    enc=0
    for i in range(t):
        enc=enc*3+state[i]
    bits=tc(3**max(0,4092-r))
    data=enc.to_bytes((bits+7)//8,'little')
    assert enc.bit_length()<=bits
    dec=int.from_bytes(data,'little')
    result=[None]*m
    for i in range(t-1,-1,-1):
        dec,result[i]=divmod(dec,3)
    assert dec==0
    for i in range(t,active):result[i]=state[i]
    assert result[:active]==state[:active] and active-t<=r
    return bits,data,result,active-t

rng=Random(147)
for r in (0,1,2048,4091,4092):
    for m in (0,4,4091,4092,4093,4096):
        words=[[2]*m,[rng.randrange(3) for _ in range(m)]]
        for state in words:
            bits,code,d,reads=record(state,r)
            if m>4092:assert 8*3+6*(8-(M-m))>=50 and d==[None]*m
            elif m>=4:
                a=rng.sample(range(m),4)
                # Activate exactly these four names, and the four short paths.
                s=tuple(state[i] for i in a)
                target=tuple(3+i for i in s)
                assert answer(F[0],target,tuple(d[i] for i in a))==21
                assert answer(F[1],target,s)==20
        if m==4092:print('packed r,b,bytes,reads',r,bits,len(code),reads)
# Fixed registry. Select arbitrary 8 positions among M by placing supplied
# records and demand records at those positions, then fill the rest by s6.
def legal(v):
    return len({v[i]%2 for i in range(6,10)})==1 and all(
        sum(v[:j])>=sum(v[6:6+j]) for j in range(1,7))

for S in [list(range(8)),list(range(M-8,M))]+[rng.sample(range(M),8) for _ in range(1024)]:
    ids=[5]*M
    for i,j in enumerate(S):ids[j]=I[i]
    assert all(ids.count(i)==1 for i in I)
    assert ids.count(5)==4088
total=tuple(ids.count(i) for i in range(12))
touch=[]
for x in product(*(range(min(t,8)+1) for t in total)):
    if not (x[5]<sum(x)<=8 and legal(x)):continue
    if legal(tuple(t-u for t,u in zip(total,x))):touch.append(x)
assert touch==[tuple(int(i in I) for i in range(12))]
print('only admissible type intersecting the selected positions',touch)
print('metadata bytes',[(a,a*M//8) for a in (3,6,9,15,24,39,76)])
print('endpoints, requests, cover checks, BFS roots',M*36*4,9*M//8,M*36*512,M*9*45)
```

```text
common degrees, candidates, cost, sensitive [4, 4, 4, 4, 4, 4, 4, 4, 8] [5, 6, 7] 7 0
common degrees, candidates, cost, sensitive [4, 4, 4, 4, 4, 4, 4, 4, 8] [5, 6, 7] 6 0
common degrees, candidates, cost, sensitive [4, 4, 4, 4, 4, 4, 4, 4, 8] [5, 6, 7] 5 0
6 plus common, baseline histogram [(1, 1), (2, 171), (3, 4970), (4, 21837), (5, 5788), (6, 1)]
c-only alternatives, pairs 126 7875
alphabet length diameter bits-lower 3 4096 7 6414
alphabet length diameter bits-lower 3 4056 2 6404
alphabet length diameter bits-lower 3 4096 0 6493
alphabet length diameter bits-lower 126 4092 0 28552
alphabet length diameter bits-lower 126 4096 7 28459
two versions, feasible test subsets [255, 256]
48 sites, cost histogram [(20, 6480), (21, 81)]
48 sites, cost histogram [(20, 6561)]
packed r,b,bytes,reads 0 6486 811 0
packed r,b,bytes,reads 1 6485 811 1
packed r,b,bytes,reads 2048 3240 405 2048
packed r,b,bytes,reads 4091 2 1 4091
packed r,b,bytes,reads 4092 0 0 4092
only admissible type intersecting the selected positions [(1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0)]
metadata bytes [(3, 1536), (6, 3072), (9, 4608), (15, 7680), (24, 12288), (39, 19968), (76, 38912)]
endpoints, requests, cover checks, BFS roots 589824 4608 75497472 1658880
```

</details>

<a id="widths18"></a>
## 反対側の下限と復元

[有限計算で支持された予想] 前半では違反を作るための最小の長い道の数だけを選ぶ。特に八件の例では長い道一件での下限を計算し、長い道四件での最悪値は最初の節で別途求める。後半は位置の符号化。二本目は直径を使って下限を強めた計算である。

<details>
<summary>入力、コードと標準出力</summary>

```python
from math import comb
from random import Random

def ceil_log(n):
    return (n-1).bit_length()

def ball(m,s):
    return sum(comb(m,j)*2**j for j in range(s+1))

def read(M,q):
    k=3*q//44+1
    assert 44*k>3*q>=44*(k-1)
    m=M-q+k
    V=ball(m,k-1)
    b=ceil_log((3**m+V-1)//V)
    return (m,k,V,b,m-k+1)

for q in (4,7,8,9,14,15,29,30,32,43):
    print('q m k V bits reads',q,*read(4096,q))
cases=[read(4096,q) for q in range(9,44)]
print('minima and full',min(t[3] for t in cases),min(t[4] for t in cases),
      ceil_log(3**4096))
for t in (0,1,2048,4088,4089):
    b=ceil_log(3**(4089-t))
    assert 2**b >= 3**(4089-t)
    print('8-item with only one long path, reads/bits',t,b)

def index(subset):
    h=len(subset)
    return sum(comb(4096,k) for k in range(1,h))+sum(
        comb(t,j) for j,t in enumerate(subset,1))

def restore(z):
    h=1
    while z>=comb(4096,h):
        z-=comb(4096,h)
        h+=1
    out=[]
    for j in range(h,0,-1):
        lo,hi=j-1,(out[-1] if out else 4096)
        while lo+1<hi:
            t=(lo+hi)//2
            if comb(t,j)<=z:lo=t
            else:hi=t
        out.append(lo)
        z-=comb(lo,j)
    assert z==0
    return tuple(reversed(out))

for h in (4,8,16,32,43,47,64):
    a=comb(4096,h)
    b=sum(comb(4096,j) for j in range(1,h+1))
    print('largest, bits for a size / through size',h,ceil_log(a),ceil_log(b))
    if h==8:
        print(a,b)
        assert 2**80<a<b<2**81
rng=Random(14718)
for h in range(1,9):
    t=[tuple(range(h)),tuple(range(4096-h,4096))]
    t.extend(tuple(sorted(rng.sample(range(4096),h))) for _ in range(1000))
    assert all(restore(index(s))==s and index(s)<2**81 for s in t)
print('round trips',8*len(t))
```

```text
q m k V bits reads 4 4093 1 1 6488 4093
q m k V bits reads 7 4090 1 1 6483 4090
q m k V bits reads 8 4089 1 1 6481 4089
q m k V bits reads 9 4088 1 1 6480 4088
q m k V bits reads 14 4083 1 1 6472 4083
q m k V bits reads 15 4083 2 8167 6459 4082
q m k V bits reads 29 4069 2 8139 6437 4068
q m k V bits reads 30 4069 3 33113523 6425 4067
q m k V bits reads 32 4067 3 33080979 6422 4065
q m k V bits reads 43 4056 3 32902273 6404 4054
minima and full 6404 4054 6493
8-item with only one long path, reads/bits 0 6481
8-item with only one long path, reads/bits 1 6480
8-item with only one long path, reads/bits 2048 3235
8-item with only one long path, reads/bits 4088 2
8-item with only one long path, reads/bits 4089 0
largest, bits for a size / through size 4 44 44
largest, bits for a size / through size 8 81 81
1951589337580920650595840 1955414105242000351926784
largest, bits for a size / through size 16 148 148
largest, bits for a size / through size 32 267 267
largest, bits for a size / through size 43 341 341
largest, bits for a size / through size 47 367 367
largest, bits for a size / through size 64 472 472
round trips 8016
```

```python
# Compression of diameter-bounded sets and a support bound.
from itertools import combinations,product
from math import comb

def diameter(A):
    return max((sum(x!=y for x,y in zip(a,b)) for a,b in combinations(A,2)),default=0)

def down(A,j):
    groups={}
    for a in A:
        stem=a[:j]+a[j+1:]
        groups[stem]=groups.get(stem,0)+1
    return {x[:j]+(y,)+x[j:] for x,l in groups.items() for y in range(l)}

def check(m,a):
    words=list(product(range(a),repeat=m))
    for sub in range(1<<len(words)):
        A={v for j,v in enumerate(words) if sub>>j&1}
        D=diameter(A)
        for j in range(m):
            B=down(A,j)
            assert len(B)==len(A) and diameter(B)<=D
            A=B
        assert all(A==down(A,j) for j in range(m))
        assert all(sum(bool(i or j) for i,j in zip(x,y))<=D for x in A for y in A)
    print('alphabet,length,all families',a,m,1<<len(words))
check(2,3)
check(4,2)

def cap(m,a,s):
    total=0
    for k in range(s+1):
        t=max(0,2*k-s)
        count=comb(m-t,k-t)
        if t and k>t:
            other=comb(k,t)*k*comb(m-t-1,k-t-1)
            assert other<=count
        total+=count*(a-1)**k
    return total

for m,a,s in [(4096,3,7),(4056,3,2),(4096,126,7)]:
    C=cap(m,a,s)
    if s==2:
        C=min(C,max(a*a,1+m*(a-1)))
    bits=((a**m-1)//C).bit_length()
    assert C<<(bits-1)<a**m<=C<<bits
    print('length,alphabet,diameter,cap,bits',m,a,s,C,bits)
for q in range(9,44):
    k=1+3*q//44
    m=4096-q+k
    s=(3*q+6*k)//50
    assert m>=4056 and s==k-1<=2
    assert ((3**m-1)//(1+2*m)).bit_length()>=6416
print('checked q=9..43')
```

```text
alphabet,length,all families 3 2 512
alphabet,length,all families 2 4 65536
length,alphabet,diameter,cap,bits 4096 3 7 274844286961 6455
length,alphabet,diameter,cap,bits 4056 3 2 8113 6416
length,alphabet,diameter,cap,bits 4096 126 7 3086107317573715126 28518
checked q=9..43
```

</details>

<a id="radii18"></a>
## 候補数から位置の種類まで使う場合の最良誤差

[有限計算で支持された予想] 次項の独立な検算からグラフの同型類の生成と独立数の計算を再利用し、辺数のみ、名前ごとの次数、隣の次数分布で費用差を別々に測る。半径0は両入力の寄与の組と総候補数ごとに最大の差を取り、テスト対象の全下方閉族で照合する。

<details>
<summary>入力、コードと標準出力</summary>

```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product


@cache
def vertices(mask):
    result = []
    while mask:
        bit = mask & -mask
        result.append(bit.bit_length() - 1)
        mask ^= bit
    return tuple(result)


def graph(n, edges):
    g = [0] * n
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j
        g[i] |= 1 << j
        g[j] |= 1 << i
    return tuple(g)


def pairs(g):
    return [(i, j) for i, nb in enumerate(g) for j in vertices(nb) if i < j]


def path(n):
    return graph(n, ((v, v+1) for v in range(n-1)))


def cone(g):
    return tuple(row | (1 << len(g)) for row in g) + ((1 << len(g)) - 1,)


def profiles(g):
    d = tuple(map(int.bit_count, g))
    return tuple((d[i], tuple(sorted(d[j] for j in vertices(row))))
                 for i, row in enumerate(g))


def isomorphic(g, h, colors, other):
    """双方の頂点色の多重集合が同じとき、全単射の存在を枝刈りつきで判定。"""
    cells = defaultdict(int)
    for i, color in enumerate(other):
        cells[color] |= 1 << i
    options = [cells[c] for c in colors]
    order = sorted(range(len(g)), key=lambda i: (options[i].bit_count(), -g[i].bit_count()))
    pre = []
    used = 0
    for i in order:
        pre.append(vertices(g[i] & used))
        used |= 1 << i
    perm = [0] * len(g)

    def search(k, image):
        if k == len(g):
            return True
        i = order[k]
        mapped = 0
        for v in pre[k]:
            mapped |= 1 << perm[v]
        for j in vertices(options[i] & ~image):
            if h[j] & image == mapped:
                perm[i] = j
                if search(k+1, image | (1 << j)):
                    return True
        return False

    return search(0, 0)


def extend(smaller):
    buckets = defaultdict(list)
    for g in smaller:
        n = len(g)
        for nb in range(1 << n):
            h = tuple(row | (((nb >> i) & 1) << n)
                      for i, row in enumerate(g)) + (nb,)
            labels = profiles(h)
            bucket = buckets[tuple(sorted(labels))]
            if not any(isomorphic(h, other, labels, colors) for other, colors in bucket):
                bucket.append((h, labels))
    return [g for bucket in buckets.values() for g, _ in bucket]


def sizes(g):
    """独立集合の全探索。全ての最大集合に含まれる点だけ削除で値が 1 落ちる。"""
    best = core = 0
    for mask in range(1 << len(g)):
        size = mask.bit_count()
        if size < best or any(g[i] & mask for i in vertices(mask)):
            continue
        core = mask if size > best else core & mask
        best = size
    return tuple((best, best - ((core >> i) & 1)) for i in range(len(g)))

# The enumerator above uses one representative for each unlabelled
# graph, as in the independent incidence-ball check. Now compare full
# per-mark signatures with direct cover tests under each observation.
from math import comb

def signature(n,e):
    r=n-1
    L=max(p for p in range(1,r+1) if comb(p,2)<=comb(r,2)-e)
    def lower(j):
        return (j*j+j+2*e-1)//(j+2*e)
    a=lower(r)
    b=lower(r-1)
    if e==0:a,b=min(a,(n+1)//2),min(b,n//2)
    return L,a,b

bulks=[]
graphs=[()]
for n in range(2,10):
    graphs=extend(graphs)
    if n<3:continue
    coll=[cone(g) for g in graphs]
    if n>3:coll.append(path(n))
    sets=[defaultdict(set) for _ in range(3)]
    for g in coll:
        v=tuple(sorted(profiles(g)))
        degrees=tuple(sorted(x[0] for x in v))
        e=sum(degrees)//2-(n-1)
        L,a,b=signature(n,e)
        for i,(alpha,beta) in enumerate(sizes(g)):
            assert a<=alpha<=L and b<=beta<=alpha
            keys=(e,(degrees,g[i].bit_count()),(v,profiles(g)[i]))
            for d,key in enumerate(keys):sets[d][key].add((alpha,beta))
    bounds=[signature(n,e) for e in range(comb(n-1,2)+1)]
    spread=lambda group:max(max(v)-min(v) for x in group.values() for v in zip(*x))
    row=tuple(max(U-x[i] for U,*x in bounds) for i in (0,1))
    gaps=tuple(spread(g) for g in sets)
    print('n,graphs,alpha and beta bounds,spreads 0/1/2',n,len(coll),row,gaps)
    assert row[0]<=(n-1)//2 and row[1]<=n//2
    assert gaps[1]*4<=n and gaps[2]*9<=2*n
    for e,cases in sets[0].items():
        for a,b in cases:
            for u,v in cases:
                bulks.append((n,a-u,a-b,u-v))
        if n==9 and e==13:
            values={9-x for x,y in cases if x==y}
            print('R0 possible costs for the selected size',sorted(values))
            assert values==set(range(3,8))

def downsets(q):
    vals=[{0}]
    for z in range(1,1<<q):
        sub={z^(1<<i) for i in range(q) if z>>i&1}
        vals.extend([p|{z} for p in vals if sub<=p])
    return vals

# Compress two input choices by sensitivity on both sides and total size.
bulks=set(bulks)
packets={(0,0,0):0}
for j in range(4):
    nxt={}
    q=j+1
    for (u,v,N),diff in packets.items():
        for n,h,a,b in bulks:
            k=u+(a<<j),v+(b<<j),N+n
            nxt[k]=max(nxt.get(k,-100),diff+h)
    packets=nxt
    for F in downsets(q):
        f=[min((t&~w).bit_count() for w in F) for t in range(1<<q)]
        actual=max(Fraction(d-f[u]+f[v],2*N) for (u,v,N),d in packets.items())
        limit=max(Fraction(4*q-t.bit_count()+f[t],2*(9*q-t.bit_count()))
                  for t in range(1<<q))
        assert actual==limit
        if q==2 and (F=={0,1,2} or F=={0,1}):print('family',sorted(F),'e0',limit)
    print('q,families,total packet types',q,len(downsets(q)),len(packets))
print('R0 storage bits',(5**4096-1).bit_length())
```

```text
n,graphs,alpha and beta bounds,spreads 0/1/2 3 2 (0, 1) (1, 0, 0)
n,graphs,alpha and beta bounds,spreads 0/1/2 4 5 (1, 1) (1, 0, 0)
n,graphs,alpha and beta bounds,spreads 0/1/2 5 12 (1, 2) (2, 1, 0)
n,graphs,alpha and beta bounds,spreads 0/1/2 6 35 (2, 2) (2, 1, 0)
n,graphs,alpha and beta bounds,spreads 0/1/2 7 157 (2, 3) (3, 1, 1)
n,graphs,alpha and beta bounds,spreads 0/1/2 8 1045 (3, 4) (4, 2, 1)
n,graphs,alpha and beta bounds,spreads 0/1/2 9 12347 (4, 4) (4, 2, 2)
R0 possible costs for the selected size [3, 4, 5, 6, 7]
q,families,total packet types 1 2 28
family [0, 1] e0 4/17
family [0, 1, 2] e0 2/9
q,families,total packet types 2 5 208
q,families,total packet types 3 19 1216
q,families,total packet types 4 167 6400
R0 storage bits 9511
```

</details>

<a id="balls18"></a>
## 独立反証　全ての名前についての球

[有限計算で支持された予想] 誘導球の比較、共通の処理を持つ任意の内部グラフ、全ての非空下方閉族での短い試験。

<details>
<summary>入力、コードと標準出力</summary>

```python
#!/usr/bin/env python3
"""匿名の誘導球と頂点被覆の有限検算。Python 3.10 以上の標準ライブラリのみ。

実行例   python3 -B r18balls.py > r18balls.out
頂点は 0 始まり。g[i] は i の隣接点のビット集合。グラフは有限単純無向。
single は指定した 1 名分、all は指定名を含む全名分の報告を照合する。
all では各名の報告の多重集合と指定名の報告の組が一致すれば、指定名を
保ったまま他の全名も対応付けられる。根の対応は印ごとに独立に選ぶ。

alpha = 独立数、beta = 印を除いた誘導グラフの独立数。
F が下方閉なら未修正数の最大値は
    max_{U in F} sum_i (alpha_i if i in U else beta_i).
U に属しても印を必ず残す義務はない。各項の最大を取ったときに実際に
残る印の集合は U の部分集合なので許される。この式により単体の振幅の
上限が任意の F で和の上限になる。出力の誤差は振幅を 2N で割った値。

任意の q>=1 での読み方
* R=2 の振幅は n=3..9 で 0,0,0,0,1,1,2 以下。従って和の振幅は
  2N/9 以下。k=4 の regular_pair に普遍頂点を加えた 2 通りを q 件
  反復すれば、どの F でも上限を達成し、一律誤差の最良値は 1/9。
* R=3 では alpha が変わらず、alpha-beta=1 の必須印の集合 S だけが
  揺らぎうる。費用は sum_i (n_i-alpha_i)+h(S)、h(S)=min_{U in F}|S-U|。
  h は包含で単調、1 個追加で増分は高々 1、全体での値は d。報告内で
  必須性が変化しうる印が w 個なら振幅は min(w,d) 以下。各該当部品は
  P9 なので N>=3q+6w。従って誤差は最大でも d/(6q+12d) である。
  最大サイズの U に P3 端点、それ以外に P9 の 3,4 の交換を用いれば
  h(U)=0 と h(全体)=d が同じ報告で実現する。交換不変性は不要。

列挙の完全性
* k 頂点の各代表に新頂点 1 個を全通りの隣接先で足し、正確な同型比較で
  重複を除く。任意のグラフは新頂点を 1 個取り除く操作の逆で生成される。
  普遍頂点つきの n 頂点グラフは、こうして得た n-1 頂点の代表に 1 点を
  全隣接で追加すれば尽きる。複数の普遍頂点は交換可能。
* R=2 の候補根の球は中心の次数、印かどうか、印に隣接するかで決まる。
  対根の球は両端の次数と各端の印の有無で決まる。単純性により両端から
  伸びる他の対は別の点である。single の完全なキーは次数列、次数対別辺数、
  印の次数と印の隣接点次数列。all の完全なキーは全名のこの最後の情報と
  指定名の情報で、前二者は復元できる。
* R=3 の普遍頂点根は、印を含む全グラフをそのまま見る。根の次数 n-1
  も読めるので、非普遍頂点しかない道と混同しない。従って許容範囲内で
  比較を要するのは道だけ。道の接続グラフは道であり、根の左右を交換
  するほかに根付き同型はない。
* 代表例と範囲外の最小性の検査では二部接続グラフを実際に構成し、
  BFS の後に誘導部分グラフを作り、根と色を保つ同型を比較する。
  頂点の色には元の次数や名前を入れない。ハッシュ値だけの判定はない。
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product


@cache
def vertices(mask):
    result = []
    while mask:
        bit = mask & -mask
        result.append(bit.bit_length() - 1)
        mask ^= bit
    return tuple(result)


def graph(n, edges):
    g = [0] * n
    for i, j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j
        g[i] |= 1 << j
        g[j] |= 1 << i
    return tuple(g)


def pairs(g):
    return [(i, j) for i, nb in enumerate(g) for j in vertices(nb) if i < j]


def path(n):
    return graph(n, ((v, v+1) for v in range(n-1)))


def cone(g):
    return tuple(row | (1 << len(g)) for row in g) + ((1 << len(g)) - 1,)


def regular_pair(k):
    """2K_k と完全二部グラフ K_{k,k} から完全マッチングを除いたもの。"""
    edges = list(combinations(range(2*k), 2))
    return (graph(2*k, ((i, j) for i, j in edges if i//k == j//k)),
            graph(2*k, ((i, j) for i, j in edges if i < k <= j and j-i != k)))


def profiles(g):
    d = tuple(map(int.bit_count, g))
    return tuple((d[i], tuple(sorted(d[j] for j in vertices(row))))
                 for i, row in enumerate(g))


def isomorphic(g, h, colors, other):
    """双方の頂点色の多重集合が同じとき、全単射の存在を枝刈りつきで判定。"""
    cells = defaultdict(int)
    for i, color in enumerate(other):
        cells[color] |= 1 << i
    options = [cells[c] for c in colors]
    order = sorted(range(len(g)), key=lambda i: (options[i].bit_count(), -g[i].bit_count()))
    pre = []
    used = 0
    for i in order:
        pre.append(vertices(g[i] & used))
        used |= 1 << i
    perm = [0] * len(g)

    def search(k, image):
        if k == len(g):
            return True
        i = order[k]
        mapped = 0
        for v in pre[k]:
            mapped |= 1 << perm[v]
        for j in vertices(options[i] & ~image):
            if h[j] & image == mapped:
                perm[i] = j
                if search(k+1, image | (1 << j)):
                    return True
        return False

    return search(0, 0)


def extend(smaller):
    buckets = defaultdict(list)
    for g in smaller:
        n = len(g)
        for nb in range(1 << n):
            h = tuple(row | (((nb >> i) & 1) << n)
                      for i, row in enumerate(g)) + (nb,)
            labels = profiles(h)
            bucket = buckets[tuple(sorted(labels))]
            if not any(isomorphic(h, other, labels, colors) for other, colors in bucket):
                bucket.append((h, labels))
    return [g for bucket in buckets.values() for g, _ in bucket]


def sizes(g):
    """独立集合の全探索。全ての最大集合に含まれる点だけ削除で値が 1 落ちる。"""
    best = core = 0
    for mask in range(1 << len(g)):
        size = mask.bit_count()
        if size < best or any(g[i] & mask for i in vertices(mask)):
            continue
        core = mask if size > best else core & mask
        best = size
    return tuple((best, best - ((core >> i) & 1)) for i in range(len(g)))


def induced(g, mask):
    old = vertices(mask)
    new = {v: 1 << i for i, v in enumerate(old)}
    return tuple(sum(new[w] for w in vertices(g[v] & mask)) for v in old)


class Balls:
    """球の同型類に逐次番号を与える。番号の比較は同じインスタンス内に限る。"""

    def __init__(self):
        self.classes = defaultdict(list)
        self.count = 0

    def identify(self, g, colors):
        labels = tuple((colors[i], tuple(sorted(colors[j] for j in vertices(row))))
                       for i, row in enumerate(g))
        bucket = self.classes[tuple(sorted(labels))]
        for h, other, index in bucket:
            if isomorphic(g, h, labels, other):
                return index
        self.count += 1
        bucket.append((g, labels, self.count))
        return self.count

    def reports(self, g, radius):
        n = len(g)
        edges = pairs(g)
        incidence = graph(n + len(edges),
                          ((v, n+e) for e, ends in enumerate(edges) for v in ends))
        by_mark = [[] for _ in g]
        for root in range(len(incidence)):
            seen = front = 1 << root
            for _ in range(radius):
                neighbors = 0
                for v in vertices(front):
                    neighbors |= incidence[v]
                front = neighbors & ~seen
                seen |= front
            ball = induced(incidence, seen)
            for x in range(n):
                colors = tuple((v == root, 2 if v >= n else int(v == x))
                               for v in vertices(seen))
                by_mark[x].append(self.identify(ball, colors))
        return tuple(tuple(sorted(r)) for r in by_mark)


def interval_reports(n, radius):
    out = []
    for x in range(n):
        word = ''.join('E' if i % 2 else 'M' if i == 2*x else 'V'
                       for i in range(2*n - 1))
        balls = []
        for r, color in enumerate(word):
            left = word[max(0, r-radius):r][::-1]
            right = word[r+1:r+1+radius]
            balls.append((color, min(left, right), max(left, right)))
        out.append(tuple(sorted(balls)))
    return tuple(out)


def partition(seq):
    classes = defaultdict(list)
    for i, item in enumerate(seq):
        classes[item].append(i)
    return tuple(tuple(group) for group in classes.values())


def check_paths():
    print('道の R=3 全根報告で一致する位置（0 始まり）')
    for n in range(3, 10):
        for radius in range(2, 5):
            reports = interval_reports(n, radius)
            assert partition(reports) == partition(Balls().reports(path(n), radius))
            if radius == 3:
                ab = sizes(path(n))
                uncertain = [c for c in partition(reports) if len({ab[i] for i in c}) > 1]
                print(f'n={n} classes={partition(reports)} varying={uncertain}')
                assert uncertain == ([(3, 4, 5)] if n == 9 else [])
    for radius, n in product(range(11), range(3, 28)):
        classes = partition(interval_reports(n, radius))
        assert classes == partition(min(radius, i, n-1-i) for i in range(n))
        varying = any(len({i % 2 for i in c}) > 1 for c in classes) and n % 2 == 1
        assert varying == (n % 2 == 1 and n >= 2*radius+3)
    print('道の打切り距離 min(R,i,n-1-i) と一致  R=0..10, n=3..27')


def keys(g):
    p = profiles(g)
    all_labels = tuple(sorted(p))
    degrees = tuple(x[0] for x in all_labels)
    joint = tuple(sorted((min(p[u][0], p[v][0]), max(p[u][0], p[v][0]))
                         for u, v in pairs(g)))
    return [((degrees, joint, item), (all_labels, item)) for item in p]


def widths(bucket):
    delta = Counter()
    for values in bucket.values():
        a, b = zip(*values)
        delta[max(a)-min(a), max(b)-min(b)] += 1
    return delta


def check_cones(n, graphs):
    # P3 は既に普遍頂点を持つ。
    allowed = [cone(g) for g in graphs]
    if n != 3:
        allowed.append(path(n))
    groups = [defaultdict(set), defaultdict(set)]
    for g in allowed:
        for both, ab in zip(keys(g), sizes(g)):
            for bucket, key in zip(groups, both):
                bucket[key].add(ab)
    for mode, bucket in zip(('single', 'all'), groups):
        delta = widths(bucket)
        print(f'R2 allowed n={n} graphs={len(allowed)} {mode:6} classes={len(bucket)} '
              f'widths={dict(sorted(delta.items()))}')
        target = max(0, (n-1)//2 - 2)
        assert max(max(pair) for pair in delta) == target


def check_general(n, graphs):
    """全単純グラフで n<=7 の R=3 の費用差を探索。非連結も含む。"""
    # 各球の外層を除けば R=2 の報告になる。また候補根ごとに
    # その根を含む三角形数が分かる。この二条件で分離できない組を直接比較。
    bins = defaultdict(list)
    for g in graphs:
        tri = tuple(sorted(sum((g[i] & nb).bit_count() for i in vertices(nb)) // 2
                           for nb in g))
        for i, (k, ab) in enumerate(zip(keys(g), sizes(g))):
            bins[k[0], tri].append((g, i, ab))
    balls = Balls()
    reports = {}
    single = defaultdict(set)
    all_names = defaultdict(set)
    for rows in bins.values():
        if len({ab for g, x, ab in rows}) == 1:
            continue
        for g, x, ab in rows:
            if g not in reports:
                reports[g] = balls.reports(g, 3)
            r = reports[g]
            single[r[x]].add(ab)
            all_names[tuple(sorted(r)), r[x]].add(ab)
    conflicts = [sum(len(s) > 1 for s in d.values()) for d in (single, all_names)]
    print(f'R3 general n={n} graphs={len(graphs)} literal_checks={len(reports)} '
          f'R3_varying_single={conflicts[0]} R3_varying_all={conflicts[1]}')
    assert conflicts == [0, 0]


def check_witnesses():
    for k in (3, 4, 5):
        left, right = map(cone, regular_pair(k))
        balls = Balls()
        assert balls.reports(left, 2) == balls.reports(right, 2)
        assert all(ab == (2, 2) for ab in sizes(left))
        assert all(ab == (k, k) for ab in sizes(right))
        print(f'R=2 n={2*k+1} all_equal=True (alpha,beta)=(2,2),({k},{k}) '
              f'error={Fraction(k-2, 2*(2*k+1))}')
    cube = graph(8, ((i, i ^ (1 << j)) for i in range(8) for j in range(3)))
    ladder = graph(8, ((i, (i+j) % 8) for i in range(8) for j in (1, 4)))
    balls = Balls()
    assert balls.reports(cube, 3) == balls.reports(ladder, 3)
    assert all(ab == (4, 4) for ab in sizes(cube))
    assert all(ab == (3, 3) for ab in sizes(ladder))
    print('R=3 cube vs Mobius ladder n=8 all_equal=True (4,4),(3,3) error=1/16')
    p = path(9)
    swap = [0, 1, 2, 4, 3, 5, 6, 7, 8]
    other = graph(9, ((swap[i], swap[j]) for i, j in pairs(p)))
    for radius in (3, 4):
        balls = Balls()
        assert (balls.reports(p, radius) == balls.reports(other, radius)) == (radius == 3)
    assert sizes(p)[3] == (5, 5) and sizes(other)[3] == (5, 4)
    print('P9 swap 3<->4 all_equal R3=True R4=False mark=3 (5,5),(5,4)')


def downsets(q):
    """台集合の部分集合を整数、その族を整数ビット集合で表す。空族も列挙。"""
    if q == 0:
        return [0, 1]
    prev = downsets(q-1)
    return [lo | (hi << (1 << (q-1))) for lo in prev for hi in prev if not hi & ~lo]


def check_families():
    for q in range(1, 6):
        full = (1 << q)-1
        # 固定の必須印 C と曖昧な印 W は互いに素。W の上下端を比較。
        choices = [(c, c | w, 2*(3*q + 6*w.bit_count()))
                   for c, w in product(range(full+1), repeat=2) if not c & w]
        counts = Counter()
        for family in downsets(q):
            if not family:
                continue
            members = vertices(family)
            d = q - max(map(int.bit_count, members))
            # 必須印集合 s に対し、F のどれかに収めるため消すべき最小数。
            h = [min((s & ~u).bit_count() for u in members) for s in range(full+1)]
            assert h[full] == d
            tight = False
            for c, high, scale in choices:
                gap = h[high]-h[c]
                assert 0 <= gap <= min(d, (high ^ c).bit_count())
                assert gap*(6*q+12*d) <= d*scale
                tight |= gap*(6*q+12*d) == d*scale
            assert tight
            counts[d] += 1
        print(f'q={q} families={sum(counts.values())} by_d={dict(sorted(counts.items()))} '
              f'cases={len(choices)*sum(counts.values())} all_tight=True')


def main():
    if not __debug__:
        raise RuntimeError('assert を有効にして実行してください')
    check_paths()
    check_witnesses()
    print('R=2 許容部品 widths={(alpha の振幅,beta の振幅): 報告類数}')
    graphs = [()]
    expected = [1, 1, 2, 4, 11, 34, 156, 1044, 12346]
    for n in range(1, 9):
        graphs = extend(graphs)
        assert len(graphs) == expected[n]
        if 2 <= n <= 7:
            check_general(n, graphs)
        if n >= 2:
            check_cones(n+1, graphs)
    print('R=3 全ての非空下方閉族（役割による制約なし）')
    check_families()
    print('OK')


if __name__ == '__main__':
    main()
```

```text
道の R=3 全根報告で一致する位置（0 始まり）
n=3 classes=((0, 2), (1,)) varying=[]
n=4 classes=((0, 3), (1, 2)) varying=[]
n=5 classes=((0, 4), (1, 3), (2,)) varying=[]
n=6 classes=((0, 5), (1, 4), (2, 3)) varying=[]
n=7 classes=((0, 6), (1, 5), (2, 4), (3,)) varying=[]
n=8 classes=((0, 7), (1, 6), (2, 5), (3, 4)) varying=[]
n=9 classes=((0, 8), (1, 7), (2, 6), (3, 4, 5)) varying=[(3, 4, 5)]
道の打切り距離 min(R,i,n-1-i) と一致  R=0..10, n=3..27
R=2 n=7 all_equal=True (alpha,beta)=(2,2),(3,3) error=1/14
R=2 n=9 all_equal=True (alpha,beta)=(2,2),(4,4) error=1/9
R=2 n=11 all_equal=True (alpha,beta)=(2,2),(5,5) error=3/22
R=3 cube vs Mobius ladder n=8 all_equal=True (4,4),(3,3) error=1/16
P9 swap 3<->4 all_equal R3=True R4=False mark=3 (5,5),(5,4)
R=2 許容部品 widths={(alpha の振幅,beta の振幅): 報告類数}
R3 general n=2 graphs=2 literal_checks=0 R3_varying_single=0 R3_varying_all=0
R2 allowed n=3 graphs=2 single classes=3 widths={(0, 0): 3}
R2 allowed n=3 graphs=2 all    classes=3 widths={(0, 0): 3}
R3 general n=3 graphs=4 literal_checks=0 R3_varying_single=0 R3_varying_all=0
R2 allowed n=4 graphs=5 single classes=10 widths={(0, 0): 10}
R2 allowed n=4 graphs=5 all    classes=10 widths={(0, 0): 10}
R3 general n=4 graphs=11 literal_checks=0 R3_varying_single=0 R3_varying_all=0
R2 allowed n=5 graphs=12 single classes=30 widths={(0, 0): 30}
R2 allowed n=5 graphs=12 all    classes=30 widths={(0, 0): 30}
R3 general n=5 graphs=34 literal_checks=0 R3_varying_single=0 R3_varying_all=0
R2 allowed n=6 graphs=35 single classes=116 widths={(0, 0): 116}
R2 allowed n=6 graphs=35 all    classes=116 widths={(0, 0): 116}
R3 general n=6 graphs=156 literal_checks=8 R3_varying_single=0 R3_varying_all=0
R2 allowed n=7 graphs=157 single classes=617 widths={(0, 0): 582, (0, 1): 11, (1, 0): 4, (1, 1): 20}
R2 allowed n=7 graphs=157 all    classes=651 widths={(0, 0): 632, (0, 1): 9, (1, 1): 10}
R3 general n=7 graphs=1044 literal_checks=98 R3_varying_single=0 R3_varying_all=0
R2 allowed n=8 graphs=1045 single classes=4423 widths={(0, 0): 3893, (0, 1): 132, (1, 0): 84, (1, 1): 314}
R2 allowed n=8 graphs=1045 all    classes=5297 widths={(0, 0): 4989, (0, 1): 102, (1, 0): 40, (1, 1): 166}
R2 allowed n=9 graphs=12347 single classes=42591 widths={(0, 0): 34080, (0, 1): 1650, (1, 0): 1362, (1, 1): 5434, (1, 2): 20, (2, 1): 9, (2, 2): 36}
R2 allowed n=9 graphs=12347 all    classes=68350 widths={(0, 0): 62623, (0, 1): 1699, (1, 0): 924, (1, 1): 3079, (1, 2): 12, (2, 2): 13}
R=3 全ての非空下方閉族（役割による制約なし）
q=1 families=2 by_d={0: 1, 1: 1} cases=6 all_tight=True
q=2 families=5 by_d={0: 1, 1: 3, 2: 1} cases=45 all_tight=True
q=3 families=19 by_d={0: 1, 1: 10, 2: 7, 3: 1} cases=513 all_tight=True
q=4 families=167 by_d={0: 1, 1: 53, 2: 97, 3: 15, 4: 1} cases=13527 all_tight=True
q=5 families=7580 by_d={0: 1, 1: 686, 2: 5443, 3: 1418, 4: 31, 5: 1} cases=1841940 all_tight=True
OK
```

</details>

<a id="storage18"></a>
## 独立反証　小さい直径への分割

[有限計算で支持された予想] 候補別の費用、三状態の全ての置換、追加照会、中心の別構成と境界での追加検査。

<details>
<summary>入力、コードと標準出力</summary>

```python
"""Independent finite checks for a catalogue of odd paths. Python 3.10+, no packages.

Run: python3 -B r18storage.py
The 32 selected paths determine the denominator. A state answers all queries
with absolute error at most 1/100. Distinct states may use overlapping covers
of the word space by assigning the first available state in a fixed ordering.
All comparisons and counts are exact.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb


def profile(n, mark, radius):
    """An incidence path has 2*n-1 vertices. Root and the unordered arms
    (near end first) canonically encode a rooted coloured induced ball.
    Positions here are zero-based and there are no external degrees.
    """
    s = "".join("!" if i == 2 * mark else "-+"[i % 2] for i in range(2 * n - 1))
    return tuple(sorted(
        (c, tuple(sorted((s[max(0, i-radius):i][::-1], s[i+1:i+1+radius]))))
        for i, c in enumerate(s)
    ))


def local_checks():
    for r in (2, 3, 4):
        # Include all six placements, which also tests any fixed side order.
        data = {tuple(profile(9, row.index(x), r) for x in "123ABC789")
                for mid in permutations("ABC")
                for row in ["123" + "".join(mid) + "789"]}
        assert len(data) == (1 if r <= 3 else 3)
        print(f"radius={r}  distinct public reports for six placements={len(data)}")
    costs = {}
    for n in (3, 9):
        covers = [mask for mask in range(1 << n)
                  if all(mask & (3 << j) for j in range(n-1))]
        cheapest = min(x.bit_count() for x in covers)
        opts = [x for x in covers if x.bit_count() == cheapest]
        assert opts == [sum(1 << j for j in range(1, n, 2))]
        # A pair gives the minimum cost for an unedited, then edited, mark.
        table = [tuple(min(x.bit_count() for x in covers if (x >> j) & 1 == b)
                       for b in (0, 1)) for j in range(n)]
        for j, pair in enumerate(table):
            assert costs.setdefault((n, j % 2), pair) == pair
        print(f"path={n}  covers={len(covers)}  minimum masks={opts}  costs={table}")
    return costs


def excess(even):
    return max(0, 3 - even)


def denominator(k):
    return 96 + 6*k


def fits(k, width):
    # An interval of width w/N is feasible exactly when w/N <= 2/100.
    return 50*width <= denominator(k)


def cost_checks(costs):
    @cache
    def dp(a, b, c, d):
        # Count all 4 types of marks by length and parity.
        # The DP records minima for 0, 1, 2, or >=3 edited marks.
        counts = [a, b, c, d]
        if not any(counts):
            return (0, 999, 999, 999)
        i = next(i for i, x in enumerate(counts) if x)
        counts[i] -= 1
        old = dp(*counts)
        u, v = costs[3 if i < 2 else 9, i % 2]
        return (old[0]+u, min(old[1]+u, old[0]+v), min(old[2]+u, old[1]+v),
                min(old[3]+u, old[2]+v, old[3]+v))

    cases = 0
    for k in range(33):
        for b in range(33-k):
            for d in range(k+1):
                assert dp(32-k-b, b, k-d, d)[3] == 32 + 3*k + excess(b+d)
                cases += 1
    assert cases == comb(35, 3)
    print(f"32-path cost profiles checked by min-plus DP={cases}")


def query_checks():
    # Each changed name coordinate can contribute to either, neither, or
    # both even counts. At an unchanged coordinate only (0,0),(1,1) occur.
    # Specify d differing long paths among the selected k long paths.
    for d in range(33):
        pairs = {(0, 0)}
        for i in range(32):
            pairs = {(a+x, b+y) for a, b in pairs
                     for x, y in ((0, 0), (1, 1), (1, 0), (0, 1))
                     if i < d or x == y}
        width = max(abs(excess(a) - excess(b)) for a, b in pairs)
        assert width == min(3, d)
        for k in range(d, 33):
            assert fits(k, width) == (d <= 2 or k >= 9)
    print("pair profiles checked=561  incompatible exactly for 3<=d<=k<=8")
    for k in (2, 3, 8, 9, 32):
        width = min(3, k)
        print(f"k={k}  maximum gap={Fraction(width, denominator(k))}  "
              f"common answer possible={fits(k, width)}")

    @cache
    def depth(k, unresolved, even):
        # Revealing one unknown component has two possible parity outcomes.
        # Both are attained. The unknown coordinates are interchangeable.
        if fits(k, excess(even) - excess(even+unresolved)):
            return 0
        return 1 + max(depth(k, unresolved-1, even+bit) for bit in (0, 1))

    worst = []
    for k in range(33):
        maximum = max(depth(k, u, e) for u in range(k+1) for e in range(33-u))
        assert maximum == (max(0, k-2) if k < 9 else 0)
        worst.append(max(worst[-1] if worst else 0, maximum))
    assert all(worst[m] == max(0, min(m, 8)-2) for m in range(33))
    print(f"worst reads for m=0..9={worst[:10]}  m>=9 stays at 6")


def hamming(v, w):
    return sum(a != b for a, b in zip(v, w, strict=True))


def words(m):
    return list(product(range(3), repeat=m))


def maximal_sizes(m):
    """Bron-Kerbosch on neighbours of zero enumerates maximal diameter-two
    classes through zero. Translation takes any nonempty class through zero.
    """
    origin = (0,)*m
    verts = [v for v in words(m) if 1 <= hamming(v, origin) <= 2]
    adj = [{j for j, w in enumerate(verts) if i != j and hamming(v, w) <= 2}
           for i, v in enumerate(verts)]
    counts = Counter()

    def visit(size, possible, excluded):
        if not possible and not excluded:
            counts[size] += 1
            return
        pivot = max(possible | excluded, key=lambda u: len(possible & adj[u]))
        for x in possible - adj[pivot]:
            visit(size+1, possible & adj[x], excluded & adj[x])
            possible.remove(x)
            excluded.add(x)

    visit(1, set(range(len(verts))), set())
    expected = Counter({9: comb(m, 2), 4: 8*comb(m, 3)})
    expected[2*m+1] += 2*m+1
    assert counts == expected
    print(f"m={m}  maximal classes through 0 by size={sorted(counts.items())}")


def add(v, w):
    return tuple((a+b) % 3 for a, b in zip(v, w, strict=True))


def neg(v):
    return tuple(-a % 3 for a in v)


def verify_cover(cols, offsets):
    """For a matrix H with these columns, use all centres x with Hx in
    offsets. Every word is within distance one of a centre iff the indicated
    finite sumset is the entire syndrome space. Unit columns certify full rank.
    """
    r = len(cols[0])
    assert all(tuple(int(i == j) for i in range(r)) in cols for j in range(r))
    image = {(0,)*r, *cols, *map(neg, cols)}
    assert len(image) == 2*len(cols) + 1
    assert len(offsets) == len(set(offsets))
    mult = Counter(add(s, v) for s in image for v in offsets)
    assert len(mult) == 3**r
    total = len(offsets)*3**(len(cols)-r)
    print(f"m={len(cols)}  rank={r}  centre syndromes={len(offsets)}  "
          f"covered syndromes={len(mult)}  multiplicities={sorted(Counter(mult.values()).items())}  "
          f"states={total}")
    return total


def representative(v):
    return next((x for x in v if x), 0) == 1


def cover_checks():
    for r in (2, 3, 4):
        cols = [v for v in words(r) if representative(v)]
        assert verify_cover(cols, [(0,)*r]) == 3**(len(cols)-r)
    # All index lists below use lexicographic base 3, starting at zero.
    g = words(5)
    cols = [g[i] for i in (1, 3, 9, 27, 81, 40)]
    offsets = [g[i] for i in (40, 25, 49, 183, 167, 136, 221, 82, 102, 215, 168,
                              222, 151, 17, 140, 194, 11, 198, 117, 72, 66, 134,
                              109, 74, 232, 33)]
    assert verify_cover(cols, offsets) == 78
    # Independent direct check on all 729 words, without using the sumset.
    space = words(6)
    balls = [v for v in space if tuple(sum(x*y for x, y in zip(v, row)) % 3
                                       for row in zip(*cols)) in offsets]
    assert len(balls) == 78
    groups = Counter(next(i for i, b in enumerate(balls) if hamming(b, v) <= 1)
                     for v in space)
    assert len(groups) <= 78 and sum(groups.values()) == 729
    print("m=6  direct first-centre partition sizes=", sorted(Counter(groups.values()).items()))

    # A second construction also improves the upper bound at m=64.
    g = words(4)
    small = [g[i] for i in (1, 3, 9, 27, 17, 34, 5)]
    offsets = [g[i] for i in (0, 37, 75, 26, 61, 38, 41, 40)]
    assert verify_cover(small, offsets) == 216
    a = [g[i] for i in (0, 2, 6, 18, 54, 22, 59, 1, 3, 9, 27, 17, 34, 7)]
    dirs = [v for v in words(2) if representative(v)]
    lifted = [v+(0, 0) for v in small] + [v+w for v in a for w in dirs]
    # Add one unused projective point so the matrix has exactly 64 columns.
    lifted.append(g[5]+dirs[0])
    assert verify_cover(lifted, [v+(0, 0) for v in offsets]) == 8*3**58


def exclude_23():
    """A short packing and projection argument strengthens the m=5 bound.

    A length-five distance-three code has size at most 18. At equality
    each symbol occurs six times in every coordinate. To see this, a slice
    with >=7 words has >=3 words with the same next symbol. Normalise the
    three tails to 000,111,222. The other tails must be permutations of
    012, of a single parity within each next-symbol group. Both remaining
    groups are occupied, and their parities are opposite since equal tails
    are forbidden. Thus the slice extends to a perfect code of length four.
    For a code of size >=18, projections outside a slice of size s>=7 lie
    in 9-s balls missing from this perfect code. Each other slice can put
    at most one point in each such ball. Then s+2*(9-s)<18, impossible.

    A 23-class cover enlarged to maximal classes has b balls, p planes
    and t four-point classes. The available total excess is 2*b-36-5*t.
    Process balls greedily, retaining disjoint balls first. Each discarded
    ball meets an earlier one in at least two points. Therefore at least
    18+5*t/2 are retained. It follows t=0, exactly 18 are retained and
    they and the discarded balls use all excess. No plane can avoid those
    18 balls: among the six centres with a specified value of one of its
    three fixed coordinates, the other two fixed coordinates must avoid
    their specified values. Only four distinct pairs remain. Two centres
    with the same triple would be within distance two.

    This leaves 23 balls. Project their centres to three coordinates. A
    fibre with >=4 centres wastes at least 4*5-9=11 points there, exceeding
    the available 10. Let h of the 27 fibres be empty. The rest have a
    first centre and a total of h-4 extra centres, at most two per fibre.
    If E edges join empty fibres, first centres can supply at most 6h-2E
    points to empty fibres. Each extra supplies at most one point along
    each of three coordinate lines, plus one more for each line with two
    empty neighbours. Such a line charges one edge and has at most two
    extras. Then 9h <= 6h-2E + 3(h-4)+2E, a contradiction.
    """
    tails = [v for v in words(3) if all(hamming(v, (a,)*3) >= 2 for a in range(3))]
    assert set(tails) == set(permutations(range(3)))
    groups = [{v for v in tails if hamming(v, t) in (0, 3)} for t in tails]
    assert all(len(g) == 3 for g in groups)
    assert len(set(map(frozenset, groups))) == 2
    assert all(s+2*(9-s) < 18 for s in (7, 8, 9))
    for b in range(24):
        for t in range(24-b):
            slack = 2*b-36-5*t
            if slack >= 0 and b-slack//2 <= 18:
                assert t == 0 and b-slack//2 == 18 and slack % 2 == 0
    assert 6 > 2**2
    assert 4*5-9 > 23*11-3**5
    for h in range(4, 28):
        assert 6*h + 3*(h-4) < 9*h
    print("m=5  23 classes excluded by packing and projection")


def exclude_26_balls():
    """First failure of A using only balls is at m=6.

    Suppose 26 distinct radius-one balls cover length five (pad if needed).
    For each choice X of two free coordinates, group the centres in the 27
    two-dimensional fibres. Write f_X for the sum of excess multiplicities
    of the crosses inside their own fibres. A centre in a fibre contributes
    a five-point cross there and one point to each neighbouring fibre.
    If every occupancy were <=3, the final argument of exclude_23, now
    with h-1 extras, would give 9h<=9h-3. So a fibre has at least 4 centres.

    Analyse only f_X<18. A single fibre with a centres wastes >=5a-9
    points, so there is a unique heavy fibre of size 4 or 5. When size 5,
    f_X>=16 and all other occupied fibres are singletons (two crosses
    overlap in at least two points). All five empty fibres must be neighbours
    of the heavy one. The heavy fibre therefore has at most one occupied
    neighbouring fibre. A missing corner of its occupied rows and columns
    exists since 5 is not a product of two integers in [1,3]. Select such
    a point, charging weight 5/3 to it. This point sees centres in two or
    three directions, as at most one occupied neighbour fibre exists.

    When size 4, the bound 9h<=9h-3 is relaxed by at most one per
    coordinate line through the heavy fibre with both neighbours empty
    (three extras in that fibre instead of at most two). Hence all six
    neighbours must be empty. Each of the six receives at most 4+4=8
    points from the heavy fibre and first centres elsewhere, so needs an
    extra centre elsewhere. Such an extra can serve at most two of the
    six. Thus f_X>=11+3*2=17. At equality there are three other doubles
    with nonadjacent centres, since triples waste >=6 and adjacent doubles
    waste 3. The two missing corners of each double each receive weight
    1/2. These six charges are on distinct noncentres within this X.

    At a point z write t for its total ball multiplicity. If z is a centre,
    its summed contribution to all f_X equals 4(t-1), since each direction
    occurs four times. Otherwise let k be the number of active directions
    at z. The summed contribution is 4t - [10-C(5-k,2)]. Its deficit from
    4(t-1) pays all the above charges at z: each charge needs an active
    pair, and when k>=4 only charges of 1/2 are possible. Consequently
    4*(26*11-243) bounds the sum of f_X plus charges over all X, which is
    at least 10*min(18, 16+5/3, 17+3). This is impossible.
    """
    plane = words(2)
    for a in range(2, 6):
        for centres in combinations(plane, a):
            multiplicities = [sum(hamming(v, c) <= 1 for c in centres) for v in plane]
            waste = sum(max(0, t-1) for t in multiplicities)
            corners = sum(t >= 2 and v not in centres
                          for t, v in zip(multiplicities, plane))
            assert waste >= max(5*a-9, 2*(a-1))
            if a == 2 and waste == 2:
                assert corners == 2
            if a == 5:
                assert corners >= 1
    origin = (0, 0, 0)
    neighbours = [v for v in words(3) if hamming(v, origin) == 1]
    assert max(sum(hamming(x, y) == 1 for y in neighbours)
               for x in words(3) if hamming(x, origin) >= 2) == 2
    for k in range(1, 6):
        deficit = 6-comb(5-k, 2)
        charge = Fraction(5, 3) if k <= 3 else Fraction(1, 2)
        assert deficit >= comb(k, 2)*charge
    assert 4*(26*11-243) < 10*min(18, 16+Fraction(5, 3), 17+3)
    print("m=5  pure ball covers need 27  mixed classes not excluded at 24..26")


def bounds():
    # If 0 belongs to a class, supports have size <=2. Distinct 2-supports
    # intersect, and their values at the common coordinate agree. This gives
    # a single pair (size <=9), a star (ball, size <=2m+1), or a triangle
    # (size <=4). With no such support the class lies in the zero ball.
    # A ball covering at m=64 with exactly ceil(3^64/129) balls has excess 3.
    # For any linear form with 43 nonzero coefficients, every ball projects
    # onto F_3 with multiplicities (43,43,43). Thus the three extra points
    # must project onto three distinct values. For any two points we can choose such
    # a form equating them, as checked below, including repeated points.
    for d in range(65):
        overlap = 0 if d <= 1 else min(43, d)
        assert 0 <= 43-overlap <= 64-d
        # Pick signs on the overlap giving sum zero, by pairs or a triple.
        assert any((2*t-overlap) % 3 == 0 for t in range(overlap+1))
    assert (-3**64) % 129 == 3 < 129-9
    for m, upper in ((3, 3), (4, 9), (5, 27), (6, 78), (7, 216), (13, 3**10),
                     (40, 3**36), (64, 8*3**58)):
        size = max(9, 2*m+1)
        lower = (3**m+size-1)//size + int(m in (5, 64))
        assert lower <= upper <= 3**(m-2)
        print(f"m={m}  lower={lower}  upper={upper}  A={3**(m-2)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    cost_checks(local_checks())
    query_checks()
    for m in range(3, 8):
        maximal_sizes(m)
    cover_checks()
    exclude_23()
    exclude_26_balls()
    bounds()
```

```text
radius=2  distinct public reports for six placements=1
radius=3  distinct public reports for six placements=1
radius=4  distinct public reports for six placements=3
path=3  covers=5  minimum masks=[2]  costs=[(1, 2), (2, 1), (1, 2)]
path=9  covers=89  minimum masks=[170]  costs=[(4, 5), (5, 4), (4, 5), (5, 4), (4, 5), (5, 4), (4, 5), (5, 4), (4, 5)]
32-path cost profiles checked by min-plus DP=6545
pair profiles checked=561  incompatible exactly for 3<=d<=k<=8
k=2  maximum gap=1/54  common answer possible=True
k=3  maximum gap=1/38  common answer possible=False
k=8  maximum gap=1/48  common answer possible=False
k=9  maximum gap=1/50  common answer possible=True
k=32  maximum gap=1/96  common answer possible=True
worst reads for m=0..9=[0, 0, 0, 1, 2, 3, 4, 5, 6, 6]  m>=9 stays at 6
m=3  maximal classes through 0 by size=[(4, 8), (7, 7), (9, 3)]
m=4  maximal classes through 0 by size=[(4, 32), (9, 15)]
m=5  maximal classes through 0 by size=[(4, 80), (9, 10), (11, 11)]
m=6  maximal classes through 0 by size=[(4, 160), (9, 15), (13, 13)]
m=7  maximal classes through 0 by size=[(4, 280), (9, 21), (15, 15)]
m=4  rank=2  centre syndromes=1  covered syndromes=9  multiplicities=[(1, 9)]  states=9
m=13  rank=3  centre syndromes=1  covered syndromes=27  multiplicities=[(1, 27)]  states=59049
m=40  rank=4  centre syndromes=1  covered syndromes=81  multiplicities=[(1, 81)]  states=150094635296999121
m=6  rank=5  centre syndromes=26  covered syndromes=243  multiplicities=[(1, 160), (2, 72), (3, 10), (4, 1)]  states=78
m=6  direct first-centre partition sizes= [(3, 1), (4, 1), (6, 6), (7, 11), (8, 15), (9, 5), (10, 11), (11, 15), (13, 13)]
m=7  rank=4  centre syndromes=8  covered syndromes=81  multiplicities=[(1, 52), (2, 21), (3, 6), (4, 2)]  states=216
m=64  rank=6  centre syndromes=8  covered syndromes=729  multiplicities=[(1, 498), (2, 171), (3, 48), (4, 12)]  states=37681029577969958679372829512
m=5  23 classes excluded by packing and projection
m=5  pure ball covers need 27  mixed classes not excluded at 24..26
m=3  lower=3  upper=3  A=3
m=4  lower=9  upper=9  A=9
m=5  lower=24  upper=27  A=27
m=6  lower=57  upper=78  A=81
m=7  lower=146  upper=216  A=243
m=13  lower=59049  upper=59049  A=177147
m=40  lower=150094635296999121  upper=150094635296999121  A=1350851717672992089
m=64  lower=26617704033275290578743016197  upper=37681029577969958679372829512  A=381520424476945831628649898809
```

</details>

<a id="cuts18"></a>
## 独立反証　分割不能点の高さ

[有限計算で支持された予想] 負の係数を持つ追加行、様々な格子、重み、商での検査、十二役の別表。二本目は査読で行った三次元の二行の独立計測で、高さ8以下の点を比較する（通常の高さでは無条件の上限が8）。

<details>
<summary>入力、コードと標準出力</summary>

```python
"""Independent exact checks for the proposed height and packet width bounds.

Run with Python 3.11+, standard library only. No workspace or network input.
Matrices are given by rows. All acceptance decisions use integers.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, lcm, prod


def cap(D, delta):
    assert delta >= D > 0
    # floor(D + log_4((delta/D)**D)) without floating point
    return D + ((delta ** D // D ** D).bit_length() - 1) // 2


def groups(n, lower=1):
    """Invariant factors of all abelian groups of order n."""
    if n == 1:
        yield ()
    for a in range(max(2, lower), n + 1):
        if a % lower == 0 and n % a == 0:
            for rem in groups(n // a, a):
                yield (a,) + rem


def table(mods):
    members = list(product(*(range(m) for m in mods)))
    index = {v: i for i, v in enumerate(members)}
    add = [[index[tuple((a + b) % m for a, b, m in zip(x, y, mods))]
            for x in members] for y in members]
    neg = [row.index(0) for row in add]
    orders = [lcm(*(m // gcd(m, a) for a, m in zip(x, mods))) for x in members]
    return members, add, neg, orders


def profiles(mods):
    """All order histograms of minimal zero-sum sequences over a finite group.

    A zero-sum-free multiset with sum s becomes a minimal zero-sum multiset
    after appending -s. Conversely, deleting any term gives such a multiset.
    Enumerate multisets in increasing index order. Search states can merge
    when the subset sums, the total and the counts by order coincide, and
    the earlier state admitted all the same continuations.
    """
    members, add, neg, orders = table(mods)
    m = len(members)
    classes = sorted(set(orders))
    unit = [(m + 1) ** classes.index(o) for o in orders]
    combined = set()
    seen = {}
    # A translation is a permutation of bits. Precompute on blocks of 8.
    masks = []
    for row in add:
        translation = []
        for j in range(0, m, 8):
            bits = [1 << u for u in row[j:j+8]]
            part = [0]
            for bit in bits:
                part.extend([x | bit for x in part])
            translation.append(part)
        masks.append(translation)

    def visit(R, s, hist, start):
        key = ((hist * m + s) << m) | R
        old = seen.get(key, m)
        if start >= old:
            return
        seen[key] = start
        combined.add(hist + unit[s])
        for t in range(start, old):
            if (R >> neg[t]) & 1:
                continue
            shift = 0
            w = R
            for part in masks[t]:
                shift |= part[w & 255]
                w >>= 8
            visit(R | shift, add[s][t], hist + unit[t], t)
    if m == 1:
        return [1], [(1,)], 1
    visit(1, 0, 0, 1)
    decoded = [tuple((z // ((m + 1) ** j)) % (m + 1) for j in range(len(classes)))
               for z in combined]
    return classes, sorted(decoded), len(seen)


def check_groups(max_order):
    """Uniform test when K intersect N is generated by primitive rays,
    G is integral on N and M is a sublattice of N of finite index m.

    In a ray decomposition of an atom the classes mod M form a minimal
    zero-sum sequence. A primitive ray u of N with class of order o has
    k(u)/D <= 1/o and <= (Delta/D)/m by a minor along u. Thus it suffices
    to majorize sum min(1/o,t/m) by 1+log_4(t), t=Delta/D >= 1.
    Between the breakpoints m/o the left side is linear and the right
    side concave. After the last breakpoint the left side is constant.
    This covers arbitrary dimension and arbitrarily many rays.
    """
    totals = [0, 0, 0, 0]
    examples = []
    for m in range(1, max_order + 1):
        for mods in groups(m):
            orders, histograms, states = profiles(mods)
            points = sorted({1} | {m // o for o in orders})
            for i, x in enumerate((1, len(histograms), states, len(histograms)*len(points))):
                totals[i] += x
            tight = []
            for t in points:
                maximum, witness = max((sum(n * min(m // o, t) for o, n in zip(orders, hist)),
                                        hist) for hist in histograms)
                assert 4 ** max(0, maximum - m) <= t ** m, (mods, t, maximum, witness)
                if maximum > m and 4 ** (maximum - m) == t ** m:
                    tight.append((t, maximum, m))
            if tight:
                examples.append((mods, tight))
            if m in [6, 12, 16, 18, 20, 24, 30, 32]:
                print('  group', mods, 'Davenport', max(map(sum, histograms)),
                      'orders', orders, 'histograms', len(histograms), 'states', states)
    print('  groups, histograms, states, endpoint checks', totals)
    print('  equality above 1 (group, [(Delta/D, numerator, denominator)])', examples)


def signed_data(A, move):
    """K = orthant cut by A*x >= 0, M = kernel of the group labels.

    If the labels generate F, row-content of f on M equals the gcd of
    f-values for edges closed with a choice of representatives in Z^d.
    Such differences generate M by telescoping. Thus no basis or heuristic
    estimate of an index or of a row divisor is needed.
    """
    d = len(A)
    m = len(move[0])
    reps = {0: (0,) * d}
    todo = [0]
    cycles = []
    for s in todo:
        for i, step in enumerate(move):
            t = step[s]
            u = list(reps[s])
            u[i] += 1
            if t not in reps:
                reps[t] = u
                todo.append(t)
            else:
                cycles.append([x - y for x, y in zip(u, reps[t])])
    if len(reps) != m:
        return None
    c = [gcd(*z) for z in zip(*cycles)]
    ca = gcd(*(sum(a * x for a, x in zip(A, u)) for u in cycles))
    def ray(steps):
        s = 0
        for order in range(1, m + 1):
            for idx in steps:
                s = move[idx][s]
            if s == 0:
                return tuple(steps.count(i) * order for i in range(d))
        raise AssertionError("invalid group action")
    rays = []
    for i, a in enumerate(A):
        if a > 0:
            rays.append(ray([i]))
            for j, b in enumerate(A):
                if b < 0:
                    g = gcd(a, b)
                    rays.append(ray([i]*(-b // g) + [j]*(a // g)))
    return tuple(c), ca, rays


def delta_value(A, c, ca, m, k):
    # Omit one coordinate row, or omit two and use A instead.
    d = len(A)
    num = max([ca * c[i] * abs(k[i]) for i in range(d)] +
              [abs(A[i]*k[j] - A[j]*k[i])*c[i]*c[j]
               for i, j in combinations(range(d), 2)])
    delta, rem = divmod(m * num, ca * prod(c))
    assert not rem
    return delta


def signed_atoms(A, move):
    """All atoms, using one integer slack of coefficient -1.

    At residual <= 0 choose a positive term next, otherwise a negative
    one. Such an ordering exists for each atom, since a nonempty
    zero-residual suffix must contain a positive term. All proper prefixes
    including the empty one have distinct (residual, group) values. The
    residual stays in [1 - max(-A,-slack), max(A)], giving a finite limit.
    Bit j of forbidden[i][t] is set iff atom j has entry i > t. Prune
    every vector above an already found atom, never a prefix of a new atom.
    """
    B = A + (-1,)
    C = move + (tuple(range(len(move[0]))),)
    d = len(B)
    bound = len(move[0]) * (max(B) - min(B))
    atoms = []
    forbidden = [[0] * (bound + 1) for i in B]
    allbits = 0
    plus = [i for i, b in enumerate(B) if b > 0]
    minus = [i for i, b in enumerate(B) if b < 0]
    assert len(plus) + len(minus) == d
    frontier = {(0,) * d: (0, 0)}
    scanned = 0
    for length in range(1, bound + 1):
        if not frontier:
            break
        nxt = {}
        for prefix, (res, label) in frontier.items():
            for i in (plus if res <= 0 else minus):
                z = prefix[:i] + (prefix[i] + 1,) + prefix[i + 1:]
                if z in nxt:
                    continue
                scanned += 1
                excluded = 0
                for pool, u in zip(forbidden, z):
                    excluded |= pool[u]
                if excluded != allbits:
                    continue
                t = C[i][label]
                s = res + B[i]
                if t or s:
                    nxt[z] = (s, t)
                else:
                    bit = 1 << len(atoms)
                    allbits |= bit
                    for pool, u in zip(forbidden, z):
                        for j in range(u):
                            pool[j] |= bit
                    atoms.append(z[:-1])
        frontier = nxt
    assert len(set(atoms)) == len(atoms)
    return atoms, scanned


def rows(d, p):
    """Every admissible primitive signed row, modulo within-sign permutations.

    Each positive/negative pair gives a primitive ambient ray with sum <=4.
    Normalize the smallest absolute negative entry to 1, take all admissible
    positive entries, then all negatives compatible with every positive.
    """
    R = sorted({Fraction(a, b) for a in range(1, 4) for b in range(1, 5-a)})
    for pos in combinations_with_replacement(R, p):
        options = sorted(v for r in R if (v := pos[0]/r) >= 1 and
                         all(a/v in R for a in pos))
        for others in combinations_with_replacement(options, d - p - 1):
            full = pos + (-1,) + tuple(-b for b in others)
            den = lcm(*(t.denominator for t in full))
            yield tuple(int(t * den) for t in full)


def quotient(move, translations):
    """Factor by a list of translations, then renumber by coordinate BFS."""
    m = len(move[0])
    parent = list(range(m))
    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for t in translations:
        for i, j in enumerate(t):
            parent[root(j)] = root(i)
    rep = list(map(root, range(m)))
    todo = [rep[0]]
    ids = {rep[0]: 0}
    out = [[] for _ in move]
    for x in todo:
        for target, step in zip(out, move):
            z = rep[step[x]]
            if z not in ids:
                ids[z] = len(todo)
                todo.append(z)
            target.append(ids[z])
    return tuple(tuple(z) for z in out)


def initial(A, p, periods):
    """Minimum required subgroup for one choice of positive-ray periods.

    Each positive coordinate has order 1,2,3 or 4, so orders dividing 3
    or dividing 4 suffice. A pair of opposite signs determines a primitive
    ray (u,v), whose allowed order divides floor(4/(u+v)) in {1,2}.
    Start with triangular relations, then impose all remaining pairs.
    """
    def relation(i, j):
        g = gcd(A[i], A[j])
        u, v = -A[j] // g, A[i] // g
        scale = 4 // (u + v)
        return u*scale, v*scale
    d = len(A)
    offsets, tail = zip(*(relation(0, j) for j in range(p, d)))
    limits = periods + tail
    states = list(product(*(range(t) for t in limits)))
    index = {x: i for i, x in enumerate(states)}
    def step(x, i):
        y = list(x)
        y[i] = (y[i] + 1) % limits[i]
        if not y[i] and i >= p:
            y[0] = (y[0] - offsets[i-p]) % periods[0]
        return index[tuple(y)]
    move = tuple(tuple(step(x, i) for x in states) for i in range(d))
    extra = []
    for i in range(1, p):
        for j in range(p, d):
            u, v = relation(i, j)
            t = tuple(range(len(states)))
            for a in [i]*u + [j]*v:
                t = tuple(move[a][x] for x in t)
            extra.append(t)
    return quotient(move, extra)


def lattices(A, p):
    """All finite-index superlattices of the required ray subgroups.

    A nonzero subgroup of a finite abelian group contains an element of
    prime order. Enumerate quotients by cyclic subgroups of prime order
    and repeat. Canonical transition tables distinguish the final kernels
    exactly, including their maps from the prescribed coordinates.
    """
    seen = set()
    todo = []
    for periods in product((3, 4), repeat=p):
        table0 = initial(A, p, periods)
        if table0 not in seen:
            todo.append(table0)
            seen.add(table0)
    for move in todo:
        yield move
        m = len(move[0])
        translations = [None] * m
        translations[0] = tuple(range(m))
        for s in range(m):
            t = translations[s]
            for step in move:
                if translations[step[s]] is None:
                    translations[step[s]] = tuple(step[j] for j in t)
            if s:
                j, order = t[s], 2
                while j > s:
                    j = t[j]
                    order += 1
                if j or any(order % k == 0 for k in range(2, order) if k*k <= order):
                    continue
                child = quotient(move, [t])
                if child not in seen:
                    seen.add(child)
                    todo.append(child)


def check_signed(d, p):
    totals = Counter()
    best = Counter()
    weighted = Counter()
    for A in rows(d, p):
        totals['rows'] += 1
        weights = []
        if d <= 4:
            for k in product(*[(1, 2, 4) if a > 0 else (-2, -1, 0, 1, 2, 4)
                               for a in A]):
                if all(-A[j]*k[i]+A[i]*k[j] > 0 for i in range(p) for j in range(p,d)):
                    weights.append(k)
        for move in lattices(A, p):
            totals['lattices'] += 1
            c, ca, rays = signed_data(A, move)
            D = max(map(sum, rays))
            delta = delta_value(A, c, ca, len(move[0]), (1,) * d)
            assert D <= 4 and len(rays) > d
            totals['max_index'] = max(totals['max_index'], len(move[0]))
            totals['max_delta'] = max(totals['max_delta'], delta)
            atoms, visited = signed_atoms(A, move)
            assert set(rays) <= set(atoms)
            for k in weights:
                Dk = max(sum(u*v for u,v in zip(k,x)) for x in rays)
                hk = max(sum(u*v for u,v in zip(k,x)) for x in atoms)
                dk = delta_value(A, c, ca, len(move[0]), k)
                assert Dk <= hk <= cap(Dk, dk), (A, move, k, Dk, dk, hk)
                weighted['tested'] += 1
                weighted['negative'] += int(min(k) < 0)
                weighted['above_D'] += int(hk > Dk)
                weighted['max_D'] = max(weighted['max_D'], Dk)
                weighted['max_delta'] = max(weighted['max_delta'], dk)
            h = max(map(sum, atoms))
            assert D <= h <= cap(D, delta), (A, move, D, delta, h)
            if delta > 16:
                continue
            totals['eligible'] += 1
            totals['nonunit'] += int(ca > 1 or max(c) > 1)
            totals['atoms'] += len(atoms)
            totals['prefixes'] += visited
            assert cap(D, delta) <= 8
            best[h] += 1
    print('  d, positive', d, p, dict(totals), 'max heights', sorted(best.items()))
    if weighted:
        print('    alternate weights on all lattices', dict(weighted))


def absdet(rows):
    a = [list(row) for row in rows]
    n = len(a)
    prev = 1
    for i in range(n - 1):
        j = next((j for j in range(i, n) if a[j][i]), None)
        if j is None:
            return 0
        a[i], a[j] = a[j], a[i]
        pivot = a[i][i]
        for j in range(i + 1, n):
            for l in range(i + 1, n):
                a[j][l] = (a[j][l]*pivot - a[j][i]*a[i][l]) // prev
        prev = pivot
    return abs(a[-1][-1])


def prefix_cone():
    """Six prefix inequalities on twelve counts, kernel in (Z/2)^3.

    Positive counts p_i can serve any later negative counts q_j (i<=j).
    The prefix inequalities make this greedy matching exact. Thus the
    ambient integer points are generated by single positives and allowed
    pairs. These generators are the extreme rays by their supports.
    """
    labels = (1, 2, 4, 7, 0, 5, 1, 2, 4, 0, 6, 3)
    unit = [tuple(int(i == j) for j in range(12)) for i in range(12)]
    prefix = [tuple(int(i < t) - int(6 <= i < t+6) for i in range(12))
              for t in range(1, 7)]
    def label(x):
        s = 0
        for a, v in zip(labels, x):
            if v % 2:
                s ^= a
        return s
    def feasible(x):
        return min(x) >= 0 and all(sum(x[:t]) >= sum(x[6:6+t]) for t in range(1,7))

    binary = [x for x in product(range(2), repeat=12) if label(x) == 0]
    assert len(binary) == 2**9
    # M is generated by binary kernel vectors and twice every coordinate.
    for f in unit + prefix:
        assert gcd(2, *(sum(a*b for a,b in zip(f,x)) for x in binary)) == 1
    minors = Counter()
    for s in range(7):
        for part in combinations(prefix, s):
            for columns in combinations(range(12), s+1):
                minor = [(1,) * (s+1)] + [tuple(r[i] for i in columns) for r in part]
                minors[8 * absdet(minor)] += 1
    assert sum(minors.values()) == comb(18, 11)
    rays = unit[:6] + [tuple(a+b for a,b in zip(unit[i], unit[6+j]))
                       for j in range(6) for i in range(j+1)]
    D = max((2 if label(x) else 1)*sum(x) for x in rays)
    delta = max(minors)
    assert (D, delta, cap(D,delta)) == (4, 16, 8)
    # A minimal zero sum over the binary vector space has at most 4 terms
    # since all but one are independent. Check every such multiset and
    # reject decompositions, including via alternative matchings.
    candidates = set()
    for count in range(1, 5):
        for group in combinations_with_replacement(rays, count):
            x = tuple(map(sum, zip(*group)))
            if label(x) == 0:
                candidates.add(x)
    atoms = []
    for x in sorted(candidates, key=lambda v: (sum(v),v)):
        assert feasible(x)
        if not any(feasible(tuple(a-b for a,b in zip(x,y))) for y in atoms):
            atoms.append(x)
    forced = (1,1,1,1,0,0,0,0,0,4,0,0)
    assert forced in atoms
    # Add 4088 copies of p5. The first four prefixes force every part to
    # have q4 = p1+p2+p3+p4, and the binary relation forces all or none.
    # Check this independently on each width-at-most-eight subvector.
    counts = tuple(a+4088*b for a,b in zip(forced, unit[4]))
    assert sum(counts) == 4096 and feasible(counts) and label(counts) == 0
    touching = []
    for x in product(*(range(min(t, 8)+1) for t in counts)):
        if not (sum(x) <= 8 and sum(x) > x[4] and feasible(x) and label(x) == 0):
            continue
        if feasible(tuple(a-b for a,b in zip(counts,x))):
            touching.append(x)
    assert touching == [forced]
    print('  labels as 3-bit integers', labels)
    print('  rays', len(rays), 'absolute minors', sorted(minors.items()))
    print('  D, Delta, H', D, delta, cap(D, delta), 'candidates', len(candidates))
    print('  atom heights', sorted(Counter(map(sum, atoms)).items()))
    print('  unique feasible packet touching the eight special positions', touching)


def equality_family():
    """Unbounded nonsimplicial family with equality. Let n=r+1 and use
    the same n prefix inequalities as above. Label p_i by a binary basis
    and its sum, q_j by zero. Every coordinate row is primitive because
    deleting any p label leaves a basis. Each prefix row evaluates to -1
    on a q unit. The lattice index is 2**r.

    After expanding unit rows, take consecutive differences of the chosen
    prefix rows (in increasing order, subtract each predecessor). Their
    supports become disjoint, with entries +/-1. A nonzero minor with the
    all-ones row has either one uncovered column or one support hit twice,
    so its absolute value is 1 or 2. The pair (p1,q1) gives 2.
    Thus Delta=2**(r+1) and D=4. The vector with every p equal to one
    and q_n=n is an atom, as no nonempty proper subset of the p labels
    sums to zero. All atoms use <=r+1 singles/pairs by binary independence.
    """
    for r in (3, 5, 11, 31, 127):
        n = r + 1
        labels = [1 << j for j in range(r)] + [(1 << r) - 1]
        pivots = {}
        total = 0
        for val in labels:
            total ^= val
            while val and val.bit_length() in pivots:
                val ^= pivots[val.bit_length()]
            if val:
                pivots[val.bit_length()] = val
        assert not total and len(pivots) == n-1
        delta = 2 * (1 << len(pivots))
        assert cap(4,delta) == 2*n
        print('  d, rows added, rays, D, Delta, atom height',
              2*n, n, n+n*(n+1)//2, 4, delta, 2*n)


def rank_set(S):
    return sum(comb(4096, j) for j in range(1, len(S))) + sum(
        comb(x-1, j) for j, x in enumerate(S, 1))


def unrank_set(code):
    for k in range(1, 9):
        if code < comb(4096, k):
            break
        code -= comb(4096, k)
    else:
        raise ValueError('unused code')
    out = []
    high = 4096
    for j in range(k, 0, -1):
        low = j-1
        while high - low > 1:
            mid = (low + high) // 2
            if comb(mid, j) <= code:
                low = mid
            else:
                high = mid
        out.append(low+1)
        code -= comb(low, j)
        high = low
    return tuple(reversed(out))


def check_codes():
    full = sum(comb(4096,j) for j in range(1,9))
    forced = comb(4096,8)
    assert 2**80 < forced <= full < 2**81
    n = 0
    for k in range(1, 9):
        for S in combinations((1,2,3,4,5,6,7,8,4089,4090,4091,4092,4093,4094,4095,4096), k):
            assert unrank_set(rank_set(S)) == S
            n += 1
    print('  C(4096,8), sum over 1..8, bits', forced, full, (full-1).bit_length())
    print('  colex rank/unrank boundary round trips', n)


if __name__ == '__main__':
    print('Twelve-dimensional cone with six signed inequalities')
    prefix_cone()
    print('Unbounded equality family')
    equality_family()
    print('Standalone position code, positions numbered from 1')
    check_codes()
    print('All full-support nonsimplicial one-row cuts in dimensions 3..5, D<=4')
    print('  Per row list, all finite-index lattices, then eligible = Delta<=16.')
    for dimension in range(3, 6):
        for positives in range(2, dimension):
            check_signed(dimension, positives)
    print('All finite abelian group profiles up to order 32')
    check_groups(32)
    print('All exact checks passed.')
```

```text
Twelve-dimensional cone with six signed inequalities
  labels as 3-bit integers (1, 2, 4, 7, 0, 5, 1, 2, 4, 0, 6, 3)
  rays 27 absolute minors [(0, 24261), (8, 1560), (16, 6003)]
  D, Delta, H 4 16 8 candidates 1856
  atom heights [(1, 1), (2, 8), (3, 11), (4, 37), (5, 29), (6, 68), (7, 26), (8, 39)]
  unique feasible packet touching the eight special positions [(1, 1, 1, 1, 0, 0, 0, 0, 0, 4, 0, 0)]
Unbounded equality family
  d, rows added, rays, D, Delta, atom height 8 4 14 4 16 8
  d, rows added, rays, D, Delta, atom height 12 6 27 4 64 12
  d, rows added, rays, D, Delta, atom height 24 12 90 4 4096 24
  d, rows added, rays, D, Delta, atom height 64 32 560 4 4294967296 64
  d, rows added, rays, D, Delta, atom height 256 128 8384 4 340282366920938463463374607431768211456 256
Standalone position code, positions numbered from 1
  C(4096,8), sum over 1..8, bits 1951589337580920650595840 1955414105242000351926784 81
  colex rank/unrank boundary round trips 39202
All full-support nonsimplicial one-row cuts in dimensions 3..5, D<=4
  Per row list, all finite-index lattices, then eligible = Delta<=16.
  d, positive 3 2 {'rows': 15, 'lattices': 124, 'max_index': 16, 'max_delta': 12, 'eligible': 124, 'nonunit': 101, 'atoms': 711, 'prefixes': 6604} max heights [(2, 2), (3, 21), (4, 100), (5, 1)]
    alternate weights on all lattices {'tested': 5213, 'negative': 749, 'above_D': 27, 'max_D': 16, 'max_delta': 48}
  d, positive 4 2 {'rows': 29, 'lattices': 407, 'max_index': 36, 'max_delta': 16, 'eligible': 407, 'nonunit': 340, 'atoms': 3877, 'prefixes': 54858} max heights [(2, 2), (3, 44), (4, 325), (5, 24), (6, 12)]
    alternate weights on all lattices {'tested': 78916, 'negative': 20308, 'above_D': 3235, 'max_D': 16, 'max_delta': 64}
  d, positive 4 3 {'rows': 35, 'lattices': 540, 'max_index': 32, 'max_delta': 36, 'eligible': 506, 'nonunit': 414, 'atoms': 5052, 'prefixes': 64172} max heights [(2, 2), (3, 49), (4, 432), (5, 14), (6, 9)]
    alternate weights on all lattices {'tested': 66389, 'negative': 8069, 'above_D': 2476, 'max_D': 16, 'max_delta': 144}
  d, positive 5 2 {'rows': 53, 'lattices': 1867, 'max_index': 108, 'max_delta': 36, 'eligible': 1732, 'nonunit': 1455, 'atoms': 23346, 'prefixes': 544176} max heights [(2, 2), (3, 102), (4, 1245), (5, 142), (6, 210), (7, 16), (8, 15)]
  d, positive 5 3 {'rows': 53, 'lattices': 1528, 'max_index': 64, 'max_delta': 36, 'eligible': 1470, 'nonunit': 1193, 'atoms': 23976, 'prefixes': 392069} max heights [(2, 2), (3, 75), (4, 1118), (5, 110), (6, 165)]
  d, positive 5 4 {'rows': 70, 'lattices': 2829, 'max_index': 81, 'max_delta': 108, 'eligible': 2252, 'nonunit': 1838, 'atoms': 34209, 'prefixes': 611409} max heights [(2, 2), (3, 130), (4, 1764), (5, 136), (6, 195), (7, 9), (8, 16)]
All finite abelian group profiles up to order 32
  group (6,) Davenport 6 orders [1, 2, 3, 6] histograms 12 states 37
  group (2, 6) Davenport 7 orders [1, 2, 3, 6] histograms 33 states 491
  group (12,) Davenport 12 orders [1, 2, 3, 4, 6, 12] histograms 95 states 913
  group (2, 2, 2, 2) Davenport 5 orders [1, 2] histograms 5 states 241
  group (2, 2, 4) Davenport 6 orders [1, 2, 4] histograms 12 states 648
  group (2, 8) Davenport 9 orders [1, 2, 4, 8] histograms 35 states 1976
  group (4, 4) Davenport 7 orders [1, 2, 4] histograms 15 states 1201
  group (16,) Davenport 16 orders [1, 2, 4, 8, 16] histograms 101 states 4365
  group (3, 6) Davenport 8 orders [1, 2, 3, 6] histograms 27 states 3400
  group (18,) Davenport 18 orders [1, 2, 3, 6, 9, 18] histograms 266 states 9941
  group (2, 10) Davenport 11 orders [1, 2, 5, 10] histograms 80 states 10187
  group (20,) Davenport 20 orders [1, 2, 4, 5, 10, 20] histograms 348 states 19385
  group (2, 2, 6) Davenport 8 orders [1, 2, 3, 6] histograms 51 states 10910
  group (2, 12) Davenport 13 orders [1, 2, 3, 4, 6, 12] histograms 280 states 29796
  group (24,) Davenport 24 orders [1, 2, 3, 4, 6, 8, 12, 24] histograms 1420 states 72451
  group (30,) Davenport 30 orders [1, 2, 3, 5, 6, 10, 15, 30] histograms 3663 states 383190
  group (2, 2, 2, 2, 2) Davenport 6 orders [1, 2] histograms 6 states 2078
  group (2, 2, 2, 4) Davenport 7 orders [1, 2, 4] histograms 16 states 11713
  group (2, 2, 8) Davenport 10 orders [1, 2, 4, 8] histograms 58 states 80079
  group (2, 4, 4) Davenport 8 orders [1, 2, 4] histograms 23 states 46008
  group (2, 16) Davenport 17 orders [1, 2, 4, 8, 16] histograms 232 states 224658
  group (4, 8) Davenport 11 orders [1, 2, 4, 8] histograms 58 states 148048
  group (32,) Davenport 32 orders [1, 2, 4, 8, 16, 32] histograms 914 states 425931
  groups, histograms, states, endpoint checks [55, 9853, 2489871, 66024]
  equality above 1 (group, [(Delta/D, numerator, denominator)]) [((2, 2), [(2, 6, 4)]), ((2, 2, 2), [(4, 16, 8)]), ((2, 2, 2, 2), [(8, 40, 16)]), ((2, 2, 2, 2, 2), [(16, 96, 32)])]
All exact checks passed.
```

```python
from itertools import combinations,product
from math import gcd
from collections import Counter
from functools import lru_cache
def dot(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def cap(d,v):
    t=d
    while 4**(t+1-d)*d**d<=v**d:t+=1
    return t
def signed(t):return [v for v in product(range(-t,t+1),repeat=3) if min(v)<0<max(v) and gcd(*v)==1]
z=lambda x:all(a>=0 for a in x)
def rays(A):
    C=[]
    for u,v in combinations(A,2):
        a=cross(u,v)
        g=gcd(*a)
        if not g:continue
        C.append(a)
    S=set()
    for a in C:
        if not z(a):a=tuple(-j for j in a)
        if not z(a) or min(dot(w,a) for w in A[-2:])<0:continue
        g=gcd(*a)
        S.add(tuple(j//g for j in a))
    return S,C
def points(n):
    for q in range(1,n+1):
        for x in range(q+1):
            for y in range(q-x+1):
                yield x,y,q-x-y
P=list(points(8))
K=[u for u in product(range(-2,4),repeat=3) if gcd(*u)==1]
c=Counter(); hist=Counter()
for a,b in combinations(signed(3),2):
    A=[(1,0,0),(0,1,0),(0,0,1),a,b]
    S,C=rays(A)
    if len(S)<=3 or max(map(sum,S))>4 or max(abs(sum(v)) for v in C)>16:continue
    c['eligible']+=1
    if len(S)==5:c['5 facets']+=1
    V={v for v in P if min(dot(v,a),dot(v,b))>=0}
    atoms=V-{(x+r,y+s,z+t) for x,y,z in V for r,s,t in V}
    assert S<=atoms
    c['atoms']+=len(atoms)
    hist[max(map(sum,atoms))]+=1
    for k in K:
        m=min(dot(k,u) for u in S)
        if m<=0:continue
        d=max(dot(k,u) for u in S);v=max(abs(dot(k,u)) for u in C)
        h=max(dot(k,u) for u in atoms)
        assert d<=h<=cap(d,v),(A,k,d,v,h)
        c['weights']+=1
        if min(k)<0:c['signed']+=1
        if d<h:c['above D']+=1
        if d<h==cap(d,v):c['nontrivial equality']+=1
print('two signed rows',c,hist)
```

```text
two signed rows Counter({'weights': 67869, 'signed': 14676, 'atoms': 8379, 'eligible': 1407, '5 facets': 336, 'above D': 240}) Counter({4: 996, 3: 375, 2: 36})
```

</details>
