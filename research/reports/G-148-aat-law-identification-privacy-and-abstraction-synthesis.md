# G-148　どの観測点と変更箇所を残すか

[GOAL](../goals/G-148-aat-law-identification-privacy-and-abstraction-synthesis.md) ・ [第2問・第7問][n40] ・ [追跡 Issue #8639](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8639)

[n40]: ../../docs/note/n1040_ten_problems_of_aat_and_shigure.md
[n36]: ../../docs/note/n1036_nonlinear_minimal_realization_and_law_discovery.md
[n34]: ../../docs/note/n1034_universal_limits_of_observation_and_change.md
[n33]: ../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md
[n27]: ../../docs/note/n1027_shigure_v2_mathematical_foundations.md
[ch11]: ../../docs/aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md
[ch20]: ../../docs/aat/algebraic_geometric_theory/part_6/chapter_20_observation_sufficiency_and_selection.md
[ch21]: ../../docs/aat/algebraic_geometric_theory/part_6/chapter_21_repair_and_observation.md
[g143]: G-143-aat-future-equivalence-and-preemptive-choice.md
[g144]: G-144-aat-change-containment-and-structural-decoupling.md
[g147]: G-147-aat-asymptotic-cost-and-arithmetic-batch-gap.md

[開予想] ラベルは次のラベルまでの主張とその根拠に及ぶ。予想が正しい場合だけに得られる保証には [開予想] を付ける。Lean 形式化は行っていない。

<a id="overview"></a>
## 何を秘密にして、何を記録に残すか

[反証済み no-go] **[第4回の完了判定は撤回した](evidence/G-148-cycles-01-04.md#return4)。** [別モデル査読](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/pull/8640#issuecomment-8253836475) のとおり、(26) が (25) を (13) に戻す。観測と変更の二つの問題に同じ添字を付けても、元の問題に固有な幾何的障害は残る。さらに旧 §18 の全件保証は送信時の付帯情報一バイトでも変わり、両方式とも同じ自由度を回復していた。

[開予想] **残す結果と次の問い。** [第1〜4回の証拠](evidence/G-148-cycles-01-04.md#overview) に、未決の計数予想 (13) とその部分証明、既知特徴に対する (27)、一般点での必要条件 (29)、比例校正の (30)–(34)、部分保存での通信量を収めた。次は第2問の B と第7問後半の C で、同じ数の入力を扱っても必要な漏洩量や記録量が違う理由を調べる。第4回で扱った A の一般化は別の問いとして残す。

<a id="state5"></a>
## 21　同じ報告を許す変位と、同じ記録を許す変位

[開予想] **第5回の比較。** 観測で区別できなくてよい二状態は、後から許された変更や観測まで含めて決める。公表前に方式を選び、後から原因や復元用の観測が判明する。

| 設定 | 同じ応答と異なる結果 | 出発点と今回の扱い |
| --- | --- | --- |
| A | [n1036 §18.8][n36] の $uv-w^2=0$ と $1$。全周回は同じでも、基準点への変更試験が分ける | [問題20.12][ch20]・[21.10][ch21] は同定後の切断等も求める。既知の有限特徴に対する (27) のみでこれを満たすとはしない |
| B | [n1027 §4.3][n27]。一様な $R$ と秘密 $S$ のとき $R$ と $R+S$ は各々 $S$ と独立。二件目で同じ $R$ を使うか新たに引くかで公開後の漏洩は全量と零に分かれる | 定理4.3 の持ち上げ障害は定性的。複数組織で原因を特定できることから、隠せる変位と漏洩量の限度を逆算したい。内部履歴は公開者が用意し、受け手は実際に出た履歴から判定する |
| C | [n1034 §3.4 R16][n34]。二表とも全部の次数制限余次元は $(2,2,1,0)$。$F_1$ は一件で核率3、$F_2$ は何件でも3未満 | 忘れる前に記録し、復元時に一件ごとの消失位置と剰余が届く。記録は変更の合成を保つ。$F_2$ の三件・六件と極限の間、特に五件の値が残る |

<a id="rate8"></a>
## 24　第8回　使い残した分は、別の入力の桁に渡せる

[反証済み no-go] [検算前の二説](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8639#issuecomment-8254506693)。どちらも、同じ値に入る変位の空間 $W\le\bigoplus V_i$ が $\prod(A_i-A_i)$ を原点以外で避ける場合を扱う。$p$ は素数、$V_i$ は有限次元 $\mathbb F_p$ 空間、$A_i\subset V_i$ は空でなければよい。$x_i=|V_i|/|A_i|$ と置く。次の不等式の係数を争った。
$$
 \dim W\le \sum_i\max\{2,a_p x_i/p^2\}.                            \tag{40}
$$
一件で三次元を隠せる最初の点 $x=p^3$ から決めると $a_p=3/p$、この値の全標数での最大は $3/2$ となる。

[反証済み no-go] **判別。** 以下の各件の入力は三次元。余った座標は零に固定する。出力の写像は線形で各出力に一つずつ独立な列を持つ。入力の直積に制限して単射であれば、その核が求める $W$ となる。

| 素数・入力 | 第1説の上限 | 第2説の上限 | 得た次元 |
| --- | --- | --- | --- |
| 11、三点二件（事前指定） | 4 | 11 | 5 |
| 5、二点二件 | 4 | $15/2$ | 5 |
| 67、二つの桁を持つ24件 | 48 | 48 | 49 |
| 37、二つの桁を持つ13件 | 26 | $26+397/450$ | 27 |
| 11、非長方形を含む13件 | 26 | $26+3/8$ | 27 |

[反証済み no-go] 最初の二行は $0\le i,j<m$ のとき $i+mj$ 一つに収める。$m=3,2$ の順。第1説は一件では次元 $k\ge3$ のとき $x\ge p^k$ より成立。単点の因子は他への射影で除ける（落とす次元はその因子の項以下）。従って二件・積4は最小である。

[反証済み no-go] 第2説は離れた桁の組替えで破れる。長さ $d$ の桁というとき値は $0,\ldots,d-1$。いくつかの桁の長さの積が $p$ 以下なら、順に先行する長さの積を掛けて足すと一つの座標に入る。

* $p=37$ では $(3,9),(4,7),(5,5)$ の桁の対を4件、6件、3件。これを $(3,3,4)$ 二組、$(4,9)$ 四組、$(5,7)$ 六組に組み替える。計12座標。
* $p=11$ では出力二座標ごとに $b+(x,y)+z(1,2)$ を使う。$b$ は下記の非長方形の八点、$x,y$ は二択、$z$ は三択。96通りの和が異なる。この組を六組。入力では $b$ を六件、二択三つの積を四件、三択二つの積を三件にする。独立反証で得たこの機構では六組が最小である。各入力を三次元とし、八点を二次元、他の桁を各一次元として、入力への全配分で (40) の超過を最大化した。機構によらない最小性は未決。

### 24.1　大きい標数で必要になる係数

[開予想] **次に残す計算。** (40) が全ての有限入力で成り立つ最小の非負係数を $a_p^*$ とする。一件の単点で $a_p^*\ge3/p$。一方 $|W|\prod |A_i|\le\prod |V_i|$、$\log_p x\le\max(2,2x/p^2)$ より $a_p^*\le2$。後者は $x=p^2 y,\ y\ge1$ で $\log_p y\le(y-1)/\log_e p\le2(y-1)$ による。許される係数の集合は閉で最小値を持つ。

[開予想] 二つの端を三本の道で結ぶ。各辺が一件の入力で、両端の頂点に一桁ずつ渡す。頂点ごとに桁をまとめると、辺が $N$ 本なら $N-1$ 座標で足りる。$p=67$ なら各道の桁の長さは順に
$$
 (4,13),(5,11),(6,9),(7,8),(8,7),(9,6),(11,5),(13,4).
$$
どの辺でも積は52以上。一般に $h=\lfloor p^{1/3}\rfloor\ge2$ とし、一つの道に
$(s,\lfloor p/(s+1)\rfloor)$ を $s=h,\ldots,\lfloor p/h\rfloor$ の順に並べる。内点では受け取る桁の積が $p$ 以下、両端では $h^3$ 以下である。各辺での積 $m$ は
$$
 \frac m p\ge \frac{s}{s+1}-\frac{s}{p}
      \ge 1-\frac1{h+1}-\frac1h.
$$
$2N+1$ 次元を隠せるから $a_p^*>2\min m/p$。従って $0\le 2-a_p^*=O(p^{-1/3})$ である。

<details>
<summary>二説の反証、長さの積、非長方形の写像、入力の全配分による縮小、三本の道の検算</summary>

```python
from fractions import Fraction as Q
from itertools import product
from math import prod
from collections import Counter

def test(p,blocks,rows,extra=(),t=0):
    assert +Counter(d for r in rows for d in r)+Counter(extra)==Counter(
        d for r in blocks for d in r)
    assert all(0<len(r)<=3 for r in blocks)
    for row in set(rows):
        totals={0}
        base=1
        for a in row:
            totals={(x+base*y)%p for x in totals for y in range(a)}
            base*=a
        assert len(totals)==base
    # One pivot per ordinary row and two per special row.
    n=3*len(blocks)-len(rows)-2*t
    a=sum(max(2,Q(3,prod(row))) for row in blocks)
    b=sum(max(2,Q(3*p,2*prod(row))) for row in blocks)
    print(p,len(blocks),n,a,b)
    assert n>a and (n>b)==(len(blocks)>2)
    return n-b

for p,d in [(11,3),(5,2)]:
    test(p,[(d,)]*2,[(d,d)])
test(37,[(3,9)]*4+[(4,7)]*6+[(5,5)]*3,
        [(3,3,4)]*2+[(4,9)]*4+[(5,7)]*6)
B={(0,0),(0,5),(2,0),(3,7),(5,2),(5,7),(7,2),(8,9)}
sums={((u+x+z)%11,(v+y+2*z)%11)
      for (u,v),x,y,z in product(B,range(2),range(2),range(3))}
assert len(sums)==96
print('two outputs:',len(sums))
test(11,[(8,)]*6+[(2,2,2)]*4+[(3,3)]*3,[],(8,2,2,3)*6,6)
# The special row uses B as a two-dimensional symbol of size 8.

def three_paths(p,path):
    assert path[0][0]**3<=p and path[-1][1]**3<=p
    assert all(b*x<=p for (a,b),(x,y) in zip(path,path[1:]))
    low=min(prod(z) for z in path)
    return 3*len(path),Q(2*low,p)
print(67,three_paths(67,[(4,13),(5,11),(6,9),(7,8),(8,7),(9,6),(11,5),(13,4)]))
for p in (997,10007,100003,1000003):
    assert all(p%i for i in range(2,int(p**0.5)+1))
    h=1
    while (h+1)**3<=p:h+=1
    b,low=three_paths(p,[(a,p//(a+1)) for a in range(h,p//h+1)])
    assert low>=2*(1-Q(1,h+1)-Q(1,h))
    print('p, blocks, lower bound:',p,b,low)

from functools import lru_cache

@lru_cache(None)
def gain(a,b,c):
    if a+b+c==0:return 0
    return max(3-max(2,Q(33,2*8**i*2**j*3**k))+gain(a-i,b-j,c-k)
               for i,j,k in product(range(min(1,a)+1),
                                    range(min(3,b)+1),range(min(3,c)+1))
               if 1<=2*i+j+k<=3)
for t in range(1,7):
    v=gain(t,2*t,t)-2*t
    print('rows, excess',t,v)
    assert (v>0)==(t==6)
```

```text
11 2 5 4 11
5 2 5 4 15/2
37 13 27 26 12097/450
two outputs: 96
11 13 27 26 213/8
67 (24, Fraction(104, 67))
p, blocks, lower bound: 997 306 1760/997
p, blocks, lower bound: 10007 1368 19040/10007
p, blocks, lower bound: 100003 6384 195570/100003
p, blocks, lower bound: 1000003 29703 1980000/1000003
rows, excess 1 -1/16
rows, excess 2 -1/8
rows, excess 3 -3/16
rows, excess 4 -1/4
rows, excess 5 -1/4
rows, excess 6 3/8
```

</details>

[開予想] **引継ぎ。** 一件の整数次元で引いた直線と、全標数に同じ節約を許す直線の双方を退ける。道の構成が強制する極限2を残す。素数なら一座標を複数の短い桁に割り当てると必ず一通り以上空く。この空きを相殺する仕組みが、任意の加法的な合成でも働くかを判別する。条件1で両説を棄却。条件2〜6と固有1〜3は未達、7の三者査読は未実施。

<a id="press7"></a>
## 23　第7回　空きのない入力でも他の入力の情報を一緒に運べる

[反証済み no-go] [二説の事前固定](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8639#issuecomment-8254330246)。第6回の $T$ を単独で圧縮したときに残る空きと、他の四件の差を避ける力の違いを測る。

### 23.1　相手の隠せる変位を固定する

[開予想] 素数 $p$、有限次元 $\mathbb F_p$ 空間 $V$。$D\subset V$ を零と任意個の直線の和集合とする。区別する必要があるのはこのうち零以外の差である。変更後にどの観測が残るか分からず、失われ得る差が各線であればこうなる。各件で一つずつ選べるなら区別すべき差は直積から零を除いたものになる。診断の可能な原因が $A$ なら $A-A\subset D$ という条件が出る。二元では $A-A$ 自体を取れる。

[開予想] $\ell(D)$ は $D$ を原点以外で避ける部分空間の最大次元、$f(D)$ は $D$ が丸ごと含む部分空間の最大次元とする。$P\le V$ に対し $f_P=f(P\cap D)$ と置く。
$$
 g_D(j)=\max_{P\le V,\ f_P\le j}(\dim P-f_P)
       =\max_{\ell(D')\le j}\big(\ell(D\times D')-\ell(D')\big).
                                                                        \tag{39}
$$
右辺は任意の有限次元の相手を許す。左辺は $V$ 内だけの計算である。$j$ は相手が同じ値に入れられる独立な変位数の上限。

[開予想] **導出。** 同時に避ける空間 $W$ を $V$ に射影して $P$ とし、射影の核の次元を $s$ とする。$P\cap D$ 内の最大部分空間の逆像は相手に単射に写り、$D'$ を原点以外で避ける。よって $s+f_P\le\ell(D')$。逆に $P$ 自体を相手の空間にして $D'=\{0\}\cup(P\setminus D)$ とすれば、$\ell(D')=f_P$ で対角部分空間が使える。特に $g_D(0)=\ell(D)$、$g_D(\dim V)=\dim V-f(D)$。後者は $P$ を一つ拡大しても $f_P$ は高々1しか増えないことから従う。

[反証済み no-go] 五択と六択では $g_D(0),g_D(1),g_D(2)$ がそれぞれ $(1,1,2),(2,2,3)$ となる。どちらも最初の利得には相手に二方向が要る。これは相手を選べるときに限る。六択を二つ合わせても利得は零だった。

### 23.2　相手を指定した場合の二説

[反証済み no-go] $U_i\le V_i$、$n_i=\dim U_i$、$f_i=f_{U_i}$、$A_i\subset U_i$、$A_i-A_i\subset D_i$ とする。整数 $f_i\le r_i\le n_i$ を取り $p^{r_i-1}<|A_i|\le p^{r_i}$。空きの割合を $e_i=1-|A_i|/p^{r_i}$ とする。次のどちらか一方が全件で成立するとき、$\operatorname{codim}W\ge\sum_i r_i$ と予測した。$W$ は $\prod D_i$ を原点以外で避ける。

| 検査 | 第6回の384択の $r=9$ で何を問題にするか |
| --- | --- |
| S　$e_i p^{2(r_i-f_i)}\le1$ | 相手を自由にしたときの余地 $r_i-f_i$ |
| Q　$e_i^2p^{n_i-r_i}\le p^{-2}$ | 同じ値に入り得る変位の数で割り当てた二乗誤差。実際には $128>1/4$ |

[反証済み no-go] **判別入力。** 先の六択の $D$ を六件。これと $D'=\{0\}\cup(\mathbb F_2^{30}\setminus D^6)$ を一件。後者には (37) の三組8,000点を取り、$f'\ge12$。$f'\ge13$ ならその13次元を使えばよく、$f'=12$ でも $r'=13$ で S を満たす。六択はどちらも等号。従って S は31桁以上を要求する。しかし二つの30桁の列の和は、核が対角部分空間であり30桁で済む。指定の8,000点で $r'=13$ の Q は $72>1/4$ で適用外。

[反証済み no-go] **独立反証で96点まで圧縮。** 六択三件の差 $D^3$ に対して、96点の集合 $C$ を下に示す。二点の差のうち少なくとも一枠は重み3以上である。$D^\vee=\{0\}\cup(\mathbb F_2^{15}\setminus D^3)$ に含まれる部分空間は、各枠の平面三つの直積で六次元を取れる。逆に最初の二枠を $A^2$ の一つの平行移動に制限すると最終枠の値が全て違って高々4個になるので $36|W|\le32^2\cdot4$。七次元は入らない。従って $f(D^\vee)=6$。

* 相手を $D^\vee$、$A'=C$ とすれば $r'=7$ で S の等号、合計16桁の予測に対し和は15桁。三枠を二枠に減らせば $M=20<24$ でこの方法は使えない。
* 相手を $(D^\vee)^2$ とし、$C^2$ の9,216点から8,192点を取る。$f'=12$、$r'=13$、**空きは零**で S、Q とも成立。合計31桁の予測に対し和は30桁。相手の差をこの8,192点の差だけにしても破れる。空き零の一つの入力に同じ仕組みを使うには20点の二枠なら四組、96点の三枠なら二組が最少である。全ての入力での最小性は未決である。

<details>
<summary>独立反証。96点を24個の代表と二つの全反転から作り、一つの差も見落としていないことを検査する</summary>

```python
"""Python 3.10+ standard library.  Binary, fields represented by bit strings."""
from itertools import product
from fractions import Fraction
L=[0,2958,3188,3526,1365,3803,1719,2625,2713,2156,1814,3135,1178,2509,389,740,1580,211,2295,3934,1090,3592,687,797]
def make():
    for v in L:
        x,y,z = v&15, v>>4 & 15, v>>8
        s = (x.bit_count()>=3) ^ (y.bit_count()>=3) ^ (z.bit_count()>=3) ^ (v!=0)
        for a,b in product(range(2), repeat=2):
            c=s^a^b
            yield (x^(31*a)) + 32*(y^(31*b)) + 1024*(z^(31*c))
B=list(make())
assert len(B)==len(set(B))==96 and all(0<=b<32768 for b in B)
A=(0,1,2,4,8,16)
D={x^y for x in A for y in A}
assert D=={x for x in range(32) if x.bit_count()<=2}
# f(D)=2. A 3-space would have a vector of weight >=3 via pivot coordinates.
assert set(range(4))<=D
e=1-Fraction(len(A),8)
assert e*4==1 and e**2*4==Fraction(1,4)
DDD={x+32*y+1024*z for x,y,z in product(D,repeat=3)}
E=(set(range(32768))-DDD)|{0}
assert {x^y for x in B for y in B}<=E
assert E & DDD=={0}
P={0,7,25,7^25}
assert P & D=={0} and {x+32*y+1024*z for x,y,z in product(P,repeat=3)}<=E
# Hence f(E)>=6. If T<=E, restrict its first two blocks to any translate
# of A^2. The last blocks have distance >=3. At most 4 such blocks exist:
# for 5 codewords extended to even parity, total distance is >=4*C(5,2)
# but <=6*2*3 by summing over the six coordinates. Double counting gives
# |T|*36 <= 32^2 * 4, whence dim(T)<=6.
assert 4*10>6*2*3 and 2**7*len(A)**2>32**2*4
# D_0=E^k gives f_0=6k by projection and P^(3k).
for k in [1,2]:
    r0=6*k+1
    A0=list(product(B,repeat=k))[:2**r0]
    e0=1-Fraction(len(A0),2**r0)
    assert 2**(r0-1)<len(A0)<=2**r0
    assert e0*4<=1
    if k==2:
        assert e0==0 and e0**2*2**(15*k-r0)<=Fraction(1,4)
    # W is diagonal between the central world and the 3*k leaves.
    codim=15*k
    total_r=r0+3*3*k
    assert codim<total_r
    print('worlds, size A0, e0, codim W, sum r:',3*k+1,len(A0),e0,codim,total_r)
```

```text
worlds, size A0, e0, codim W, sum r: 4 96 1/4 15 16
worlds, size A0, e0, codim W, sum r: 7 8192 0 30 31
```

</details>

<details>
<summary>別の20点からの同時反例と、五択・六択および相手の全ての部分空間による (39) 左辺</summary>

```python
from itertools import product
def subspaces(n):
    result={tuple([0])}
    cur=result
    while cur:
        cur={tuple(sorted(P+tuple(v^u for u in P))) for P in cur for v in range(1<<n) if v not in P}
        result=result|cur
    return sorted(result,key=len)
def profile(n,D):
    allp=subspaces(n)
    fs=[P for P in allp if set(P)<=D]
    values={}
    for P in allp:
        f=max(len(F) for F in fs if set(F)<=set(P)).bit_length()-1
        values[f]=max(values.get(f,0),len(P).bit_length()-1-f)
    return [max(v for h,v in values.items() if h<=j) for j in range(n+1)]
A={0,1,2,4,8,16}
D={x^y for x in A for y in A}
print('5,6',profile(4,{x for x in D if x<16}),profile(5,D))
print('duals',profile(4,{0}|(set(range(16))-D)),
             profile(5,{0}|(set(range(32))-D)))
B=[0,39,124,154,207,241,285,339,362,452,571,661,684,
   738,782,816,869,899,984,1023]
BB={x^y for x,y in product(B,repeat=2)}
D2={x+32*y for x,y in product(D,repeat=2)}
assert BB&D2=={0} and len(set(B))==20
assert 2**5*len(A)**2>1024
for k in range(1,5):
    print(k,len(B)**k,2**(4*k+1))
    assert (len(B)**k>=2**(4*k+1))==(k==4)
# Full linear dimension is also checked for the truncated subset.
X=[sum(x<<(10*i) for i,x in enumerate(t)) for t in product(B,repeat=4)][:2**17]
assert len(set(X))==2**17
base={}
for x in X:
    while x:
        i=x.bit_length()
        if i not in base:base[i]=x;break
        x^=base[i]
print('size, rank, required, actual', len(X),len(base),8*3+17,40)
print('S: six and thirty dimensions',len(B)**3,2**13,
      (8192-len(B)**3)*2**2,8192)
```

```text
5,6 [1, 1, 2, 2, 2] [2, 2, 3, 3, 3, 3]
duals [2, 3, 3, 3, 3] [2, 3, 3, 3, 3, 3]
1 20 32
2 400 512
3 8000 8192
4 160000 131072
size, rank, required, actual 131072 40 41 40
S: six and thirty dimensions 8000 8192 768 8192
```

</details>

[開予想] **引継ぎ。** (39) と96点の配置を残す。相手の空きが零なら自由な選択の効果は消える、という説明を退ける。相手が一件で隠せる変位の数と、実際に同じ値に集めてよい集合の数の関係を問う。条件1で中心二説は棄却、条件2〜6と固有要件1〜3は再検査。認定の三者査読（7）は未実施。

<a id="cap6"></a>
## 22　第6回　同じ公開値に集められる数は、更新を保つかで変わる

[開予想] **[三説の事前固定](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8639#issuecomment-8254092012)。** 有限ベクトル空間 $V$ と非空集合 $A$ に対し、和写像 $A\times B\to V$ が単射となる最大の $|B|$ を $M(A)$、部分空間に限るときを $L(A)$ と書く。$r=\log_p(|V|/L)$ とし、一件で使う割合を $\rho=|A|/p^r$ とする。積の場合は空間も集合も直積とする。

[反証済み no-go] **前回の差。** 差が平面を埋めれば残る集合をその商に単射に投影できる。二元三点は $\rho=3/4$、前回の五点 $X$ は $\rho=5/8$ である。$X+X$ の補集合に二点とその和はないので $M=L=2$。しかし三件では $L\ge16>2^3$ だった。今回は、各件で余りが余次元2の部分空間の個数以下、すなわち $\rho\ge1-p^{-2}$ のときを判別する。

| 予測 | 二元 $A=\{0,e_1,\ldots,e_5\}\subset\mathbb F_2^5$ を二件 | 結果 |
| --- | --- | --- |
| 任意集合も各件の $L$ の積まで | $M=16$ | 20個の配置で反証 |
| 部分空間のみ積。さらに $M=L$ で $A-A$ が $r$ 次元部分空間を含まなければ二件で利得 | $L=16,\ M>16$ | この入力では成立。利得の一般則は八点で反証 |
| 利得は平行移動で数える上限 $\lfloor M(A)|V|/|A|\rfloor$ に到達 | $M=21$ | 21個は不可能 |

### 22.1　20個の構成と上限

[反証済み no-go] 五ビットに偶数パリティの一ビットを足し、六ビットの偶数重み空間 $E$ と同一視する。$A+A$ は重み0と2。$B$ で任意の異なる二点の差は重み4以上を要する。$n$ 点の二点間距離の総和は各座標により高々 $6n^2/4$、必要量は $4\binom n2$ なので $n\le4$。六座標を三対に分け、二対ずつを合わせた重み4の三語と零は平面を成す。従って $L=M=4$。差集合中に三次元部分空間はない。五桁に戻して三つの独立な座標を指定すれば、その全てを1にできるからである。

[反証済み no-go] 二件での独立反証による構成は短い。六座標を三つずつに分けて $a_{ij}=(e_i,e_j)$ と置き、添字を $\mathbb F_3$ とする。$u$ は全て1。
$$
 B=\big(\{(0,0)\}\ \cup\
   \{(a_{ij},u+a_{i+j,i-j}):i,j\in\mathbb F_3\}\big)
       +\langle(u,u)\rangle .                                      \tag{37}
$$
二つの添字の一方だけが違うことと両方違うことが、添字の変換で入れ替わる。二枠の距離は $(2,4),(4,2),(6,6)$ に限る。従って20点。別の探索から得た20点でも差を直接検算した。

[反証済み no-go] 任意の $B$ の第1枠を $z+A$ に制限すると、第2枠の値は重ならず高々4個。
$t_z=4-\#\{(x,y)\in B:x\in z+A\}$ とすれば
$\sum_z t_z=128-6|B|$。21個なら余りは2。
どの $w+A$ 上で足しても、二つの平行移動の交わりが常に偶数個だからこの和は偶数。異なる二点ならどちらか一方を含む平行移動があるので、余りは一点に集中する。一方、$\chi(x)=(-1)^{x_1+x_2+x_3}$ は $A$ で総和零、従って $\sum_z\chi(z)t_z=0$ となって矛盾する。これで $M=20$。部分空間の大きさは二の冪なので $L=16$ となる。

[反証済み no-go] **利得がない例。** $A=\{0,e_1,\ldots,e_7\}$ に変える。差集合はやはり重み2以下、三次元部分空間を含まない。しかし三桁の非零列を並べた行列の核は重み1も2も含まず、$8\cdot16=128$ に達する。二件でも16の二乗を超せない。

<details>
<summary>二組の20点、距離の内訳、全平行移動と余りの全配置、八点に対する検査行列</summary>

```python
from itertools import combinations,product
from collections import Counter
A=[0,1,2,4,8,16]
D={a^b for a in A for b in A}
def ok(S,n):
    return all(any(((x^y)>>(5*i))&31 not in D for i in range(n))
               for x,y in combinations(S,2))
def space(basis):
    W={0}
    for x in basis:
        W.update([v^x for v in W])
    return W
T=31
# Omit the sixth bit in the parity extension.
def e(i,j):
    return ((1<<i)|(8<<j))&31
H={0}|{(e(i,j)<<5)^(T^e((i+j)%3,(i-j)%3))
       for i,j in product(range(3),repeat=2)}
H|={1023^x for x in H}
assert ok(H,2) and len(H)==20
J={0,78,117,219,281,318,355,391,468,488,
   535,555,632,668,705,742,804,906,945,1023}
assert ok(J,2)
print('sizes and periods',[(len(Y),[x for x in Y if {x^z for z in Y}==Y])
                            for Y in [H,J]])
print('distances',sorted(Counter(tuple((d:=((x^y)>>(5*i)&31).bit_count())
  +(d%2) for i in (0,1)) for x,y in combinations(H,2)).items()))
Cs = [space((i,j)) for i,j in combinations(range(1,32),2)]
Cs = {tuple(sorted(S)) for S in Cs if ok(S,1)}
assert all(not ok([*S,x],1) for S in Cs for x in set(range(32))-set(S))
print('planes, pair',len(Cs),max(map(len,Cs))**2,all(ok([x*32+y for x,y in product(c,d)],2)
                                                    for c,d in product(Cs,Cs)))
print('slack',Counter(len(set(A)&{x^y for x in A}) for y in range(32)),
       sum((-1)**((x&7).bit_count()) for x in A))
# Each pair of distinct possible deficits gives a translate of A
# cutting their support in one point. A double deficit fails the sign check.
def bad(a,b):
    if a==b:
        return sum((-1)**((u&7).bit_count()) for u in (a,b))!=0
    return any(((a^x) in A)!=((b^x) in A) for x in range(32))
print('deficit pairs excluded',sum(bad(a,b) for a in range(32) for b in range(a,32)))
# Last 3-bit axis group. Columns for 1..7 make a single perfect code.
C=[x for x in range(128) if all(sum((x>>(j-1)&1)*(j>>i&1) for j in range(1,8))%2==0
                                   for i in range(3))]
assert all((x^y).bit_count()>=3 for x,y in combinations(C,2))
print('perfect',len(C),8*len(C),len(C)**2)
```

```text
sizes and periods [(20, [0, 1023]), (20, [0, 1023])]
distances [((2, 4), 90), ((4, 2), 90), ((6, 6), 10)]
planes, pair 15 16 True
slack Counter({0: 16, 2: 15, 6: 1}) 0
deficit pairs excluded 528
perfect 16 128 256
```

</details>

<a id="transfer6"></a>
### 22.2　非線形な集合を別の入力にすると、加法を守っても積を超す

[反証済み no-go] **第2説前半への独立反証。** (37) の20点を二組並べ400点を得る。10点の代表を先頭の零から辞書式順に $b_0,\ldots,b_9$、$h=(u,u)$ とする。$b_1,\ldots,b_9,h$ が基底を成すことを下で検査する。各整数を七桁の二元ベクトルとして
$$
 \begin{aligned}
 X&=(93,78,68,35,124,4,33,108,120,102),\\
 Y&=(111,4,31,69,76,121,18,25,104,63).
 \end{aligned}
$$
$(b_i+sh,b_j+th)$ を $(X_i+X_0+Y_j+Y_0,s,t)$ に送る線形写像の像は、この400点上で $96\cdot4=384$ 点。像ごとに一つずつ残す。得た $T\subset E^4$ は $L(T)=2^{11}$。九桁で分離でき、八桁では足りない。各件で $\rho=3/4$ である。

$A^4$ と $T$ の各元の和から両方を一意に戻せる。このため40次元から20次元への加法の核により
$$
 L(A^4\times T)\ge2^{20}>2^{19}=L(A)^4 L(T).                         \tag{38}
$$
等号まで決まる。他の四因子で同時に読める集合の各平行移動に制限すると最初の一件には4点までしかない。平行移動について足すと $M(A^4\times T)\le4\cdot32^3\cdot 2^{20}/(6^3\cdot384)<2^{21}$。従って左辺の $L$ は $2^{20}$。ここでは別々の最適値の積が破れる。$T$ を九桁の像そのものに置き換えると、その差が九次元全体を埋めるため、$A^4$ とその像の間に追加の節約はない。両方式の総量まで違うかを決めるには $A^4$ だけで何桁必要かを検査する必要がある。

[反証済み no-go] **他の標数と、使い切らない例。** $\mathbb F_7$ 上の値 $(0,0,0,1,1,1,2)$ のグラフには、差に直線がなくても二件での利得が出ない。縦軸を使い一件で全て埋まる。さらに二元10桁で重み $0,2,4,7,9$ の386点を $J$ とする。差に単位ベクトルと全1は現れず、従って超平面もない。$M(J)=L(J)=2$ で $\rho=193/256$。もし二件で5点を詰められれば、そのうち4点がアフィン平面を成す場合は残り1点との差で別の平行な平面も使え、8点になって体積に反する。他の場合はアフィン独立なので四次元に移すと零と単位ベクトル4個。各剰余類にある $J^2$ の点は距離3以上で高々2点となり、$386^2>2\cdot2^{16}$ に反する。よって $M(J^2)=4$ で、こちらでも二件の利得はない。

<details>
<summary>独立反証の配置、全ての差と像、他の標数と重みを変えた例</summary>

```python
"""Exact checks, no non-standard dependencies. Run with Python 3.10 or later."""
from itertools import combinations, product


def span(vectors):
    table = {0}
    for v in vectors:
        table |= {a ^ v for a in table}
    return table


def differences(S):
    return {x ^ y for x in S for y in S}


def e(i, j):
    # In E6 (length-six even weight space) puncture the final bit.
    return ((1 << i) | (8 << j)) & 31


def example20():
    A = [0, 1, 2, 4, 8, 16]
    D = differences(A)
    assert D == {i for i in range(32) if i.bit_count() <= 2}
    assert not any(len(S := span(U)) == 8 and S <= D
                   for U in combinations(D - {0}, 3))
    # L >= 4, while the Plotkin inequality 4*C(m,2) <= 6*floor(m^2/4)
    # on parity-extended words excludes m = 5.
    assert span([7, 25]) & D == {0}
    assert 4 * 10 > 6 * (5**2 // 4)

    base = [0] + [e(i, j) | ((31 ^ e((i+j) % 3, (i-j) % 3)) << 5)
                  for i, j in product(range(3), repeat=2)]
    B = [v ^ (1023 * t) for v in base for t in range(2)]
    assert len(set(B)) == 20
    assert all((z & 31) not in D or (z >> 5) not in D
               for z in differences(B) - {0})
    assert len(span(base + [1023])) == 1024
    assert (4 * 32) // len(A) == 21
    # A putative 21-packing has 2 units of unused capacity t(z) over
    # all translates z+A.  All sums of t over these translates are even.
    # Further, its signed sum using this character must vanish.
    chi = lambda v: (-1)**((v & 7).bit_count())
    assert sum(map(chi, A)) == 0
    assert all(len(set(A) & {x ^ v for x in A}) % 2 == 0 for v in range(32))
    assert all(any((x ^ v) not in A for x in A) for v in range(1, 32))
    assert not any(chi(x) + chi(y) == 0 and
                   all(((x ^ z) in A) == ((y ^ z) in A) for z in range(32))
                   for x in range(32) for y in range(x, 32))
    print('I, III: |V|=32, |A|=6, L=M=4, M(A^2)=20; proposed 16 and 21')
    return A, D, base


def linear_counterexample(A, D, base):
    # Both arrays are found by a search over pairs of 10-subsets of F2^7.
    # Arbitrary labels on base are affine-linear, independently of the
    # remaining generator 1023, since base[1:] + [1023] is a basis.
    X = [93, 78, 68, 35, 124, 4, 33, 108, 120, 102]
    Y = [111, 4, 31, 69, 76, 121, 18, 25, 104, 63]
    assert len({x ^ y for x in X for y in Y}) == 96
    H = {}
    for i, j, s, t in product(range(10), range(10), range(2), range(2)):
        label = (X[i] ^ X[0] ^ Y[j] ^ Y[0]) | (s << 7) | (t << 8)
        v = (base[i] ^ (1023*s)) | ((base[j] ^ (1023*t)) << 10)
        H.setdefault(label, v)
    T = set(H.values())
    assert len(T) == 384 and len(H) == 384
    # Rank 9, since the image contains 384 > 256 points.
    assert len(span(H)) == 512
    # T is a packing for A^4, so the sum map into F2^20 is one-to-one
    # on A^4 x T. Its kernel has dimension 40 - 20 = 20.
    assert all(any(((w >> j) & 31) not in D for j in (0, 5, 10, 15))
               for w in differences(T) - {0})
    assert len(A)**4 * len(T) == 497664
    # Slice by a translate of the last four factors. Each such fiber
    # contributes at most M(A)=4, so the upper bound is <2^21.
    assert 4 * 32**3 * 2**20 < 2**21 * 6**3 * len(T)
    print('II(a): 5 binary factors, all densities 3/4. L(T)=2^11, '
          'L(A^4 x T) = 2^20 > 2^19 = L(A)^4 L(T)')


def small_odd():
    # For |V| < 49, p odd, a possible obstruction has (p,n,r) =
    # (5,2,1) or (3,3,2), since any 2 points give a line over F3.
    # Normalize away the affine part of each graph.
    for p in (3, 5, 7):
        count, first = 0, None
        for rest in product(range(p), repeat=p-2):
            f = (0, 0) + rest
            slopes = [{(f[(i+t) % p] - f[i]) * pow(t, -1, p) % p
                       for i in range(p)} for t in range(1, (p+1)//2)]
            if not set.intersection(*slopes):
                count += 1
                if first is None:
                    first = f
        assert count == {3: 0, 5: 0, 7: 924}[p]
        if p == 7:
            print('II(b): F7^2 graph', first, 'M=L=7, M(A^2)=49')
    for full in [False, True]:
        P = [(1, 0), (0, 1), (1, 1)]
        P.extend(q for q in product(range(3), repeat=2)
                 if (full or q != (0, 0)) and q not in P)
        for vec in product(range(3), repeat=len(P)-3):
            f = (0, 0, 0) + vec
            D = {((x-u) % 3, (y-v) % 3, (z-w) % 3)
                 for (x, y), z in zip(P, f) for (u, v), w in zip(P, f)}
            assert any(all((x, y, (a*x+b*y) % 3) in D
                           for x, y in product(range(3), repeat=2))
                       for a, b in product(range(3), repeat=2))


def strict_counterexample():
    # V=F2^10, choose even weight below 5 and odd weight above 5.
    A = {x for x in range(1024) if x.bit_count() in (0, 2, 4, 7, 9)}
    D = differences(A)
    assert len(A) == 386
    assert all((1 << i) not in D for i in range(10)) and 1023 not in D
    # Any hyperplane avoiding all e_i is exactly the even-weight plane
    # and contains 1023. In a 5-packing a 4-point affine plane would
    # imply an 8-packing. Otherwise, the 5 points form an affine simplex.
    # Each 4-space fiber of A^2 then has min distance 3, hence size <=2.
    assert len(A)**2 > 2 * 2**16
    assert all((x ^ y).bit_count() < 3 for x, y in combinations(
        [z for z in range(16) if z.bit_count() >= 3], 2))
    assert 2*1024 // len(A) == 5
    print('II(b), III: strict example |V|=1024, |A|=386, '
          'rho=193/256, M=L=2, M(A^2)=4 < 5')


if __name__ == '__main__':
    A, D, base = example20()
    linear_counterexample(A, D, base)
    small_odd()
    strict_counterexample()
```

```text
I, III: |V|=32, |A|=6, L=M=4, M(A^2)=20; proposed 16 and 21
II(a): 5 binary factors, all densities 3/4. L(T)=2^11, L(A^4 x T) = 2^20 > 2^19 = L(A)^4 L(T)
II(b): F7^2 graph (0, 0, 0, 1, 1, 1, 2) M=L=7, M(A^2)=49
II(b), III: strict example |V|=1024, |A|=386, rho=193/256, M=L=2, M(A^2)=4 < 5
```

</details>

[反証済み no-go] **反例の縮小と限度。** 二件では $2(3/4)^2>1$ より体積だけで第2説前半は破れない。(38) の構成で六択を二件に減らし、残りを一つの補助入力にまとめた場合にも、1桁節約には $2(3/4)4^2=24$ 点が必要で20を超える。実際、補助入力の平行移動について足すと、二件側の上限20に補助空間の大きさを掛けたものが、全体の詰められる数と補助入力数の積以上となる。同じ理由で二件の六択と他の二件なら $2(3/4)^2 4^2=18$ 点が必要となる。五件の絶対最小性は未決。反例そのものは、後ろの代表を一つでも落とすと $\rho\ge 3/4$ が九桁では崩れるところまで縮めた。

[反証済み no-go] **全反転を落としてはいけない。** [R16 (12a)][n34] の二件で $H=\langle u\rangle^2$、$W$ を同じ記録に入る差の空間とし、$d=2-\dim(W\cap H)$ とする。$d=0$ なら $H+(A+A)^2=E^2$ より $W=H$ に限る。$d=1,2$ はどちらでも $|W|=16$ が可能。よって $\log_2 |W|+\dim(W\cap H)$ の各最大値は順に4、5、4。通常の次元だけの最大化では二件の最適性を決められない。

<details>
<summary>二件で全反転が何個独立に残るかを変え、上限に達する基底を探す</summary>

```python
from itertools import product,combinations
def span(t):
    S={0}
    for v in t:S|={x^v for x in S}
    return S
D={x for x in range(32) if x.bit_count()<=2}
pair={x+32*y for x,y in product(D,repeat=2)}
def ok(W): return W&pair == {0}
u=31
H=span([u,u<<5])
for d in range(3):
    if d==0:
        print('both',len(H),ok(H),len({i^x for i in H for x in pair}))
    else:
        cols=[1023] if d==1 else []
        def dfs(L,S,start):
            if len(S)==16:
                print('d',d,L,len(S&H));return True
            for v in range(start,1024):
                if v in S:continue
                T=S|{x^v for x in S}
                if ok(T) and len(T&H)==2**(2-d) and dfs(L+[v],T,v+1):
                    return True
        assert dfs(cols,span(cols),1)
```

```text
both 4 True 1024
d 1 [1023, 7, 57, 218] 2
d 2 [7, 25, 224, 800] 1
```

</details>

[開予想] **引継ぎ。** 第6回は独立反証で三説を退け、部分空間と任意集合の差、平行移動での数え上げ、(37)–(38) を残す。全体の利得を一件の使用率だけで抑える説明は捨てる。次は別の入力が同時に隠せる変位の規模を変えると、いつ利得が現れるかを問う。条件1で棄却。一般性（2、固有1）・根拠と壁（3）・新規性（4）・二問への適用（5、固有2）・採否（6、固有3）は未認定。認定の三者査読（7）は未実施。

<a id="round5"></a>
### 21.1　第5回　組織ごとに丸めるか、一括で丸めるか

[反証済み no-go] [検算前の三説](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8639#issuecomment-8253984093)。素数 $p$、各件の原因数 $m_i\ge1$。$\mathbb F_p^k$ に各 $m_i$ 点の集合 $A_i$ を自由に置き、和から各項を一意に戻せるときの最小 $k$ を測る。個別説は $u_i=\log_p m_i$ を各々切り上げて足す。総数説は総和の切上げ、半桁説はこれと $\sum\lfloor u_i+1/2\rfloor$ の大きい方を取る。

| 二元・三件 | 個別 | 総数 | 半桁 | 実際 |
| --- | --- | --- | --- | --- |
| 各3点 | 6 | 5 | 6 | 6 |
| 各5点 | 9 | 7 | 7 | 8 |

三点の差集合は平面全体であり、その平面同士が直和でなければならない。五点なら一組を平行移動して零を含め、張る空間の次元を $r$ とすると $3\le r\le4$。残る二組の和25点は各剰余類に高々 $\lfloor 2^r/5\rfloor$ 個。七桁なら計16または24で足りない。

八桁での三組は、各整数を二進表示して
$$
 \{0,113,182,139,94\},\quad \{0,1,2,4,8\},\quad \{0,16,32,64,128\}.
$$
四桁の $X=\{0,1,2,4,8\}$ について $X+X$ の外の五点を $C$ とする。非零十五点を $C,U^{-1}C,V^{-1}C$ に三等分できる可逆写像 $U,V$ を取った。三項の差の和が零なら、ある $x$ について $x,Ux,Vx$ が全て $X+X$ に入るので $x=0$。同じ125通りを、和そのものでも再検査した。

<details>
<summary>三つの五点集合と衝突の検査。巡回群で二点ずつを合わせたときの値の種類数も比較する</summary>

```python
from itertools import product, combinations
def span(rows):
    s = {0}
    for x in rows:
        s |= {x ^ y for y in s}
    return s

def direct(sets):
    x = [0]
    for a in sets:
        x = [v ^ z for v in x for z in a]
        if len(set(x)) < len(x):
            return False
    return True

# 5 choices. A linear map on the first five slots can be written
# on four independent differences and projected onto span dimension r.
def single_bound(m,k):
    return max((2**r//m)*2**(k-r) for r in range(min(k,m-1)+1))
print("cosets", single_bound(5,7), 5**2)
# For 3, the three pair differences in any one block fill a plane.
print("planes", all(len(span([x,y])) == 4
                    for x,y in combinations(range(1,64),2)))
print("3", direct([[0,1<<(2*i),2<<(2*i)] for i in range(3)]))
X = [0,1,2,4,8]
D = {x^y for x in X for y in X}
C = set(range(16))-D
def ev(A,x):
    y = 0
    for i,v in enumerate(A):
        if x>>i & 1:
            y ^= v
    return y
# Quotient by the graph of a four-bit variable and two bijections.
T = {}
for A in product(range(1,16), repeat=4):
    if len(span(A)) == 16:
        T.setdefault(frozenset(x for x in range(1,16)
                               if ev(A,x) in C), A)
for U,A in T.items():
    if C.isdisjoint(U) and (V:=frozenset(range(1,16))-C-U) in T:
        B=T[V]
        break
print("caps", len(T), sorted(C), sorted(U), sorted(V))
# Output (a(x)+y,b(x)+z). Check (x,y,z) directly.
Y = [[ev(A,v) ^ ev(B,v)<<4 for v in X], X, [v<<4 for v in X]]
print("5", A, B, Y, direct(Y))
# Check pair sums in cyclic groups of several exponents.
for m in (3,4,5,6,7,8):
    print("pair",m,max(len({(x+y)%m for x in (0,a) for y in (0,b)})
                       for a,b in product(range(1,m),repeat=2)))
```

```text
cosets 24 25
planes True
3 True
caps 168 [7, 11, 13, 14, 15] [3, 4, 6, 8, 9] [1, 2, 5, 10, 12]
5 (1, 6, 11, 14) (7, 11, 8, 5) [[0, 113, 182, 139, 94], [0, 1, 2, 4, 8], [0, 16, 32, 64, 128]] True
pair 3 3
pair 4 4
pair 5 4
pair 6 4
pair 7 4
pair 8 4
```

</details>

[反証済み no-go] **独立反証と小さな反例。** 積 $P=\prod m_i$ を小さくする。$p=5$ の二点二組は $\{0,1\},\{0,2\}$ を使い一桁、個別説は二桁。$p=3$ の二点三組の総数説と、二点・四点の半桁説はどちらも二桁を予測する。二点の差が直線全体を埋め、他の組はその商でも全ての和を区別する必要があるので、実際にはどちらも三桁になる。$P<8$ で単点以外の複数組は二点二組と二点・三点だけ。$p\ge P$ では混合基数で一桁、$p<P$ なら二元の二点・三点で三桁、他は二桁で、後二説の予測に合う。
逆向きにも、$p=7$ の三点三組は半桁説の三桁を要しない。$0,1,2$ を $e_1,e_2,(2,3)$ の各方向に取る。最後の差の係数が $\pm1$ なら第2座標、$\pm2$ なら第1座標を他の二つで消せない。

三説を同時に破る最小積24の例は $p=5$ の二点・二点・六点。予測は4、2、2だが、三桁で初めの二組を一桁に、残りを二桁に収めるのが最適。二桁で初めの二方向が従属なら和四点の差が直線を埋め、剰余類が五つしかない。独立なら和を単位正方形にできる。六点を置くとき、上下に隣接する二行では同列・隣列が禁止され計二点まで。行・列とも巡回的に数え、五対で延べ十点以下では六点に足りない。

<details>
<summary>独立反証。各集合を平行移動し、和で衝突した枝を打ち切る。最小性は積26以下の全サイズ列で照合する</summary>

```python
"""Small additive packing counterexamples. Run with python3 a5ref.py.

Only the standard library is used. The search normalizes by translation and
prunes on actual collisions. There is no assumption of linear factors,
arithmetic progressions, pairwise independence, or a coordinate normal form.
"""

from itertools import product
from math import isqrt, prod


def ceil_log(p, m):
    d, bound = 0, 1
    while bound < m:
        d, bound = d + 1, bound * p
    return d


def nearest(p, m):
    # floor(log_p m + 1/2) >= d iff m^2 >= p^(2d-1).
    d, threshold = 0, p
    while m * m >= threshold:
        d, threshold = d + 1, threshold * p * p
    return d


def conjectures(p, sizes):
    lo = ceil_log(p, prod(sizes))
    hi = sum(ceil_log(p, x) for x in sizes)
    return hi, lo, max(lo, sum(nearest(p, x) for x in sizes))


def feasible(p, sizes, k):
    """Decide existence by constructing disjoint translates of all partial sums."""
    if prod(sizes) > p**k:
        return False
    points = list(product(range(p), repeat=k))
    index = {x: i for i, x in enumerate(points)}
    n = len(points)
    plus = [[index[tuple((x + y) % p for x, y in zip(a, b))]
             for b in points] for a in points]

    def visit(i, sums):
        if i == len(sizes):
            return True
        # Translate this factor so that it contains 0. Other elements can be
        # chosen in increasing order. Each new translate must avoid all others.
        masks = [sum(1 << row[s] for s in sums) for row in plus]

        def extend(start, remaining, used):
            if remaining == 0:
                if i + 1 == len(sizes):
                    return True
                return visit(i + 1, [j for j in range(n) if used & (1 << j)])
            for a in range(start, n - remaining + 1):
                if not used & masks[a] and extend(
                    a + 1, remaining - 1, used | masks[a]
                ):
                    return True
            return False

        return extend(1, sizes[i] - 1, masks[0])

    return visit(0, [0])


def certify(p, sizes, k, factors, expected):
    """Check an upper witness by enumerating actual tuples, then rule out k-1."""
    assert tuple(map(len, factors)) == sizes
    assert all(len(set(a)) == len(a) for a in factors)
    assert all(len(v) == k and all(0 <= x < p for x in v)
               for a in factors for v in a)
    sums = {tuple(sum(col) % p for col in zip(*t)) for t in product(*factors)}
    assert len(sums) == prod(sizes)
    assert not feasible(p, sizes, k - 1)
    assert conjectures(p, sizes) == expected
    print(f"p={p}  m={sizes}  P={len(sums)}  K={k}  predictions={expected}")


def line(p, v, count):
    return [tuple((i * x) % p for x in v) for i in range(count)]


def examples():
    certify(5, (2, 2), 1, [[(0,), (1,)], [(0,), (2,)]], (2, 1, 1))
    axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    certify(3, (2, 2, 2), 3, [line(3, v, 2) for v in axes], (3, 2, 3))
    certify(3, (2, 4), 3,
            [line(3, axes[0], 2), [(0, a, b) for a, b in product(range(2), repeat=2)]],
            (3, 2, 2))
    certify(2, (3, 5), 5,
            [[(0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 1, 0, 0, 0)],
             [(0, 0, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 1, 0),
              (0, 0, 0, 0, 1), (0, 0, 0, 1, 1)]], (5, 4, 4))
    certify(7, (3, 3, 3), 2,
            [line(7, v, 3) for v in [(1, 0), (0, 1), (2, 3)]], (3, 2, 3))
    pair = [line(5, v, 2) for v in [(1, 0, 0), (2, 0, 0)]]
    certify(5, (2, 2, 6), 3,
            pair + [line(5, axes[1], 5) + [axes[2]]], (4, 2, 2))
    certify(5, (2, 2, 2, 3), 3,
            pair + [line(5, axes[1], 2), line(5, axes[2], 3)], (4, 2, 2))


def size_lists(limit, first=2):
    """All nondecreasing lists of factors >=2 with product <= limit."""
    for x in range(first, limit + 1):
        yield (x,)
        for tail in size_lists(limit // x, x):
            yield (x,) + tail


def minimality():
    # Remove singleton factors. One remaining factor gives all three predictions.
    # For p >= P, the digits in mixed radix give K=1. At most one factor can
    # round up to 1, since the prime p is not a square. Thus predictions 2 and
    # 3 are exact in that entire infinite tail. For conjecture 1, P>=4 is
    # necessary for any failure, and p=2,3 at P=4 have a forced value K=2.
    small_primes = [p for p in range(2, 27)
                    if all(p % q for q in range(2, isqrt(p) + 1))]
    conflicts = []
    over_candidates = []
    for sizes in size_lists(26):
        P = prod(sizes)
        if len(sizes) == 1:
            continue
        for p in small_primes:
            if p >= P:
                continue
            hi, lo, third = conjectures(p, sizes)
            assert lo <= third <= hi
            if P < 8:
                assert hi == lo
            if P < 24 and hi - lo >= 2:
                conflicts.append((p, sizes))
                assert feasible(p, sizes, lo)
            if third > lo:
                over_candidates.append((p, sizes))
                assert not feasible(p, sizes, third - 1)
    assert set(conflicts) == {(p, (2, 2, 2, 2)) for p in (5, 7, 11, 13)}
    assert set(over_candidates) == {
        (3, (2, 2, 2)), (3, (2, 2, 2, 2)), (3, (2, 2, 2, 3)), (3, (2, 2, 6))
    }
    print("Before P=24, hi-lo >= 2 and p<P:", conflicts)
    print("Before P=27, third > lo:", over_candidates)
    print("Minimum products: C1=4, C2=8, C3-low=8, C3-high=27, all=24.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable verification.")
    examples()
    minimality()
```

```text
p=5  m=(2, 2)  P=4  K=1  predictions=(2, 1, 1)
p=3  m=(2, 2, 2)  P=8  K=3  predictions=(3, 2, 3)
p=3  m=(2, 4)  P=8  K=3  predictions=(3, 2, 2)
p=2  m=(3, 5)  P=15  K=5  predictions=(5, 4, 4)
p=7  m=(3, 3, 3)  P=27  K=2  predictions=(3, 2, 3)
p=5  m=(2, 2, 6)  P=24  K=3  predictions=(4, 2, 2)
p=5  m=(2, 2, 2, 3)  P=24  K=3  predictions=(4, 2, 2)
Before P=24, hi-lo >= 2 and p<P: [(5, (2, 2, 2, 2)), (7, (2, 2, 2, 2)), (11, (2, 2, 2, 2)), (13, (2, 2, 2, 2))]
Before P=27, third > lo: [(3, (2, 2, 2)), (3, (2, 2, 2, 2)), (3, (2, 2, 2, 3)), (3, (2, 2, 6))]
Minimum products: C1=4, C2=8, C3-low=8, C3-high=27, all=24.
```

</details>

[開予想] **引継ぎ。** 三説とも棄却。残すのは全ての和を区別する条件と上の最小例。個数を対数で丸める方法は、差が部分空間を埋めるか、その補集合で空間を分けられるかを見失う。次は、他の入力が一意に読めるまま詰められる集合の大きさを一件で調べることが、複数件でどこまで効くかを問う。中心が反証されたためこの回で認定の査読は行わない。

[開予想] **第5回の照合。** 条件1は三説とも反証。条件2（一般性、固有1）・3（根拠と壁）・4（新規性）・5（二問への適用、固有2）・6（工学、固有3）は後継で再検査する。条件7は未審査。位置をまたぐ合成が必要な B、C の同時解決はまだ主張しない。
