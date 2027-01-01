# G-150　仕様変更に追従する検査と中間抽象の最小規模

[GOAL](../goals/G-150-aat-abstraction-redundancy-geometry.md) ・ [追跡 Issue #8651](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8651)

## 1. 結論と判定

探索中。第1回の[二次情報の反例](#c1)を受け、第2回では[集計後の検査](#c2)に必要な情報の下界を導いた。次は照合の許容差がこの下界に及ぼす影響を調べる。

| 合格条件 | 判定 |
| --- | --- |
| 1. 既存手法との差と AAT 固有性 | 未達。対ごとの集計で検査できる |
| 2. SE 価値と適用範囲 | 未達。集計と逆転検出は実例あり、両者を合わせる需要は未確認 |
| 3. 入力と実装 | 部分的。各対の違反件数を加減できる |
| 4. 証明・反例・実在根拠・独立査読 | 未達。独立反証と有限検算まで |

## 8. 探索履歴と検算

<a id="c1"></a>
<details>
<summary>第1回　同じ仮想仕事と二次形式でも、追従の可否と最小追加数が違う</summary>

[反証済み・不可能性] **二次までの情報で H1 を判定する案。** 仕様 $F(z,t)=0$ の基点を原点とする。$z$ は内部値、$t$ は公開要求。$J=F_z$、$B=F_t$、$\Omega=\ker J^\top$ とする。実数上で全ての要求方向 $\tau$ と自己応力 $\omega\in\Omega$ に対して仮想仕事 $\omega^\top B\tau$ が零で、かつ内部の非零方向 $u\in\ker J$ ごとに二次係数 $\omega^\top D^2F[(u,0),(u,0)]/2$ が非零となる応力があるとする。

独立反証で得た一変数一要求の組は
$$
 F_0=(z-t)^2,\qquad F_1=(z-t)^2+t^4.
$$
いずれも $J=B=0$、$\Omega=\mathbb R$、二次係数は全方向で $\omega(u-\tau)^2$。前者は $z=t$ で全て通り、後者は $t\ne0$ なら通らない。追加変数を零にすると元の式に戻り、各 $t$ で $z=t$ だけを実現する拡張に限ると、最小追加数は前者が 0、後者が 1。後者には $(z-t)^2+(y-t^2)^2$ が使える。式を自由に交換できるなら両方とも 0 になる。H3 の高次障害であり、[n1027](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) 定理4.4 (Ia) のイデアル所属を仮想仕事だけに弱められない。

**どこまで守れるか。** 基点の要求を固定し、全内部変数を原点近くに限れば、ある $c>0$ で $\|F(z,0)\|\ge c\|z\|^2$。さもなくば比が零に向かう列の単位方向の部分極限 $u$ は一次展開から $Ju=0$、各応力を掛けた二次展開から全二次係数が零となり、仮定に反する。補助値 $y$ を自由に選べる検査では $A=(z-t)^2+y^2$ と $A(1-(z-t)y)^2$ が全ての健全点 $(t,0,t)$ で同じ二次情報を持つが、後者は $z\ne t$ を $y=1/(z-t)$ で通す。局所的な孤立から任意の補助値を許した検出は従わない。

**係数と遷移。** $2z=t$ は有理数上で常に解け、整数上では $t=1$ で破れる。整数除算で $t/2$ を切り捨てても等式は戻らない。また二つの真偽値の一致を要求すると 00 と 11 はともに通るが、一度に一方しか書けず途中も一致を要するなら相互に移れない。同時書込みなら移れる。解の存在と移行の可否は別の問いである。

[計算検証済み] Python 3 の標準ライブラリだけで、$-1$ から $1$ までの $1/4$ 刻みの直積と、整数の例を検算する。

```python
from fractions import Fraction as Q
from itertools import product

xs = tuple(Q(i, 4) for i in range(-4, 5))
for t, z, y in product(xs, xs, xs):
    f = (z - t)**2
    g = f + (y - t**2)**2
    assert (f == 0) == (z == t)
    assert (f + t**4 == 0) == (z == t == 0)
    assert (g == 0) == (z == t and y == t**2)
    if z != t:
        v = 1 / (z - t)
        assert (f + v*v) * (1 - (z - t)*v)**2 == 0 < f + v*v
print("grid", len(xs)**3, "integer lifts of 2z=t",
      [t for t in range(-3, 4) if any(2*z == t for z in range(-3, 4))])
```

```text
grid 729 integer lifts of 2z=t [-2, 0, 2]
```

</details>

<a id="c2"></a>
<details>
<summary>第2回　累積度数のどの列を残しても、元の行で逆転がないか</summary>

[需要確認済み] [Prometheus #17255](https://github.com/prometheus/prometheus/issues/17255) の例では、上限 5 と無限大で度数 $(1,1)$ の行と、5、10、無限大で $(1,2,1)$ の行を足す。[PR #17278 の実装](https://github.com/prometheus/prometheus/blob/44df626620f93c02485a03134735e6bb3c8b6a10/model/histogram/float_histogram.go#L346-L384) は共通の区切りにまとめる。共通列の累積値は $(1,2)+(1,4)=(2,6)$、度数に戻すと $(2,4)$。別に [#19426](https://github.com/prometheus/prometheus/issues/19426) は classic histogram の累積値の逆転を発見したいという提案である。

[需要未確認] この二つを組み合わせ、将来の任意の共通列について**集計前に一行でも逆転していたか**を調べる追加要件を置く。対象は検査前の非負整数列であり、検証済みの native histogram や浮動小数点の rate をこの列と同一視しない。

[反証済み・不可能性] **列合計だけでは足りない。** $(2,1,3),(0,2,3)$ と $(1,1,3),(1,2,3)$ はともに合計 $(2,3,6)$。第1・2列を残すと前者だけが失敗し、第1・3列なら両方通る。全行が同じ $n$ 列を持つとき、全行で $x_i\le x_j$ となる $i<j$ と対角の組は自然順序に含まれる半順序。選択した列上で全ての対がこの関係に入ることが、各行を非負の度数で表せる必要十分条件である。併合は関係の共通部分でよい。

逆にそのような半順序ごとに、各 $i$ の上集合の指示行を入れる。関係にない $i<j$ は $i$ の行で逆転する。第 $j$ 列の合計を $nj$（1 始まり）にする補完行は非負で単調。公開合計と行数を同じにしても、全半順序を区別する必要がある。前半から後半への対だけを自由に選べるので少なくとも $\lfloor n^2/4\rfloor$ ビット要る。

**現存する一行を値で指定して取り消せる場合。** $m=\binom n2$ とし、各対の逆転行数を持てば最大 $N$ 行で $m$ 個の $0,\ldots,N$ の整数で済む。独立反証で次の下界を得た。$i<j$ に対して第 $h$ 列が $[h=i\ \text{または}\ h>j]$ の行を用意する。その逆転は $(i,k)$、$i<k\le j$ だけ。各行の複製数を合計 $N-1$ 以下で任意に選び、零行で埋め、各列合計を $(N-1)h$ とする単調な一行を加える。二つの選択の相違する始点 $i$ 一つで、相違する最大終点 $j$ を取る。始点 $i$、終点 $j$ 以上の行を共通分だけ取り消せば、対 $(i,j)$ で片方だけが落ちる。従って少なくとも $\binom{N-1+m}m$ 状態、固定 $n$ で最悪 $m\log_2(N+1)+O_n(1)$ ビット。$N=1$ なら合計だけで足りるため、この近似は $n$ について一様でない。逆転回数以外の符号化も許している。

**変えると壊れる条件。** 連続した区間だけを選べるなら隣接対に限れる。行に欠測があり観測済みの列だけで検査するときは $(1,\text{欠測},0)$ で推移性が壊れる。各対だけを読む行で $(0,0),(1,1)$ または $(1,0),(0,1)$ を選べば、列合計とマスクを変えずに $m$ ビットを独立に必要とする。

**比較と引継ぎ。** 全行の保管と走査、対ごとの違反件数を加減する集計で同じ保証を得られる。半順序だけで扱える場合の要約は直接検算からも出る。汎用的な AAT 固有の差としては採らず、同じ公開合計の二つの入力に同じ取消しを施す下界の方法を残す。次は照合の許容差が中間情報の最小量をどう変えるかを問う。

[計算検証済み] $n=1,\ldots,6$ で半順序を全列挙する。各行に $n$、半順序数、対数、$N=10$ の下界の状態数を出す。最後の二つの照合は 0 始まり。

```python
from itertools import combinations, product
from math import comb

for n in range(1, 7):
    edges = list(combinations(range(n), 2))
    k = len(edges)
    def inv(x):
        return {(i,j) for i,j in edges if x[i] > x[j]}
    def totals(rows):
        return tuple(map(sum, zip(*rows)))
    zero = (0,)*n
    target = tuple(n*(i+1) for i in range(n))
    count = 0
    for bits in product((0,1), repeat=k):
        poset = {e for e,b in zip(edges,bits) if b}
        if any((i,j) in poset and (j,l) in poset and (i,l) not in poset
               for i,j,l in combinations(range(n), 3)):
            continue
        rows = [tuple(int(i == j or (i,j) in poset) for j in range(n))
                for i in range(n)]
        rows.append(tuple(x-y for x,y in zip(target,totals(rows))))
        assert totals(rows) == target and min(rows[-1]) >= 0
        assert set(edges)-set().union(*map(inv,rows)) == poset
        count += 1
    trigger = {(i,j): tuple(int(h == i or h > j) for h in range(n))
               for i,j in edges}
    assert all(inv(x) == {(i,h) for h in range(i+1,j+1)}
               for (i,j),x in trigger.items())
    print(n, count, k, comb(10-1+k,k))

# The layouts and counts in Prometheus #17255.
a, b = ({5: 1, None: 2}, {5: 1, 10: 3, None: 4})
c = [a[i]+b[i] for i in (5,None)]
print("merged", c[0], c[1]-c[0])
bad, good = [(2,1,3),(0,2,3)], [(1,1,3),(1,2,3)]
assert totals(bad) == totals(good)
for queries in ((0,1), (0,2)):
    i,j = queries
    print(queries, [all(x[i] <= x[j] for x in d) for d in (bad,good)])
```

```text
1 1 0 1
2 2 1 10
3 7 3 220
4 40 6 5005
5 357 10 92378
6 4824 15 1307504
merged 2 4
(0, 1) [False, True]
(0, 2) [True, True]
```

</details>
