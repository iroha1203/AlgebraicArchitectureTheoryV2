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
