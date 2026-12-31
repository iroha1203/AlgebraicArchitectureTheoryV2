# G-149　版をまたいで個体と変更を読み戻すための検査

[GOAL](../goals/G-149-aat-evolving-vocabulary-bridges-and-governance-stability.md) ・ [第10問](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) ・ [追跡 Issue #8641](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8641)

[n39]: ../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md
[n34]: ../../docs/note/n1034_universal_limits_of_observation_and_change.md
[E]: ../../docs/aat/algebraic_geometric_theory/appendix_e_change_paths_and_costs.md
[H]: ../../docs/aat/algebraic_geometric_theory/part_3/chapter_8_constrained_changes_and_completions.md
[143]: G-143-aat-future-equivalence-and-preemptive-choice.md
[145]: G-145-aat-lifting-comparisons-and-migration-gluing.md
[146]: G-146-aat-degenerate-separation-and-finite-word-bounds.md

証拠ラベルは次のラベルまでの主張と根拠に適用する。紙上の結果と有限計算を区別する。Lean 形式化は行っていない。

<a id="c1"></a>

## 1　同じ時点の表では何が区別できないか

[開予想] **比較の出発点。** 一度選んだ仕様を全運用に使う。何版先で必要な情報がそろうかを問う。先を読んだ後なら個体の代表や変更の書き方を選び直せる。必要な比較は保存する。

| 設定 | 既知の範囲と問い | 一致する観測と食い違う結果 |
|---|---|---|
| A　分裂・合流 | [n1039][n39] §§2, 17 の周期からの再構成。[G-143][143] §24 では一変数の平行移動を扱う | 幾何点ごとの個体数が同じでも、$y$ の差を $s$ 倍と $s^3$ 倍のどちらで消せるかが異なる |
| B　異なる語彙 | [問題E.1][E] の共通拡張と [問題8.10][H] の生成規則。名前付き有限族内の最小性は命題E.7 | 同じ端点と同じ写像を生成する二規則を同一視する比較が一方にだけあると、生成対象は同じでも評価の充満性が異なる |
| C　次の検証を選ぶ規則 | [n1034][n34] §§6, 11 の相互認証。四欄の独立配線では $27/32$ が臨界密度 | 全欄が通り各候補の出現回数も同じ二表が、外部不合格一件の後には全滅と一件だけの脱落に分かれる |

### 1.1　対象、指定した比較、比較の一致

[開予想] 代数閉体 $k$ 上の有限有向グラフを使う。頂点 $v$ に有限型で対角がアフィンの代数的スタックの射 $p_v:X_v\to Y_v$ を置く。辺 $e:a\to z$ に、後の版から前の版を読む $X_e,Y_e$ と指定同型 $p_a X_e\simeq Y_e p_z$ を与える。道 $w$ では合成を用いる。$X$ は名前や導出を持つ実現、$Y$ は保持する Atom・Law と観測、許容された変更や比較を持つ実現である。$p$ が忘れるものは先に宣言する。

$w:a\to z$、試験 $T$ に対して以下を問う。選択は各入力ごとでよい。

0. $y\in Y_z(T)$ に対し $p_a x\simeq Y_w y$ となる $x\in X_a(T)$ があるか。
1. $x,x'\in X_z(T)$ と $p_z x\simeq p_z x'$ の**指定した**同型に対し、$X_w x\simeq X_w x'$ でその戻した値に写るものがあるか。
2. $p_z$ が恒等へ送る任意の自己同型を $X_w$ も恒等へ送るか。

各問いの入力を表すのは、順に $Y$、$D=X\times_Y X$、相対慣性 $K$（$p$ で消える自己同型を付けた対象）である。積は同型を指定する2引き戻しとする。任意の前後の道を付けても、成功する試験上の三性質は保たれる。

<details>
<summary>第1回の予測と反例　検査の方向数、厚み、反復数</summary>

[反証済み no-go] [検算前の三説](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8641#issuecomment-8253730245) は GOAL の H1–H3 を検査長について具体化したもの。幾何点とその双対数環の全てで三問が通る長さを $b\ge1$ とする。$Y,D,K$ の冪零根基の冪零指数の最大を $h$ とし、被約なら1と数える。全有限長局所試験に必要な長さとして、H1 は $b$、H2 は $hb$ を上限とし、H3 はこの二値を固定しても有限の上限がないとする。

**一つの微小方向。** $s$ の上で $y$ を $y+s^N g$ に替える加法群の商から $s$ を読む。毎回 $y,g$ を $s$ 倍して戻す。$N=3$ では体と双対数で一回、一般には三回必要である。実際 $s^j(y'-y)$ が $s^N$ で割れ、$s^N g=0$ なら $s^j g=0$ とするのが後二問。$s$ を $k[s]/(s^N)$ の変数、差を1にすれば最小性が出る。これは [G-143][143] §24.3 の既知例である。

**被約でも残る。** 独立反証で得た一頂点一辺の例は任意標数で働く。

$$
 X=[\mathbb A^3_{s,q,x}/\mathbb G_a]\longrightarrow Y=\mathbb A^1_s,\qquad
 x\longmapsto x+s g,\qquad
 F(s,q,x)=(s^3,0,s^2q),\quad F(g)=0 .
$$

零切断があり、$K$ のアトラスは $sg=0$、$D$ のアトラスはアフィン空間なので $h=1$。指定比較の式は $s^3g=s^2(q'-q)$ である。双対数では $s$ が単元か $s^2=0$。$k[s]/(s^3)$ で差を1にすると失敗し、二回で $x$ は零になる。これで H1 と H2 がともに破れる。

**二つの微小方向。** 平面の原点のブローアップから平面を読む。手前にこの読取り、後に原点を除いた開集合の包含を置き、平面の恒等と開集合上の標準持ち上げで結ぶ。比較とその一致は後の包含から従う。二重積のチャートは $x(t-u)=0$ または $x(1-tu)=0$ の形で被約。平面の入力 $(a,b)$ が持ち上がるには局所環上で $a$ と $b$ の一方が他方で割り切れることが必要十分である。全ての一変数切断環で成功するが、$k[e,f]/(e,f)^2$ の $(e,f)$ は失敗する。前例と必要な試験が入れ替わる。

**一つの固定図で全ての精度を分ける。** 標数を2以外とし、$U=\{(s,z):z^2=s^2\}$ 上、$s\ne0$ の所でだけ $z$ と $-z$ を同一視する。関係は $U\amalg U[1/s]$ というエタール同値関係で、商代数空間 $X$ の対角はアフィン。$p:X\to\mathbb A^1_s$ は $z=s$ による切断を持つ。$D$ のアトラスは $k[s]$ 上有限自由で一般点で被約だから被約、$K=X$。$F(s,z)=(s^2,sz)$ は関係を保つ。

代数閉剰余体の有限長局所環ではエタールなアトラスに持ち上げられる。$s$ が非単元なら $z$ も非単元で、比較は一致に限られる。$j$ 回後の座標は $s^{2^j-1}z$。長さ $\ell$ 以下の環全てでは $2^j\ge\ell$ が十分で、$k[s]/(s^\ell)$ で $z=s,-s$ を比べれば必要でもある。単元なら二つの符号は常に同じ対象を与える。よって $h=b=1$ でも全精度共通の段はなく、H3 のこの形が残る。これは [n1039][n39] §17 の全周期条件を課した反例ではない。

**相互認証。** 先に配線と外部合格集合 $S$ を決める。各行は二種類の要求についてそれぞれ二欄から次の担当を選び直す。添字を $n\ge2$ の巡回順に取り、行 $i$ の四欄を $(i,i+1\,;\,i,i+1)$ または $(i,i\,;\,i+1,i+1)$ とする。どちらも各候補は全体に四回出る。前者の最大生存集合は $S$、後者は一件でも外れると空になる。後者では一行が残れば全ての後続行が必要になるからである。外部基準の密度と次数だけでは両者を区別できない。この有限配線の差からランダム配線の相転移は推論しない。

[有限計算で支持された予想] **再現。** 以下は Python 3 標準ライブラリで独立に実行できる。各素数の行は順に体、双対数、長さ3の一変数、長さ3の平方零での失敗数の対（加法群の $(s,q'-q)$、ブローアップの $(a,b)$）。後段は符号の例の長さと最小段、二配線で比べた不合格集合の総数である。

```python
from itertools import product

def ring(p, n, square=False):
    R = list(product(range(p), repeat=n))
    def mul(x,y):
        return tuple(sum(x[i]*y[j-i] for i in range(j+1)
                         if not square or i in (0,j))%p for j in range(n))
    return R,mul

for p in (2,3,5):
    # (s,d) with no solution s^3*g=s^2*d and pairs not lifting to a blowup
    counts = []
    for n,sq in [(1,False),(2,False),(3,False),(3,True)]:
        R,mul = ring(p,n,sq)
        I = {x:{mul(x,y) for y in R} for x in R}
        a = sum(mul(mul(s,s),d) not in I[mul(mul(s,s),s)] for s in R for d in R)
        b = sum(x not in I[y] and y not in I[x] for x in R for y in R)
        assert a == (p**3*(p-1)**2 if n==3 and not sq else 0)
        assert b == ((p*p-1)*(p*p-p) if sq else 0)
        counts.append((a,b))
    print(p,counts)

# Probe all lifts of z*z=s*s on the two branches in characteristic 3
for n in range(1,6):
    R,mul = ring(3,n)
    branches = [(s,{z for z in R if mul(z,z)==mul(s,s)}) for s in R if s[0]==0]
    for j in range(5):
        if all(len(Z)==1 for s,Z in branches):
            break
        branches = [(mul(s,s),{mul(s,z) for z in Z}) for s,Z in branches]
    assert j==(n-1).bit_length()
    print(n,j)

# Direct iteration of the successor rule, including every nonempty outage
for n in range(2,9):
    good = [(i,(i+1)%n,i,(i+1)%n) for i in range(n)]
    bad = [(i,i,(i+1)%n,(i+1)%n) for i in range(n)]
    def core(rows,S):
        A = set(range(n))
        while True:
            B = {i for i,(a,b,c,d) in enumerate(rows)
                 if i in S and (a in A or b in A) and (c in A or d in A)}
            if B==A:
                return A
            A=B
    for mask in range((1<<n)-1):
        S={i for i in range(n) if mask>>i&1}
        assert core(good,S)==S and not core(bad,S)
print("wiring",sum((1<<n)-1 for n in range(2,9)))
```

```text
2 [(0, 0), (0, 0), (8, 0), (0, 6)]
3 [(0, 0), (0, 0), (108, 0), (0, 48)]
5 [(0, 0), (0, 0), (2000, 0), (0, 480)]
1 0
2 1
3 2
4 2
5 3
wiring 501
```

</details>

[開予想] **次に区別すること。** 三問と二種類の長さ3の反例を残す。冪零根基だけで全精度の長さが決まる説を退ける。符号の例で全ての有限精度に共通する失敗は、原点で一致しない二つの枝を一本の付値環上で追うと見える。これと、ブローアップで一度に二方向が必要な現象を合わせれば、どこまで有限長で判定できるか。
