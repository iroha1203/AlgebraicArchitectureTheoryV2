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

[紙上証明済み・査読通過] **比較の出発点。** 一度選んだ仕様を全運用に使う。何版先で必要な情報がそろうかを問う。先を読んだ後なら個体の代表や変更の書き方を選び直せる。必要な比較は保存する。

| 設定 | 既知の範囲と問い | 一致する観測と食い違う結果 |
|---|---|---|
| A　分裂・合流 | [n1039][n39] §§2, 17 の周期からの再構成。[G-143][143] §24 では一変数の平行移動を扱う | 幾何点ごとの個体数が同じでも、$y$ の差を $s$ 倍と $s^3$ 倍のどちらで消せるかが異なる |
| B　異なる語彙 | [問題E.1][E] の共通拡張と [問題8.10][H] の生成規則。名前付き有限族内の最小性は命題E.7 | 同じ端点と同じ写像を生成する二規則を同一視する比較が一方にだけあると、生成対象は同じでも評価の充満性が異なる |
| C　次の検証を選ぶ規則 | [n1034][n34] §§6, 11 の相互認証。四欄の独立配線では $27/32$ が臨界密度 | 全欄が通り各候補の出現回数も同じ二表が、外部不合格一件の後には全滅と一件だけの脱落に分かれる |

### 1.1　対象、指定した比較、比較の一致

[紙上証明済み・査読通過] 代数閉体 $k$ 上の有限有向グラフを使う。頂点 $v$ に有限型で対角がアフィンの代数的スタックの射 $p_v:X_v\to Y_v$ を置く。辺 $e:a\to z$ に、後の版から前の版を読む $X_e,Y_e$ と指定同型 $p_a X_e\simeq Y_e p_z$ を与える。道 $w$ では合成を用いる。$X$ は名前や導出を持つ実現、$Y$ は保持する Atom・Law と観測、許容された変更や比較を持つ実現である。$p$ が忘れるものは先に宣言する。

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

<a id="c2"></a>

## 2　付値環と三つの微小変化

[紙上証明済み・査読通過] **相対的な復元の中定理。** §1.1 の図式で次は同値である、というのが[第2回で検査した命題](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8641#issuecomment-8253919027)である。

* **U**　ある長さ $B$ の全ての道で、三問が全ての $k$ スキーム上で通る。
* **V と T**　ある長さ $b$ の全ての道で次の二検査が通る。
  * **V**　任意の付値環上の入力が、ある支配拡大後に三問の該当するものを通る。拡大は入力ごとに選べ、分数体も拡大できる。体も含める。
  * **T**　$X_z$ の任意の幾何点 $x$ で、相対接複体の写像
    $$
      T_{p_z,x}\longrightarrow T_{p_a,X_w x}
    $$
    が次数 $-1,0,1$ の各コホモロジーに零写像を誘導する。順に、観測を固定した微小自己同型、変形、持ち上げの障害である。
* **R**　ある長さの全ての道で、次の四角形に対角の射 $h$ と三角形を埋める二つの同型があり、外周で元の指定同型を与える。
  $$
   \begin{matrix}
     X_z&\xrightarrow{X_w}&X_a\\
     p_z\downarrow&\nearrow h&\downarrow p_a\\
     Y_z&\xrightarrow{Y_w}&Y_a .
   \end{matrix}
  $$

同値は**長さの存在**についてである。各条件の最小長は一致するとは限らない。V は固定した道については体と離散付値環で足りる。T は三つの線形写像を調べればよく、Law や更新を一次に限らない。

### 2.1　二検査を別々に外す

[反証済み no-go] **障害を外す。** $X=\operatorname{Spec}k[t]/(t^2)$ を $Y=\operatorname{Spec}k[t]/(t^3)$ に入れ、更新を恒等とする。V は通り、相対の微小自己同型と変形は零だが、$Y$ の恒等点が持ち上がらない。閉埋め込みの余法加群は原点で一次元であり、障害に恒等が作用する。

**付値環を幾何点に替える。** $X=\mathbb G_m\amalg\{0\}\to Y=\mathbb A^1$ を標準射とし両側で二乗する。開部分では相対接複体は零、原点の余法方向は二乗で消える。幾何点は全て通る。しかし $k[[t]]$ の $t$ は何度二乗しても、支配拡大後も非零の非単元で、問0に失敗する。§1 の符号の例では問1に同じ問題が出る。

**長さを等しくする。** $X=\operatorname{Spec}k[t]/(t^4)$ から $Y=\operatorname{Spec}k[s]/(s^3)$ へ $s=t^2$ と読み、$t\mapsto t^2,\ s\mapsto0$ で戻す。零で対象が持ち上がり、同じ $s$ なら戻した $t$ は同じだから一段で U が成立する。しかし $k[s,t]/(s^3)$ 上の関係 $s-t^2,t^4$ の前者が $-t^4$ に移る。原点で両者は独立な余法方向で相対微分は零。T の次数1は一段では消えない。

**次元だけで長さを抑える。** 標数 $p>0$ で直線から直線への $p^N$ 乗を読取りとする。両側の更新は $p$ 乗で係数は固定する。V では根を添加して付値を延長すればよい。根は整域上で一意。T では変数の微分も関係の一次の像も零。$B$ 段後、普遍変数 $s$ に対する $x^{p^N}=s^{p^B}$ は $B\ge N$ で初めて多項式解を持つ。その解で R も成立する。

標数零でも $X=\mathbb A^1$ から $Y=\operatorname{Spec}k[t^m,t^{m+1}]$ への正規化で両側を二乗すると、V では付値環の整閉性が使える。分数体上で原点なら零に持ち上げる。T は原点で $dt$ と二つの関係 $a-t^m,b-t^{m+1}$ がともに微小な一次の情報を失うので成立する（$m\ge2$）。具体的に前者の関係は $a+t^m$ 倍され、後者も同様である。一方、問0の普遍点を持ち上げるには $2^B\in\langle m,m+1\rangle$ が必要。分数体では根の値が一意だからである。この条件で R が得られ、$m=2^N$ なら最小長は $N$ になる。

<a id="infinitesimal"></a>

### 2.2　全ての道で一斉に微小な差を消す

[紙上証明済み・査読通過] **導出の前半。** R なら U は三角形を使えばよい。問1では指定同型に $h$ を適用し、問2では $X_w\simeq h p_z$ を使う。逆に U の長さの道を三つつなぐ。右端の区間で $Y_z$ の滑らかなアトラス上の対象を問0で持ち上げる。中央で二重の重なり上の指定比較を問1で持ち上げる。左端で三重の重なり上の二通りの合成が問2で一致する。従って降下により $h$ が得られる。$X_z$ のアトラスに引き戻したときも、元の対象から運んだものと最初の持ち上げとの比較を中央で取り、左端で重なりと整合させる。指定同型を保つから外周の式も満たす。R の四角形は $Y_z$ の恒等射を経由するので、相対接複体の写像は零である。

**T に限れば $2B$ が十分で最良。** 独立反証で得た短縮を使う。右から長さ $B$ を二つ取る。最初に $Y_z$ の滑らかなアトラス $U$ 上で問0を使う。$X_z\times_{Y_z} U$ の滑らかなアトラス $A$ 上で、元の入力から運んだものと先の持ち上げとを比較する。次の $B$ で問1により $A$ 上の指定比較が得られる。これで $A\to U$ からの四角形が $U$ の恒等を経由する。幾何点での相対接の次数0と1へは、$A/U$ からそれぞれ全射と同型がある（滑らかな基底変更と滑らかなアトラスの接の完全列）。次数 $-1$ は問2を双対数で使えば一段分の $B$ で既に消える。§2.1 の長さの違う例を一辺にし、残りを始点の恒等とする $B$ 頂点の有向閉路では、どの $B$ 辺にも一度その辺が現れ、$2B-1$ 辺には一度しか現れない道がある。従って最良である。

以下では V と T から U を導く。$\mathbb L_p$ を相対余接複体とし、アフィン $S=\operatorname{Spec} A$ からの点 $x$ と $A$ 加群 $M$ に対して

$$
 E^i_p(x,M)=\operatorname{Ext}^i_A(Lx^*\mathbb L_p,M)
$$

と置く。$Lx^*$ は導来引き戻しを表す。T では $A=M$ が体である。使用する変形理論の内容を明記する。

* イデアル $M$ の平方零拡大 $S\subset S'$ と、$p x$ の $S'$ への指定延長の下で、$x$ の延長障害は $E^1$。二つの延長の差は $E^0$。延長を固定した自己同型で $S$ に制限すると恒等となるものは $E^{-1}$。いずれも $Y$ での同定を含める。零のとき、それぞれ局所延長、指定比較の局所延長、比較の一致が得られる。
* これは相対余接複体の平方零変形理論である。滑らかなアトラスで $Y$ を置き換え、その上で $X$ に滑らかなアトラスを取ると、スキームへの射は [第12章 §12.2](../../docs/aat/algebraic_geometric_theory/part_4/chapter_12_deformations_and_obstructions.md) の多項式表示で計算できる。関係の値の一次の差を変数の補正で割るのが障害で、スキームの場合の変形は相対導分。後者から $X$ のアトラスの相対接空間を引く（写像の余核と核を取る）と変形と微小自己同型になる。滑らかな座標変更は持ち上がり、二重の重なりで同じ計算になる。これらの群と三つの類は可換な四角形に沿って移る。参照は M. Olsson, *Deformation theory of representable morphisms of algebraic stacks* の変形理論。ここで変形する点の始域はスキームである。
* 滑らかなアトラスと余接の三角から、$Lx^*\mathbb L_p$ はアフィン上で次数1以下の各項有限射影加群の複体で表せる。次数の下限は仮定しない。従って $E^i$ は次数 $-1$ 以上の平坦加群の複体を $M$ とテンソルしたコホモロジーで計算できる。

**一つの終点に向かう無限列。** $S,x$ を固定し、前に道を足し続ける。各段で $x$ を戻し、その点の $E^i(-,M)$ の順極限を $E^i_\infty(M)$ とする。係数の短完全列で長完全列を保つ。T より全ての素イデアル $\mathfrak p$ で $i\le1$ なら
$E^i_\infty(\kappa(\mathfrak p))=0$ である。代数閉包での消滅は体拡大の忠実平坦性で戻せる。

$A$ を Noether 環とする。有限生成 $M$ で $E^i_\infty(M)=0$ を $-1$ から1へ帰納する。素因子列により $M=A/\mathfrak p$ で十分。その分数体での消滅から各元はある $f\notin\mathfrak p$ で消える。一方、$M$ 上の $f$ 倍の短完全列によれば、その核は $E^{i-1}_\infty(M/fM)$ の像であり、帰納法で零。これで消滅が従う。分数体への局所化では各項有限射影での計算と順極限を使った。

**一様な長さ。** 一つの固定した類は各無限列に沿って有限段で消える。消えない有限語の木は有限分岐なので、König の補題でその高さは有限である。全入力に使える類を次のように取る。三問をそれぞれ
$$
 p_0=p:X\to Y,\qquad p_1:X\to D,\qquad p_2:X\to K
$$
の持ち上げと読む。$p_1$ は対角、$p_2$ は恒等自己同型を付ける射。$p_1$ はアフィン、$p_2$ は閉埋め込みである。後二問の持ち上げを、入力を固定した同型と、その同型の一致として扱う。

各 $p_i$ の行先に有限型アフィンの滑らかなアトラスを取り、そこで始域にも同様のアトラスを取る。得た射を $\operatorname{Spec}(P/J)\to\operatorname{Spec} A_0$、$P=A_0[t_1,\ldots,t_r]$ と表示する。$\operatorname{Spec}(P/J^2)$ に渡る一つの延長問題を作る。これは行先と、閉部分上で指定した持ち上げを持つ。問0では対象の障害、問1では同じ観測上の二延長の差、問2では恒等からの差を取る。順に $E^1,E^0,E^{-1}$ の元で、係数は $J/J^2$ である。任意の平方零延長問題は、滑らか局所にアトラスを選んで変数の値を任意に延長するとこれから来る。$J$ は平方零イデアルに入るので $J^2$ は消える。従って有限個のこれらの類を必ず消す長さ $c$ を選べる。以後、**既に選んだ解を保ったまま平方零の厚みを一層加える**のに、局所的には $c$ 段で十分である。

<a id="blowup"></a>

### 2.3　付値環での選択を一つのブローアップに集める

[紙上証明済み・査読通過] **貼り合わせに使う補題。** $S=\operatorname{Spec} A$ を有限型アフィン、$I$ をイデアルとする。$Z$ をこのイデアルのブローアップ、$S_n=V(I^n)$、$Z_n=Z\times_S S_n$ とする。次を満たす $N\ge1$ を取る。

$$
 j\ge N:\qquad I^j\xrightarrow{\sim}\Gamma(Z,\mathcal O_Z(j)),
 \qquad H^q(Z,\mathcal O_Z(j))=0\quad(q>0).
 \tag{1}
$$

ここで $\mathcal O_Z(1)=I\mathcal O_Z$。Rees 代数の [高次成分の回復](https://stacks.math.columbia.edu/tag/0AG7) と [Serre 消滅](https://stacks.math.columbia.edu/tag/01XO) が使える。この $N$ で、対角がアフィンの有限型代数的スタック $W$ に対し

$$
 W(S)\ \xrightarrow{\sim}\ W(Z)\times_{W(Z_N)} W(S_N)
 \tag{2}
$$

が成り立つ。$N$ は貼りたい対象や $W$ によらない。

**充満忠実性。** $A=\Gamma(Z,\mathcal O_Z)\times_{\Gamma(Z_N,\mathcal O_{Z_N})}A/I^N$ である。実際、右の元の第二成分を持ち上げ、第一成分との差を (1) の $I^N$ で表せばよい。単射性も同じ同型から出る。同型空間は $S$ 上アフィンなのでこれで比較が貼れる。平坦な基底変更後も (1) とこの議論は保たれる。

**対象。** $Z$ 上と $S_N$ 上に対象と指定同型を取る。$W$ に滑らかな全射アトラス $U\to W$ を取り $U$ をアフィンとする。この射もアフィンである。対角を引き戻してから $U$ との積を射影すればよい。$S_N$ 上の対象を $U$ に持ち上げられるエタール被覆を取り、$S$ 上のエタール近傍に延長する。標準エタール表示を局所で持ち上げればよい。有限個のアフィン近傍の $I$ 進完備化と $S\setminus V(I)$ で fpqc 被覆が得られる。完備化は平坦で閉部分を覆い、開部分ではブローアップは同型である。充満忠実性を平坦な重なりに使い、[fpqc 降下](https://stacks.math.columbia.edu/tag/0GRH)を行えばよいので、以下は $A$ が完備で $S_N$ 上の持ち上げを選べた場合を扱う。

$Z$ 上の対象でアトラスを引き戻した滑らかなアフィン射の切断を、指定同型により $Z_N$ で得る。$Z_j$ から $Z_{j+1}$ への延長では、局所切断の差は
$$
  \mathcal O_Z(j)/\mathcal O_Z(j+1)
$$
と相対接束とのテンソルに値を取る。この商は $Z_1$ 上の加群であり、そこでの接束はアフィン $S_1$ 上のベクトル束の引き戻し。従ってそのテンソルの $H^1$ は (1) と有限自由加群の直和因子への分解から零になる。切断を全ての $j\ge N$ へ整合的に延長できる。

[射影的な場合の存在定理](https://stacks.math.columbia.edu/tag/0885) により切断は $Z$ 上の切断を与える。詳しくは、有限表示アフィン射の代数を有限個の負の捻りの直和で生成し、関係イデアルも有限個の捻りで生成する。形式的な切断の各生成元の値を連接層間の射の充満忠実性で戻すと、各関係の零性もその忠実性で戻る。これで $Z$ と $S_N$ で $Z_N$ 上一致する $U$ への射が得られ、先の環の式で $S$ 上に貼れる。元の指定同型を使った切断なので、得られる対象と同型も (2) の右辺で与えたものを回復する。

**V の役割。** $S$ を被約とし、$S$ 上で三問の一つの入力を固定する。$b$ 段戻した後の解のスタックを $S$ 上に作り、その有限型スキームの滑らかなアトラスを $P$ とする。V より、任意の付値環からの入力は支配拡大後に $P$ に持ち上がる。滑らかな全射を通すには、さらに厳密 Hensel 化等で持ち上げればよい。

稠密開集合上で $P\to S$ を平坦にし、[平坦化定理](https://stacks.math.columbia.edu/tag/081R) でその開集合を変えないブローアップ $Z\to S$ を取る。狭義変換は平坦有限表示で、しかも $Z$ 上全射である。実際 $Z$ の各点に対し、その点を中心とし一般点が稠密開集合に入る付値環を取れる。V で持ち上げた射は一般点で狭義変換を通り、付値環が整域なので全体で通る。従って $Z$ 上で fppf 局所に解がある。この議論では離散付値環と体だけでも十分である。閉点の上の非空性を示すには、その点を通り稠密開集合と交わる曲線を取り正規化する。孤立点では体を使う。平坦有限表示の像は開で、有限型の $Z$ の全閉点を含むから全射となる。逆にこの被覆から任意の付値環へ戻すときは、中心の中に全体が入る場合もあるため、まず**全ての有限型被約入力**に同じ議論を適用し、付値環の像の閉包を基底に取る。そこで一般点を含む稠密開上のブローアップを使えば付値環の射が上がる。忠実平坦な被覆では閉点上の局所環で一般点上への生成化を取り、その整域商を支配する付値環へ移ればよい。

### 2.4　対象まで戻す順序と得られる長さ

[紙上証明済み・査読通過] **導出の後半。** 問2、問1、問0の順に、まず有限型アフィン $S$ 上の**一つの固定入力**が、十分前へ戻ればどの道でも解けることを示す。各問でその後、入力スタックの有限型アフィンの滑らかなアトラスを一入力に取る。この入力について得た長さを使うと、任意のスキーム上で局所的に解ける。

局所解を大域解にする追加段を $d_i$ と書く。問2は等号なので $d_2=0$。全入力で問2に $B_2$ 段あれば、問1の局所解は $d_1=B_2$ 段戻すと重なりで一致する。問1まで $B_1$ 段あれば問0では $d_0=B_1+B_2$ を使える。重なりに指定比較を取り、三重の重なりで一致させて降下するためである。問1の入力にある指定同型をここで使う。従って各問を終えるたびに、アトラスでの最大長に $d_i$ を加えた値を全入力での $B_i$ にできる。

固定入力に対しては次の再帰を用いる。

1. 被約な $S$ の問2では V と恒等切断の閉性により $b$ 段で十分。
2. 被約な $S$ の問1または0では、末尾 $b$ 段の各語について §2.3 の $Z$ 上で局所解を得る。さらに $d_i$ 段前ではこれが大域解になる。中心が空ならここまででよい。そうでなければ元の入力を $S_N$ に制限する。次元が真に小さいので帰納法で十分な長さ $a$ を得る。二つの解を $\max(b+d_i,a)$ 段前にそろえ、さらに $d_i$ 段戻す。すると $Z_N$ 上で問1なら比較が一致し、問0なら同じ観測を保つ同型が得られる。(2) を解の空間に使う。これは当該入力による $p_i$ の引き戻しであり、アフィンの $S$ 上で有限型、対角はアフィンである。末尾語は有限通りなので最大を取れる。
3. $S$ が被約でないときは、冪零根基の冪による各層を順に戻す。各平方零段で §2.2 の $c$ と $d_i$ を加えればよい。先に得た解そのものを大域的に保つ必要はなく、局所でそれを延長し、入力に対する解として降下する。

被約で次元零のときに稠密開は全体である。従ってこの再帰は停止し、$\max_i B_i$ が U の長さになる。V と T の一方だけで済ませる二説が §2.1 で失敗した理由は、この再帰では稠密開からの貼り合わせと、中心の厚みを上げる操作とが別に現れるためである。

### 2.5　独立反証の範囲

[有限計算で支持された予想] 検査長の存在について反例は得られなかった。長さの数値と実際の解の有無は別に計算した。最長は下表の範囲での値。有限長の試験による結果と一般の導出を区別する。

| 入力 | 比較したもの | 結果 |
|---|---|---|
| 一変数の切断環、標数2、82頂点 | 可換四角形95,784件で T と U。T を通る辺を全て合成 | U を通らない相異なる合成は長さ順に35,954、5,156、868、0。逆は1,696、0 |
| 正規化、904個の数値半群 | 8,136ループの最小長。問1の等化子を別に計算 | 最長9。問1を通っても問0に失敗する段が延べ3,019件 |
| 無限小群の分類スタック | 普遍自己同型を試す必要条件と、二つの三角形を埋める十分条件を62,320件で比較 | 一致。最長32 |
| 二変数のブローアップ、982イデアル | (1) の大域切断と一次コホモロジーを独立に検査 | 各々622件と726件で低次に失敗。必要な安定化開始次数はそれぞれ最大8 |

<details>
<summary>切断環、曲線、無限小群の計算と全出力</summary>

[有限計算で支持された予想] **切断環。** $p^*:k[s]/s^n\to k[t]/t^m$ で $s\mapsto h(t)$、$2\le m,n\le 5$ とする。二頂点 $(m,n,h),(M,N,H)$ の間で $h(f)=g(H)\bmod t^M$ を課す。係数を $\mathbb F_2$ に取る。V は唯一の点で成立。コードの C は U の一つの道での成否を表す。

問0には $u^m=0,\ h(u)=g(s)\bmod s^N$ を検査する。この範囲では $\mathbb F_4$ で足りる。$g=0$ では零、$h$ の一次項があれば逆代入でよい。先頭次数が2で $u$ の次数が1なら先頭係数は1、次数3は決まり、次数4だけ二次方程式になりうる。$u$ の次数が2なら先頭係数1で足りる。$h$ の先頭次数が3なら $u$ の先頭係数1と次の一次方程式で足り、4なら先頭係数1だけでよい。問1は $f(t)-f(v)$ が $(H(t)-H(v),t^M,v^M)$ に属するかの検査。問2は自動である。

相対表示の原点で関係 $r=s-h(t),q=t^m$ を取り、$n\operatorname{ord}(h)=m$ のとき $q$ を省く。これは $s^n=0$ の下で $h(t)^n$ が既に $t^m$ の単元倍となるためである。微分は $r\mapsto-h'(0)dt,\ q\mapsto0$。四角形の作用は
$$
 r\longmapsto g'(0)r_z+[t^M](g(H)-h(f))q_z,\quad
 q\longmapsto[t^M]f^m q_z,\quad dt\longmapsto f'(0)dt .
$$
微分の核と余核で零かを判定する。C と T の各々は前後に道を足しても成功を保つので、失敗した合成だけ残せばよい。

**単項曲線。** 2から23までの整数から冗長でない2個または3個を取り最大公約数を1とする。更新は $r=2,\ldots,10$ 乗。指数 $e=r^B$ に対し問0は半群所属、問1は $t^e-u^e$ が生成元 $a$ の $t^a-u^a$ で生成するイデアルに属すること。後者は次数 $e$ の単項式を並べ、指数差 $a$ のものを結んで $0$ と $e$ が連結かを調べる。例えば $\langle3,4\rangle$ では $0\to4\to1\to5$ と動けても5は半群に属さない。

**無限小群。** 標数 $\ell>0$、$F$ を加法群の $\ell$ 乗写像とし、$A_m=\ker F^m$ と置く。$BA_m\to BA_n$ は $F^d$、更新は両側で $F^r$。$1\le m,n\le32,\ \max(0,m-n)\le d\le m,\ 1\le r\le5$。V では根の添加で torsor を自明化する。T は群の相対接のシフトで計算でき、各変数と関係式が $\ell^r$ 乗になる。$j=rB$ として問2には $j\ge d$ が必要。問1で自明な束の間の普遍同型を使うと、$k[y]/y^{\ell^n}$ で $z^{\ell^d}=y^{\ell^j},\ z^{\ell^m}=0$ が必要。従って $j\ge n$ または $j\ge d,\ j-d+m\ge n$ を要する。両問の条件があれば $F^{j-d}:A_n\to A_m$ で全 torsor に R が成立する。計算では三角形を満たす指数を別に探索した。

```python
from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations, product
from math import gcd

cache = lru_cache(maxsize=None)


# 1. Truncated local schemes over F_2. Integer bits = polynomial coefficients.
def order(poly):
    return (poly & -poly).bit_length() - 1 if poly else 10**6


def multiply(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


@cache
def compose(a, b, n):
    r = 0
    for i in reversed(range(a.bit_length())):
        r = (multiply(r, b) ^ ((a >> i) & 1)) & ((1 << n) - 1)
    return r


@cache
def maps(source, target):
    # Images of t from k[t]/t^source in k[u]/u^target.
    return tuple(range(0, 1 << target, 1 << ((target + source - 1) // source)))


def row_reduce(v, pivots):
    while v and (v.bit_length() - 1) in pivots:
        v ^= pivots[v.bit_length() - 1]
    return v


@cache
def equalizer(m, h):
    # Membership f(t)-f(u) in (h(t)-h(u)) modulo t^m, u^m.
    difference = [0] + [(1 << (m * i)) ^ (1 << i) for i in range(1, m)]
    pivots = {}
    for i, j in product(range(m), repeat=2):
        v = 0
        for e in range(1, m):
            if (h >> e) & 1:
                if i + e < m:
                    v ^= 1 << (m * (i + e) + j)
                if j + e < m:
                    v ^= 1 << (m * i + j + e)
        v = row_reduce(v, pivots)
        if v:
            pivots[v.bit_length() - 1] = v
    good = set()
    for f in range(0, 1 << m, 2):
        v = 0
        for e in range(1, m):
            if (f >> e) & 1:
                v ^= difference[e]
        if not row_reduce(v, pivots):
            good.add(f)
    return frozenset(good)


# F4 = F2[w]/(w^2+w+1). Up to target length 5 all needed roots live in F4.
fourmul = tuple(tuple((p ^ (7 if p >= 4 else 0))
                      for p in (multiply(i,j) for j in range(4)))
                for i in range(4))


@cache
def possible_sections(m, h, n):
    assert n <= 5
    l = (n + m - 1) // m
    answers = set()
    for tail in product(range(4), repeat=n-l):
        u = (0,) * l + tail
        value = [0] * n
        for i in reversed(range(h.bit_length())):
            nxt = [0] * n
            nxt[0] = (h >> i) & 1
            for j, a in enumerate(value):
                if a:
                    for k in range(l, n-j):
                        nxt[j+k] ^= fourmul[a][u[k]]
            value = nxt
        if max(value) < 2:
            answers.add(sum(t << i for i, t in enumerate(value)))
    return frozenset(answers)


def conclusion(a, z, f, g):
    m, _, h = a
    M, N, H = z
    return (g in possible_sections(m, h, N) and f in equalizer(M, H))


def tangent(a, z, f, g):
    m, n, h = a
    M, N, H = z
    rel_a = order(h)*n > m
    rel_z = order(H)*N > M
    no_linear_a = not (h & 2)
    no_linear_z = not (H & 2)
    # coker of differential in relative cotangent complex (degree 0)
    if no_linear_a and no_linear_z and f & 2:
        return False
    # kernel in degree -1, evaluated on available basis vectors
    if no_linear_a:
        if g & 2:
            assert no_linear_z
            return False
        if rel_z and ((compose(g,H,M+1) ^ compose(h,f,M+1)) >> M):
            return False
    if rel_a and rel_z and m * order(f) == M:
        return False
    return True


def extend_bad(bad, predicate):
    successors = defaultdict(list)
    for a,z,f,g in bad:
        successors[a].append((z,f,g))
    current = bad
    counts = [len(current)]
    while current:
        following = set()
        for a,z,f,g in current:
            for w,u,v in successors[z]:
                F = compose(f,u,w[0])
                G = compose(g,v,w[1])
                if not predicate(a,w,F,G):
                    following.add((a,w,F,G))
        assert following.issubset(current)
        if following == current:
            raise AssertionError(('persistent obstruction',min(following)))
        current = following
        counts.append(len(current))
    return counts


def truncated(length):
    vertices = [(m,n,h) for m,n in product(range(2,length+1),repeat=2)
                for h in maps(n,m)]
    bad_t, bad_c = set(), set()
    counts = [0]*4
    for a,z in product(vertices,repeat=2):
        m,n,h = a
        M,N,H = z
        for f,g in product(maps(m,M),maps(n,N)):
            if compose(h,f,M) != compose(g,H,M):
                continue
            t = tangent(a,z,f,g)
            c = conclusion(a,z,f,g)
            counts[2*t+c] += 1
            if t and not c:
                bad_c.add((a,z,f,g))
            if c and not t:
                bad_t.add((a,z,f,g))
    print('Truncated schemes, maximal length',length)
    print('vertices',len(vertices),'commutative squares',sum(counts))
    print('counts (neither, C only, T only, both)',counts)
    print('T edges => bad C distinct composites by length',extend_bad(bad_c,conclusion))
    print('C edges => bad T distinct composites by length',extend_bad(bad_t,tangent))
    smallest = min((a,f,g) for a,z,f,g in bad_t if a==z)
    print('first C-only loop, polynomial bit masks',smallest)
    v = (4,3,4)
    assert (v,v,4,0) in bad_t
    for n in range(2,length+1):
        z = (n,2,0)
        assert 0 in equalizer(n,0)
        assert equalizer(n,0) == {0}
    print()


# 2. Normalization of reduced monomial curves with semigroup S.
def in_semigroup(gens, bound):
    reachable = [True] + [False]*bound
    for a in range(1,bound+1):
        reachable[a] = any(a>=g and reachable[a-g] for g in gens)
    return reachable


def equalizer_curve(gens,n):
    # Degree-n homogeneous binomial membership via graph connectivity.
    q = deque([0])
    reached = {0}
    while q:
        t = q.popleft()
        if t == n:
            return True
        for a in gens:
            for x in (t-a,t+a):
                if 0<=x<=n and x not in reached:
                    q.append(x)
                    reached.add(x)
    return False


def curves():
    number = loops = equality_without_section = 0
    worst = (0,None)
    first_gap = None
    for size in (2,3):
        for gens in combinations(range(2,24),size):
            if gcd(*gens)!=1:
                continue
            if any(in_semigroup(gens[:i],g)[g] for i,g in enumerate(gens) if i):
                continue
            number += 1
            table = in_semigroup(gens,600)
            assert all(table[-max(gens):])
            for r in range(2,11):
                loops += 1
                n = r
                B = 1
                while n<len(table) and not table[n]:
                    if equalizer_curve(gens,n):
                        equality_without_section += 1
                        if first_gap is None:
                            first_gap = (gens,r,B,n)
                    n *= r
                    B += 1
                assert equalizer_curve(gens,n)
                if B>worst[0]:
                    worst = (B,(gens,r,n))
    print('Reduced monomial curves',number,'loops',loops)
    print('longest minimal B (B, (generators, r, r^B))',worst)
    print('C1 without C0 (loop, length) pairs',equality_without_section)
    print('first gap (generators, r, B, r^B)',first_gap)
    print()


# 3. Infinitesimal stabilizers. X=B alpha_(p^m), Y=B alpha_(p^n).
# p=F^d or zero (d=m). Both transitions are F^r. Symbolic exponents.
def alpha():
    loops = 0
    worst = (0,None)
    failures = [0,0,0]
    for m,n in product(range(1,33),repeat=2):
        for d in range(max(0,m-n),m+1):
            for r in range(1,6):
                loops += 1
                B = 1
                while True:
                    j = r*B
                    faithful = j>=d
                    lift_trivial_iso = (j>=n or (j>=d and j-d+m>=n))
                    # A joint homomorphism F^a certifies all torsors.
                    candidates = [a for a in range(max(m,n)+1)
                                  if a+m>=n and
                                  min(m,a+d)==min(m,j) and
                                  min(n,a+d)==min(n,j)]
                    assert bool(candidates)==(faithful and lift_trivial_iso)
                    if candidates:
                        break
                    if not faithful and not lift_trivial_iso:
                        failures[0] += 1
                    elif not faithful:
                        failures[1] += 1
                    else:
                        failures[2] += 1
                    B += 1
                if B>worst[0]:
                    worst = (B,(m,n,d,r))
    print('Infinitesimal classifying stacks, loops',loops)
    print('longest minimal B (B, (m,n,d,r))',worst)
    print('obstructions at shorter lengths (both, C2 alone, C1 test alone)',failures)
    print()


if __name__=='__main__':
    truncated(4)
    truncated(5)
    curves()
    alpha()
```

```text
Truncated schemes, maximal length 4
vertices 32 commutative squares 7576
counts (neither, C only, T only, both) [2737, 153, 1538, 3148]
T edges => bad C distinct composites by length [1538, 202, 0]
C edges => bad T distinct composites by length [153, 0]
first C-only loop, polynomial bit masks ((4, 3, 4), 0, 4)

Truncated schemes, maximal length 5
vertices 82 commutative squares 95784
counts (neither, C only, T only, both) [25158, 1696, 35954, 32976]
T edges => bad C distinct composites by length [35954, 5156, 868, 0]
C edges => bad T distinct composites by length [1696, 0]
first C-only loop, polynomial bit masks ((4, 3, 4), 0, 4)

Reduced monomial curves 904 loops 8136
longest minimal B (B, (generators, r, r^B)) (9, ((15, 22), 2, 512))
C1 without C0 (loop, length) pairs 3019
first gap (generators, r, B, r^B) ((3, 4), 5, 1, 5)

Infinitesimal classifying stacks, loops 62320
longest minimal B (B, (m,n,d,r)) (32, (1, 32, 1, 1))
obstructions at shorter lengths (both, C2 alone, C1 test alone) [238830, 62090, 116015]

```

</details>

<details>
<summary>二つのアフィン開から (1) を検算する</summary>

[有限計算で支持された予想] $I=(x^a y^{d-a}:a\in S)$、$0,d\in S\subseteq\{0,\ldots,d\}$、$\gcd(S)=1$、$2\le d\le10$。両端の生成元に対応する二開でブローアップを覆える（各生成元の $d$ 乗は両端の積）。重なりでは $t=x/y$ の全整数乗を使える。$D=jd+L$、$L\ge0$ とし、$y^D t^a$ で指数を読む。$\mathcal O_Z(j)$ の二開での指数は
$$
 [0,L]+\langle S\rangle,\qquad D-[0,L]-\langle d-S\rangle .
$$
大域切断は交わり、$H^1$ は和集合の補集合で数える。$I^j$ は $S$ の $j$ 個の和に $[0,L]$ を加える。$L\ge d-1$ では両端だけで足りる。法 $d$ の各最小代表は高々 $d-1$ 個の和で、値も $(d-1)^2$ 以下。よって $j\ge2d$ で和集合に抜けはなく、交わりの $a\le D/2$ の側は最小代表に $d$ を加えても $d-1+\lfloor D/(2d)\rfloor\le j$ 個で足りる。逆側も同じなのでこの範囲で打ち切れる。

```python
"""Exact Cech checks on homogeneous monomial blowups, Python standard library."""
from math import gcd


def bitset(values):
    r = 0
    for v in values:
        r |= 1 << v
    return r


def reachable(gens, bound):
    s = 1
    for a in gens:
        if not a:
            continue
        k = a
        while k <= bound:
            s |= s << k
            k *= 2
        s &= (1 << (bound + 1)) - 1
    return s


def reflect(bits, width):
    return int(format(bits, '0%db' % width)[::-1],2)


def check(S):
    d = max(S)
    bound = 3*d*d+2*d
    conductor_bound = (d-1)**2
    A = reachable(S,bound)
    B = reachable([d-a for a in S],bound)
    for side in (A,B):
        assert (side >> conductor_bound) == (1 << (bound-conductor_bound+1))-1
    powers = 1
    failures = [[],[]]
    for j in range(2*d+1):
        left = A
        right = B
        J = powers
        bad = [0,0]
        for L in range(d-1):
            D = j*d+L
            # Cech degree D: global sections and ideal membership on [0,D].
            mask = (1 << (D+1))-1
            global_sections = (left & mask) & reflect(right & mask,D+1)
            assert not J & ~global_sections
            bad[0] += (global_sections ^ J).bit_count()
            # For Cech H1 inspect [min(0,D-C), max(D,C)], C a conductor bound.
            C = conductor_bound
            extra = max(0,C-D)
            width = D+2*extra+1
            union = ((left << extra) & ((1<<width)-1)) | reflect(
                (right << extra) & ((1<<width)-1), width)
            bad[1] += width - union.bit_count()
            left |= left << 1
            right |= right << 1
            J |= J << 1
        for i in range(2):
            if bad[i]:
                failures[i].append((j,bad[i]))
        nxt = 0
        for a in S:
            nxt |= powers << a
        powers = nxt
    assert all(not row or row[-1][0] < 2*d for row in failures)
    return failures


if __name__=='__main__':
    n = 0
    totals = [0,0]
    worst = [(0,None),(0,None)]
    counts = [0,0]
    for d in range(2,11):
        for mask in range(1 << (d-1)):
            S = (0,) + tuple(i for i in range(1,d) if mask & (1 << (i-1))) + (d,)
            if gcd(*S)!=1:
                continue
            n += 1
            failures = check(S)
            for i,row in enumerate(failures):
                if row:
                    counts[i] += 1
                    totals[i] += len(row)
                    if row[-1][0]+1 > worst[i][0]:
                        worst[i] = (row[-1][0]+1,S)
    print('Blowups, homogeneous monomial ideals',n)
    print('ideals with defects (H0 vs ideal, H1 nonzero)',counts)
    print('defective (ideal, j) pairs',totals)
    print('largest stabilization thresholds (j0, S)',worst)
    print('first example of each defect',check((0,1,3,4)),check((0,2,3)))
```

```text
Blowups, homogeneous monomial ideals 982
ideals with defects (H0 vs ideal, H1 nonzero) [622, 726]
defective (ideal, j) pairs [1163, 1089]
largest stabilization thresholds (j0, S) [(8, (0, 1, 9, 10)), (8, (0, 1, 10))]
first example of each defect [[(1, 1)], []] [[], [(0, 1)]]
```

</details>

<a id="histories"></a>

## 3　同じ判定が二つの問題で何を保証するか

[紙上証明済み・査読通過] **履歴での意味。** 無限に延びる道だけを残す。各無限路 $\alpha$ について $X$ の整合列（各版の対象、隣接版での接続同型、それらを保つ同型の列）のスタックを $L_X(\alpha)$ と書く。$Y$ も同様。§2 の条件は次とも同値である。

$$
  L_X(\alpha)\longrightarrow L_Y(\alpha)
  \quad\text{が全ての $\alpha$ で同値。}
  \tag{3}
$$

**R から。** R の長さで区切り、$Y$ の列の一区間後の対象に $h$ を適用する。接続には $X_w\simeq h p_z$ と次の区間の $p h\simeq Y$ を使う。二つの三角形の整合で $X$ に戻す合成も $Y$ に戻す合成も列の恒等と同型になる。中間の位置は右から制限して一意な同型を除き補える。

**逆。** 一本の列から有限型アフィン対角のスタックへの射・同型・同型間の等式は、ある有限段に降りる（[n1039][n39] §17.2 の近似）。各段までの対象と比較にアフィンアトラスを取り、接続同型も含めて対象・比較・合成可能な対の空間をアフィンに取る。逆極限では全段のアトラスを選ぶ積が fpqc 被覆になる。行先は有限表示なのでこの三つの空間上のデータと等式を有限段に戻せる。有限列は末尾の頂点と同値である。

(3) の準逆は三角恒等式を満たすように選ぶ。その準逆に最初の $X$ への射影を続けた射を、$Y$ のある有限段へ降ろす。$p$ を掛けたときの同型は $Y$ 側、その射に列の $p$ を前合成したときの同型と外周の式は $X$ 側で降ろす。段を共通に取るとその接頭語で R を得る。接頭語の被覆から有限部分被覆を取り、右への延長で最大長にそろえられる。ここでは列ごとに準逆を選び直せる。得られる対角は各有限語で残りの選択に先立って使える。元の有限グラフで無限に延長できない道にも適用するときは、頂点数だけ長さを加えれば、残りに閉路が含まれて、必要な接頭語が無限に延長できる。

### 3.1　A　何を個体の識別子として残せるか

[紙上証明済み・査読通過] 版ごとに、保存候補 $Y$ と、分裂・合流、再同定を含む実際の $X$ からの観測 $p$ を先に指定する。$Y$ には [n1039][n39] §8.10 の (G10),(G11) を実現する表があるとする。例えば各辺が同値の場合、またはスキームに §8.2 の判定を使える場合である。**この表で個体と比較を過不足なく追えるか**は (3) である。従って V と T で必要十分に判定できる。

実際に $X$ の表を作るには先に R の語 $u$、次に $Y$ の表の語 $v$ を置く。$X_{uv}$ を $q=q_v p_{\mathrm{end}(v)}$ と $j=h_u j_v$ で分解できる。$q$ と列の射影の合成は (3) と $Y$ の (G11) の合成だから同値。これで共通長は両方の長さの和以下である。逆に指定観測と整合する復元なら (3) が必要になる。これが [第13章 問題13.10](../../docs/aat/algebraic_geometric_theory/part_4/chapter_13_fragments_and_globalization.md) の対象と比較の相対有限決定への帰結である。周期だけから任意の $X$ に適した $p$ を見つける問題は残る。

### 3.2　B　共通拡張で余分な選択を残さずに済むか

[紙上証明済み・査読通過] **保持するものと射を固定する。** [付録E §E.5][E] の向きで二理論から共通拡張に解釈を置く。二理論の構文は任意とする。観測の型と式を両側に解釈し、どの観測の間に比較を要求するかを指定する。対応する sort の間の同型、指定した操作・部分定義域・関係との可換性、および要求する比較どうしの式を含める。新しい対応に必要なら補助 sort と関係も宣言する。個々の業務のオブジェクトへの割当ては指定しない。

二理論の直和にこの宣言を自由に加えた理論を $P$ とする。同型には往復の操作と両逆の Law を置く。対応する関係・定義域は両向きの含意で保存する。拡張間の射は両解釈とこれらの指定データを保つ理論解釈、同じ翻訳は導出可能な同値で同一視する。このとき $P$ は始対象である。任意の拡張で両側の解釈と指定項を代入すれば解釈が得られ、全ての原始記号の翻訳が決まる。比較に可逆な項による変更も許すなら、射に各指定解釈との同定も付ける。生成元の同定を与える成分が項全体での同定を決めるので、この始対象からの射の亜群は可縮である。これは追加できる語彙や Law をあらかじめ有限列挙する最小性ではない。

この構文上の性質だけでは、指定していた端点も変更も持ち上がらないことがある。次を別に入力する。

* 保持する両端点、観測、変更、比較の意味条件を [第8章 定義8.1][H] と同様に生成規則の像から独立に定める。対象と一段変更の二つの亜群を同定付きの端点写像とともに使う。費用は意味側の一段変更の同型不変関数とし、解釈が費用を保存することを課す。各費用を計算する欄も観測に含める。
* $P$ の実現と一段変更からこの意味側への評価関手をそれぞれ $p$ とする。各版の実現方式は §1.1 の表示を持ち、制限が評価と端点写像に可換とする。個々の追加語彙を持つ他の拡張へも、指定データの解釈に沿う制限がこれらの写像を保つことを求める。語彙が時間とともに制限される場合はこの指定を各辺と可換に取り、$P$ の各辺への代入を与える。

(3) を二つとも満たすことは、**自由に生成した最小拡張そのもの**で全履歴の端点と一段変更・比較を回復できるために必要十分である。同値を端点で2引き戻しすれば、指定した端点の上でも、任意の有限本をつないだ経路でも成立する。費用を各段で保存するから総和、下限および最適経路の亜群まで保つ。従って V と T は、この $P$ が損失のない拡張の中でも始対象になる十分条件を与える。

**二種類の失敗。** 意味側の対象が $P$ に一つも持ち上がらなければ、どの追加拡張からも $P$ に制限できるためその対象は欠ける。一方、$P$ で余分な選択が残るときは、さらに Law を課すことで一つを選べる場合がある。例えば一つの端点対に二つの異なる定数のいずれかを指定する場合、片方を明記した各拡張はその対を一意に持ち上げる。両方の拡張への射を持つ損失のない拡張は存在しない。もしあれば、二つの持ち上げは同じ端点上で比較できるが、指定した定数が相異なるので比較できない。このように、一般の追加 Law を伴うあらゆる最小拡張の存在判定は別の問いである。また、無限の整合列を有限の構文式と同一視していない。

### 3.3　どの復元方式を採用できるか

[紙上証明済み・査読通過] **固定する判断。** 係数を記号のまま扱う校正ソフトウェアを想定する。二系統の機器の読出しと補正を別々に管理してきた。機器別の校正を一つのサービスにまとめたり、再び分割したりする。ドライバは個々の係数と補正の記録を、配布側は公開する係数と適用先を持つ。丸めの前に式を最適化し、自動微分や複数変数の打切り計算にも使う。従って数値を一組ずつ代入してから別々に補正を探す方法だけでは不足する。分岐も表も使えるが、比較を含め、係数の代入で同じ結果を与えるという仕様である。

保管する公開データ、一段変更と料金、個体や変更を同じとする規則を先に固定する。更新表の採用時に、次の二案を比較する。

* 公開データだけを版間のキーにし、元の実現、変更、指定された変更間の比較まで一つの有限窓で復元する。両体系の接続には §3.2 の自由な仕様を使う。
* 個別の対応を記録する台帳も残す。公開データだけでは決まらないときは、台帳の追加情報を用いて照合する。どの経路にも記録保管・読出しは必要であり、この案ではさらに対応の書込み・照合・保管が要る。

**採用条件は、登録する有限な更新表の全運用で前者が完全かどうか**である。料金の例はロールアウト一回につき一件、対象機器への書込み一本につき一件を加算する。変更に伴う適用先と書込み本数を観測に含める。同じ仕様を満たすもののうち、追加の対応記録を必要としないものを優先する。台帳にも書込み一件ごとの費用がかかる。実行時間や総費用の優劣まで仮定しない。個別の対応を持たせる案でも、そもそも表現できない端点の欠落は解消しない。

**数式で試す一例。** 入力の尺度の二乗 $s$ と三乗 $t$ を係数として扱う。公開側の Law は $t^2=s^3$。尺度そのものは引数にない。内部では校正表の基準点をずらすとオフセット $y$ が $y+sg$ となり、ずらした量 $g$ を比較に残す。$s=0$ で全ての移動が自己同型になる。一台の読取りと二台に分けた読取りでそれぞれ一欄と二欄を使う。外部に見せるのは機器群の識別子、$s,t$ と配布対象である。版間でこの公開情報は不変とする。

内部の旧欄を読むときは、二入力からの和 $M=(1,1)$ と、一入力からの複製 $M=(1,1)^{\mathsf T}$ を使う。いずれも $y,g$ に $tM$ を作用させる。二つの配布先を一つの論理群にまとめる場合にも、実際に書き込む宛先一覧は保持する。例えば一段変更として同じ $s,t$ 上での再校正を取り、前後の欄とこの一覧を持ち、比較は前後それぞれで行う。配布先二台を一回で変更すれば料金は3、別々なら4である。公開側の一段変更では補正の書き方を問わず、二つの内部端点のいずれにも同じ公開側の端点を指定する。自由な接続では、公開する欄の同定だけを加える。従ってこの例の $p$ は、対象については上記の商から公開欄を読む射、変更では二端点についてのその積と一覧の恒等である。

V は一段で通る。問0には零を選べる。$s\ne0$ の付値環では $t/s$ が整であり、問1で $g=(t/s)M(y'-y)$ と取れる。$s=0$ なら $t=0$。問2も通る。相対接複体は各欄で $[k\xrightarrow{s}k]$（次数 $-1,0$）。$s\ne0$ なら両群は零で、原点では作用する行列が零なので T も通る。

それでも**一段では台帳を外せない**。$k[t]/t^2$ に $s=0$ として代入し、差に単位ベクトルを取ると、$s g=t M(y'-y)$ は解けない。二段なら $t^2=s^3$ により、二つの行列の積を $M'$ として $g=s^2 M'(y'-y)$ が使える。元の自己同型も消える。実際、零切断との比較をこの式で取ると、$y$ を $sg$ だけずらした際の差は $s^3M'g$ で、元の比較を二回戻したものに一致する。これが R の自然性を与える。変更も同じ二段でよい。機器二台、一版、二版で既に差が見える。三乗係数を使わず、各版で単に和と複製を行う方式では、標数零で原点での往復が二倍のためどの長さでも通らない。

**一般の採用保証との違い。** 個々の表で二段と分かるのは上の式による。一般の登録規則で、版にまたがる対象と変更のそれぞれに V と T の証明が付いていれば、これらを合成する全運用に同じ有限長が存在し、自由な仕様への追加の対応指定を省けるというのが §2 の数学的な保証である。一例で使った基準点、割り算、作用の可換性、配布前後の独立性を一般には課さない。V は平坦化した被覆、T は有限個の表示での線形写像で検証できる。§2.4 から得た長さが実際の保持期限に入るか、復元コードが資源制約を満たすかは別に確認する。有限長の存在だけで例えば二版しか保管できない製品を承認することはできない。

### 3.4　何が既知の結果を越えるか

[紙上証明済み・査読通過] §2 の二つの別々の試みは §2.1 で反例を持つ。付値環での延長だけから全ての Law を復元することはできず、任意の精度の微小な試験を一つずつ解いても共通長に移れない。前者に不足するのが関係の一次の像、後者に不足するのが一般点と特殊点を一つの環の中で比較する情報である。二つを合わせた後にも、付値環上の解の非一意性と、無限に多くの厚みが残る。§§2.2–2.4 は比較の一致を先に確定してからブローアップで有限の厚みへ戻す。この順序により両方を処理した。

| 近い結果 | 使えること | 今回の差 |
|---|---|---|
| [G-143][143] §§22–24、(29.2) | 固定長の局所環の上での比較、有限段の逆極限、一部の加法群商。形式級数の換算では別の一様性が要る | 観測を指定したときに、全ての厚みと全ての版に共通の長さを取るための条件。固定した係数換算での形式解の存在は扱わない |
| [G-145][145] (148), (162)–(163) | 固定語彙で経路の比較の混合積を調べ、平坦な個体輸送を使う | 経路の各端点、各辺と比較を別の語彙上で生成できるかを、その前に調べる。輸送の平坦性は仮定しない |
| [G-146][146] (96) と [n1034][n34] §11 | 固定した検査が見逃す差、認証表での脱落 | 見逃しがない検査も、次にその検査が生き残ることを保証しない。§1 の二表の差は外部の不合格を配った後に生じる。C の一般分類には数えない |
| [n1039][n39] N1、変形理論、平坦化と射影的な存在定理 | 有限表示への近似、平方零の障害、一つの射の局所的改善と形式的切断の実現 | いずれも異なる版の制限が、指定した比較を含めて、有限段後に共通の射を経由するという判定をそのまま与えない |

既存の近似・降下定理は導出に使った。一般の pro 対象の同型判定、付値環による被覆、形式的貼り合わせに関する文献を網羅した優先権の主張はしない。

<details>
<summary>校正例の係数代入を全列挙する</summary>

[有限計算で支持された予想] 体、一方向と二方向の平方零拡大で $t^2=s^3$ を満たす組を取り、各行に（総数、一段で問1または2が失敗した数）を出す。問1は単位ベクトル、問2は $s$ の核全体を使う。二段では積行列の係数を掛ける前の $t^2$ で既に両方が通る。

```python
from itertools import product

# a+b*e mod e^2 and a+b*e+c*f mod (e,f)^2
for p in (2,3,5,7):
    counts=[]
    for n in (1,2,3):
        A=list(product(range(p),repeat=n))
        Z=A[0]
        def mul(x,y):
            return (x[0]*y[0]%p,)+tuple((x[0]*v+y[0]*u)%p for u,v in zip(x[1:],y[1:]))
        pairs=miss=0
        for s in A:
            I={mul(s,x) for x in A}
            K=[x for x in A if mul(s,x)==Z]
            for t in A:
                if mul(t,t)!=mul(mul(s,s),s):
                    continue
                pairs+=1
                # Test entry 1 of both matrices, acting on the universal difference.
                first=t in I and all(mul(t,x)==Z for x in K)
                miss+=not first
                assert mul(t,t) in I and all(mul(mul(t,t),x)==Z for x in K)
        counts.append((pairs,miss))
    print(p,counts)
```

```text
2 [(2, 0), (6, 1), (20, 9)]
3 [(3, 0), (15, 2), (99, 56)]
5 [(5, 0), (45, 4), (725, 504)]
7 [(7, 0), (91, 6), (2695, 2064)]
```

</details>

<details>
<summary>独立査読での別解法と、厚みが足りない場合に実際に貼れない二例</summary>

[反証済み no-go] (2) で $N=1$ に固定することはできない。

* $S=\mathbb A^2$、$I=(y^4,xy^3,x^3y,x^4)$ で $W=\mathbb A^1$ とする。$x^2y^2$ は $I\mathcal O_Z$ に入り、$I$ には入らない。$Z$ 上でこの関数、$S_1$ 上で零を指定すると、$Z_1$ 上で一致するが $S$ には貼れない。原点の外で関数が決まってしまう。
* $I=(y^4,xy^3,x^4)$ では、$W=B\mathbb G_a$ を取る。二開の重なりで $y^4t^{-1}=y^5/x$ は $I\mathcal O_Z$ の一次 Čech 類を与える。指数 $-1$ は一方の開では負で、他方でも $5\notin\langle3,4\rangle$。これで貼った torsor の $Z_1$ 上の指定自明化と、$S_1$ 上の自明 torsor は $S$ に貼れない。貼れたなら $S$ がアフィンなので自明で、$S_1$ の自明化のずれは $A\to A/I$ の全射性で補正できる。すると先の非零類が零になる。

[有限計算で支持された予想] どちらも $N=2$ から (1) が成り立つ。以下は査読1での別法をまとめた。切断環では $\mathbb F_{16}$ で持ち上げを探索し、普遍平方零拡大を剰余体係数に押し出して直接調べ、比較は $k[H]$ への所属で調べる。後者は $k[H]$ が自己入射的な切断多項式環で $k[t]/t^M$ への包含が $k[H]$ 線形に分裂することによる。曲線では各剰余類の最小代表と二項式の係数行列、ブローアップでは二つの半直線の端点を使う。無限小群では小例を加法多項式の係数の全探索でも調べる。末尾は校正の二変数での打切りである。

```python
from itertools import product
from functools import lru_cache
from collections import Counter,defaultdict

# Coefficients in F_16 repr. as elements of F2[b]/(b^4+b+1).
def mult(a,b):
    r=0
    for i in range(4):
        if b%2:r ^= a
        b//=2
        a=2*a ^ (19 if a>=8 else 0)
    return r

mul=tuple(tuple(mult(i,j) for j in range(16)) for i in range(16))
assert all(len(set(mul[i]))==16 for i in range(1,16))
def poly_mult(a,b,N):
    p=[0]*N
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:N-i]):
                p[i+j] ^= mul[x][y]
    return tuple(p)

cache=lru_cache(None)
@cache
def evaluate(u,h,N): # h(u)
    p=[0]*N
    power=(1,)+(0,)*(N-1)
    for c in h:
        if c:
            p=[x ^ mul[c][y] for x,y in zip(p,power)]
        power=poly_mult(power,u,N)
    return tuple(p)

def nil_maps(m,n,q=2): # generator of length m into length n
    e=(n-1)//m+1
    return ((0,)*e+t for t in product(range(q),repeat=n-e))

# Avoid enumerating the same F16 substitution powers for each h.
@cache
def all_section_images(m,N):
    hs=tuple(nil_maps(m,m))
    ans={h:set() for h in hs}
    for u in nil_maps(m,N,16):
        power=u
        partial={(0,):(0,)*N}
        for i in range(1,m):
            partial={w+(c,):(a if not c else tuple(x^y for x,y in zip(a,power)))
                     for w,a in partial.items() for c in (0,1)}
            power=poly_mult(power,u,N)
        assert not any(power)
        for h,val in partial.items():
            if max(val)<2: ans[h].add(val)
    return ans

# B=k[t]/t^M contains k[H] as a split submodule over k[H]
# because k[H] is a truncated polynomial algebra and is self-injective.
# Hence the equalizer of B => B tensor over k[H] B is k[H].
@cache
def equalizer(z):
    M,N,H=z
    return {evaluate(H,a,M) for a in nil_maps(N,N)}

@cache
def universal_lifts(a,z,f,g):
    m,n,h=a
    M,N,H=z
    # Universal test extension C = k[t,s]/(s^N,(s-H,t^M)*(s,t)).
    # Write s=H+q, tq=q^2=0 and t^(M+1)=H^N=0.
    # Is there a lift of f satisfying t^m=0 and h(t)=g(s)?
    L=M+int(not any(evaluate(H,(0,)*N+(1,),M+1)))
    for c1,c2 in product(range(2),repeat=2):
        lifted=f+(c2,)
        if (not any(evaluate(lifted,(0,)*m+(1,),L)) and
            h[1]*c1==g[1] and evaluate(lifted,h,L)==evaluate(H,g,L)):
            return True
    return False

def tangent(a,z,f,g):
    # First order deformations over the trivial base value.
    M,N,H=z
    if any(evaluate(v,f,2)[1] for v in nil_maps(M,2) if not any(evaluate(v,H,2))):
        return False
    return universal_lifts(a,z,f,g)

def check(length):
    V=[(m,n,h) for m in range(2,length+1) for n in range(2,length+1)
       for h in nil_maps(n,m)]
    labels={}
    for a,z in product(V,repeat=2):
        m,n,h=a; M,N,H=z
        for f,g in product(nil_maps(m,M),nil_maps(n,N)):
            if evaluate(f,h,M)!=evaluate(H,g,M):continue
            q0=g in all_section_images(m,N)[h]; q1=f in equalizer(z)
            labels[a,z,f,g]=(tangent(a,z,f,g),q0 and q1)
    print('length',length,len(V),len(labels),Counter(labels.values()))
    for tag in [(True,False),(False,True)]:
        start=defaultdict(list)
        bad={edge for edge in labels if labels[edge]==tag}
        for a,z,f,g in bad:start[a].append((z,f,g))
        cnt=[]
        while bad:
            cnt.append(len(bad))
            nxt=set()
            for a,z,f,g in bad:
                for w,u,v in start[z]:
                    e=(a,w,evaluate(u,f,w[0]),evaluate(v,g,w[1]))
                    if labels[e]==tag:nxt.add(e)
            assert len(nxt)<len(bad)
            bad=nxt
        print(tag,cnt+[0])
    a=(4,3,(0,0,1,0))
    print('sharp length',labels[a,a,(0,0,1,0),(0,0,0)])
for length in (4,5):check(length)
from heapq import heappop,heappush
from itertools import combinations, product
from collections import Counter
from math import gcd

# Apéry representatives by shortest paths modulo d.
def apery(gens,d):
    a=[10**9]*d
    a[0]=0
    q=[(0,0)]
    while q:
        dis,x=heappop(q)
        if dis!=a[x]:continue
        for g in gens:
            b=dis+g; y=b%d
            if b<a[y]:
                a[y]=b
                heappush(q,(b,y))
    return a

def curve_compare(gs,n):
    # Solve sum a_g(x)(x^g-1)=x^n-1, deg a_g<=n-g over the prime field.
    # The matrices are oriented incidence matrices, hence any field works.
    piv={}
    def redact(col):
        while col and col.bit_length() in piv:
            col ^= piv[col.bit_length()]
        return col
    for g in gs:
        for i in range(n-g+1):
            c=redact((1<<i)|(1<<(i+g)))
            if c:piv[c.bit_length()]=c
    return redact((1<<n)|1)==0

sets=loops=gaps=0
worst=(0,None)
for k in (2,3):
    for G in combinations(range(2,24),k):
        d=G[0]
        if gcd(*G)!=1 or any(apery(G[:i],d)[g%d]<=g for i,g in enumerate(G) if i):continue
        sets+=1
        ap=apery(G,d)
        for r in range(2,11):
            loops+=1
            j=1
            while r**j<ap[r**j%d]:
                gaps+=curve_compare(G,r**j)
                j+=1
            if j>worst[0]:worst=j,(G,r,r**j)
print('curves',sets,loops,gaps,worst)
assert (sets,loops,gaps,worst[0])==(904,8136,3019,9)

# Čech dimensions: along each residue class mod d, left has minimum A;
# right has maximum D-B. Count intersections and gaps of the two half lines.
def blowup(G,d):
    ap=apery(G,d)
    bp=apery([d-x for x in G],d)
    powers={0}
    bad=[[],[]]
    for j in range(2*d+2):
        h0=h1=0
        for L in range(d+1):
            D=j*d+L
            lo=[min(ap[(r-u)%d]+u for u in range(L+1)) for r in range(d)]
            hi=[D-min(bp[(D-r-u)%d]+u for u in range(L+1)) for r in range(d)]
            intdim=sum(max(0,(b-a)//d+1) for a,b in zip(lo,hi))
            h0+=intdim-len({x+u for x in powers for u in range(L+1)})
            h1+=sum(max(0,(a-b)//d-1) for a,b in zip(lo,hi))
        for t,val in enumerate((h0,h1)):
            if val:bad[t].append((j,val))
        powers={p+x for p in powers for x in G}
    return bad

count=0
badsets=[0,0];badpairs=[0,0];worst=[(0,None),(0,None)]
for d in range(2,11):
    for k in range(d):
        for S in combinations(range(1,d),k):
            G=(0,)+S+(d,)
            if gcd(*G)!=1:continue
            count+=1
            for t,row in enumerate(blowup(G,d)):
                if row:
                    badsets[t]+=1; badpairs[t]+=len(row)
                    if row[-1][0]+1>worst[t][0]:worst[t]=row[-1][0]+1,G
print('blowups',count,badsets,badpairs,worst)
assert count==982 and badsets==[622,726] and badpairs==[1163,1089] and [x[0] for x in worst]==[8,8]
print('blowup witness',blowup((0,1,3,4),4),blowup((0,2,3),3))
for G in [(0,1,3,4),(0,1,4)]:
    print(G,blowup(G,4))
    A=apery(G,4)
    B=apery([4-a for a in G],4)
    H0=[a for a in range(5) if a>=A[a%4] and 4-a>=B[(4-a)%4] and a not in G]
    H1=[a for a in range(4-max(B),max(A)+1) if a<A[a%4] and 4-a<B[(4-a)%4]]
    print('degree 4, j=1, H0 gaps',H0,'H1 gaps',H1)
    assert (H0,H1)==(([2],[]) if 3 in G else ([],[-1]))
    assert max((q[-1][0] for q in blowup(G,4) if q))==1
from itertools import product
from collections import Counter
from functools import lru_cache
cache=lru_cache(None)
# Frobenius on the basis t^e of F_p[t]/t^L.
# Test comparison lifting and faithfulness on all monomials.
@cache
def test(p,m,n,d,j):
    M,N=p**m,p**n
    kernel_vanishes=all(e*p**j>=M for e in range(1,M) if e*p**d>=M)
    targets={e*p**j for e in range(1,N) if e*p**j<N}
    lifts={e*p**d for e in range(1,N) if e*M>=N and e*p**d<N}
    return kernel_vanishes,targets<=lifts

def additive(p,m,n,d,j):
    # Enumerate all maps z=sum a_i*y^(p^i) and check their
    # restrictions in both directions using y^(p^n)=x^(p^m)=0.
    for coeffs in product(range(p),repeat=n):
        if any(c and i+m<n for i,c in enumerate(coeffs)):continue
        if all(tuple((coeffs[i-d] if d<=i<d+n else 0) for i in range(u))
               ==tuple(int(i==j) for i in range(u)) for u in (m,n)):
            return True
    return False
for p in (2,3,5):
    count=0
    for m,n in product(range(1,5),repeat=2):
        for d in range(max(0,m-n),m+1):
            for j in range(0,6):
                count+=1
                ok=all(test(p,m,n,d,j))
                assert ok==additive(p,m,n,d,j)==(j>=d+max(n-m,0))
    print('prime',p,'exponent cases',count)
# Exact closed thresholds give original global tally.
hist=Counter(); defect=Counter()
for m,n,r in product(range(1,33),range(1,33),range(1,6)):
    for d in range(max(0,m-n),m+1):
        q2=max(1,(d+r-1)//r)
        q1=max(1,(min(n,d+max(0,n-m))+r-1)//r)
        hist[max(q2,q1)]+=1
        defect['both']+=min(q2,q1)-1
        defect['q1']+=max(0,q1-q2)
        defect['q2']+=max(0,q2-q1)
print('all alpha',sum(hist.values()),max(hist),defect)
assert (sum(hist.values()),max(hist),defect['both'],defect['q2'],defect['q1'])==(62320,32,238830,62090,116015)

# Test calibration on all two-variable truncated coefficient rings up to
# total order two.  R=F_p[e,f]/(e,f)^d with d=2,3.  Examine every value
# of (s,t) and every element of the kernel.  One entry of M is 1.
for p,d in ((2,2),(3,2),(5,2),(2,3),(3,3)):
    mons=[(i,k-i) for k in range(d) for i in range(k+1)]
    indices={v:i for i,v in enumerate(mons)}
    terms=[[] for _ in mons]
    for i,(ix,iy) in enumerate(mons):
        for j,(jx,jy) in enumerate(mons):
            if (ix+jx,iy+jy) in indices:
                terms[indices[ix+jx,iy+jy]].append((i,j))
    R=list(product(range(p),repeat=len(mons)))
    zero=R[0]
    @cache
    def mul(s,t):
        return tuple(sum(s[i]*t[j] for i,j in xs)%p for xs in terms)
    pairs=first=autom=0
    for s in R:
        ss=mul(s,s)
        sss=mul(ss,s)
        ideal={mul(s,z) for z in R}
        ann={z for z in R if mul(s,z)==zero}
        for t in R:
            tt=mul(t,t)
            if tt!=sss:continue
            pairs+=1
            first+=t not in ideal
            autom+=any(mul(t,z)!=zero for z in ann)
            assert tt in ideal and all(mul(tt,z)==zero for z in ann)
            assert mul(ss,s)==tt
    print('calibration',p,d,'pairs',pairs,'bad at 1 (q1,q2)',first,autom,'bad at 2 (q1,q2)',0,0)
```

```text
length 4 32 7576 Counter({(True, True): 3148, (False, False): 2737, (True, False): 1538, (False, True): 153})
(True, False) [1538, 202, 0]
(False, True) [153, 0]
sharp length (False, True)
length 5 82 95784 Counter({(True, False): 35954, (True, True): 32976, (False, False): 25158, (False, True): 1696})
(True, False) [35954, 5156, 868, 0]
(False, True) [1696, 0]
sharp length (False, True)
curves 904 8136 3019 (9, ((15, 22), 2, 512))
blowups 982 [622, 726] [1163, 1089] [(8, (0, 1, 9, 10)), (8, (0, 1, 10))]
blowup witness [[(1, 1)], []] [[], [(0, 1)]]
(0, 1, 3, 4) [[(1, 1)], []]
degree 4, j=1, H0 gaps [2] H1 gaps []
(0, 1, 4) [[], [(0, 4), (1, 1)]]
degree 4, j=1, H0 gaps [] H1 gaps [-1]
prime 2 exponent cases 276
prime 3 exponent cases 276
prime 5 exponent cases 276
all alpha 62320 32 Counter({'both': 238830, 'q1': 116015, 'q2': 62090})
calibration 2 2 pairs 20 bad at 1 (q1,q2) 9 3 bad at 2 (q1,q2) 0 0
calibration 3 2 pairs 99 bad at 1 (q1,q2) 56 8 bad at 2 (q1,q2) 0 0
calibration 5 2 pairs 725 bad at 1 (q1,q2) 504 24 bad at 2 (q1,q2) 0 0
calibration 2 3 pairs 288 bad at 1 (q1,q2) 145 7 bad at 2 (q1,q2) 0 0
calibration 3 3 pairs 7047 bad at 1 (q1,q2) 4538 26 bad at 2 (q1,q2) 0 0
```

</details>


<a id="review2"></a>

### 3.5　第2回の判定

[紙上証明済み・査読通過] **確定した部分結果は §2 と (3) の相対判定、それを指定観測・全履歴に適用した場合の帰結である。** G-149 全体への波及とは分ける。

| 独立査読 | 中心を大予想とする判定 | 部分結果 | 根拠 |
|---|---|---|---|
| 1　厳密性 | No major findings | No major findings | 普遍的な平方零の厚み、(2)、比較の一致からの順序、$2B$ を点検。別法の計算は上記 |
| 2　新規性と波及 | Major finding | No major findings | A の相対有限決定が進む。B では全履歴に残らない端点がある。次数 $-1$ の検査の独立性にも再検討の余地 |
| 3　工学 | Major finding | No major findings | 校正例の二段は直接計算で決まる。一般の有限長の存在から、実際に登録する表の範囲に共通の保持期間までは出ていない |

[反証済み no-go] 査読2の例で $Y=\{0,1\}$、$X=\{0\}$、$p$ は包含とする。二点モデルで $c=0$ を固定し $d$ を観測するとき、共通仕様に $c=d$ を課す場合である。両側で定値0に戻し、変更は恒等だけにする。V・T・R は一段で成立し両方の整合列は一点だが、元の $d=1$ は持ち上がらない。従って、履歴だけを回復したことから問題E.1で指定した端点の回復を結論してはいけない。

[開予想] **第2回の照合。** 条件1–4 は相対判定の範囲で支持。条件5は A のみ、6は具体的な一括採否が不足し、7は中心の二件の差し戻し。GOAL §5 の固有要件1は有限表示とアフィン対角を持つ動的な A・B の範囲で、2は A の相対復元のみ、3は登録規則への適用が課題。横断照合は §3.4。第1回の精度別検査から、付値環と微小な変化を合わせた判定へ進んだ。

* **残す結果**　相対判定と (2) の貼り合わせ。V か T の一部を省く二説は §2.1 で棄却した。
* **退けた説明**　全履歴での同値だけで両理論の元の端点も保つという説明と、一例の直接計算だけで登録規則の採否まで決まるという説明。
* **次に判別する一問**　独立に指定した全端点と比較を固定して、有限の構文で書ける変更とその同一性を何段で保証できるか。同じ段数で版をまたぐ比較も戻せるか。

<a id="c3"></a>

## 4　履歴を読み戻す窓と、有限の変更規則で比較を作る窓

[紙上証明済み・査読通過] [第3回の事前予測](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8641#issuecomment-8254371751)では、端点が消える反例を受け、**全ての元の端点を評価先に残したまま**、実際に有限回で使える規則を調べる。検査の長さについては、各問の最大、三問を解く長さの和、いくら長くしても足りない、の三説を比べる。

**二方向の読み方。** §1.1 のまま各頂点から前後に無限に延長できるとする。孤立した初期版の影響を区別するためである。道の射を $F=X_w,G=Y_w$ とも書く。段数には零も許す。

* 右に延ばすときは §3 の全整合列を使う。途中まで同じでも、後で違う続きがあり得る。
* 左に延ばすときは、道 $\cdots\to v_2\to v_1\to v_0$ に沿い、$X_{v_0}(S)\to X_{v_1}(S)\to\cdots$ を使う。対象は有限の段番号とその段の対象の組。比較は双方を共通の有限段へ送って得た同型で、さらに有限段へ送って等しくなるものを同一視する。合成も共通の有限段で行う。これを $E_X(S)$ と書く。$E_Y(S)$ も同様である。ここには無限の構文式も、局所的にしか存在しない式を付け加える操作もない。

**判定。** 有限図式において、次の四条件は同値である。

1. ある長さで V と、相対接複体の**次数0と1だけ**の T が全ての道で通る。
2. 各問 $i=0,1,2$ にそれぞれ長さ $a_i$ があり、その長さの全ての道で、全ての入力に対して fppf 局所的に通る。
3. 全ての右への道で (3) が成り立つ。
4. 全ての左への道と全てのアフィン $S$ で、$E_X(S)\to E_Y(S)$ が同値である。

さらに、条件2が成り立つなら、**図式の大きさを問わず** R に次の長さが使える。どちらの行も、与えた非負整数に対してこれ以上短くできない例がある。

$$
 L=
 \begin{cases}
 a_1+a_2 & \text{全ての }Y_e\text{ が同値のとき},\\
 a_0+a_1+a_2 & \text{一般の場合}.
 \end{cases}
 \tag{4}
$$

第一行では $a_0$ の値を引数に使わないが、問0がどこかで通るという仮定は使う。長さ零はその場での同値を表す。

### 4.1　なぜ有限段と全ての履歴で同じ判定になるか

[紙上証明済み・査読通過] **残る微小自己同型を検出する。** V では問2を幾何点に使う。$K$ の冪零根基の指数の全頂点での最大を $h$ とする。長さ $b$ の一段で、出力側の恒等切断のイデアルは $K$ の冪零根基に入る。任意の幾何点の、恒等を還元に持つ相対自己同型を $k'[\epsilon]/\epsilon^2$ 上に取る。$k'$ はこの点の代数閉体であり、対象は定値に延長しておく。

$k'[\epsilon]/\epsilon^j$ から $k'[\epsilon]/\epsilon^{j+1}$ へこの比較を延長する障害は、その点での相対接の次数0にある。指定している $Y$ 側の比較は恒等である。$b$ 段戻すと消えるので、$h-1$ 回繰り返せば $\epsilon^{h+1}=0$ まで延長できる。最後に $b$ 段戻すと、恒等切断のイデアルの各値の $h$ 乗が零である。従って値は全て $(\epsilon^2)$ に入る。つまり $hb$ 段で元の微小自己同型は消え、T の次数 $-1$ が従う。§2 で1から2へ進める。

**局所から大域へ。** 2を仮定する。問1の局所的な持ち上げは、さらに $a_2$ 段で重なり上の差が恒等になるので大域化する。重要なのは、同じ段数で、元の段での合成や恒等とも整合することである。局所的に選んだ「合成の持ち上げ」と「持ち上げの合成」の差にも問2を適用できる。これで $a_1+a_2$ 段後には、元の入力の比較から、それを持ち上げた比較を合成と整合して作れる。途中で使った被覆を細かくしても同じになる。

$Y_z$ のアトラスで問0を使い $a_0$ 段戻す。得た局所解の間の指定同型に上の構成を使い、三重の重なりでの等式を同時に得て降下する。アトラスへの $X_z$ の引き戻しで、元の $X_z$ の対象を戻したものとの比較にも同じ構成を適用する。これで指定された外周を保つ相対的な R が (4) の第二行で得られる。全ての $Y_e$ が同値なら、任意の頂点から出る長さ $a_0$ の道に問0を使い、$Y$ 側の準逆でその頂点自身の全入力を局所的に持ち上げられる。従って $a_0=0$ に取り直せる。R から1と3へは §§2–3、3から R へは (3) の逆を使う。

**有限回の規則。** R から4へは、共通の段で表した適用先や比較、比較どうしの等式に三問をそれぞれ適用する。任意の一件について有限段先でよい。逆に4なら、各問いの入力スタックの有限型アフィンの滑らかなアトラスで、一つの普遍入力を取る。左へ無限に延びる道ごとに、問0は本質的全射性、問1は充満性、問2は忠実性である有限段で通る。問1で指定した比較との一致も有限段先に求める。成功した道を左へ延ばしても成功する。有限分岐の木で通らない段の長さが無限に大きければ通らない無限路があるので、全ての道に共通の有限長になる。アトラスを引き戻して2を得る。

従って、履歴の同値がすでに保たれている図式であれば、有限個の規則で提示した変更の解釈を**有限段だけで**確かめられる。$Y_e$ が同値でなければ、この「有限段」は元の要求も $Y$ 側の規則で運ぶ。§3.5 の反例を避けるには、元の端点の回復にこの一般の場合をそのまま使ってはいけない。

### 4.2　最大で足りない理由と和の最良性

[紙上証明済み・査読通過] **一般の三数。** $a,b,c\ge0,\ l=a+b+c$ とする。以下は一頂点一ループである。$H$ に対し $BH$ は群 $H$ の分類スタック、$C_q$ は位数 $q$ の定数巡回群とする。$Y$ は $j=0,\ldots,l-1$ に $BC_2$、最後の $j=l$ に一点を置いた直和。$X$ と $p$ は同じ番号で次の通りとする。

| 番号 | $X$ | $p$ |
|---|---|---|
| $0\le j<a$ | 空 | 空からの射 |
| $a\le j<a+b$ | 一点 | 自明な束 |
| $a+b\le j<l$ | $BC_4$ | 法2 |
| $l$ | 一点 | 恒等 |

戻すと番号が一つ増え最後はそのまま。両側とも同種の成分の間は恒等、残りの群準同型は自明とする。問0の局所的な最小長は $a$。問1では指定した $C_2$ の元を出せない地点から抜けるまでの $b$。問2では核の元を最後まで運ぶ $c$。束は fppf 局所で自明なのでこれらは任意の入力の判定である。

$l>0$ なら $l-1$ 段後にも先頭の $BC_2$ に対する $Y$ の射は恒等だが、行先の $p$ に切断がない。$C_2\to C_4$ の切断なら生成元を位数が2以下の奇数へ送る必要がある。残りの成分にも切断はない。代数閉体上の自明な束での自己同型への作用を見れば、2同型を許してもこの不可能性は変わらない。従って最小長は $l$。$l=0$ は恒等である。

**意味を全て残す二数。** $Y=BC_2$ 上の $X$ に、$b$ 個の $BC_2$ と最後の $B(C_2^{1+c})$ を置き、最初の $b$ 個から恒等、最後から第一射影で読む。$Y$ の更新は恒等。前半は順に次へ移し、最後へ入るとき $x\mapsto(x,x,0,\ldots,0)$、最後では
$$
 (x,y_1,\ldots,y_c)\longmapsto (x,0,y_1,\ldots,y_{c-1})
$$
とする。$c=0$ なら $x$ だけを残す。問1には二対象が同じ成分に入る $b$、問2には $c$ 段が必要十分。$b,c>0$ では $b+c-1$ 段後、先頭と最後からの同じ $x$ の入力が、最後の座標で $x$ と零に分かれる。可換群なので共役でこの差を消せない。一つの $h$ は両者を実現できない。どちらかが零なら他方の局所的な長さが下界となる。

[反証済み no-go] **一件の変更でも一段の局所比較はそのまま使えない。** $Y=\mathbb G_m$ 上、二つの記法を表す二コピーの $Y$ と、$Y\times B\mu_2$ の直和を $X$ とする。標数を2以外とする。前二者を後者へ、自明な二重被覆と $z^2=t$ の二重被覆により送る。最後は束を自明なものに替える。$Y$ の更新は恒等。$a_0=0,a_1=a_2=1$ だが、$k[t,t^{-1}]$ 上で最初の二記法を送った後に比較はない。単元の指数の偶奇で分かる。二段で比較はある。この例は大域的な比較の存在、直前の群の例は比較と合成の整合を区別している。

**次数0も残る。** 標数 $p>0$、$\alpha_p=\ker(\mathbb G_a\xrightarrow{(-)^p}\mathbb G_a)$ で $B\alpha_p\to *$ を恒等で更新する。付値環上の束は根を加えて自明化でき、相対自己同型は整域上で自明。V は通り、次数1は零である。しかし群の関係 $x^p$ による次数0は消えず、$\epsilon^2=0$ の自己同型 $x=\epsilon$ が永遠に残る。次数1は §2.1 の閉埋め込みで、V は同節の原点と開部分で、それぞれ省けない。

**有限性を外す。** $B\alpha_{p^n}\to *$ を高さ $n=1,2,\ldots$ の順に包含でつなぎ、反対側の端では自明な群の頂点を繰り返せるようにする。各辺で関係の次数が増すので T の次数0は零、次数1も零で V も通る。しかし $x=\epsilon$ は全段で残る。有限の高さ $N$ で零写像により最初へ戻す閉路なら、検査は一段で通っても R は最小で $N$ 段かかる。従って無限の候補を順次登録する場合には、各表で有限の長さがあることに加えて共通の数値を確認する必要がある。

<a id="profile"></a>

### 4.3　登録する各版の提示から窓を計算する

[紙上証明済み・査読通過] **局所的な証拠からの上界。** 版や辺の個数が無限でもよい。右端の版の各問について、§2.2 の入力スタックの有限型アフィンの滑らかなアトラス $S$ を使う。次の証拠を取り、全ての版と全ての対象語で共通の数値を上から指定する。

1. $S$ を被約化し、その上で $b_i$ 段後の解を fppf 局所的に与える。代わりに、稠密開の外を中心とするブローアップ上でこれを与えてもよい。その場合は (1) の $N$ を示し、厚い中心 $S_N$ に元の入力を制限して同じ手続きを繰り返す。この中で使う語は同じ $b_i$ 段であり、ブローアップごとに次の語を読まない。問2では被約化上での等号を直接確かめる。
2. この操作に使うブローアップの回数を $r_i$ 以下、$S$ と経由した各厚い中心で、その被約化から元へ戻す平方零の拡大回数の合計を $\ell_i$ 以下とする。冪零根基の指数が $h$ のときはその $1,2,4,\ldots$ 乗を使って $\lceil\log_2 h\rceil$ 回で済む。
3. 問 $i$ で、平方零の拡大一回の既存の局所解を延長するには、さらに $c_i$ 段戻せば局所で必ず可能であることを示す。§2.2 の $P/J^2$ で三問それぞれの一つの類を調べれば足りる。$\ell_i=0$ ならこの証拠は不要である。

次の式を $i=2,1,0$ の順に使う。

$$
 d_2=0,\quad d_1=a_2,\quad d_0=a_1+a_2,\qquad
 a_i=b_i+2r_i d_i+\ell_i(c_i+d_i).
 \tag{5}
$$

既にある問の局所長が直接分かるときは、そちらを上式に使ってよい。例えば問2は、相対自己同型のアトラスの普遍元が恒等に戻るまでの段数を使える。

**導出。** 問 $i$ の局所解を大域化する追加段は §4.1 により $d_i$ で足りる。被約化での解から一層上がるには、まず $d_i$ で被約化上の解を一つにする。次に $c_i$ で局所解に延長する。局所被覆そのものを平方零拡大に延ばす必要はない。従って一層の加算は $c_i+d_i$ である。

一回のブローアップでは、ブローアップと厚い中心での局所解を長い方にそろえる。両者で同時に $d_i$ 段使って大域化し、重なりでさらに $d_i$ 段使って、問1では二つの比較を一致させ、問0では指定同型を持ち上げる。(2) で貼り、$2d_i$ の加算を得る。全ての中心についてこれを繰り返す。元のアトラスから任意の入力に移るときは局所的な解でよい。以上で (5) となる。最終的な大域化は (4) に含まれている。

有限図式では §2.2 の一様化、§2.3 の平坦化、次元の低下により、V と T が通ればこうした有限の証拠が存在する。提示からの評価と、適切な提示の探索の計算量を区別する。(4) の最良性から (5) の各加数がいつでも最良とは言えない。実際に差が開く例を §6 に示す。

### 4.4　A の復元と B の有限構文をどこまで同時に与えるか

[紙上証明済み・査読通過] **A の側。** §3.1 では $Y$ に表があればよかった。ここでも $L$ とその表の長さを足せる。とくに全ての $Y_e$ が同値なら、$L$ 段の語に $D_w=Y_z,\ q_w=p_z,\ j_w=h_w$ を与えれば (G10),(G11) が得られる。実際、$L_Y$ は $Y_z$ への射影で同値である。$L=0$ で正の窓を求める場合は一辺へ延ばす。

**B の側。** [問題8.10][H] の許容規則について、各版に次の入力を置く。

* $Y$ は、両理論の端点の割当て、操作と翻訳、部分定義域・関係の保存、固定する観測、要求する証人を独立に指定した $\mathrm{Adm}_H$ とする。許容された全ての比較を含める。変更に先立って端点の亜群についても同じことをする。版ごとに別表示でもよいが、版間の意味の輸送は両方で同値とし、端点写像と固定データ、料金を保つ。
* $X$ は各版で使える**実際の有限式と有限比較語**の亜群とする。各段で、全入力の型、適用域、解釈式、規則間の比較生成元・関係を与える。評価 $p$ の健全性と版間での輸送を [命題8.2][H] のように確認する。**段ごとの完全性は課さない。**
* これらの亜群に §1.1 の有限型表示を与える。これは一版内での表示の仮定である。例えば有限個の式の型で、パラメータや比較の空間を有限表示の式で与え、合成が生成元に戻せる場合を含む。複数の書き方があり、指定した比較が取れない場合も含む。無限担体の操作も係数や写像の有限表示があれば使える。局所式の貼り合わせで新たな大域式が増える場合は、スタック化が元の式の亜群を保つかを確認する。必要なら貼り合わせの証拠を有限に記述し、規則で本当に許可したことを示す。
* 版の利用法も構文として与える。ある左への運用で、各式を有限段の位置に置く。次の位置へ置き換える有限の比較を追加し、各段の比較との自然性、合成・恒等の関係を課す。逆向きの比較も使える。この規則による比較語は、全ての文字が現れた最大の位置へ運び、そこで一つの比較にできる。二語が等しいなら有限個の関係の適用をさらに先へ運べばその位置で等しい。逆方向は置換の比較を取り消せばよい。従ってこの構文亜群は $E_X$ である。各段の式と置換の列は全て有限である。意味側は全輸送が同値なので $E_Y\simeq Y_{v_0}$ となる。

ここで使うのは運用を一つずつ指定したときの構文である。複数の運用を一つに合わせ、同じ式の間に独立な置換 $r,s$ を並べて関係を課さなければ、意味側で恒等になる $s^{-1}r$ が残り得る。例えば二対象を二本の同型で結ぶ自由亜群ではこのループは非自明である。

これで §4 の4は、**元の全端点・全許容変更・全比較に対する有限構文の完全性**そのものである。とくに §3.5 の $d=1$ は消せない。この仮定は候補の側に同値を要求しない。問題8.10 に対して、補助 sort とフェーズの変更、非線形規則、比較語の関係を持つ上記の規則系の完全性に、意味の全入力についての無制限な構文探索を使わない判定を与える。

**有限の表示を直接作る。** あらかじめ $\alpha=a_1$ 段とその先の $\beta=a_2$ 段の置換だけを指定する。$G$ で戻す意味側の同値を用いて同じ語彙の上で読む。このとき次の亜群が既に $\mathrm{Adm}_H$ と同値になる。

* 対象は出発版の有限式。
* 射は、二式を $\alpha$ 段置換した後の**局所的な**比較から、さらに $\beta$ 段後に作った大域比較である。$\alpha$ 段後の大域比較だけでは §4.2 の二重被覆で失敗する。

アフィン試験では、有限表示の忠実平坦なアフィン被覆上の $\alpha$ 段後の比較で、二重の重なり上で $\beta$ 段後に一致するものを取る。これを $\alpha+\beta$ 段の実際の大域比較に降ろして、その段の等式で割る。被覆と比較の有限データを持つ大域比較だけを採用する。全ての元の指定比較はこの形で持ち上がる。被覆なしの表現が必要なら、**$\alpha+\beta$ 段後の全ての大域比較を取り、さらに $\beta$ 段後の等式で割る**ことでも同じ結果を得る。いずれも合成と逆は共通の段で取り、問2で等式の判定が完全になる。特に前者を使う場合、元の構文に被覆上だけの比較を増やさずに済む。対象については、右側から当該版へ到達する長さ $L$ の語の $h$ と意味の逆輸送を使えば、元の版で有限式を選べる。これは対象全体の回復であり、出発版で生成規則同士の比較がすでに十分とは仮定していない。

同じ条件を端点にも変更にも確認すれば、評価による同値と端点写像の可換性を使い、**元の端点の指定同型を含む**変更の亜群の同値が得られる。固定条件を追加する場合も2引き戻しを使う。従って [付録E][E] の有限長の経路と全ての比較が保たれる。各辺の料金と同型を保つので、長さを固定しない費用の下限も、達成時の最適経路の亜群も保たれる。

§3.2 の二理論からの自由な仕様 $P$ をこの規則で実装した場合には、保持する端点と変更についてもこの結果を使える。このとき、解釈と指定項に加えて版間の置換と比較の関係を保つ拡張の中で、自由にこれらを宣言したものが始対象である。比較の生成元と式の代入先が全て指定されているからである。**ここでの B の主な結論は問題8.10の有限構文の完全性と比較の有限表示である。** 比較の指定自体を変える拡張まで含む問題E.1の全面解決とは区別する。

<a id="commission"></a>

## 5　元の変更を残す登録規則

### 5.1　局所式と大域式を区別する小さな規則系

[紙上証明済み・査読通過] §4.2 の二重被覆が、有限の比較語の生成にどう現れるかを示す。標数は2以外。入力側は信号 $x$ を、出力側は二次の応答を使う二つの語彙を持つ。意味側では、固定した両端点間に、式 $y=t x^2$ を全ての代入で満たす変更を許す。$t$ は任意の可逆な校正係数。係数は観測であり、別の係数との比較を許さない。固定端点上での比較は等号とする。この定義に規則名や中間計算の表現を使っていない。$x=1$ の代入で $t$ は一意であり、意味側は $\mathbb G_m$ である。

係数環 $A$ で次の三種類の原始規則を使う。規則の指定には、和が1の三つの直交冪等元 $e_i$ を含める。零も許して、開かつ閉な部分 $\operatorname{Spec}(e_i A)$ ごとに第 $i$ 種を用いる。以下の行列、比較、置換もこの分解に沿って与え、分解が一致するところで比較する。例えば $A=k\times k$ では、二成分で規則の種類を独立に選べるため、三通りでなく九通りが必要である。

1. $x^2$ の後で $t$ 倍する。
2. $tx$ と $x$ を掛ける。
3. 階数1の有限射影加群 $L$ と自明化 $\tau:L^{\otimes 2}\simeq A$ を作業用の型として使う。$t x^2$ を $\tau^{-1}$ でこの型のテンソル積へ送り、$\tau$ で出力に戻す。

三番目のデータは有限行列の冪等元の像と互いに逆な二つの写像で書ける。比較生成元は、同じ $t$ に対して自明化を保つ行列同型とする。像の間の行列は左右を指定冪等元で挟んだ形で読み、積・単位・逆と行列の等式を関係とする。前二者の規則の内部では恒等のみを置き、三者の間にはまだ比較を置かない。これで式の亜群は、最初の二コピーと $\mathbb G_m\times B\mu_2$ の直和である。後者の表示は局所フレームで $\tau$ を1にする選択が $\mu_2$ の束となることから従う。任意のアフィンで、逆にその束から作る線束は有限個の行列で記述できる。従ってここで大域式を増やす必要はない。各アフィンでの表示を使い、アフィンを越えた試験に対しては線束そのものを用いる。

一種目からは $\tau(1\otimes1)=1$、二種目からは $\tau(1\otimes1)=t$ とする三種目への置換を許す。三種目の置換では入出力の式を維持し、作業型を標準の一つに戻す。$t$ は変えない。置換に対する比較の関係は §4.4 のものを用いる。各式の出力が同じだから健全である。この規則系の有限比較語で、異なる記法の同一視をいつ実現できるかを問う。

$t$ が可逆変数のままでは、**先の二式は一段後には大域的に比較できない**。その比較行列があれば $t$ が平方になる。局所比較のずれが二段目で消え、同じ $t$ のどの二式も有限の比較語で一意に比較できる。正規形は三種目で標準の作業型を選んだもの。置換を三種目の恒等へ変えると、今度は $\mu_2$ の自己同型が消えず、比較語が余る。比較の生成をやめれば、乗算の順序だけが異なる二記法の比較も欠ける。これは [例8.3][H] の規則名の重複に、同じ結果を得る異なる大域的な型の問題も生じる例である。

### 5.2　未知の次版を含む一括採否

[紙上証明済み・査読通過] **登録基準。** §3.3 の校正機器二台に対し、機器のドライバを提供する側と係数表を配布する側が別に更新できるとする。以下は製品の実測値ではなく、保持期限を含めて固定した設計問題である。

* 月次更新で直近一年、すなわち最大12回の版間の読取りが使える。登録時には次々版以降の式も、どの分割・統合を採るかも決まっていない。基準が許す全ての登録系列について同じ保証を要求する。機器の分割と統合、据置きも許す。有限の更新表を固定して使う場合を含む。
* 公開する校正係数、論理識別子、実際の適用先、端点、許された変更とその比較を固定し、これらには全単射または亜群同値な表示変更を許す。各業務では配布回数と機器への書込み数の和を請求し、書込み一件の違いも保存する。元の端点を一つでも欠く、比較が余る、または必要な比較を作れない方式は採用しない。
* 選択肢は、公開情報をキーとする共通方式と、各機器の表現にまたがる対応も別途保存する方式である。共通方式でも12回分の更新定義、公開データ、検査証拠を保存する。別途保存にはさらに、個別の対応を使うたびにその記録の書込みと管理が必要になる。同じ保証が得られれば追加の対応台帳を持たない案を採用する。台帳の有無で許容変更やその料金は変えない。照合、保管、実装の費用を無料とは置かず、総費用の優劣は結論にしない。

**登録時に提出するもの。** 対象と一段変更のそれぞれについて §4.4 の型、等式、評価を提示する。表示は版ごとに異なってよく、式・変数の個数、行列の形や群は一つに固定しない。次の三項目を確認する。

| 入力 | 実際に必要な証拠 | 参照する更新 |
|---|---|---|
| 意味側の一つの原始記録 | 意味側アトラスでの fppf 局所持ち上げ。指定端点と費用欄を含む | 現版 |
| 指定した比較を持つ二式 | 入力アトラスの被約化上での局所的な比較。必要ならブローアップ一回とその中心の被約化で別々に与え、(1) の $N$ を示す。入力と厚い中心を通じ平方零の層は合計一層まで | 一回 |
| 厚みと同一性 | 比較の延長を §2.2 の普遍平方零拡大で検査。相対自己同型が消えることはその普遍元で検査 | いずれも二回まで |

新しい辺を登録するたびに、その辺を含む一辺と隣接する二辺の証拠を確認する。特定の二台用の式を強制せず、後から追加される規則にもこの同じ基準を使う。入力の全域性、意味との可換性、費用保存は別に型と Law で検証する。通常の条件分岐、引数渡し、表による実装も、それらを含む実現がこの表示と両立すれば使える。

**その時点での採否。** 問0は $a_0=0$、問2は $a_2=2$ としてよい。問1には $b_1=1,r_1=1,\ell_1=1,c_1=2$ が使える。(5) と (4) より

$$
 a_1\le 1+2\cdot2+(2+2)=9,\qquad L\le 9+2=11 .
 \tag{6}
$$

したがって **新しい表をこの基準だけで受け入れ、共通方式を採用できる**。A では台帳を使わず高々11回先から同一性と比較を読む。B では9回後の局所比較をあと2回で一つにする。§2.4 のように問1の大域化、合成の整合を順に見積もると $9+2+2=13$ 回を見込むことになり、一年に収まるとは分からない。これは従来の手順での十分長である。§4.1 では二つの作業に同じ2回を使う。11回をこの基準での下限とは主張しない。古い版で意味から式を復元するときも同じ窓の $h$ を使える。実際に選ばれた各区間で証拠を合成すればよく、将来の11回分の全ての組合せを登録時に列挙しない。長さが足りない初期・終端でまだ受け取っていない版の値を取り出せるという保証はない。

**何がこの判断を決めたか。** 特定の式の実装試験だけなら §3.3 の二段で足りる。しかしここでの採否は、今後登録される任意の式について、上の三点の検査しか行っていない時点で個別対応を持たずに済むか、である。局所での持ち上げから一段での比較は出ない。付値環と T の成功だけでも、§4.2 の高さの例で一年は超え得る。個々の固定表で有限の保証があることからも、未登録の更新を含む共通の11回は出ない。**(5) で厚い中心を含めた段数を求め、(4) で合成を保つ一つの復元を実現する**ことが、この基準全体の採用を決める。これらは版の保持長の保証であり、処理時間、証拠のバイト数や総費用の上界ではない。式が巨大な場合の登録可否には別に製品の資源検査が必要である。

### 5.3　特異な係数と補正の項が同時に効く入力

[紙上証明済み・査読通過] §5.2 の各欄を実際に作れる例を示す。$\mathbb Q$ の代数閉包を使う。校正係数の式は有理数係数であり、ここで書く比較は同じ式で元の係数上でも使える。$s,t$ は §3.3 の二乗、三乗の係数で $t^2=s^3$。記号微分用の一次の補正 $\delta$ を入力に加え、$\delta^2=0$ とする。この補正の方向は記号計算に渡す共通の引数で、両端点、各機器、変更の前後で同じものを固定する。公開する係数環は $k[s,t,\delta]/(t^2-s^3,\delta^2)$ である。$d$ 欄の内部では $y\mapsto y+sg$、$g\in\mathbb G_a^d$ を比較とし、$\delta$ は保つ。$d$ は一欄と二欄の間で変わる。これを有限の構文で使う場合、欄の値が式のパラメータ、$g$ が比較生成元、合成は加法である。アフィンでは加法群の束は全て自明である。

一回の読取りで、行列 $M$ と多項式ベクトル $Q$ を各辺で選び、$Q(0)=0$ として、
$$
 \delta'=\delta,\qquad y'=t(My+\delta Q(y)),\qquad
 g'=t\left(Mg+\delta\frac{Q(y+sg)-Q(y)}s\right)
 \tag{7}
$$
とする。最後の差商は変数の多項式として先に差を取り、各単項式から $s$ をくくったものである。入力時に $s$ の逆元を要求しない。二つの差を足せば合成を保つ。$\delta$ を落としてから原始式を計算すると補正が欠ける。端点を二つ使う変更と配布先には §3.3 の端点ごとの規則を使う。

証拠は次のようになる。問0では零を選ぶ。問1の入力アトラスは係数曲線に二つの $y$ と共通の補正 $\delta$ を加えたもの。変更では前後の $y$ の組を使う。同じ $\delta$ を使うため、被約化から一層でよい。独立な二つの補正を許せば、その積は一般には消えず、この短い評価はそのままでは使えない。

* 被約化で $(s,t)$ をブローアップすると $s=u^2,t=u^3$ の正規化になる。$s$ のチャートが全てを覆う。$j\ge1$ なら $(s,t)^j=u^{2j}k[u]$ で、ブローアップはアフィンだから (1) は $N=1$ で成立する。自由な欄を加えても同じである。そこで $g=u M(\bar y-y)$ を使い、被約な中心では零を使う。この二つが同時に要る。以下、一段での不成立を示すときには $M$ に係数1があるものを選ぶ。一段でこの比較が元の曲線上に存在するなら、差を単位ベクトルとし係数1の成分を取って $u\in k[u^2,u^3]$ となり矛盾する。
* 二回の合成の $y$ の式は $t^2P(y)$ という多項式になる。$Q(0)=0$ による。比較は $t^2$ と $P$ の差商との積。平方零拡大のイデアルを $J$ とし、閉部分で指定済みの比較を $g$、その任意の延長を $\tilde g$ とする。$\bar y-y-s\tilde g=e\in J$ である。二回後に、指定済みの比較を戻した値の延長として
  $$
    s^2\big(P(\bar y)-P(y)\big)
  $$
  が使える。$s$ 倍が所要の差になり、$e=0$ として計算すれば閉部分での一致も分かる。$s g=0$ なら差商の各項が $g$ の成分を因子に持つため、二回後に自己同型は消える。
* 一回では比較を延長できない場合がある。$s=\delta=0,\ t^2=0$ として $(t)$ で割れば零が比較になるが、$t M(\bar y-y)$ の一成分が $t$ なら持ち上がらない。補正を捨てることもできない。$s=t=1,\ Q(y)=y^2,\ y=1$ で補正項は $\delta$ そのものである。

この例は $M,Q$ が変わるたびに一辺と二辺の証拠を作り直せる。二段の式が既に十分なことはこの族の特性である。§5.2 で受け入れる基準は、$t^2P(y)$ の形、既知の零切断、さらに係数曲線や加法群という表示も求めない。

### 5.4　証明で残った論点と既知の窓との比較

[紙上証明済み・査読通過] [G-143][143] §§21–23 の $W_{wv}$ は、二つの等長区間で比較を取ってからその像を残す。これに近いのは §4.4 の**被覆を使わない**構文表示である。§4 の新しい部分は、独立に与えた意味側に対し、付値環と二次数の写像で完全性を特徴づけ、異なる長さの局所試験から大域の比較を作って合成の整合まで取る (4) と、版ごとの提示からの (5) を与える点にある。有限分岐、直和、順極限の構文表示や、同値が分かってからの経路費用の保存自体には新規性を求めない。

両極限を定義だけで交換する方針では、元の端点が消える §3.5 の例がある。片方の極限の代数性だけを仮定しても、個々の変更の復元にはならない。別の方針として局所的な同型を一斉に選んで直ちに合成しようとすると、§4.2 の群の拡大が妨げる。前者は元の意味を保たなくてもよいという強い主張への反証、後者は局所判定に必要な長さを最大で済ませられるという主張への反証である。§4 の主張にはどちらも解消できた。**各周期だけでこの検査が通る場合に、語を任意に切り替えても同じ保証を得られるか**は、§4 の範囲では決まらない。

<a id="tests3"></a>

## 6　異なる入力での反証と検算

[有限計算で支持された予想] [第3回の三説](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8641#issuecomment-8254371751)のうち、最大だけの説は局所一段の失敗で、有限の和でも足りないとする説は §§4–5 の構成で退けられる。以下の数字はこの構成とは別に計算した。

| 検査 | 観測結果 |
|---|---|
| 二重被覆と校正の入力 | 係数の平方根の有無と、128組の二更新を多項式のまま検算。88組では二更新後にも記号微分の補正が残る |
| 分裂、合流、指定された比較 | 有限群の可換四角形76,760件。一段で比較が局所で持ち上がり核も消えるが R がないもの1,236件。問1の後に問2を通す組合せ26,779,776件には全て R がある |
| 和の必要性 | 一般の三数343組と意味を保つ二数63組で最小長は (4) に一致 |
| 非線形な切断環 | 4標数、31,817件。R を持つ冪がある14,168件とない17,649件を相対接で区別。$a_0,a_1>0$ で和の上限を達成するものは1,500件 |
| 非平滑な群と分岐 | 31,112図のうち3,060図で条件1・4と R が同時に失敗。他は同時に成功 |
| 非平坦な持ち上げ | 255曲線のうち254例で厚い中心が必要。84例で再帰の各段の次数を検査。射影曲線の錐125例では関数が貼れても $H^1$ が残った |

<details>
<summary>式 (7) の整数係数での検算と二重被覆</summary>

分割時の行は $(x,\pm x)$ とその逆順、合流時は $x\pm y$ と入力の逆順とし、二次式を使うか選ぶ。$1,t,\delta,t\delta$ を $s$ と残りの変数の多項式上の基底とし、打切りなしで積を読む。比較式は $s$ による記号的な割算から別に作る。二重被覆のみ係数を $\mathbb F_p$ とし、$t^n$ の指数が $-16,\ldots,16$ で定数項を非零スカラー倍した全ての単元について、平方根を数える。ここでの非平方なスカラーによる失敗は代数閉包には持ち越さない。

```python
# Exact symbolic audit of (7). Keys are exponents of s,t,delta,y1,y2,g1,g2.
from itertools import product
class P(dict):
    def __add__(a,b):
        c=P(a)
        for m,v in b.items():
            c[m]=c.get(m,0)+v
            if not c[m]:del c[m]
        return c
    def __neg__(a):return P({m:-v for m,v in a.items()})
    def __sub__(a,b):return a+-b
    def __mul__(a,b):
        c=P()
        for u,x in a.items():
            for v,y in b.items():
                w=[i+j for i,j in zip(u,v)]
                if w[2]>=2:continue
                w[0]+=3*(w[1]//2)
                w[1]%=2
                m=tuple(w)
                c[m]=c.get(m,0)+x*y
                if not c[m]:del c[m]
        return c
    def cancel_s(a):
        # The symbolic ring is free over Z[s,y1,y2,g1,g2].
        assert all(m[0]>0 for m in a)
        return P({(m[0]-1,)+m[1:]:v for m,v in a.items()})
def var(j):return P({tuple(int(i==j) for i in range(7)):1})
s,t,d,x,y,g,h=map(var,range(7))
def shift(X,H):return tuple(a+s*b for a,b in zip(X,H))
def step(X,edge):
    neg,swap,q=edge
    def mix(a,b):return a-b if neg else a+b
    if len(X)==1:
        a=X[0]
        b=-a if neg else a
        U,V=(a,b),(a*a,b*a)
        if swap:U=U[::-1]
    else:
        a,b=X[::-1] if swap else X
        U,V=(mix(a,b),),(a*b,)
    return tuple(t*(u+d*v if q else u) for u,v in zip(U,V))
def compare(X,H,e):
    return tuple((z-y).cancel_s() for z,y in zip(step(shift(X,H),e),step(X,e)))
edges=list(product((False,True),repeat=3))
for X,H in [((x,),(g,)),((x,y),(g,h))]:
    outputs=set(); mixed=0
    for e,f in product(edges,repeat=2):
        A=step(X,e); B=compare(X,H,e)
        assert shift(A,B)==step(shift(X,H),e)
        C=step(A,f); D=compare(A,B,f)
        assert shift(C,D)==step(step(shift(X,H),e),f)
        # Check divisibility in the cusp ring before using the normalization.
        assert any(m[0]==0 and m[1]==1 and m[2]==0 for w in A for m in w)
        assert all(m[0]>=3 for w in C for m in w)
        assert all(m[0]>=2 and (m[5] or m[6]) for w in D for m in w)
        outputs.add(tuple(tuple(sorted(w.items())) for w in C))
        mixed+=any(m[2] for w in C for m in w)
    print("input",len(X),"pairs",len(edges)**2,"distinct",len(outputs),"with delta",mixed)
# Laurent line with trivialization t^n. A change of generator t^k
# modifies n by 2*k. Compare the two finite rewriting rules.
for p in (3,5,7):
    units=range(1,p)
    good=bad=0
    for n in range(-16,17):
        for a in units:
            hits=[(k,u) for k in range(-16,17) for u in units
                  if 2*k==n and u*u%p==a]
            if hits:good+=1
            else:bad+=1
            if n%2:assert not hits
            if n==0 and a==1:assert len(hits)==2
    print("Laurent prime",p,"solutions / failures",good,bad)
print("local",1+2*2+1*(2+2),"window",1+2*2+1*(2+2)+2)
```

```text
input 1 pairs 64 distinct 17 with delta 40
input 2 pairs 64 distinct 32 with delta 48
Laurent prime 3 solutions / failures 17 49
Laurent prime 5 solutions / failures 34 98
Laurent prime 7 solutions / failures 51 147
local 9 window 11
```

</details>

<details>
<summary>有限群の全準同型と和を達成する二族</summary>

一対象の亜群の四角形について構造同型は底の群準同型を共役して恒等にできる。二つの三角形を埋める同型のうち上のものは対角を共役して等号にでき、外周の式により下のものも等号にできる。代数閉体上の束の自明化でこの計算が使える。四群の位数の和でこの範囲の最小の一段失敗は $1,2,4,2$ である。

```python
"""Skeletal finite groupoids over an algebraically closed field, as constant classifying stacks.
Only stdlib.  The maps in the squares have identity structural 2-cell. Arbitrary target
conjugations in a one-object square can be absorbed into the bottom homomorphism.
"""
from itertools import product
from functools import lru_cache
from collections import Counter

# Group operations as Cayley tables, identity numbered zero.
def table(n,mul):
    return tuple(tuple(mul(i,j) for j in range(n)) for i in range(n))
def cyc(n): return table(n,lambda x,y:(x+y)%n)
def vec(d): return table(2**d,lambda x,y:x^y)
def dih(n): return table(2*n, lambda x,y: (x%n+(-1 if x>=n else 1)*(y%n))%n+n*((x//n)^(y//n)))
one,two,four=cyc(1),cyc(2),cyc(4)
def identity(A): return tuple(range(len(A)))
def zero(A): return (0,)*len(A)
@lru_cache(None)
def comp(v,u): return tuple(v[x] for x in u)
@lru_cache(None)
def homs(A,B):
    # generate homomorphisms from a choice of images of generators, by table closure
    def rec(t):
        if len(t)==len(A):
            yield tuple(t[x] for x in range(len(A))); return
        j=next(x for x in range(len(A)) if x not in t)
        for y in range(len(B)):
            w=t.copy(); w[j]=y
            pending=[j]; ok=True
            while ok and pending:
                i=pending.pop()
                for l in list(w):
                    for u,v in [(i,l),(l,i)]:
                        a=A[u][v]; b=B[w[u]][w[v]]
                        if a in w:
                            if w[a]!=b: ok=False; break
                        else:
                            w[a]=b;pending.append(a)
            if ok: yield from rec(w)
    return tuple(rec({0:0}))

# Each skeletal square tracks objects and their isotropy homomorphisms.
# p:X->Y represented by tuples (object, group hom) indexed by X components.
def ident(X): return tuple((i,identity(A)) for i,A in enumerate(X))
def compose(v,u): return tuple((v[j][0],comp(v[j][1],h)) for j,h in u)
def validate(X,Y,p,F,G):
    for U,V,t in [(X,Y,p),(X,X,F),(Y,Y,G)]:
        assert len(U)==len(t)
        for A,(j,h) in zip(U,t):
            B=V[j]; assert len(h)==len(A) and max(h)<len(B)
            assert all(h[A[i][j]]==B[h[i]][h[j]] for i in range(len(A)) for j in range(len(A)))
    assert compose(p,F)==compose(G,p)
def tests(X,Y,p,F,G):
    q0=all(any(t==d for t,_ in p) for d,_ in G)
    q1=all(F[i][0]==F[j][0] and set(G[y][1])<=set(p[F[i][0]][1])
           for i,(y,_) in enumerate(p) for j,(z,_) in enumerate(p) if y==z)
    q2=all(all(u[x]==0 for x,f in enumerate(h) if f==0)
           for (_,h),(_,u) in zip(p,F))
    # X is abelian-componentwise here. Even allowing natural isomorphisms,
    # the two factors must coincide as group maps. Identity 2-cells suffice.
    h=all(any(t==d and any(comp(f,s)==v and
                    all(F[i]==(j,comp(s,r)) for i,(w,r) in enumerate(p) if w==y)
                    for s in homs(Y[y],X[j]))
                 for j,(t,f) in enumerate(p)) for y,(d,v) in enumerate(G))
    return q0,q1,q2,h
def least(example,limit):
    X,Y,p,F,G=example; validate(X,Y,p,F,G)
    u,v=ident(X),ident(Y)
    values=[]
    for n in range(limit+1):
        values.append(tests(X,Y,p,u,v))
        u,v=compose(F,u),compose(G,v)
    return tuple(col.index(True) if any(col) else None for col in zip(*values))
def delayed(a,b,c):
    Y=[two]*(a+b+c)+[one]
    X=[one]*b+[four]*c+[one]
    p=[(a+j,tuple(x%2 for x in range(len(A)))) for j,A in enumerate(X)]
    F=[(min(j+1,b+c),identity(A) if j+1<len(X) and X[j+1]==A else zero(A))
       for j,A in enumerate(X)]
    G=[(min(j+1,len(Y)-1),identity(A) if j+1<len(Y) and Y[j+1]==A else zero(A))
       for j,A in enumerate(Y)]
    return X,Y,p,F,G
def equiv(b,c):
    X=[two]*b+[vec(c+1)]
    p=[(0,tuple(x%2 for x in range(len(A)))) for A in X]
    F=[(j+1,(0,1+2*int(j+1==b and c>0))) for j in range(b)]
    F.append((b,tuple((x&1)|((2*(x&~1))%len(X[-1])) for x in range(len(X[-1])))))
    return X,[two],p,F,ident([two])
def sharp():
    for a,b,c in product(range(7),repeat=3):
        assert least(delayed(a,b,c),a+b+c)==(a,b,c,a+b+c)
    for b,c in product(range(9),range(7)):
        assert least(equiv(b,c),b+c)==(0,b,c,b+c)
    print("Sharpness: 343 triples in [0,6]^3 and 63 equivalence pairs in [0,8]x[0,6] attain all exact thresholds.")
    print("Positive minimal examples:",least(delayed(1,1,1),3),least(equiv(1,1),2))

def mixed():
    # One-object squares p -> p' -> p''. For a specified structural isomorphism
    # represented by c in K', strictify by replacing G by Ad_c G.
    # A compatible h iff a strict group hom s with s p=F and p' s=G exists,
    # since the triangle at X can be absorbed by conjugating s.
    groups=(one,two,cyc(3),four,vec(2),dih(3))
    objs=[(A,B,f) for A in groups for B in groups for f in homs(A,B)]
    L=[[] for p in objs]; R=[[] for p in objs]
    counts=Counter(); ex=None
    for i,(A,B,f) in enumerate(objs):
        for j,(C,D,g) in enumerate(objs):
            lifts={(comp(h,f),comp(g,h)) for h in homs(B,C)}
            for u in homs(A,C):
                gf=comp(g,u)
                q2=all(u[t]==0 for t,x in enumerate(f) if x==0)
                for v in homs(B,D):
                    if comp(v,f)!=gf: continue
                    q1=set(v)<=set(g)
                    h=(u,v) in lifts
                    assert not h or q1 and q2
                    if q1: L[j].append((i,u,v))
                    if q2: R[i].append((j,u,v))
                    counts['squares']+=1
                    if q1 and q2 and not h:
                        counts['one_step_failures']+=1
                        size=sum(map(len,(A,B,C,D)))
                        if ex is None or size<ex[0]: ex=size,tuple(map(len,(A,B,C,D))),f,g,u,v
    @lru_cache(None)
    def factorizations(i,j):
        A,B,f=objs[i]; C,D,g=objs[j]
        return {(comp(h,f),comp(g,h)) for h in homs(B,C)}
    for k,(left,right) in enumerate(zip(L,R)):
        for i,u,v in left:
            for j,w,t in right:
                assert (comp(w,u),comp(t,v)) in factorizations(i,j)
        counts['q1_then_q2_pairs']+=len(left)*len(right)
    print("Groups 1,C2,C3,C4,V4,S3; morphism objects",len(objs),dict(counts))
    print("A smallest one-step failure by sum of orders (size,orders,f,g,u,v)",ex)
    print("Every tested q1-then-q2 composite has a compatible diagonal.")
if __name__=='__main__':
    sharp(); mixed()
```

```text
Sharpness: 343 triples in [0,6]^3 and 63 equivalence pairs in [0,8]x[0,6] attain all exact thresholds.
Positive minimal examples: (1, 1, 1, 3) (0, 1, 1, 2)
Groups 1,C2,C3,C4,V4,S3; morphism objects 102 {'squares': 76760, 'one_step_failures': 1236, 'q1_then_q2_pairs': 26779776}
A smallest one-step failure by sum of orders (size,orders,f,g,u,v) (9, (1, 2, 4, 2), (0,), (0, 1, 0, 1), (0,), (0, 1))
Every tested q1-then-q2 composite has a compatible diagonal.
```

</details>

<details>
<summary>切断環での fppf 局所解、通常の解、相対接を別々に求める</summary>

$p^*:k[t]/t^m\to k[x]/x^n,\ t\mapsto q(x)$ とする。更新の $t$ の像を $g$ とする。問0の局所解は $g=0$ なら常に存在する。$g\ne0$ なら $q\ne0$ かつ $n\,\operatorname{ord}(g)\ge m\,\operatorname{ord}(q)$ が必要十分である。

実際 $q=x^d u(x),g=t^e v(t)$ と単元を分ける。$t=z^d$ とし、$w^d u(z^e w)=v(z^d)$ を満たす $w$ を加えると、$x=z^e w$ が条件を満たす。$z$ で割ると方程式は単元倍を除きモニックで次数 $d$。$z$ の冪の層で順に多項式除算をすれば $1,\ldots,w^{d-1}$ の基底により自由である。逆に忠実平坦な代数はこの Artin 局所環上で非零自由加群である。解 $x$ の乗算作用素を同じ基底を持つ $k[[t]]$ 自由加群の $t$ 進完備化上に持ち上げる。作用素の $d$ 乗は $t^e$ と可逆作用素の積、$n$ 乗の像は $t^m$ 倍に含まれる。実際 $t^m$ で割った式から従い、$t$ で割って可逆な作用素の逆は逐次持ち上がる。$nd$ 乗を比べると必要性が得られる。

問1は二変数の差のイデアル所属で検査する。R は両三角形を満たす多項式を探索する。局所両問を通って素体で解がない場合は、候補 $h$ の $h(q)$ の式で低次の係数を決め、$q(h)$ の式で未定係数から影響を受けない次数の不一致を調べる。先頭の $p$ 乗根が一意のときはそれも確定する。判定のつかない場合はアサーションが止まる。接では絶対接の長完全列により、次数0の核と余核、次数1の核の三つの上での冪零性を使う。

```python
"""Exhaust all endosquares over short Artin lines X_n -> Y_m.
Fields for coefficients are F_p, the test stacks are base changed to Fpbar.
Morphism p*:B=k[t]/t^m -> A=k[x]/x^n takes t to q(x).
All valuative inputs factor through the unique reduced point.
"""
from functools import lru_cache
from itertools import product
from collections import Counter
from math import comb

inf=10**6
def order(f): return next((i for i,x in enumerate(f) if x),inf)
def var(n):return tuple(int(i==1) for i in range(n))
@lru_cache(None)
def polynomials(n): return tuple((0,)+c for c in product(range(P),repeat=n-1))
@lru_cache(None)
def sub(f,g): # f(g) mod x^len(g)
    n=len(g); r=[0]*n
    for a in reversed(f):
        r=[a]+[sum(g[j]*r[i-j] for j in range(1,i+1))%P for i in range(1,n)]
    return tuple(r)
def equalizer(q):
    """Check f(x)=f(y) in k[x,y]/(x^n,y^n,q(x)-q(y)) by exact row reduction."""
    n=len(q); basis={}
    def reduce(v):
        for i in range(n*n):
            if not v[i]: continue
            if i not in basis: return i,v
            v=[(a-v[i]*b)%P for a,b in zip(v,basis[i])]
        return None,v
    def diff(f,i=0,j=0):
        v=[0]*(n*n)
        for l,c in enumerate(f):
            if i+l<n:v[n*(i+l)+j]=c
            if j+l<n:v[n*i+j+l]=(-c)%P
        return v
    for i,j in product(range(n),repeat=2):
        k,r=reduce(diff(q,i,j))
        if k is not None:
            inv=pow(r[k],-1,P)
            basis[k]=[(x*inv)%P for x in r]
    return {f for f in polynomials(n) if reduce(diff(f))[0] is None}

def local0(q,g):
    # q=x^d*u, g=t^e*v for units u,v. If g!=0, q(H)=g with H^n=0
    # after fppf extension is equivalent to ne>=md.
    # Sufficiency: take t=z^d then H=z^e*w and adjoin w satisfying
    # w^d*u(z^e*w)=v(z^d). Mod z this is monic up to a unit.
    # Nilpotent leading tails do not change finite freeness (division by
    # induction along the z-adic filtration). Necessity: a nonzero flat
    # B-algebra is free as a B-module, possibly of infinite rank. Lift the
    # operator of multiplication by H to the t-adic completion of a free
    # k[[t]]-module on that basis. Its d-th power is t^e times an automorphism
    # (invertible modulo t); its n-th power maps into t^m. Raise both to nd.
    if not any(g):return True
    return any(q) and len(q)*order(g)>=len(g)*order(q)
def no_lift_over_closure(q,u,v):
    # A negative search for a factor over the prime field alone would not
    # suffice. Certify impossibility over k by order and coefficient checks.
    n,m=len(u),len(v); d=order(q)
    if d==inf: return any(u) or any(v)
    if any(v) and order(v)%d:return True
    ell=order(v)//d if any(v) else (m+d-1)//d
    r=max((n+d-1)//d,(m+n-1)//n,ell)
    # These are linear restrictions over F_p. All coefficients of a
    # candidate s in degrees <r are uniquely determined, since the q^i
    # have mutually distinct leading orders until they vanish.
    H=[s for s in polynomials(m) if sub(s,q)==u and order(s)>=ell and n*order(s)>=m]
    if not H:return True
    s=H[0]
    if any(v) and r==ell and d==P:
        # The leading coefficient is uniquely determined also in the closure.
        H=[h for h in H if h[ell]==v[ell*d]*pow(q[d],-1,P)%P]
        if not H:return True
        s=H[0]; r+=1
    # Expand q(s+t^r Z) in Z. Coefficients before 'fixed' are immutable.
    fixed=min([m]+[r*i+order(sub(tuple(a*comb(j,i)%P for j,a in enumerate(q) if j>=i),s))
                   for i in range(1,n)])
    return v[:fixed]!=sub(q,s)[:fixed]

def tangent(q,f,g):
    # At the point T_X^0 and T_X^1 have dimension 1 for n>1, else 0.
    # Their maps to T_Y are q'(0) and [x^n]q^m. Relative H^0 is the
    # kernel in degree zero. Relative H^1 is an extension of the kernel in
    # degree one by the cokernel in degree zero. Nilpotence on the graded
    # terms is equivalent to eventual vanishing of H^0,H^1.
    n,m=len(f),len(g)
    d=(n>1 and m>1 and q[1]!=0)
    r=(n>1 and m>1 and order(q)*m==n)
    return not ((n>1 and (not d or not r) and f[1]) or (m>1 and not d and g[1]))
def run(p,limit):
    global P
    P=p; sub.cache_clear(); polynomials.cache_clear()
    counts=Counter(); maximum=-1; witness=None
    for n,m in product(range(1,limit+1),repeat=2):
        A=polynomials(n); B=polynomials(m)
        for q in A:
            if m*order(q)<n:continue
            counts['morphisms']+=1
            good1=equalizer(q)
            good0={g for g in B if local0(q,g)}
            # A solution over the prime field is also a solution over k.
            lifts={(sub(h,q),sub(q,h)) for h in B if n*order(h)>=m}
            gs={}
            for g in B:gs.setdefault(sub(g,q),[]).append(g)
            for f in A:
                for g in gs.get(sub(q,f),[]):
                    counts['squares']+=1
                    a0=a1=ah=None
                    u,v=var(n),var(m); orbit=set()
                    while (u,v) not in orbit:
                        j=len(orbit);orbit.add((u,v))
                        if a0 is None and v in good0:a0=j
                        if a1 is None and u in good1:a1=j
                        if (u,v) in lifts:
                            ah=j;break
                        if v in good0 and u in good1:assert no_lift_over_closure(q,u,v)
                        u,v=sub(u,f),sub(v,g)
                    b=tangent(q,f,g)
                    assert b==(ah is not None),(q,f,g,b,ah)
                    assert b==(a0 is not None and a1 is not None)
                    if b:
                        assert max(a0,a1)<=ah<=a0+a1
                        counts['eventual_h']+=1
                        if ah>maximum: maximum=ah;witness=(n,m,q,f,g,a0,a1)
                        if ah>max(a0,a1):counts['needs_more_than_max']+=1
                        if a0*a1 and ah==a0+a1:counts['sharp_positive_pair']+=1
                    else:counts['valuations_alone_fail']+=1
    print('F_%d, 1<=n,m<=%d:'%(P,limit),dict(counts))
    print('  largest first h:',maximum,'(n,m,q,f,g,a0,a1):',witness)
if __name__=='__main__':
    for p,L in [(2,6),(3,4),(5,3),(7,3)]:run(p,L)
    print("No violation of (I) or (II) in the tested endosquares.")
```

```text
F_2, 1<=n,m<=6: {'morphisms': 211, 'squares': 17155, 'eventual_h': 9066, 'valuations_alone_fail': 8089, 'needs_more_than_max': 1548, 'sharp_positive_pair': 972}
  largest first h: 3 (n,m,q,f,g,a0,a1): (1, 5, (0,), (0,), (0, 0, 1, 0, 0), 3, 0)
F_3, 1<=n,m<=4: {'morphisms': 82, 'squares': 4486, 'eventual_h': 1834, 'valuations_alone_fail': 2652, 'needs_more_than_max': 196, 'sharp_positive_pair': 196}
  largest first h: 2 (n,m,q,f,g,a0,a1): (1, 3, (0,), (0,), (0, 0, 1), 2, 0)
F_5, 1<=n,m<=3: {'morphisms': 45, 'squares': 2181, 'eventual_h': 709, 'valuations_alone_fail': 1472, 'needs_more_than_max': 80, 'sharp_positive_pair': 80}
  largest first h: 2 (n,m,q,f,g,a0,a1): (1, 3, (0,), (0,), (0, 0, 1), 2, 0)
F_7, 1<=n,m<=3: {'morphisms': 75, 'squares': 7995, 'eventual_h': 2559, 'valuations_alone_fail': 5436, 'needs_more_than_max': 252, 'sharp_positive_pair': 252}
  largest first h: 2 (n,m,q,f,g,a0,a1): (1, 3, (0,), (0,), (0, 0, 1), 2, 0)
No violation of (I) or (II) in the tested endosquares.
```

</details>

<details>
<summary>高さを変える無限小群と全ての分岐</summary>

$\alpha_{p^h}$ の元を $p^s$ 乗で高さ $h'$ に送る。$s+h'\ge h$ が必要で、等号のときだけ関係の一次部分が残る。$h=1,2,3$ から各頂点を選び、三閉路の各辺と逆方向の任意の部分集合に、零写像を含む全ての異なるこうした射を置く。接での残存、残りの高さ、零でない自己同型が順極限まで残るかをそれぞれ別のグラフで調べる。

```python
"""Characteristic p. At vertex v use B(alpha_{p^h[v]}) -> point.
Edges are written in the direction in which objects are transported, opposite
to the statement. The edge label s means x |-> x^(p^s), s=h[source] means 0.
These exponents also describe the lowest term for a nonzero additive polynomial.
"""
from itertools import product
from collections import Counter
def height(N,arrows):
    # First integer L for which there are no paths of length L.
    out=[[] for v in range(N)]
    for a,b in arrows:out[a].append(b)
    dp=[0]*N
    def dfs(x):
        if dp[x]<0:raise ValueError('cycle')
        if not dp[x]:
            dp[x]=-1
            dp[x]=1+max((dfs(y) for y in out[x]),default=0)
        return dp[x]
    try:return max(map(dfs,range(N)))
    except ValueError:return None
def thresholds(h,E):
    # T_{B(alpha)} has H^-1 Lie and H^0 the relation term, H^1=0.
    # H^0 is nonzero iff x^(p^(s+h[w])) equals the defining relation.
    b=height(len(h),[(v,w) for v,w,s in E if s+h[w]==h[v]])
    # Actual survival of a nonzero infinitesimal automorphism over the
    # affine universal test, by residual height. Remaining height never
    # exceeds the target height. All states are reachable from initial
    # tests of some height <=h[v].
    offsets=[sum(h[:v]) for v in range(len(h))]
    a=height(sum(h),[(offsets[v]+r-1,offsets[w]+r-s-1)
                     for v,w,s in E for r in range(s+1,h[v]+1)])
    # Failure of (c) requires a tail with accumulated exponent bounded,
    # hence eventually zero increments; conversely a zero-increment cycle
    # carries a nonzero automorphism forever. Independent Boolean test.
    reach={(x,y) for x,y,s in E if s==0}
    for z in range(len(h)):
        reach|={(x,y) for x,y in product(range(len(h)),repeat=2) if (x,z) in reach and (z,y) in reach}
    c=all((x,x) not in reach for x in range(len(h)))
    assert c==(a is not None)==(b is not None),(h,E,a,b,c)
    if c:assert b<=a<=sum(h)
    return a,b
def run():
    # Every graph includes a directed 3-cycle, plus 3 optional branches.
    pairs=[(0,1),(1,2),(2,0),(0,2),(1,0),(2,1)]
    count=Counter()
    for h in product(range(1,4),repeat=3):
        labels=[list(range(max(0,h[v]-h[w]),h[v]+1))+([-1] if j>=3 else [])
                for j,(v,w) in enumerate(pairs)]
        for L in product(*labels):
            E=[(v,w,s) for (v,w),s in zip(pairs,L) if s!=-1]
            count[thresholds(h,E)]+=1
    print('3-vertex graphs, all labels on a cycle plus 3 optional branches:',sum(count.values()))
    print('Histogram (first h, first H^0=0):',dict(count))
    print('No disagreement between (a), (b), and (c).')
    for N in (1,2,8,64,256):
        h=tuple(range(1,N+1))
        E=[(j,j+1,0) for j in range(N-1)]+[(N-1,0,N)]
        a,b=thresholds(h,E)
        assert (a,b)==(N,1)
        print('Cycle of heights 1..%d, final zero map: (first h, first H^0=0)=%s'%(N,(a,b)))
    print('Infinite ascending chain: H^0 zero in one step yet nonzero Lie automorphisms persist.')
if __name__=='__main__':run()
```

```text
3-vertex graphs, all labels on a cycle plus 3 optional branches: 31112
Histogram (first h, first H^0=0): {(None, None): 3060, (3, 3): 702, (2, 2): 2640, (1, 1): 216, (4, 3): 654, (3, 2): 6273, (2, 1): 4544, (5, 3): 957, (4, 2): 3531, (5, 2): 1962, (3, 1): 2484, (6, 3): 720, (6, 2): 2160, (7, 3): 588, (8, 3): 273, (9, 3): 348}
No disagreement between (a), (b), and (c).
Cycle of heights 1..1, final zero map: (first h, first H^0=0)=(1, 1)
Cycle of heights 1..2, final zero map: (first h, first H^0=0)=(2, 1)
Cycle of heights 1..8, final zero map: (first h, first H^0=0)=(8, 1)
Cycle of heights 1..64, final zero map: (first h, first H^0=0)=(64, 1)
Cycle of heights 1..256, final zero map: (first h, first H^0=0)=(256, 1)
Infinite ascending chain: H^0 zero in one step yet nonzero Lie automorphisms persist.
```

</details>

<details>
<summary>厚い中心を必要とする単項曲線と、三問で平方零の層数が必要になる例</summary>

標数2とし $\langle m,m+1\rangle$ の正規化を使う。$(u^m,u^{m+1})$ のブローアップは正規化である。§2.1 と同じ二乗の更新を使うと $c_i=1$ で足りる。指定した解の任意の延長を二乗すればよい。厚い中心は指数 $m-1$ が必要十分である。$j=m-2$ では $m(m-1)-1$ が抜け、$j\ge m-1$ では $jm$ 以上が全て現れる。

問1の冪零根基は二つの変数の差で生成される。$2^L$ 乗が零になる最小の $L$ は $\lceil\log_2 m\rceil$ である。実際、次数 $D<m$ では差を結ぶ辺はなく、$D\ge m$ なら次数 $D$ で差 $m,m+1$ の辺を使い $0$ から $D$ へ進める。$D=m$ は一辺、$D>m$ は $0$ から $i\to i+m+1\to i+1$ を $i<D-m$ で繰り返し、最後に $m$ 進む。

$s\ge1$ とし、$m=2^s+1$ なら $2^s<m$、$2^{s+j}$ の $m$ による商と余りは $0\le j\le s$ で $2^j-1$ と $m-2^j$ だから、初めて半群に入るのは $j=s$。従って真の R は $2s$、(5) の問0は $s^2+4s+2$。大きな指数の行はこの公式の整数計算で、小例でのイデアル列挙と区別した。

問0で一点から $k[t]/t^m$ のスペクトルへの包含、問1で $2^L$ 乗写像、問2で $B\alpha_{2^L}$ を使うと、それぞれ二乗の更新で平方零の層数が必要になる。最初の例で求めるのは $t^{2^j}=0$、後二者では $2^L$ 乗で初めて消える差および普遍自己同型の消滅である。

```python
"""Reduced monomial cusps, their blow-ups and three nilpotent-layer equality examples.
All examples over an algebraically closed field of characteristic two.
Normalization p: Spec k[u] -> Spec k[t^m,t^(m+1)]; F,G double all exponents.
"""
from collections import Counter
def ceil2(n):return (n-1).bit_length()
def inH(m,d):return d//m>=d%m
def ideal(m,d,j):
    # Degree d in (t^m,t^(m+1))^j iff d in H and floor(d/m)>=j.
    return d>=j*m and inH(m,d)
def firstN(m):
    # For j>=m-1 every exponent >=j*m belongs to H. The immediately
    # preceding j fails at exponent m*(m-1)-1. Higher cohomology on this
    # affine blow-up vanishes. Verify the transition by an independent test.
    j=m-1
    assert not ideal(m,j*m-1,j-1)
    for d in range(j*m,(j+1)*m):
        assert any(inH(m,d-j*m-i) for i in range(j+1))
    return j
def q1(m,d):
    # In the homogeneous degree d part of the tensor product, two
    # monomials are equal iff their u-exponents are connected by
    # differences +/-m, +/-(m+1) within [0,d].
    stack=[0];seen={0}
    while stack:
        i=stack.pop()
        if i==d:return True
        for j in (i-m,i+m,i-m-1,i+m+1):
            if 0<=j<=d and j not in seen:seen.add(j);stack.append(j)
    return False
def cusp(m,full=True):
    N=firstN(m) if full else m-1
    # Reduced input atlas for q0 is the cusp itself. Blow-up in I is
    # Spec k[t], with I^j O_Bl=t^(jm) k[t]. The thick center has nilideal
    # I/I^N, exact exponent N, so log2-ceiling layers by successive squaring.
    l0=ceil2(N)
    # Q1 atlas is Spec k[u,v]/(u^m-v^m,u^(m+1)-v^(m+1)).
    # Its reduction is the diagonal; the nilradical is generated by u-v.
    # (u-v)^(2^L) vanishes precisely at the first passing q1 length.
    if full:
        l1=next(L for L in range(m+1) if q1(m,1<<L))
        assert l1==ceil2(m)
    else:l1=ceil2(m)
    # b0=b1=0, r0=1, r1=0, c0=c1=1, a2=0.
    # After one doubling, any partial lift modulo a square-zero ideal
    # extends by squaring any representative. The same holds for equality.
    a1=l1;d0=a1
    a0=2*d0+l0*(1+d0)
    # A lift on a faithfully flat cover forces t^d in the ring: the ratio
    # t^((m+1)d)/t^(md) descends by faithful flatness and a nonzero divisor.
    ah=next(L for L in range(2*ceil2(m)+1) if inH(m,1<<L))
    assert l1<=ah<=a0 and inH(m,1<<a0)
    return N,l0,l1,ah,a0
def layers():
    # Y_m=Spec k[t]/t^m, X_m likewise. q0: * -> Y_m, G(t)=t^2.
    # q1: X_m -> *, F(x)=x^2. q2: B(alpha_{2^L}) -> *, F=Frobenius.
    # All three have b=0 and c=1 for the respective question.
    # q1: this atlas has nilideal (x,y), exact exponent 2m-1, one spare layer.
    count=Counter()
    for m in range(2,4097):
        exact=next(L for L in range(14) if 2**L>=m)
        assert exact==ceil2(m)
        count[0,ceil2(m)-exact]+=1
        count[1,ceil2(2*m-1)-exact]+=1
        assert ceil2(2*m-1)>=exact
    for L in range(1,257):
        # Smooth atlas for the inertia stack is A^1 x alpha_{2^L}.
        # Its nilideal has exponent 2^L. Frobenius^r is zero iff 2^r>=2^L.
        assert ceil2(2**L)==L and (1<<(L-1))<2**L
        count[2,0]+=1
        # A second q1 family: p:A^1 -> A^1 given by t |-> t^(2^L).
        # The input atlas has ideal (u-v) of exact exponent 2^L, and
        # F=G=squaring kills all differences precisely after L steps.
        count[1,0]+=1
    print('Nilpotent layers: (question, bound - actual threshold):',dict(count))
def run():
    C=Counter()
    for m in range(2,257):
        N,l0,l1,ah,a0=cusp(m)
        C['cases']+=1;C['h later than q1']+=int(ah>l1)
        C['N=1 insufficient']+=int(N>1)
    print('Blow-up normalization m=2..256:',dict(C))
    for t in (1,2,3,5,7,16,32,64,128,256):
        m=2**t+1
        row=cusp(m,t<=7)
        assert row==(2**t,t,t+1,2*t,t*t+4*t+2)
        print('m=2^%d+1: (N,l0,l1,first h,a0)='%t,row)
    layers()
if __name__=='__main__':run()
```

```text
Blow-up normalization m=2..256: {'cases': 255, 'h later than q1': 240, 'N=1 insufficient': 254}
m=2^1+1: (N,l0,l1,first h,a0)= (2, 1, 2, 2, 7)
m=2^2+1: (N,l0,l1,first h,a0)= (4, 2, 3, 4, 14)
m=2^3+1: (N,l0,l1,first h,a0)= (8, 3, 4, 6, 23)
m=2^5+1: (N,l0,l1,first h,a0)= (32, 5, 6, 10, 47)
m=2^7+1: (N,l0,l1,first h,a0)= (128, 7, 8, 14, 79)
m=2^16+1: (N,l0,l1,first h,a0)= (65536, 16, 17, 32, 322)
m=2^32+1: (N,l0,l1,first h,a0)= (4294967296, 32, 33, 64, 1154)
m=2^64+1: (N,l0,l1,first h,a0)= (18446744073709551616, 64, 65, 128, 4354)
m=2^128+1: (N,l0,l1,first h,a0)= (340282366920938463463374607431768211456, 128, 129, 256, 16898)
m=2^256+1: (N,l0,l1,first h,a0)= (115792089237316195423570985008687907853269984665640564039457584007913129639936, 256, 257, 512, 66562)
Nilpotent layers: (question, bound - actual threshold): {(0, 0): 4095, (1, 1): 4095, (2, 0): 256, (1, 0): 256}
```

</details>

<details>
<summary>中心を厚くして次元を下げる手順を再帰的に使う</summary>

上の曲線の環を $R_0$ とし、$A_d=k[u,t_1,\ldots,t_d]$、$R_d=R_{d-1}+t_d A_d$ とする。$d>0$ なら中心 $(t_d,t_du)$ のブローアップは $A_d$ のスペクトルで、$t_d$ のチャートだけで足りる。$u^m\in R_d$ を使った。$j$ 乗を $t_d^j$ で割った部分は $\sum_{i=0}^j u^i R_d$ であり、これが $A_d$ になる最小の $j$ は $m-1$。従って厚い中心の被約化は $R_{d-1}$ のスペクトルで、冪零根基の指数は $m-1$。この提示で $r_0=d+1$ となる。最後の5行は整数式の評価である。

```python
"""Recursion in (III) with a genuinely thick center at every depth, char. 2.

A_d = k[u,t_1,...,t_d], R_0=k[u^m,u^(m+1)], R_d=R_{d-1}+t_d A_d.
Equivalently R_d consists of all monomials except pure powers u^j for
j outside the numerical semigroup H=<m,m+1>. Normalize Spec R_d by
Spec A_d, and double exponents for F,G. For d>0 blow up I=(t_d,t_d u).
The t_d chart is the entire blow-up since (t_d u)^m = t_d^m u^m,
and has ring R_d[u]=A_d. On this affine chart I^j O=t_d^j A_d.
The ideal I^j in R_d is t_d^j (R_d + ... + u^j R_d).
Its saturation holds exactly from N=m-1 onward. The thick center
R_d/(t_d^N A_d) has reduction R_{d-1}, and nilradical of exponent N.
At d=0 use I=(u^m,u^(m+1)) as in the cusp example.

Q1 has homogeneous ring k[u,v,t_1,...,t_d] modulo u^m-v^m,
u^(m+1)-v^(m+1), and t_i(u-v). The extra relations do not change
whether u^D=v^D. Thus the same q1 threshold as at d=0.
"""
from itertools import product

def inH(m,e):
    return e>=0 and e//m>=e%m
def inR(m,e,t):
    return e>=0 and (any(t) or inH(m,e))
def member(m,e,t,j):
    # t is an exponent vector for t_1,...,t_d.
    if t and t[-1]<j:return False
    if t:rest=t[:-1]+(t[-1]-j,)
    else:rest=();e-=j*m
    return any(inR(m,e-i,rest) for i in range(j+1))
def normalized(m,e,t,j):
    return t[-1]>=j if t else e>=j*m
def audit(m,d):
    N=m-1
    # Check saturation and its failure one step before, including mixed
    # monomials of earlier parameters. Exponents >=m(m-1) in u are automatic.
    for j in (N-1,N,N+1):
        discrepancies=0
        for t0 in product(range(2),repeat=max(0,d-1)):
            for last in ([j-1,j,j+1] if d else [0]):
                if last<0:continue
                t=t0+(last,) if d else ()
                for e in range(m*(m-1)+2+(0 if d else m*j)):
                    old=member(m,e,t,j);new=normalized(m,e,t,j)
                    assert not old or new
                    if new and not old:discrepancies+=1
        assert (discrepancies==0)==(j>=N)
    # Nonzero monomial in each power of the nilradical below N.
    for j in range(1,N+1):
        assert member(m,0,(0,)*(d-1)+(j,),N)==(j==N) if d else member(m,j*m,(),N)==(j==N)
    return N
def bounds(m,d):
    L=(m-2).bit_length(); a1=(m-1).bit_length()
    r=d+1;l=r*L
    a0=2*r*a1+l*(1+a1)
    # The first h is constrained by the pure u-coordinate, and it works
    # simultaneously on all other coordinates since all t_i belong to R_d.
    h=next(j for j in range(2*a1+1) if inH(m,1<<j))
    assert h<=a0 and a1<=h
    return r,l,a1,a0,h
if __name__=='__main__':
    count=0
    for m,d in product(range(2,16),range(6)):
        audit(m,d); bounds(m,d); count+=1
    print('Monomial ideal comparison at N-1,N,N+1, including thick-center exponent:',count,'cases.')
    for m,d in [(3,2),(7,5),(9,8),(257,63),(2**128+1,1023)]:
        print('m, dimension, (r0,l0,a1,a0,first h):',m,d+1,bounds(m,d))
```

```text
Monomial ideal comparison at N-1,N,N+1, including thick-center exponent: 84 cases.
m, dimension, (r0,l0,a1,a0,first h): 3 3 (3, 3, 2, 21, 2)
m, dimension, (r0,l0,a1,a0,first h): 7 6 (6, 18, 3, 108, 3)
m, dimension, (r0,l0,a1,a0,first h): 9 9 (9, 27, 4, 207, 6)
m, dimension, (r0,l0,a1,a0,first h): 257 64 (64, 512, 9, 6272, 16)
m, dimension, (r0,l0,a1,a0,first h): 340282366920938463463374607431768211457 1024 (1024, 131072, 129, 17303552, 256)
```

</details>

<details>
<summary>高次コホモロジーだけが残る射影的な例</summary>

[反証済み no-go] 標数零の滑らかな平面 Fermat 曲線 $C$（次数 $m\ge4$）のアフィン錐を頂点でブローアップする。これは $\mathcal O_C(-1)$ の全空間である。次数 $j$ 以上の関数の大域切断には不足がない。しかし次数 $r\ge j$ の一次コホモロジーには
$$
 H^1(C,\mathcal O_C(r))=H^2(\mathbb P^2,\mathcal O(r-m))
$$
がある。平面超曲面の短完全列で分かる。三変数の指数が全て負で和が $r-m$ の単項式が基底となる。従って $j=m-2$ から初めて消える。低次の非零類は対応する厚みで自明化できる加法群の束を与えるが、アフィンの元の空間には降りない。

[有限計算で支持された予想] 各項の次元を列挙し、総和の二項係数と比較した。

```python
"""Non-affine blow-up guard test. Characteristic zero, smooth plane curve C of
degree m and R=k[x,y,z]/(x^m+y^m+z^m), I=(x,y,z). Bl_I Spec R is the
total space of O_C(-1) with exceptional zero section E. For j>=0:

  H^i(Bl,O(j)) = direct sum over r>=j of H^i(C,O_C(r)).
  H^0(C,O_C(r))=R_r, so Gamma(Bl,O(j))=I^j at all j.
  H^1(C,O_C(r))=H^2(P^2,O(r-m)), by the plane hypersurface exact sequence.

The Cech basis in H^2 consists exactly of Laurent monomials with three
strictly negative exponents summing to r-m. Hence N=m-2 is forced by H^1.
For N'<N, a nonzero class of weight N' in H^1(Bl,O) gives a G_a-torsor
trivial on E_(N') but unable to descend from the affine base. This is a
failure of an overly weak gluing lemma without the higher-cohomology
condition, not a counterexample to the claimed bound.
"""
from math import comb

def basis(m,r):
    for x in range(1,m-r-1):
        for y in range(1,m-r-x):
            z=m-r-x-y
            if z>=1:yield (-x,-y,-z)
def rank(m,r):return comb(max(0,m-r-1),2)
def compute(m):
    dims=[]
    for r in range(m+2):
        d=sum(1 for _ in basis(m,r));dims.append(d)
        assert d==rank(m,r)
        # Normal forms mod x^m+y^m+z^m have x-degree <m.
        nr=sum(r-x+1 for x in range(min(m,r+1)))
        assert nr==comb(r+2,2)-comb(max(0,r-m+2),2)
    # Classes vanishing on E_j have exactly weights >=j.
    for j in range(m+1):assert sum(dims[j:])==comb(max(0,m-j),3)
    N=next(j for j in range(1,m+1) if not sum(dims[j:]))
    assert N==m-2
    return N,sum(dims[1:]),sum(dims[N-1:]),sum(dims[N:])
if __name__=='__main__':
    cases=[compute(m) for m in range(4,129)]
    print('Degree 4..128, global sections saturated at j=1 but H^1 fails in all',len(cases),'cases.')
    print('m : (N, kernel at 1, kernel at N-1, kernel at N)')
    for m in (4,5,10,31,64,128):print(m,cases[m-4])
    print('Minimal guard witness m=4, r=1, Cech exponent:',list(basis(4,1)))
```

```text
Degree 4..128, global sections saturated at j=1 but H^1 fails in all 125 cases.
m : (N, kernel at 1, kernel at N-1, kernel at N)
4 (2, 1, 1, 0)
5 (3, 4, 1, 0)
10 (8, 84, 1, 0)
31 (29, 4060, 1, 0)
64 (62, 39711, 1, 0)
128 (126, 333375, 1, 0)
Minimal guard witness m=4, r=1, Cech exponent: [(-1, -1, -1)]
```

</details>


<details>
<summary>査読1の別解法　連立方程式と冪等な像</summary>

[有限計算で支持された予想] $X$ を $B(C_2^2)$ 二成分、$Y$ を $BC_2$ 一成分または二成分とする一頂点一辺で全ての可換な表を取った。$h$ の列を未知数とする階数判定と、周期に入った冪等元の像の上での同値判定が79,040件で一致。成功した10,304件中、最大を超えたもの364件、意味側一成分の同値で正の二数の和に達したもの36件。

```python
from itertools import product
from collections import Counter
from functools import lru_cache
def rank(rows):
    pivots={}
    for n in rows:
        while n:
            i=n.bit_length()-1
            if i not in pivots:
                pivots[i]=n
                break
            n^=pivots[i]
    return len(pivots)
def dot(a,x):
    return (a&x).bit_count()&1
def apply(M,x):
    return (M[0] if x&1 else 0) ^ (M[1] if x&2 else 0)
def mapform(c,M):
    return dot(c,M[0]) + 2*dot(c,M[1])
def compose(M,N):
    return (apply(M,N[0]),apply(M,N[1]))
I=(1,2)
V=range(4)
mats=list(product(V,repeat=2))
# One-loop examples with X two copies BV, Y one or two copies B(C_2).
# p_i consists of an object index and a linear form. F and G arbitrary compatible.
# First R via solving a simultaneous GF(2)-linear system for its unknown columns.
# Limiting equivalence independently from eventual idempotent images of F,G.
def examine(p,F,G):
    limits=[None]*4
    powers={}
    X=tuple((i,I) for i in range(len(F)))
    Y=tuple((i,1) for i in range(len(G)))
    while (X,Y) not in powers:
        powers[X,Y]=len(powers)
        ok0=ok1=ok2=diag=True
        for y,(w,g) in enumerate(Y):
            target={i for i,(v,_) in enumerate(p) if v==w}
            inputs=[(X[i],u) for i,(v,u) in enumerate(p) if v==y]
            seen={j for (j,M),u in inputs}
            if not target:ok0=False
            if len(seen)>1 or (g and any(not p[j][1] for j in seen)):ok1=False
            for (_,M),u in inputs:
                if any(apply(M,x) for x in V if not dot(u,x)):ok2=False
            def solve(j):
                # H(1) unknown vector, equations in its two entries and RHS.
                rows=[p[j][1]+4*g]
                for (_,M),u in inputs:
                    for bit,x in product(range(2),range(2)):
                        rows.append((dot(u,1<<x)<<bit) + 4*dot(M[x],1<<bit))
                return rank(rows)==rank(a&3 for a in rows)
            if not any(seen<={j} and solve(j) for j in target):diag=False
        for i,ok in enumerate((ok0,ok1,ok2,diag)):
            if ok and limits[i] is None:limits[i]=len(powers)-1
        X=tuple((F[j][0],compose(F[j][1],M)) for j,M in X)
        Y=tuple((G[j][0],g*G[j][1]) for j,g in Y)
    # Choose idempotent power and restrict p to its image.
    onset=powers[X,Y]; cycle=len(powers)-onset
    X,Y=next((U,W) for (U,W),d in powers.items() if d>=onset and d%cycle==0)
    xs={i for i,_ in X};ys={i for i,_ in Y}
    eq=len({p[i][0] for i in xs})==len(xs)==len(ys)
    for i in xs:
        z,u=p[i]
        eq &= rank(X[i][1])==Y[z][1]==int(bool(mapform(u,X[i][1])))
    a,b,c,L=limits
    assert eq==(L!=None)==(None not in limits[:3]),(limits,p,F,G)
    if eq:
        equivG=len({j for j,g in G if g})==len(G)
        assert max(a,b,c)<=L<=b+c+(0 if equivG else a)
    return tuple(limits)
def test():
    C=Counter()
    for n in (1,2):
        options=list(product(range(n),V))
        for p in product(options,repeat=2):
            for G in product(product(range(n),range(2)),repeat=n):
                maps=[]
                for j,r in p:
                    l,k=G[j]
                    maps.append([(i,M) for i,(z,u) in enumerate(p) if z==l
                                   for M in mats if mapform(u,M)==k*r])
                for F in product(*maps):
                    a,b,c,L=examine(p,F,G)
                    C['total']+=1;C['pass' if L is not None else 'fail']+=1
                    if L is not None:
                        if L>max(a,b,c):C['beyond_max']+=1
                        if a and b and c and L==a+b+c:C['sharp_triple']+=1
                        if b and c and L==b+c and n==1 and G[0][1]:C['sharp_pair']+=1
    print(C)
if __name__=='__main__':test()
```

```text
Counter({'total': 79040, 'fail': 68736, 'pass': 10304, 'beyond_max': 364, 'sharp_pair': 36})
```

</details>

<details>
<summary>査読1の別解法　巡回群、単項曲線の階数、直積環、校正式の値</summary>

[有限計算で支持された予想] 巡回群は各剰余類の代表の選び方を直接探索する。単項曲線は次数ごとの関係の行列を使う。校正式の観測は、$t=1,8$ と各入力 $-1,0,1$ の双対数の値を使う。二更新後の補正は $t^2,t^3$ の線形結合で、各変数の次数は2以下なのでこれで区別できる。補正が残るのは $40+48=88$ 組。

```python
from itertools import product
from collections import Counter
def rank(rows):
    pivots={}
    for n in rows:
        while n:
            i=n.bit_length()-1
            if i not in pivots:
                pivots[i]=n
                break
            n^=pivots[i]
    return len(pivots)
# For cyclic components BH_j -> BC2 with the C4 non-split extension,
# coherence of a lift is the inhomogeneous cocycle equation for (C2 -> C2).
# If a value b in C2 is requested, the chart H with order d can
# realize it by some local lifts l; for a section the 2-cocycle has to split.
def chart(d,q):
    if not d:return False,False,False
    B=range(2 if q else 1)
    lifts=[[i for i in range(d) if i%2==a] for a in B]
    horn=any(all((f[i]+f[j])%d == f[(i+j)%len(B)]
                 for i,j in product(B,repeat=2)) for f in product(*lifts))
    return True,all(lifts),horn
def check_cyclic(a,b,c):
    n=a+b+c
    H=[0]*a+[1]*b+[4]*c+[1]
    ans=[]
    for L in range(n+1):
        q0=q1=q2=R=True
        for i in range(n+1):
            j=min(i+L,n)
            obj,ar,horn=chart(H[j],j<n)
            q0 &= obj
            if H[i]:q1 &= ar
            # Difference choices modulo 2 represented by bit 2.
            if H[i]==H[j]==4:q2=False
            R &= horn
        ans.append((q0,q1,q2,R))
    return tuple(r.index(True) for r in zip(*ans))
for a,b,c in product(range(7),repeat=3):
    assert check_cyclic(a,b,c)==(a,b,c,a+b+c)
print('Cyclic q0,q1,q2,R passed 343 triples')
# For a cusp, H homogeneous degree D relations by linear algebra over F2.
# Use vector space with generators u^a v^(D-a), a=0..D.
def rel(m,D):
    rows=[(1<<a) ^ (1<<(a+i)) for i in (m,m+1) for a in range(D-i+1)]
    return rank(rows)==rank(rows+[1^(1<<D)])
def check_cusp(m):
    T=4*m*m
    R={i*m+j*(m+1) for i,j in product(range(T//m+1),repeat=2) if i*m+j*(m+1)<=T}
    q1=next(i for i in range(m) if rel(m,2**i))
    assert q1==(m-1).bit_length()
    N=None
    for j in range(m):
        I={r+j*m+l for r in R for l in range(j+1) if r+j*m+l<=T}
        if I==set(range(j*m,T+1)):N=j;break
    assert N==m-1
    h=next(i for i in range(m+2) if 2**i in R)
    s=(m-1).bit_length()-1
    if m==2**s+1:assert h==max(1,2*s)
    return q1,h,N
rows=[check_cusp(m) for m in range(2,50)]
print('Cusp via independent ranks and sumsets:',len(rows), 'h>q1',sum(h>q for q,h,N in rows),'N>1',sum(N>1 for _,_,N in rows))
# Distinct rule tags on Spec(k x k); descent can mix two tags.
mixed=set(product(range(3),repeat=2))
global_names={(x,x) for x in range(3)}
assert len(mixed-global_names)==6
print('Rule tags over k x k:',len(global_names),len(mixed))
# Independent tallies for all named coefficients of the two-step Q-law.
# Normalize s=u^2,t=u^3. At u=1 and 2, test values as pairs (body,delta)
# at x,y=0,1,-1. The body is linear and the first correction quadratic;
# after two steps their powers of u^3 are 2,3, so these samples separate all.
edges=list(product((1,-1),(False,True),(False,True)))
def step(t,vec,e):
    a,s,q=e
    if len(vec)==1:
        (x,dx),=vec
        body=(x,a*x)
        tang=(dx,a*dx)
        Q=(x*x,a*x*x)
        if s:body=body[::-1];tang=tang[::-1]
    else:
        (x,dx),(y,dy)=vec[::-1] if s else vec
        body=(x+a*y,)
        tang=(dx+a*dy,)
        Q=(x*y,)
    return tuple((t*b,t*(d+q*z)) for b,d,z in zip(body,tang,Q))
for num in (1,2):
    tally=Counter()
    for e,f in product(edges,repeat=2):
        sig=tuple(step(t,step(t,[(x,0) for x in V],e),f)
              for t in (1,8) for V in product((-1,0,1),repeat=num))
        tally[sig]+=1
    print('Q-law:',num,len(tally),sum(cnt for sig,cnt in tally.items() if any(d for out in sig for b,d in out)))
```

```text
Cyclic q0,q1,q2,R passed 343 triples
Cusp via independent ranks and sumsets: 48 h>q1 39 N>1 47
Rule tags over k x k: 3 9
Q-law: 1 17 40
Q-law: 2 32 48
```

</details>

<a id="review3"></a>

### 6.1　第3回の判定と圧縮

[紙上証明済み・査読通過] **系譜。** 第1回の精度別の成功と一様長の差 → 第2回の付値環と微小な変化による相対判定 → 元の端点が消える例 → 第3回の全ての許容変更を残す有限の構文と、同じ区間での履歴復元。三問の最大では群の拡大に敗れ、和なら必ず足りる。付値環と T の二次数は判定に、局所的な証拠は数値の評価に使う。

| 独立査読 | 中心（§4 と適用） | 部分結果 | 確認と反映 |
|---|---|---|---|
| 1　厳密性 | No major findings | No major findings | §6 の七検算を再現し、別法でも照合。直積環の式の選択、係数1、指数の範囲を明記 |
| 2　新規性と波及 | No major findings | No major findings | A の相対有限決定と B の有限規則。零段と一運用ごとの関係を明記 |
| 3　工学 | No major findings | No major findings | 個別式の二段と登録全体の11回を区別。13回の見積りは下限でないことを明記 |

| 照合 | 第3回での根拠 |
|---|---|
| 1 多世界、2 一般性 | §6 の独立反証・別解法と §4.2 の最良性。非可換群、任意標数、非被約な Law、可変な欄を含む |
| 3 証明の壁、4 新規性 | §§2.1、4.2、5.4 の失敗を二方向の判定と段数の加算で解消 |
| 5 波及、6 工学、7 査読 | §§4.4、5.1–5.3 と本節の三件 |
| 固有1 | §1.1 の動く型と比較に同じ検査。B では意味の同値と各版の有限型表示が前提 |
| 固有2 | A の問題13.10 の相対的な有限決定と (G10)–(G11)、B の問題8.10 を前進。問題E.1 の全範囲、C は含めない |
| 固有3 | 二台の校正系で、履歴と許容変更の双方に同じ一年分の保存案を採用できる。§3.4 の横断照合も参照 |

[開予想] **引継ぎ。** 残す結果は (4) の最良性と (5) の評価、退けた説明は局所の最大で済む説と無限の式が必要とする説である。次に判別する一問は、**各閉路を別々に繰り返して得る復元・完全性から、任意の切替えで同じ結論が従うか**。この強化はまだ自然に試せるため、ここでは最終認定を保留する。

<a id="period"></a>

## 7　周期と一度の切替えから、全ての運用の有限窓へ

[紙上証明済み・査読通過] **第4回の主張。** [n1039][n39] §§8.1, 8.10, 17.1 と同じく **任意の体** $k$ 上の有限型アフィン対角の代数的スタックを有限有向グラフに置く。辺は逆向きの任意の射。無限に続けられない頂点を除き、閉路から到達できる頂点 $V_\infty$ から始める。これで各頂点の前後へ無限に延ばせる。以下、射の間の式は2同型を許し、同値の逆には準逆を使う。道 $w:a\to z$ で $F_w:X_z\to X_a$ とする。

**周期の入力。** 各非空閉路 $c$ に対し、同じクラスの $Y_c$ と $i_c:Y_c\to X_v$、$r_c:X_v\to Y_c$、自己同値 $u_c$ があり
$$
 r_c i_c\simeq1,\qquad F_c i_c\simeq i_c u_c,\qquad
 r_c F_c\simeq u_c r_c,\qquad F_c^a\simeq i_c u_c^a r_c\quad(a\gg0)
$$
を満たすことを求める。これが (G12) である。さらに閉路 $c,d$ の基点間の道 $p$ 全てで、$r_c F_p i_d$ が同値であることを求める。これが (G13)。空の $p$ も許す。単純閉路には限らない。

**結論。** この入力があることと、同じクラスで (G10)–(G11) が得られることは同値である。より詳しくは、各頂点に一つずつ
$$
 R_v=r_c F_p:X_v\longrightarrow Y_c,\qquad
 J_v=F_t i_d:Y_d\longrightarrow X_v
$$
を選ぶ。過去の閉路から来る道 $p$、未来の閉路へ至る道 $t$ は、各選択で変えてよい。§2 の判定 R とは添字または合成で区別する。語 $w:a\to z$ の検査を
$$
 F_w \ \simeq\
 F_w J_z\, (R_a F_w J_z)^{-1} R_a F_w
 \tag{8}
$$
とする。**全語が (8) を通る共通の正の長さが存在し、その最小値は (G10)–(G11) の最小窓に等しい。** 分解は $q_w=(R_a F_w J_z)^{-1}R_a F_w$ と $j_w=F_w J_z$ で与えられる。ここでの同型は全ての試験の間で自然でなければならない。

これで [n1039][n39] §17.2 の N1 と合わせると、北極星候補Ⅰ の 1、2、3 が同値になる。とくに §17.7 の標数零の $[\mathbb A^m/\mathbb G_a]$ で、作用や辺の群方向の式に制限はない。非可逆変更そのものを、両端点と比較を含むスタックとして各頂点に置いてもよい。既知の (G12)–(G13) から結果を導く部分を以下で示す。閉路の長さを有限個に制限する判定法や、体を決めずに自然同型の存在を判定するアルゴリズムまでは与えない。

[第4回の事前予測](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8641#issuecomment-8255095527)で比較した三説のうち、単純閉路だけにする説と全版で同じ意味への読取りが必須とする説の反例は §9 に置く。§8 は (8) で得た窓と、変更を表す有限の構文に必要な段数の関係を扱う。

### 7.1　ある区間で必要な分解

[紙上証明済み・査読通過] まず (G12)–(G13) の下で (8) を満たす語を考える。一般に $F=A B$ と書けて $R_a A$ と $B J_z$ が同値なら、二つの準逆を消して (8) を得る。逆に (8) で $A=F_w J_z$、$B=(R_a F_w J_z)^{-1}R_a F_w$ とすれば両方が同値になる。この $A,B$ を使えば $R_a,J_z$ を別の選択に替えても、(G13) により同じ二つの同値が得られる。前後に任意の道を足しても同じ議論が使える。特に失敗は連続部分へ移る。

長さ $B$ で (8) が通るとする。隣接する二語 $w,w'$ で $q_w j_{w'}$ が同値となる。整合列を $B$ 段ずつに区切り、間に分解の中間項を挿入して中間項だけを残す。抜いた段は右からの制限で一意な同型を除いて補える。残る列は全て同値で、第一項への射影が同値。これが (G11) の $q_w\pi_B$ である。

逆に (G10)–(G11) の任意の分解 $F_w=j_w q_w$ を使う。続きとして $t d^\infty$ を取ると、その整合列の $X_z$ への射影は $J_z$ によって与えられる。周期では十分な冪ごとに (G12) の分解を挿入すればよい。従って $q_w J_z$ は同値で、$R_a F_w J_z$ の同値性から $R_a j_w$ も同値となる。これで長さを変えず (8) が従う。(G12)–(G13) 自体の必要性は [n1039][n39] の G17 を使った。

同じ G17 の連続部分の条件も確認できる。長さ $B$ の語 $w$ が $c=w p$ と閉じるとき、$J_z=F_p i_c$ を選べば $F_w J_z\simeq i_c u_c$。よって (8) から $F_w$ は $i_c$ を通る。十分長い道はどこか一つの強連結成分に $B$ 辺以上続けてとどまるので、この形の $w$ を含む。

**残るのは、失敗する長い語がいつか尽きること。** 語の順序で右から左に辺を適用していく。§7.2 で、固定した有限精度では比較がいつか持ち上がり、余分な自己同型も消えることを使う。§7.3 で非一意な選択や厚みを処理し、§7.4 で一つの余次元1の入力に絞る。§7.5 でその入力の軌跡が真の閉部分に任意の高い次数で近づき続ける可能性を排し、§7.6 で一般点の比較から分母を除く。有限精度の長さの上限を初めから仮定する箇所はない。

### 7.2　精度ごとの比較と、固定入力での選択の一致

[紙上証明済み・査読通過] 任意の代数閉体拡大 $K$ と、剰余体 $K$ の長さ $\le m$ の局所 Artin $K$ 代数 $A$ を使う。次の二命題が一つの長さ $b_m\ge1$ 以上の全ての語 $w$ と、任意の読取り $R=R_a$ で成り立つ。

* $x,x'\in X_z(A)$ と $R F_w x\simeq R F_w x'$ の**指定した**比較があれば、それに写る $F_w x\simeq F_w x'$ がある。
* $h\in\operatorname{Aut}(x)$ が $R F_w h=1$ なら $F_w h=1$。

これは [G-143][143] §23.2 の二つの検査である。後者は、$F_w x$ の全自己同型が $F_w$ で来るとは言っていない。念のため使用する一様性を確認する。

<details>
<summary>固定精度での導出と体の拡大</summary>

[紙上証明済み・査読通過] 長さを一つ固定し $\bar k$ 上で積の構造定数を動かす。極大イデアルの基底と単位を指定し、極大イデアルの冪零性を課すと有限型の基底と有限自由な普遍代数を得る。二対象、または自己同型を持つ一対象の空間をこの代数に沿い係数制限する。アフィンの滑らかなアトラスと同型空間は積の表で係数制限でき、滑らかさはアフィンの冪零持ち上げ、全射性は幾何点での局所 Artin 環の持ち上げで確認できる。従って有限型スタックである。

二対象がどれかの $R$ への比較を全ては持ち上げられない、または自己同型が非自明でどれかの $R$ により消える、という失敗を追う。失敗が出る前の入力でも $R F_e$ を使えば失敗している。長さが有界でなければ、全部分語で失敗し得る再出する無限列を取れる。ここで再出とは、出現する各有限語が有界間隔で繰り返されること。全ての有限部分が失敗し得る片側無限列は有限分岐性で存在し、その閉なシフト不変集合の中に極小な非空閉不変集合を取ればよい。ある語をいくらでも長く避けられると、その語なしの列を含む真の閉不変部分集合ができる。

列に現れる有限語の一位置に印を付け、その語の全ての失敗例で印の位置に来る値の閉包を取る。頂点を固定して非空で包含極小の閉包を取る。語を延ばしても同じ閉包になる。印の二度の出現を含む語で考えると、印の間の閉路はこの閉包をそれ自身に稠密に写す。十分な冪の像は稠密な構成可能集合だから、非空開集合を含む。他方 (G12) を通った対象も自己同型も、どの読取りとの合成でも (G13) により失敗できない。開集合には実際の失敗例があり、$\bar k$ での像への持ち上げは有限型のファイバーで取れるので矛盾する。

ここで $R$ を一斉に量化した失敗集合の構成可能性は使わない。体を拡大して失敗が出れば、そのときの一つの $w,R$ については有限型の同型空間の像とその補集合で失敗を記述できる。従って $\bar k$ でも失敗する。各長さの最大を取れば $b_m$ となる。

</details>

[紙上証明済み・査読通過] **固定した左向きの列での問題。** 出発点の未来から来る $J:Y\to X_0$ を一度決める。$n$ 段までの合成を $T_n:X_0\to X_n$、$J_n=T_n J$ と書く。添字は適用の順である。入力 $x:S\to X_0$ に対し、求めるのは
$$
 P_n(x) = S\times_{T_n x,\, X_n,\, J_n}Y,
 \qquad (y,\theta:T_n x\simeq J_n y)
 \tag{9}
$$
の切断である。二組が同じとは $Y$ での同型が $\theta$ を保つことである。$J_n$ は $R J_n$ が同値となる $R$ を持つ。よって $y$ と $R\theta$ を固定した標準の一組に一意に同一視できる。残るのは二つのアフィンな同型空間の間の射のファイバーであり、$P_n$ は $S$ 上アフィンかつ有限表示である。次の合成 $M:X_n\to X_{n'}$ で $(y,\theta)$ を $(y,M\theta)$ に送る。入力が恒等射なら、切断の存在は (8) と同値である。

**ある段の二解は、その先の共通の有限段で一致する。** まず $n$ を固定する。$P_n\times_S P_n$ の二解で $h=\theta'\theta^{-1}$ とする。長さ $\le m$ の上記試験上、$R M J_n$ が同値なので $R M h$ を唯一の $Y$ の矢 $\gamma$ に戻せる。$(J_n\gamma)^{-1}h$ に第二の検査を使うと $M h=M J_n\gamma$ となる。ここでは $|M|\ge b_m$ を使う。従って二解は (9) で一致する。

全試験での一致に戻すには、**この固定した二解の空間だけ**を調べる。普遍入力 $S=X_0$ で取り、代数閉包上で有限型アフィンの滑らかなアトラスを取る。座標環 $A_0$ の随伴素イデアル $\mathfrak p$ ごとに、局所環で極大イデアルの十分高い冪とその環のソクルの共通部分が零になる。ソクルは極大イデアルで殺される有限次元部分空間であり、Krull の共通部分定理を使った。これら有限個の Artin 商への写像の核は全体でも零である。非零の核があればその随伴素イデアルで局所化して非零のソクルを含むからである。

各商には基礎体を含む係数体が取れる。代数閉体上の有限生成の剰余体は分離生成なので、分離超越基底を持ち上げてから有限分離拡大を持ち上げればよい。係数体を代数閉包まで忠実平坦に拡大できる。これらの長さの最大を $m$ に取れば、二解の一致を課す閉部分のイデアルが零になる。従って一致はアトラス上、さらに元の体上でも成立し、任意の $S$ に使える。とくに**ある段で fpqc 局所解があれば、その先で大域解がある**。ここでは一致させるための段数は $n,J$ に依存してよい。

### 7.3　非被約入力と有限全射を越えて解を戻す

[紙上証明済み・査読通過] 今後は $\bar k$ 上で証明すればよい。実際、$\bar k$ 上で全ての長さ $B$ の語が通れば、固定した各語の (9) には fpqc 局所解がある。§7.2 でその後の全ての長い延長に大域解があり、語は有限個なので長さをそろえられる。最小値の等式は元の体の上で §7.1 を使う。体の拡大の前後で最小値が同じとは仮定しない。

固定した列で「いつか解ける」とは、ある $P_n(x)$ に切断があることをいう。$S$ は有限型アフィンとする。解は後へ運べる。

**平方零拡大。** $S\subset S^+$ に $x$ の延長があるとし、$S$ 上に (9) の切断があるとする。$J_n$ に関する §2.2 の $E^i$ を考える。$J_n$ は左逆を持つので相対接の完全列により、幾何点 $y$ で $E^{-1}=0$、$E^0,E^1$ は順に
$$
 \operatorname{coker}\big(T^{-1}_Y\to T^{-1}_{X_n}\big),
 \qquad
 \operatorname{coker}\big(T^{0}_Y\to T^{0}_{X_n}\big)
$$
である。右辺は $y,J_n y$ で取る。ここで $T^{-1}$ は微小自己同型、$T^0$ は特殊ファイバーの同定を付けた一次変形である。この段落の上添字付き $T$ は接複体のコホモロジーを表す。

* 微小自己同型は、その値を $R M J_n$ で $Y$ に戻して引く。§7.2 の第二の検査を双対数環で使えば、$b_2$ 段後には余核への写像が零となる。
* 一次変形 $x_\epsilon$ に対し $M=M_2 M_1$ とし、適用する順に $b_2,b_1$ 段を取る。$R M x_\epsilon$ を $R M J_n$ により、特殊ファイバーの同定ごと $y_\epsilon$ に戻す。$x_\epsilon,J_n y_\epsilon$ に第一の検査を $M_1$ と読取り $R M_2$ で使う。得た比較の特殊ファイバーは、同定を使うと $R M_2$ で恒等になる自己同型である。第二の検査により $M_2$ で恒等になる。従って特殊ファイバーの同定まで保ち、余核で零となる。

よって幾何点での $E^i$ の順極限は $i\le1$ で零。§2.2 の素因子列の議論は段ごとに射 $J_n$ が変わっても同じである。平方零イデアルを係数とする延長障害がある有限段で消え、局所的に解を延長できる。§7.2 で大域化できる。これを繰り返せば $S_{\rm red}$ でいつか解けるなら $S$ でもいつか解ける。

**有限全射。** 有限全射 $S'\to S$ の上でいつか解けるなら $S$ でもいつか解ける。この主張は有限全射が平坦でなくても使える。被約な $S$ に帰着し、その次元で帰納する。$S=\operatorname{Spec} A,\ S'=\operatorname{Spec} B$ とする。解を先へ運ぶと $S'\times_S S'$ で二つの引き戻しは一致する。(9) がアフィンだから、その段の解は
$$
 A'=\operatorname{Eq}(B\rightrightarrows B\otimes_A B)
$$
上にある。$A\subset A'$ は有限であり、各生成点では体上の忠実平坦降下により等号である。$I=\operatorname{Ann}_A(A'/A)$ は $A'$ でもイデアルで、
$$
 A=A'\times_{A'/I} A/I .
$$
$V(I)$ は次元が小さいか空である。その被約化に $\operatorname{Spec} A'$ を引き戻せば、解のある有限全射を得る。帰納法と平方零の場合で $A/I$ 上もいつか解ける。$A'$ 上の解と同じ段にそろえ、さらに §7.2 で $A'/I$ 上で一致させる。アフィン性と上の環の式で貼ればよい。

**正規な入力。** 整かつ正規な $S$ でいつまでも解けないとする。生成点の代数閉包上では §7.2 の第一の検査で $T_n x$ と $J_n y$ を比較できる。$y$ は $R T_n x$ を同値 $R J_n$ で戻したものを取る。比較が取れた段の後で体上に降下し、有限表示性で稠密開に延長する。開の外の余次元1の点は有限個である。各点の局所環でいつか解けると、同じ段へそろえて生成点での比較を §7.2 で一致させられる。(9) のアフィン性と[正規整域の高さ1の局所環の共通部分による表示](https://stacks.math.columbia.edu/tag/031T)から $S$ 上で解けてしまう。従って**一つの固定した余次元1の点の離散付値環で、全段とも解けない**。

### 7.4　繰り返す区間に含まれる稠密な像

[紙上証明済み・査読通過] (8) に失敗する語が任意に長く存在すると仮定する。§7.1 の部分語の性質を使い、§7.2 と同じく全部分語が失敗する再出する列を取る。ここでは道を左へ無限に延ばす。始点の頂点を固定し、この列に現れる非空語 $v$ の中で
$$
 Z=\overline{F_v(X_{\mathrm{end}(v)})}_{\rm red}
$$
が包含極小になるものを選ぶ。空の像では失敗しない。$v$ の各出現の**左端**に印を付ける。ある印からさらに左の印までの道 $d$ を考えると、$dv$ は $v$ で始まる。従って $dv$ の像の閉包も $Z$ で、$F_d$ は $Z$ を $Z$ へ稠密に写す。出現が重なる場合も同じである。

そのため各 $F_d$ は $Z$ の既約成分を置換し、各成分から行先の成分への射は支配的である。実際、各行先の生成点を稠密に覆う成分が一つは必要で、成分は有限個しかない。各被約既約成分の正規化を使う。$F_d$ は対応する正規化の間で支配的な射に持ち上がり、合成を保つ。

<details>
<summary>ここで使うスタックの正規化と稠密性</summary>

[紙上証明済み・査読通過] 有限型の被約スタックでは、滑らかなスキームアトラスで[有限な正規化](https://stacks.math.columbia.edu/tag/03GR)を取り、[滑らかな基底変更との可換性](https://stacks.math.columbia.edu/tag/03GV)で関係の二つの射の上の正規化を合わせる。有限代数の降下により表現可能有限全射になり、稠密開上は同型。ここでは各被約成分に個別に適用する。正規化上の滑らかなチャートは正規である。

正規な整スタックから整スタックへの支配的な射は、行先の正規化へ持ち上がる。行先の滑らかなアトラスを引き戻すと、始域の滑らかなチャートの各成分から、行先チャートの該当成分への射も支配的となる。これには[生成点の近くでの平坦性](https://stacks.math.columbia.edu/tag/052B)を両側のチャートで使えばよい。詳しくは、行先のアトラス上で平坦な稠密開を選び、その開の像を行先の開とする。平坦性は滑らかな被覆で降下する。この開の逆像は始域で稠密であり、滑らかな引き戻しでも稠密である。そこで各成分の生成点は平坦性により生成点へ写る。よって整閉性で局所的に持ち上がる。有限射の分離性と始域の被約性で重なりと合成の一致が出る。構成可能な像を使う箇所でも、[Chevalley の定理](https://stacks.math.columbia.edu/tag/054K)をチャートに適用できる。稠密な構成可能像が開を含むことは、チャートで得た開の像を取ればよい。

</details>

[紙上証明済み・査読通過] **入力を固定する。** 一つの印から左へ進む。$J=F_v J_{\mathrm{end}(v)}$ として (9) を使う。有限全射と滑らかなアトラスを経て、$Z$ の各成分の正規化上でいつか解けたとする。§§7.2–7.3 を $Z$ のアトラスに使えば $Z$ で解ける。さらに $F_v$ を通じて出発版の被約化 $X_{\mathrm{end}(v),{\rm red}}$ へ引き戻し、厚みも戻せる。すると列のある語 $w v$ で $F_{w v}$ は $F_{w v}J_{\mathrm{end}(v)}$ を通るので (8) が得られ、矛盾する。

従ってある成分の正規化の、滑らかな有限型アフィンアトラスの一つの整成分 $S$ で解けない。ここに §7.3 を適用し、局所環 $V=\mathcal O_{S,\xi}$、一様化元 $\pi$ を固定する。$\xi$ は高さ1である。印のたびに、該当する正規化に持ち上げた入力を $z_i:\operatorname{Spec} V\to D_i$ と書く。$D_i$ はいずれかの成分の正規化である。重要なのは、**各 $z_i$ は同じ $S$ からの支配的な射の制限である**こと。これは正規化への持ち上げを一度選んだ後、印の間の射を順に合成したことによる。

<a id="contact"></a>

### 7.5　何度も現れる場所での接触の次数

[紙上証明済み・査読通過] **一つの局所計算。** 体上本質的有限型の正規局所整域 $A$、その上本質的有限型の局所整域 $B$、局所単射 $A\hookrightarrow B$ に対し
$$
 \forall l\ \exists m\qquad
 A\cap\mathfrak m_B^m\ \subset\ \mathfrak m_A^l .
 \tag{10}
$$

実際 $A$ は [excellent](https://stacks.math.columbia.edu/tag/07QW) で、[完備化も正規](https://stacks.math.columbia.edu/tag/0C23)な局所整域。$\widehat A$ が $A$ 上平坦なので $B\otimes_A\widehat A$ は $\operatorname{Frac}(B)\otimes_A\widehat A$ に入る。後者は $\operatorname{Frac}(A)$ を経由する平坦性により $\widehat A$ 上平坦、従って前者は捩れを持たない。前者を $\mathfrak m_B$ が生成する極大イデアルで局所化する。これは非零の Noether 局所環で、各 $\mathfrak m_B^n$ で割った商は $B/\mathfrak m_B^n$ と変わらない。従って $\widehat A$ はこの局所環を経てその完備化 $\widehat B$ に入る。

$\widehat A$ で $\ker(\widehat A\to B/\mathfrak m_B^n)$ の共通部分が零となった。各 $l$ で、これら降鎖の $\mathfrak m_A^l$ を法とした像は有限長なので安定する。安定像の間の写像は、両方が安定した後の同じ段を使って全射。どこかの安定像に非零元があれば、全ての $l$ に整合的に延ばし、完備性と各核の閉性で共通部分に非零元を得てしまう。これで (10) を得る。

**印の前後を固定する。** 相次ぐ二印の間の語は有限種類である。この語を文字とし、各印には今の成分も記す。こうしてできる列でも各有限部分が有界間隔で現れる。成分を忘れれば、印を定める語 $v$ まで含めて元の列の有限部分を取ればよい。成分を加える場合は次の理由による。成分の有限置換群を $G$ とし、文字列のシフト軌道の閉包と $G$ の積で、シフトと同時に今の文字の置換を左から掛ける。極小な非空閉不変部分集合の射影は底空間全体である。群の右移動はシフトと可換で各ファイバーで推移的に働くから、全ての点が極小集合に属する。置換を初期成分に作用させた列も再出する。

同じ正規化 $D$ にある印を一つ選び、その前後の有限部分と印の位置を指定する。この指定を満たす全ての出現を考える。$D$ 上で次の二つの**最小の被約閉部分スタック**を取る。

* $W$ は、十分後の出現の $z_i$ の特殊点を全て含む。
* $H$ は、任意の $m\ge1$ ごとに、十分後の出現で $z_i\bmod\pi^m$ が全て $H$ を通る。出現をどこまで進めるかは $m$ に依存してよい。

どちらも有限交叉を取れる。後者で交叉を被約化するときは、根基のある一定の冪が元のイデアルに入るので、その倍の精度を使う。Noether 性で最小のものがあり、$W\subset H$。印のある成分を固定し、前後の有限部分と印の選び方の中で $(H,W)$ が成分ごとの包含で極小になるものを選ぶ。これ以上前後を指定しても、出現する限りどちらも変わらない。

**このとき $H=D$ である。** すなわち $D$ の任意の真の閉部分のイデアルは、ある無限部分列の上で引き戻した次数に有限の上限を持つ。前後にさらに有限の語を指定しても同じである。

導出を示す。上で選んだ印の二出現を結ぶ任意の区間 $d$ に対し、$F_d$ が $D$ に誘導する射を $f_d$ とする。$f_d$ は $H,W$ をそれぞれ自身に稠密に写す。実際、二出現を含む有限部分全体を指定し、その中のどちらの印でも同じ最小性を使える。行先の $H$ の逆像を被約化すると元の $H$ を含み、逆に元の $H$ の像の閉包は行先の $H$ を含む。いずれも各 $m$ で十分後の出現に適用する。$W$ も同様である。

一つの区間 $c$ を固定し、$\nu:D\to X$ を元の頂点への射、$r=r_c\nu$ と置く。$Y_c$ 上の被約閉包
$$
 C=\overline{r(D)},\qquad C'=\overline{r(H)}
$$
は $u_c$ でそれぞれ保たれる。$f_c$ が双方の始域で支配的で $r f_c\simeq u_c r$ だからである。十分大きな一つの $a$ を固定すると
$$
 \nu f_c^a\simeq i_c u_c^a r,\qquad
 \overline{i_c(C)}=\nu(D),\qquad \overline{i_c(C')}=\nu(H).
$$
ここでは $\nu$ の有限性も使った。$H$ が真の閉部分なら $C'\subsetneq C$。実際、正規化は稠密開上で同型なので $\nu(H)$ は $\nu(D)$ になれない。

どの別の区間 $d$ でも、$\varphi_d=r_c F_d i_c$ は (G13) により $Y_c$ の自己同値であり、$C,C'$ をそれぞれ保つ。上の二つの稠密な像に $r_c F_d$ を適用すると分かる。従って $\mathcal I$ を $C'$ の $Y_c$ 上のイデアルとすると
$$
  \mathcal B_d=(r f_d)^*\mathcal I,\qquad
  (f_c^a)^*\mathcal B_d
   =(\varphi_d u_c^a r)^*\mathcal I
   =r^*\mathcal I .
 \tag{11}
$$
イデアルの引き戻しは構造層で生成するイデアルを意味する。$C'\subsetneq C$ とすれば、右辺は整な $D$ 上で生成点において零でなく、どの点の滑らかなチャートでも茎が零でない。

一方、$f_c^a(W)$ は $W$ で稠密な構成可能集合である。$W$ の最小性で、ある固定した出現 $i$ の特殊点 $p$ がこの像に入る。以後この $i$ から各後続の出現に至る区間を $d$ とする。$f_d z_i$ がその出現の入力なので、$H$ の定義から
$$
  \operatorname{ord}_V z_i^*\mathcal B_d\ \longrightarrow\ \infty.
$$
$S\to D$ はこの固定した $z_i$ を与える支配的な射である。$D$ の滑らかなアフィンチャート $U$ を取り、$S\times_D U$ で $\xi$ の上のファイバーの一つの生成点 $\xi'$ を選ぶ。$U$ での像を $u$ とする。必要なら滑らかなスキームチャートをさらに取る。$S$ 上滑らかなので $\mathcal O_{S\times_D U,\xi'}$ は離散付値環で $\pi$ は引き続き一様化元である。§7.4 の支配性の議論により
$$
 A=\mathcal O_{U,u}\longrightarrow B=\mathcal O_{S\times_D U,\xi'}
$$
は局所単射で (10) を満たす。ゆえに $\mathcal B_d$ は $u$ で任意の高い極大イデアルの冪に入るようになる。

$p$ に写る $W$ の一点を $f_c^a$ に沿って一つ選び、$u$ と合わせ、$D\times_{f_c^a,D}U$ でその上の一点を取る。これは両者が同じスタックの点を表すので体拡大後に可能である。この一点の上の滑らかなスキームチャートの一点の局所環にも上の任意の高い冪の包含が移る。しかし (11) によればここへ移したイデアルは、**全て同じ非零の茎**である。Krull の共通部分定理に反する。これで $H=D$ が従う。

この議論では $f_c^a$ を経由した後のイデアルを一つに固定した。毎回 $r f_d$ が $\varphi_d r$ と同型だとは仮定していない。特殊点で保たれる自己同型群とそこで消える核が同時に正次元でもよい。

### 7.6　分母を除いて本物の比較を作る

[紙上証明済み・査読通過] 前節で選んだ印を使う。$Z_0=\nu(D)\subset X$ に被約構造を入れる。印から左にさらに適用する固定の語 $\tau$ を $b_1$ 段以上取り、そこでの未来から来る表示を $J_*:Y_*\to X$ とする。この語が続くように印の指定を拡げる。以下でも、列の一つの出現を選んで前後を有限に指定するので、その指定を満たす出現は何度でもある。

**稠密開での自然な比較。** $Z_0$ 上で $F_\tau z\simeq F_\tau J_* y$ を求める (9) は、§7.2 により全幾何点上で解を持つ。従って生成点の近くでの平坦性により、ある稠密開 $U\subset Z_0$ 上で fppf 局所解がある。§7.2 でさらに一定の段数を進め、語を $\sigma$ に延長し、印の指定にもそれを含める。$L=F_\sigma$ と書くと、$U$ で一つの**自然な**解
$$
 \eta_z:L z\simeq L J_* y(z)
$$
がある。$L$ の行先の読取り $R$ も一つ固定する。

$Z_0$ の二対象と $a:R L z\simeq R L z'$ を持つスタックを $E$、$z,z'$ と $h:z\simeq z'$ を持つスタックを $P$ とする。$P\to E$ は $a=R L h$ とする射である。$E$ 上に、$a$ に写る比較 $L z\simeq L z'$ を表すアフィン有限表示の空間 $Q$ を取る。$z,z'$ がともに $U$ にある開で、$Q$ の切断 $s$ が得られる。$\eta_z,\eta_{z'}$ で両側を取り替え、$R L J_*$ の充満忠実性で $a$ に対応する唯一の比較を $Y_*$ から運べばよい。この切断を $P$ に戻すと **$L h$ と一致する**。$\eta$ の自然性による。$L h$ 自身は $P$ 全体で定義される。

**一つの有限な分母の評価。** $U$ の補集合のイデアルを $\mathcal J$ とする。$E$ の有限型アフィンの滑らかな全射アトラスを取り、二つの $\mathcal J$ の積の有限個の生成元 $f$ と、$Q$ の相対座標 $g$ を取る。$P$ も $E$ 上アフィンである。同型空間の間の射のファイバーを取ればよい。各 $D(f)$ で $g(s)=b/f^l$ と書く。切断の一致により、全ての組に共通のある $N\ge l$ があって、アトラスに戻した $P$ 全体で
$$
 f^N g(L h)=f^{N-l}b .
 \tag{12}
$$
実際、局所化した環での等号に有限回 $f$ を掛ければよい。$P$ が被約である必要はない。

**実際の出現での使用。** $x$ を §7.4 の出発時の固定した $V$ 上の入力とし、ある出現までの語の長さを $n$ と書く。$z=T_n x$ はその出現の $z_i$ を $\nu$ で戻した対象である。$J$ は §7.4 で選んだ出発時の表示のまま
$$
 y=(R L T_n J)^{-1} R L T_n x,\qquad z'=T_n J y
$$
とする。$a:R L z\simeq R L z'$ にはこの同値が与える比較を使う。

$n\ge b_1$ なら §7.2 の第一の検査を $T_n$ と読取り $R L$ で使うと、幾何学的生成点で $a$ は $R L h$ と書ける。特に $z'$ も $Z_0$ を通る。$V$ が整域で $Z_0$ が閉だからである。こうして $E$ の $V$ 点を得た。さらに、**先に $m$ を決めて** $n\ge b_m$ とすれば、$V/\pi^m$ 上、忠実平坦な拡大後に $a=R L h$ と書ける。剰余体の代数閉包への拡大は §7.2 の係数体を使う。

§7.5 で $H=D$ であったから、ある整数 $e$ があって、今の指定を満たす無限に多くの出現で $z^*\mathcal J$ の次数は $e$ 以下である。ここで初めて $m>\max(e,2Ne)$ を固定し、その中から $n\ge\max(b_1,b_m)$ の出現を一つ取る。上の $h$ により $z'$ での次数も同じである。$V$ を必要なら厳密 Hensel 化し、$E$ のアトラスに持ち上げる。一様化元は変わらない。次数が $2e$ 以下となる生成元 $f$ を一つ取れる。

(12) を $\pi^m$ を法として使うと、全ての $g$ で
$$
 f^{N-l}b \in (f^N,\pi^m)=(f^N).
$$
最初の包含は $h$ を取った忠実平坦拡大から降下する。従って $b/f^l$ は整である。$Q$ の全ての座標が延長し、関係は分数体で成り立つので環でも成り立つ。こうして $L z\simeq L z'$ が得られる。これは $T_n$ の後に $\sigma$ を適用した時点での (9) の解である。§7.2 で拡大前にもその先で解ける。全段で解けない $V$ を選んだことに反する。

これで (8) の失敗する長さが有界となり、§7 の結論が従う。$b_m$ の増え方は一度も制限していない。特に $\sigma$ の長さは最終の $m$ に依存しない。高精度で使ったのは、$z$ と $z'$ を**既に通った長い区間**で比較する検査である。

<a id="windows"></a>

## 8　有限の証拠による長さと、異なる語彙の規則への適用

### 8.1　局所的に戻せる長さと、比較の違いを消す長さ

[紙上証明済み・査読通過] 次の方法なら、全周期を列挙せず**有限の長さを認証する**こともできる。まず (G12)–(G13) の下で (8) の $R,J$ を固定する。以下の二数をそれぞれの条件が全語で通る最小の非負整数とする。

* $\alpha$ は、長さ $\alpha$ の各 $w$ で $F_w x\simeq F_w J_z y$ が fppf 局所的に解ける長さ。全入力、すなわち出発側のアトラスで調べる。
* $\beta$ は、長さ $\beta$ の各 $v$ で $R_a F_v h=1$ なら $F_v h=1$ となる長さ。$h$ は全ての入力自己同型を動き、核を表すスタック上で一つの等式を調べる。

最小の正の窓を $B_{\min}$ とすると
$$
 \max(1,\alpha,\beta)\ \le\ B_{\min}\ \le\ \max(1,\alpha+\beta).
 \tag{13}
$$
実際 (8) があればその長さで両方が通る。逆の上界には次の有限の構成を使う。**二数の和は全ての組で最良**である。

**有限の入力だけで上界を保証する形。** この段落では (G12)–(G13) を要しない。$\alpha,\beta$ はそれぞれ検査する語の長さとし、最小でなくてよい。各長さ $\alpha$ の語 $w$ に表示 $A_w:D_w\to X_{\mathrm{start}(w)}$、各長さ $\beta$ の語 $v$ に読取り $P_v:X_{\mathrm{end}(v)}\to C_v$ を与え、次を確かめる。

1. $F_w x\simeq A_w y$ が全入力で fppf 局所的に解ける。
2. $P_v h=1$ なら $F_v h=1$。ここで $h$ は $X_{\mathrm{end}(v)}$ の自己同型。
3. $P_v A_w$ と $P_v F_w F_{v'} A_{w'}$ はつながる全ての $v w$、$v w v'w'$ で同値。

$P_v A_w$ が同値なので、問1の各解で $P_v$ を適用した比較をそろえられる。これで二解の違いは $P_v$ の核に入る。問2により $F_v$ を掛ければ消える。従って
$$
 q_{vw}=P_v F_w,\qquad j_{vw}=F_v A_w (P_v A_w)^{-1}
 \tag{14}
$$
とすれば $F_{vw}\simeq j_{vw}q_{vw}$ が**大域的かつ自然に**成り立つ。アトラスの二重の重なりでも、同じ入力同型に沿って二解を比べればよい。問3が $q_{vw}j_{v'w'}$ の同値性を与え、§7.1 で復元になる。両方が零なら、この形では各 $P_v$ が同値となる。実際 $P_v A_w$ が同値、全対象が局所的に $A_w$ から来て、$P_v$ が忠実なので、充満性も局所的に得られて一意に降下する。この場合は各辺でも読取りの間が同値となることを別に確かめて一段に取る。

(G12)–(G13) の下では $A_w=F_w J_z,\ P_v=R_a F_v$ と取れる。問3は自動であり、両方零なら辺も同値である。これで (13) が従う。§4.2 の「意味を全て残す二数」の例では、$J$ は最後の成分の $x\mapsto(x,0,\ldots,0)$、$R$ は第一射影である。全入力が局所でその成分に来るのは $b$ 段後、自己同型の核が全て消えるのは $c$ 段後。二つの異なる入力成分での作用の違いは $b+c-1$ 段まで残る。従って $\alpha=b,\beta=c$ で上界に達する。零の場合も同節の通り。

(14) は上界を一つ示す証明書である。固定した読取りや共通仕様への射が全辺で保存される必要はない。最小性の検査には (8)、またはより短い窓での失敗を使う。検査対象の語が有限であることと、与えられた射の同値性や局所解の存在を機械的に判定できることは別である。

### 8.2　周期ごとの相対的な同値だけを課す

[紙上証明済み・査読通過] §1.1 の可換な図式 $p:X\to Y$ に戻り、$X$ の辺を $F$、$Y$ の辺を $G$ と書く。$Y$ には有限の復元窓があるとする。各 $G_e$ が同値である必要も、$X$ に復元窓を指定しておく必要もない。このとき次の四つは同値である。

1. 各非空閉路 $c$ の反復で、$p$ が整合列の同値を与える。
2. 各非空閉路を反復する左向きの運用で、全てのアフィン上 $E_X\to E_Y$ が同値になる。
3. 全ての左右の運用で、それぞれの同値が成り立つ。
4. §2 の相対判定 R が共通の有限段で成り立つ。

2から1は閉路を一辺にまとめた §4 を使う。§4 のこの使い方では、アトラスから有限段を取ることと局所解を合わせることしか要らず、体は任意でよい。1から3を示す。$Y$ の周期のスタックは有限表示でアフィン対角なので、1の下で $X$ の周期のスタックもそうである。N1 による周期の分解に上添字 $X,Y$ を付ける。周期の同値 $P_c$ は
$$
 p i_c^X\simeq i_c^Y P_c,\qquad P_c u_c^X\simeq u_c^Y P_c,\qquad
 P_c r_c^X\simeq r_c^Y p
 \tag{15}
$$
を満たす。最初の二式は初項とシフトから従い、最後は $p (F_c)^a\simeq(G_c)^a p$ に十分な冪の分解を入れ、左から $r_c^Y$ と $(u_c^Y)^{-a}$ を掛ければよい。これで (G13) が $Y$ から $X$ へ移る。$X$ に §7 を適用できる。

両方の窓が通る共通の長さで、同じ過去と未来の道を選ぶ。(15) より (8) の $q^Y_w p_z$ と $P_d q^X_w$ は自然に同型になる。ここで $d$ は $J_z$ に使った未来の閉路である。整合列からの射影に合成すると両辺の $q\pi$ は同値だから、任意の右向きの運用で $p$ が同値を与える。(3) と §4 から4と左向きの同値も従う。残る向きは制限と §4 による。

**指定した四角形まで保つ段数。** 条件1の下で $X,Y$ に復元長 $B_X,B_Y$ があるとき、4には
$$
                         B_X+B_Y
 \tag{16}
$$
が使える。ここでは全辺が同値の側に限り、長さ零で恒等分解を使ってよい。両方零ならその場での相対同値を意味する。この上界は各組で最良である。

実際、長さ $B_X$ の語 $w$ の $F_w$ と、そのさらに左の長さ $B_Y$ の語 $v$ の $G_v$ だけを分解する。略記して
$$
 F_w\simeq j q,\qquad G_v\simeq j' q',\qquad E=q' p j
$$
とする。(8) の表示で $E$ は同値である。(15) によって $p$ を $J$ の向こうまで移すと、周期の同値と (G13) の合成になる。零段の恒等分解を使う場合にも同じことが言える。実際、全辺が同値ならその側の $R,J$ 自体が同値である。

**有限の表だけを使う場合にも、この一つの合成 $E$ が同値なら足りる。** 準逆 $K$ と同型 $E K\simeq1$ を固定し、
$$
                 h=F_v j K q' G_w
$$
とする。$w$ の指定同型と $F_w$ の分解により $b:q' G_w p\simeq E q$ がある。$E$ の充満忠実性で、$K q' G_w p\simeq q$ を、$E$ で送ったとき $E K$ の約分に続く $b$ となるように取る。これを使い $h p\simeq F_v j q\simeq F_v F_w$ を得る。もう一方は
$$
 p h\simeq G_v p j K q' G_w
 \simeq j' E K q' G_w\simeq j' q' G_w\simeq G_v G_w
$$
である。外周の二つの比較を比べると、$v$ の指定同型と $G_v\simeq j'q'$ の自然性で、$j'$ の中で $E K q' G_w p$ から $E q$ に行く二通りだけが残る。これらは上の $b$ による指定で一致する。これで元の四角形に整合する。

**和を必要とする指定同型。** $b,c\ge0$ とする。一頂点一辺で $X$ は $0,\ldots,b$ の離散集合、$F(j)=\max(0,j-1)$。$Y=B(C_2^c)$ で、$G$ は基底を $e_i\mapsto e_{i+1}$ と移し最後を消す。$p$ は全てを自明な束に送り、四角形 $G p\simeq p F$ の指定同型は $j=1$ で $e_1$、他では零とする。$c=0$ なら全て零。両者の周期の極限は一点で、それぞれ最小の窓は $b,c$ である。これは一点を通るのに必要な段数を見ればよい。

$b,c>0$ なら $n=b+c-1$ 段後の四角形で、$j=b$ の比較は $e_c$、$j=0$ では零。$h:Y\to X$ は定値、$X$ に自己同型はなく、$p h\simeq G^n$ の比較を $p$ に沿って戻したものも $j$ によらない。従ってこの段では実現できない。相対判定 R は延長で保たれるので最小長は $b+c$ である。いずれかが零なら他方の定値化が必要になる。**二つの復元の長さだけを見て、四角形にもそれらの最大を使うことはできない。**

### 8.3　意味を同値で運ぶ有限構文の場合

[紙上証明済み・査読通過] §4.4 の問題8.10 において、$Y$ の全辺が同値なら §8.2 の1や2を**各周期だけで**確かめればよい。元の全端点と指定比較を残したまま、個々の任意の運用で有限の規則が完全となる。逆にいずれかの周期で欠ける変更や比較があれば、全運用への保証は不可能である。

このとき、4の相対的な R に必要な最小の正の長さは、$X$ の (8) の最小窓に**等しい**。(16) で一方が出る。逆は $q_w=p_z,\ j_w=h_w$ として §4.4 を使えばよい。従って単に整合列と構文の二つの極限が同値になるだけでなく、一方の最小窓で、どの元の変更にも移せる自然な表示が得られる。$p_z$ が全射であることもこの構成から同型を除いて得られる。

(13) には $P_v=p_{\mathrm{end}(v)}$ を使ってよい。(15) で同値な行先への取り替えとなる。条件1の二つの局所解を意味の比較でそろえれば、§4.4 の問1の局所長に $\alpha$ が使える。逆に問1の長さが分かれば、$p_z J_z$ が同値なので条件1が通る。問2の長さは $\beta$ である。従って (13) と (4) が**同じ二数で**、実際に有限規則で生成する比較と全履歴の読取りを同時に保証する。解が関手として初めから存在することを構文の前提にしていない。

<a id="contrast"></a>

## 9　何を弱めると壊れるか

### 9.1　周期の選び方と二つの降下の失敗

[反証済み no-go] [第4回の判別入力](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8641#issuecomment-8255095527)には一頂点二辺、各欄二値だけで足りる。

* 二規則 $(x,y)\mapsto(y,0),(0,x)$ のどちらも二回で零。単純閉路の安定部分は一点で、それらを結ぶ任意の道で (G13) が通る。しかし交互の積には二点が残る。単純閉路だけを調べる説を退ける。二点の状態だけでも、二つの定値写像の積は定値であり、一方が置換なら単純閉路間の切替えで既に検出される。三状態では零と二つの単位ベクトルだけにすれば [n1039][n39] §8 の G5 後半と同じ反例になる。
* 二規則 $(x,y)\mapsto(x,x),(y,y)$ は交互にしても一段で (8) が通る。最後に読んだ入力のどちらの欄を使うかだけが違う。全辺で同値に運ぶ一つの読取り $p$ を要求すると、第一の規則から $p$ は $y$ によらず、第二から $x$ によらない。よって対角の二点を区別できず、履歴を復元できない。三点 $\{00,11,10\}$ に制限しても、三点から同じ二点への異なる二つのレトラクションで同じ現象が起きる。二状態で一段の復元が可能なら残る点数が1か2なので共通の読取りがある。
* (G13) を外す最小の例には二状態の恒等と定値を使える。各周期単独では安定する。状態数を変えなくても、群 $C_2$ の分類スタック一つで群の恒等と零を併用すれば、自己同型だけで切替えに失敗する。

**各試験で自然でも、試験の間で自然とは限らない。** 独立反証で得た例を示す。$Z$ を原点二重直線とし、二つの直線を貼る開 $D(t)$ 上で $1/t$ だけ平行移動して加法群の束 $P$ を貼る。$1/t$ が二つの多項式の差にならないため、$P$ は非自明である。$Z$ の対角は二つのチャート間の交叉がアフィンなのでアフィンである。$X=Z\times B\mathbb G_a$、$e\in Z(k)$ として $F(z,Q)=(e,z^*P)$ とする。任意のアフィン試験を一つ固定すれば $z$ ごとに自明化でき、$F$ はその亜群上で定値関手と自然同型になる。ところがスタックの同型では、$Z$ から自明な束で入る射に沿って戻すと $P$ が自明化されてしまう。$F^2$ は定値だから最小窓は二段。§7.2 の解の一致は、この種の追加段を許して初めて使える。

**高さ1だけで貼るときの正規性。** 被約環 $k[t^2,t^3]$ 上での比較 $t^2 g=t^3$ は、分数体と正規化で解けても元の環では解けない。二乗後の分子 $t^6$ なら解ける。§7.3 は正規化から戻すとき、二重の重なりと導手の厚みを使う。さらに $A=k+(s,t)^2 k[s,t]$ は次数2、3の単項式で生成される二次元の整域である。$s^2 g=s^3$ は全ての高さ1で解ける。$s^2,t^2$ がともに消える点は余次元2であり、どちらかで割れば $s$ を書ける。しかし $s\notin A$ なので大域解はない。

**有限性。** 同じ体上で辺だけを無限個にした例もある。無限体上の平面に相異なる直線 $L_i$ を原点経由で $i=1,2,\ldots$ と取り、方程式を $\ell_i$、方向ベクトルを $v_i$ とする。$F_i(x)=v_i\prod_{j\le i}\ell_j(x)$ は $L_i$ に入り、$L_j$ を $j\le i$ のときだけ零にする。適用順に添字が厳密に減る間だけ任意に長く非零になり、どの閉路も二乗で零になる。従って一点に至る共通窓はない。

逆に四辺のまま、有限型を外すこともできる。[n1039][n39] §8 の G7 の計数を使い、四文字で同じ非空部分が二回連続しない無限列を一つ取る。長さ $n$ のこのような語の数 $s_n$ は
$$
 s_0=1,\qquad s_{n+1}\ge4s_n-\sum_{1\le j\le (n+1)/2}s_{n+1-j}\ge2s_n
$$
を満たす。末尾に長さ $j$ の重複ができた語は後半を消した語から復元でき、最後の不等式は帰納法と等比級数による。無限列は有限分岐性で取れる。各位置と吸収点の直和に対し、文字が一致すれば次の位置へ、不一致なら吸収点へ送る。吸収点は常に保つ。どの閉路も二乗で定値、切替えも一点の間で通るが、無限列の任意の有限部分だけ位置の差を保てる。

### 9.2　全周期が二周で分解しても、幾何点では見えない長さに上限はない

[紙上証明済み・査読通過] **頂点数、辺数、次元、全周期に十分な反復回数（二回）、幾何点での成功段数を全て固定する。** §9.1 の無限列から長さ $N-1$ の語 $a_0\ldots a_{N-2}$ を取る。$N\ge2$。四文字に対応する四辺を使う。以下は語を辺の**適用順**に読む。標数零の代数閉体で $\zeta$ を原始 $N$ 乗根とし、$s'=\zeta s,\ P=(s^N-1)^N$ とする。文字 $e$ に対し多項式 $q_e$ を中国剰余定理で
$$
 q_e(s)\equiv
 \begin{cases}
 s-\zeta^j & (j<N-1,\ a_j=e),\\
 0 & \text{それ以外}
 \end{cases}
 \pmod{(s-\zeta^j)^N}\qquad (0\le j<N)
 \tag{17}
$$
と取る。最後の位置では必ず零になる。$P(s')=P(s)$ である。

**加法群一つの作用。** $\mathbb A^7$ の座標を $(s,u,v,x,y,w_0,w_1)$ とし、$g\in\mathbb G_a$ が $(x,y)$ を $P(u,v)g$ だけ平行移動する。ここで $P(u,v)$ はスカラー $P$ と列ベクトル $(u,v)$ の積。$L=vx-uy$ と $D=x+x^2+L^2$ を使う。$\lambda(e)$ は文字番号 $0,1,2,3$ の偶奇である。$u,v$ を保ち、
$$
 (x',y')=(u,v)q_e(s)D,\quad w'_0=w'_1=w_{\lambda(e)}+L^2,
 \qquad g'=q_e(s)\big(u(1+2x)g+P u^2 g^2\big)
 \tag{18}
$$
とする。$L$ の不変性と $D$ の差を取れば、作用との可換性と比較の合成が分かる。$P=0$ と $u=v=0$ のどちらでも固定化群が跳ぶ。群方向の式も対象に依存する。

残すのは $(s,u,v,w)$、表示 $i$ は $x=y=0,w_0=w_1=w$。各語の読取りは最初の文字で $w_{\lambda(e)}+L^2$ を選ぶ。以後 $L'=0$ なのでこの値はそのまま残る。$i$ の上の更新は $s$ の回転のみ。ある位置で文字が一致しなければその根の近くで $(x',y')$ は $P$ の倍数となり、その後もそうである。二回繰り返した語には必ず不一致があり、長さ $N$ でも全ての開始位置で不一致がある。従ってどちらの場合も最終の $(x',y')=(u,v)A$ で $A$ が $P$ で割れる。$-A/P$ が零との比較を与える。比較との可換性は普遍的な多項式環で $P$ と零でない方向成分を掛けて確かめられるので、任意の代入で成立する。これで (G12) と (G13) を得る。

逆に $s=1+\epsilon,\ \epsilon^N=0,\ u=1,v=0,\ x=1,y=0$ で、選んだ $N-1$ 文字を適用すると、最初の $D$ は2であり、以後 $x+x^2$ の一次の項により $x$ の次数は一回に一つずつ増える。最後でも非零で、$P=0$ だから平行移動で零にはできない。(8) はこの語で失敗し、最小窓は $N$。一方、幾何点では一段でよい。$P=0$ では係数 $q_e$ が零で、$P\ne0$ なら割り算ができる。共通の読取りを全辺で同値に運ぶこともできない。$x=y=0$ に限っても §9.1 の複写の二規則が働く。

**残る自己同型と消える自己同型が同じ点でともに正次元。** 今度は $(s,w,x)$ の上で $(h,g)\in\mathbb G_a^2$ が $(w,x)$ を $P(h,g)$ だけ平行移動する。$s'$ は同じとし、
$$
 w'=w+\lambda(e)x,\quad x'=q_e(s)(x+x^2),\qquad
 h'=h+\lambda(e)g,\quad g'=q_e(s)((1+2x)g+P g^2)
 \tag{19}
$$
とする。残る側は $(s,w)$ と $h$ の商で、$i$ は $x=g=0$。$p$ は $x,g$ を忘れる。各辺が $p$ を保つとは限らない。$P=0$ では $g=1$ が $h'=1$ を生む文字があり、$pF_e$ を回転と $p$ の合成で置き換えるとこれを失う。

各閉路 $c$ の回転を $u_c$ とし、$r_c=u_c^{-2}p F_c^2$ と置く。$F_c^2\simeq i p F_c^2$ は上と同じ割り算による。$F_c i=i u_c$ と合わせて $r_c F_c\simeq u_c r_c$、$r_c i=1$、全ての切替えの同値が出る。同様に全ての長さ $N$ の語が通り、$N-1$ 文字の反例も残る。この例では $i$ の像は $P\ne0$ で稠密であり、その上での比較 $-x/P$ は $P=0$ まで一般には延ばせない。$s=\zeta^j(1+\epsilon)$ の局所環で分母が必要とする次数は $N$。§7.6 が解消した分母と §7.5 の二つの自己同型の問題が同時に現れる。

[反証済み no-go] 以上で、全周期に十分な反復回数や幾何点の長さから共通窓を見積もる方法は、次元と図式の大きさを加えても破れる。ここで多項式の次数と重複度は動かしている。入力の全ての表示の大きさを固定してまで不可能とは主張しない。

<a id="use4"></a>

## 10　どの記録を残すか、どの規則を受け入れるか

### 10.1　周期の保証から有限の表を作る手順

[紙上証明済み・査読通過] **有限窓を探すことと、ある保持期限での採否を分ける。** (G12)–(G13) を証明済みの入力に対し、頂点ごとに過去と未来の代表を一つずつ選ぶ。各長さで全ての (8) を調べる。自然同型を肯定側から探索できる表示なら、長さと探索量を交互に増やす。§7 によりどこかで必ず全ての語に同型が得られる。その段の $q_w,j_w$ を保存する。一つ短い長さが通らないことも判定できれば最小性まで分かる。

例えば係数を計算可能な $\overline{\mathbb Q}$ とし、スタックは有限表示のアフィンアトラスとアフィンな関係の亜群、検査する各合成はこの表示間の関手で与える。必要な準逆も計算できることを仮定する。自然同型は出発側の対象のアフィンから行先の矢のアフィンへの射で、両端の等式と、出発側の矢のアフィン上の自然性を満たすもの。座標の多項式を列挙し、イデアルへの所属で検証できる。これは正の解を出す手順である。解がない長さで探索を止めない。

**加法群商で一つの語の可否を決められる場合。** 両辺の射がアフィン空間と加法群の作用亜群で多項式表示されているとする。対象を $f(z),g(z)$、群の元 $s$ の像を $f_*(z,s),g_*(z,s)$ とする。同型を与える多項式 $a(z)$ が満たす条件は
$$
       g(z)=a(z)\cdot f(z),\qquad
       a(s\cdot z)-a(z)=g_*(z,s)-f_*(z,s).
 \tag{20}
$$
行先の軌道 $t\cdot f(z)$ の一座標が $t$ について次数 $d>0$ なら、$t\cdot g(z)$ は $t$ を $t+a(z)$ に替えた式でなければならない。$t^{d-1}$ の係数差を元の最高次係数の $d$ 倍で割ると唯一の候補を得る。標数零なので、多項式であるかと (20) の代入で決まる。出発側の作用は任意でよい。

軌道が定値なら $g=f$ が必要であり、残るのは第二式だけである。出発側の作用が正の重みの次数を保つ場合、特に任意の線形表現の場合、$s$ を重み零とすると左辺は重み別に分かれる。右辺に現れる重みの有限個の単項式だけを未知係数とする線形方程式で足りる。従って各語にこのいずれかの方法を使える場合は、正の入力で最小窓まで計算できる。定値軌道と任意の非斉次な出発側作用を組み合わせた場合の停止判定には使っていない。§7 の存在証明にはこの制限はない。

### 10.2　どちらの校正記録を採るかを後で決める二台の例

[紙上証明済み・査読通過] §5.2 と同じく月次、保持は12回までとする。工場の表と現地での再校正の表の二つがあり、機器別または統合後の校正サービスが両方の候補値を受け付ける。各版間で使う承認方針はこの二つのどちらを採るかである。**方針の列は先に分からない。** 最初の登録時点で全運用に有効な読み方を決め、実際の処理では区間内で使った方針と版定義に従う。承認前の二つの原票は別途保存する。ここで一件にするのは、承認された個体と変更の対応である。原票まで同一視することはしない。

| 固定する要求 | 記録と費用 |
|---|---|
| 二台の論理識別子、実際の宛先、前後の端点と観測、許容される変更、比較の全て | 月次の方針、型と規則、証拠、採用した値を残す。連続するどの運用でも、異なる採用値を潰さず、同じ値に余分な比較を残さない |
| 対象一つの校正と任意の有限列の配布 | 配布一回と宛先一台への書込み一回を各一件。二台同時は3、別々は4。どの値を採るかで書込みの宛先を変えない |
| 共通方式と個別の対応台帳を追加する方式 | どちらも原票と12回分の定義・証拠を持つ。後者では個別対応一件にさらに一件の書込みとその管理が必要。保証を満たすならその追加記録を不要とする方式を採用する |

**一つの仕様で何を検査するか。** 運用時には分割・統合の両方向を許す。機器ごとに宛先を持たせたまま、同じ係数を共有できる機器を一欄にまとめられる。欄を複製する場合にも原票と宛先を保つ。次の登録規則を、対象、一段変更と比較、必要な端点のそれぞれについて使う。

1. 各方針の一回の読取りで、承認済み表示 $A_w$ からの**局所的な**表示を、実際の式とアトラス上で与える。
2. 各方針に一つ読取り $P_v$ を置く。それで消える自己同型は一回の読取りで消えることを、普遍自己同型上で確認する。
3. §8.1 の問3の二つの合成が同値である証拠を出す。表示は供給者ごとに異なってよい。記録したい端点・宛先・費用とその輸送を別に指定し、これらの同値と各辺が保つことを確認する。
4. 許容変更の規則では、§4.4 の意味と評価、版ごとの有限式・比較語・置換も与える。既に指定された各方針で全ての意味への局所的な表示があり、同じ意味の二式の指定比較が一回で局所的に持ち上がり、意味で消える比較が一回で消えることを確認する。

この設計例では分割と統合の表示を一つの版の選択肢として持たせ、更新表の辺は二つにする。一種類の入力表あたり1と2は各二つの検査、3は二文字4通りと四文字16通り。4は段の方針を二種類に分け、方針間の全四遷移に対して行う。同じ系に固定された登録条件であり、将来の任意の長さの列を列挙しない。入力の式、アトラス、同値の証拠のサイズと実行費用は別に見積もる必要がある。

**採否。** 1–3 から (14) で二回の読取りが得られる。承認済みの表と元の実現を独立に二段ずつで分解した場合でも、二表をつなぐ $q' p j$ を全てのつながる組で確認すれば (16) の構成で四回で指定比較までそろう。4からは §8.3 と §4.4 で二段の規則で元の全許容変更を生成し、指定された大域比較が得られる。従って**この検査だけを約束した供給者を、個別対応の台帳なしで受け入れられる**。いずれも12回に収まる。版の読取りを続けられる区間についての保証であり、未承認の入力の将来の選択を推定するものではない。

ここで一つの方針に固定して通ったことは、採否を決めない。§9.1 ではそれだけだと運用次第で個体を失う。全周期の分解まで確認できれば §7 により何らかの長さで上のような表を必ず作れるが、§9.2 によりそれでも12回に収まるとは言えない。**採用を決めるのは、(8) の有限な分解を局所検査から作る (13)–(14) と、異なる表の比較を合わせる (16) の構成である。** §5.2 の登録規則では各版に同じ意味への読取りが必要だった。今の1–3では各辺で保存される一つの読取りが存在しなくてもよい。保証するのは読取りの長さと対応台帳の要否であり、総費用の優位ではない。

### 10.3　承認と比較が実際に異なる入力

[紙上証明済み・査読通過] 前節の条件を満たす一つの実装を、§5.1 の二次の校正で示す。標数は2以外。固定した宛先での係数の記録を
$$
 X=\mathbb G_m^2\ \amalg\ (\mathbb G_m\times B\mu_2)
$$
とする。初めの成分は候補値 $t_0,t_1$、次は承認された値 $t$ と二乗すると自明になる作業用の線束である。§5.1 と同じく、規則の種類は開閉分解ごとに選べる。方針 $e\in\{0,1\}$ の読取り $F_e$ は前者から $t=t_e$ として、階数1の自由加群と $\tau(1\otimes1)=t$ を後者へ渡す。後者では $t$ を保ち作業型を標準の $\tau(1\otimes1)=1$ に戻す。校正の出力 $t x^2$ は作業型の符号の取り方によらない。前後の端点を持つ変更には同じ式を両方で使い、宛先のリストを添える。二台の場合は二つの欄の積を使い、同じ値を共有する場合は対角の値を一回書いて宛先を二つ記録できる。

$A_e$ は標準の作業型、$P_e$ は前者で $t_e$、後者で $t$。1では平方根を加えた有限自由被覆で比較できる。2では符号が消える。3では全ての合成が係数上の恒等である。ところが $t_e$ が変数なら、承認済みの標準の作業型から来た同じ $t_e$ と一回では大域比較できない。§5.1 の単元の計算による。二回が最小である。また $X$ に一つの読取りを置き両方の方針で同値に運べるなら、二つの独立な係数の双方によらないことになり、採用値を失う。

許容変更では、方針を業務入力の一部とする。意味は**指定された** $e$ の下で全ての $t$ を許す $x\mapsto t x^2$ とし、観測で $t$ を固定する。生成規則は二つの候補を受け取って指定された一方を使う式と、作業用の線束で計算する式。比較語には §5.1 の行列同型と各読取りの置換を使う。左向きの列で次に適用する方針を各段に付けると、方針 $e$ の段からどちらの方針 $e'$ の段へも $P_{e'}F_e=P_e$ である。これは各業務が指定した候補を読むことを表し、候補の選び直しを許していない。全ての $t$ に標準の作業型があり、一段の局所比較と符号の消滅で4が通る。逆に、作業型を以後も恒等で運ぶ方式では、符号の自己同型を捨てられず比較が余る。両案とも同じ校正結果を出すが、後者は承認できない。

この実装だけなら直接二回と計算できる。一括の採否では、式の種類や被覆をこの実装に限定しない。さらに §5.2 の条件では一段での比較を直接与えられない非平坦な候補も、(5) と (13) の組合せによって11回で受け入れられる。

<a id="tests4"></a>

## 11　周期、無限の続き、比較の長さを別々に測る

[有限計算で支持された予想] Python 3.10 以降の標準ライブラリだけで、各欄を単独実行できる。全列挙の範囲は各コードで固定した。数値の検算で全スタックへの主張を置き換えてはいない。

| 入力 | 調べ方と結果 |
|---|---|
| 一頂点二辺と二頂点四辺の有限集合 | 41,060図。全閉路の像からの判定と、無限の続きの全ての安定像からの判定が一致。各語の (8) と直接求めた最小窓にも不一致なし |
| 非線形の切断環、非可換な自己同型、非平坦な慣性 | 反証担当が安定部分を指定して調べた三族。合格した20,608組、1,312組、328,192組で、共通窓は最大4、2、6。単純閉路を通っても合成で落ちるものがそれぞれ12,288組、768組、196,608組 |
| (16) の比較 | 位数2、3、5の巡回群の積を使い22,348件。二側の最大を超えたもの20,608件。各側1–64段の4,096組で和に到達する比較を構成 |
| (17)–(19) | 11標数、422語、141,496件の局所計算。原点の自己同型と対象の相違を別に測り、最小窓 $N$ に一致。差商の検算は903,983入力 |
| (20) と採否 | 200組の軌道で20組に多項式でない唯一の候補。二つの方針の一年分4,096通りで選択した係数は保たれ、比較の有無を区別 |

<details>
<summary>有限集合　無限の続きから直接得た安定像と切替えの全検査</summary>

[有限計算で支持された予想] 一頂点では状態数2–4、二辺は重複を許す無順序対。二頂点では2状態と3状態、両向きの辺と各自己辺を一つずつ使う。まず全ての道の積を閉じ、各閉路の冪等な冪と全切替えを求める。別に、接頭語の積のグラフで、像をこれ以上小さくせず無限に延ばせる頂点を求める。この像がその続きの整合列からの射影像である。

その像の一つで手前の一辺が非単射なら、前に任意に長い道を足したとき二履歴が区別できない。逆に全て単射なら各道の各位置で、隣同士の安定像の間が全単射になる。今回の強連結な図では、どの安定像も別の安定像の直前に置ける有限の接頭語の像なので、濃度は全て同じである。そこで $F_w$ 自体の像が、各安定像の制限から過不足なく得られるかを直接調べられる。

```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from collections import Counter

def maps(a,b):
    return list(product(range(a),repeat=b))
def mul(f,g):
    return tuple(f[x] for x in g)
def act(f,T):
    return frozenset(f[x] for x in T)
def ident(n):
    return tuple(range(n))
@lru_cache(None)
def retract(f):
    u=f
    while mul(u,u)!=u:
        u=mul(u,f)
    return u

def inspect(N,edges):
    # First method: close all words, include empty paths for switches.
    empty={(i,i,ident(n)) for i,n in enumerate(N)}
    words=set(edges)
    todo=list(words)
    while todo:
        i,j,u=todo.pop()
        for b,c,v in edges:
            if j==b:
                h=(i,c,mul(u,v))
                if h not in words:
                    words.add(h)
                    todo.append(h)
    cycles=[set() for _ in N]
    for i,j,u in words:
        if i==j:cycles[i].add(retract(u))
    R=[next(iter(T)) for T in cycles]
    ranks=[len(set(u)) for u in R]
    ok=len(set(ranks))==1
    if ok:
        r=ranks[0]
        # Every loop contains its whole idempotent image. All cross maps on images.
        ok=all(len(set(t))==r for T in cycles for t in T)
        if ok:
            ok=all(len(set(mul(p,mul(f,q))))==r for i,j,f in words|empty
                   for p in cycles[i] for q in cycles[j])
    # Independent inverse-limit test: possible eventual minimal prefix images.
    # A chain of subsets can stay at its size indefinitely iff there is a cycle.
    # In the prefix automaton the image is constant along a cycle.
    def nexts(w):
        i,j,f=w
        return {(i,b,mul(f,g)) for a,b,g in edges if a==j}
    graph={w:nexts(w) for w in words|empty}
    # Count a stabilized prefix only if an infinite continuation is possible
    # without a further image loss. Prune sinks of each such graph.
    survive=set(graph)
    while True:
        new={w for w in survive if any(y in survive and set(y[2])==set(w[2])
                                     for y in graph[w])}
        if new==survive:break
        survive=new
    tails=[{frozenset(f) for a,j,f in survive if a==i} for i in range(len(N))]
    # If a tail at any vertex can collapse under a preceding edge, an
    # arbitrarily long periodic prefix there still loses its two histories.
    full=all(len(act(f,T))==len(T) for a,j,f in edges for T in tails[j])
    assert ok==full
    if not full:return None
    def direct(i,j,f):
        # Image size gives a lower bound on the quotient. On each possible tail
        # the quotient must be a bijection to the same set.
        return all(act(f,T)==frozenset(f) and len(T)==len(set(f)) for T in tails[j])
    def check(i,j,f):
        U=frozenset(R[j])
        # J is inclusion. Invert R_i F J as map on the chosen stable states.
        D={R[i][f[x]]:x for x in U}
        assert len(D)==len(U)==len(set(R[i]))
        return all(x==f[D[R[i][x]]] for x in f)
    for u in graph:
        assert direct(*u)==check(*u)
    layer=set(edges)
    for n in range(1,len(graph)+2):
        bad={w for w in layer if not direct(*w)}
        if not bad:return n
        layer=set().union(*(graph[w] for w in bad))
    raise AssertionError("unbounded bad prefixes")

def test():
    print("transfer,copy", inspect([4],[(0,0,f) for f in ((0,0,1,1),(0,2,0,2))]),
          inspect([4],[(0,0,f) for f in ((0,3,0,3),(0,0,3,3))]))
    for n in range(2,5):
        C=Counter(inspect([n],[(0,0,f),(0,0,g)])
                  for f,g in combinations_with_replacement(maps(n,n),2))
        print("one",n,sum(C.values()),C)
    E=((0,0),(0,1),(1,0),(1,1))
    N=(2,3)
    C=Counter(inspect(N,[(i,j,f) for (i,j),f in zip(E,W)])
              for W in product(*(maps(N[i],N[j]) for i,j in E)))
    print("two",N,sum(C.values()),C)
test()
```

```text
transfer,copy None 1
one 2 10 Counter({1: 6, None: 4})
one 3 378 Counter({None: 282, 1: 69, 2: 27})
one 4 32896 Counter({None: 29376, 1: 1666, 2: 1242, 3: 612})
two (2, 3) 7776 Counter({None: 6720, 2: 372, 3: 360, 1: 324})
```

</details>

<details>
<summary>独立反証　三つの合成表、反復指数、長い語、降下の反例</summary>

[有限計算で支持された予想] ここでの「合格」は各族で**指定した部分**への分解である。例えば切断環の恒等射は原点だけへの分解に合格しないが、環全体を残せば復元できる。三族とも、各生成元の反復を先に調べ、次に全ての到達積の反復を調べてから、分解しない積のグラフで最長の道を取る。

* $\mathbb F_2[x,y]/(x,y)^3$ の全自己射で原点に戻るかを見る。
* $H=Q_8\times C_2^2$ の中心へのねじれ、内自己同型、二次元の線形変換を含む1,024射を共役で256類にする。$Q_8$ を残す。積の像が8元になったときの分解を、射影・表示の各四通りについて (8) と照合する。残した群の上の射は同型なので切替えを保つ。
* $\mathbb F_2[t]$ 上で $x$ を $t^3 g$ だけずらす二欄の加法群商では、基底を保ち $x,g$ の両方に同じ行列を使う。二つの行列の射が自然同型となることと、法 $t^3$ で一致することは同値。必要性は $t^3=0$ と単位ベクトル、十分性は差を $t^3$ で割った比較による。基底だけを残す全4,096類を調べる。

三文字の長い語の例は $Q_8\times C_2^{1537}$ の後半の基底を一致する文字でだけ移すもの。有限型の仮定を外す別の試験では、$X=\mathbb G_m$ と二乗の順極限の層 $Y$ を使う。アフィン上では被覆を有限個のアフィンで細分でき、順極限で等しくなることを検査できる。$Y$ 上で二乗は同型、各周期の構文の極限は $Y$ と一致するが、$X\to Y$ が同一視する全ての2冪根を一つの有限段で潰すことはできない。標数零の例である。

```python
"""Python 3.9+, stdlib. Finite tests for the all-words assertion, one vertex."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product

def systems(name, maps, unit, mul, ready, contexts=None):
    # Full right Cayley graph, including products already factored. Exponent
    # testing uses powers of each reachable product, independently of the DAG.
    @lru_cache(None)
    def exponent(a):
        seen, x = set(), a
        while not ready(x):
            if x in seen:
                return 0
            seen.add(x)
            x = mul(x,a)
        return len(seen)+1
    gens = [a for a in maps if exponent(a)]
    counts, compatible, mixed, witness = Counter(), Counter(), 0, None
    for ab in combinations_with_replacement(gens, 2):
        todo, graph, peak = [unit], {}, 0
        while todo:
            x = todo.pop()
            if x in graph:
                continue
            graph[x] = tuple(mul(x,a) for a in ab)
            if not all(map(exponent, graph[x])):
                mixed += 1
                break
            peak = max(peak, *map(exponent, graph[x]))
            todo.extend(graph[x])
        else:
            length, active = {}, set()
            def longest(x):
                if ready(x):
                    assert all(map(ready, graph[x]))
                    return 0
                if x not in length:
                    assert x not in active, "nonfactoring cycle"
                    active.add(x)
                    length[x] = 1 + max(map(longest, graph[x]))
                    active.remove(x)
                return length[x]
            B = longest(unit)
            counts[peak,B] += 1
            if contexts is not None and contexts[ab[0]] & contexts[ab[1]]:
                compatible[peak,B] += 1
            if witness is None or witness[0] < B:
                witness = (B,ab)
    n = len(maps)
    print(name, 'maps',n,'pairs',n*(n+1)//2,'single-loop survivors',len(gens),
          'mixed failures after single-loop test',mixed)
    print('  all-loop survivors',sum(counts.values()),'(max power,min B)',sorted(counts.items()))
    if contexts is not None:
        print('  with common p among tested projections',sum(compatible.values()),sorted(compatible.items()))
    return witness

def artin():
    # Coefficient bits: x,y,x^2,xy,y^2. The residue field is F_2.
    def prod(a,b):
        u,v = a&1, (a>>1)&1
        t,w = b&1, (b>>1)&1
        return 4*u*t ^ 8*(u*w ^ v*t) ^ 16*v*w
    maps = list(product(range(32), repeat=2))
    def sub(a,b):
        basis = (a,b,prod(a,a),prod(a,b),prod(b,b))
        table = [0]
        for v in basis:
            table += [r^v for r in table]
        return table
    values = {f:sub(*f) for f in maps}
    def mul(f,g):
        v = values[f]
        return (v[g[0]],v[g[1]])
    B,(a,b) = systems('Artin',maps,(1,2),mul,lambda f:f==(0,0))
    prev = {a:'a',b:'b'}
    for _ in range(B-2):
        prev = {mul(x,y):s+t for x,s in prev.items() for y,t in ((a,'a'),(b,'b'))}
    print('  maximal example a,b',a,b,'last nonzero',[(s,x) for x,s in prev.items() if x!=(0,0)])
    assert all(mul(x,y)==(0,0) for x in prev for y in (a,b))

def comp(f,g):
    return tuple(f[x] for x in g)

def inverse(f):
    assert set(f)==set(range(len(f)))
    return tuple(f.index(i) for i in range(len(f)))

def groups():
    # K=Q8, i^a j^b (-1)^c encoded as a+2b+4c. H=K x C2^2.
    K,H,V = range(8),range(32),range(4)
    def dot(s,x):
        return ((s&x)&1)^(((s&x)>>1)&1)
    def op(x,y):
        return x^y^(4*(dot(x,y)^((x>>1)&y&1)))
    def twist(s,x):
        return x^(4*dot(s,x))
    aut = [tuple(twist(s,x) for x in K) for s in V]
    assert set(aut)=={tuple(op(op(s,x),next(y for y in K if op(s,y)==0)) for x in K) for s in K}
    P = [tuple((x&7) ^ (4*dot(s,x>>3)) for x in H) for s in V]
    I = [tuple(x | (8*j*(x&1)) for x in K) for j in V]
    R = {comp(u,p) for p in P for u in aut}
    J = {comp(i,u) for i in I for u in aut}
    def make(a,b,s,j,d):
        return tuple(twist(d,x&7) ^ (4*dot(s,x>>3)) ^
                     (8*((a*(x>>3&1))^(b*(x>>4))^(j*(x&1)))) for x in H)
    raw = {make(*m) for m in product(V,repeat=5)}
    def orbit(f):
        return [tuple(twist(s,x) for x in f) for s in V]
    canonical = {f:min(orbit(f)) for f in raw}
    maps = sorted(set(canonical.values()))
    assert len(maps)==256 and len(raw)==1024
    def ready(f):
        return len(set(f))==8
    contexts, split = {}, 0
    for f in raw:
        assert all(f[op(x,y)]==op(f[x],f[y]) for x in H for y in H)
        assert all(comp(p,f) in R for p in P) and all(comp(f,i) in J for i in I)
        # Any two choices from R,J differ from P,I by automorphisms
        # on the exterior. They cancel in the sandwich.
        contexts[f] = set()
        for s,p in enumerate(P):
            pf = comp(p,f)
            for i in I:
                fi = comp(f,i)
                b = comp(p,fi)
                test = comp(fi,comp(inverse(b),pf))
                assert (canonical[f]==canonical[test])==ready(f)
            h = comp(f,I[0])
            u = comp(p,h)
            if pf==comp(u,p):
                contexts[f].add(s)
                assert (comp(h,p)==f)==ready(f)
        power,seen = f,set()
        while not ready(power) and power not in seen:
            seen.add(power)
            power = comp(power,f)
        if ready(power):
            split += 1
            i = next(i for i in I if set(i)==set(power))
            v = comp(P[0],power)
            r = comp(inverse(comp(v,i)),v)
            u = comp(r,comp(f,i))
            assert r in R and u in aut and comp(r,i)==tuple(K)
            assert comp(f,i)==comp(i,u) and comp(r,f)==comp(u,r)
            t = r
            for _ in range(len(seen)+1):
                t = comp(u,t)
            assert power==comp(i,t)
    print('Q8 raw maps',len(raw),'split',split,'sandwiches checked',len(raw)*len(P)*len(I))
    @lru_cache(None)
    def mul(f,g):
        return canonical[comp(f,g)]
    systems('BQ8 up to 2-isomorphism',maps,tuple(H),mul,ready,contexts)

def nonflat():
    # [A^2/G_a^2] over F_2[t], translation by t^3 g. Two linear functors
    # A,B are isomorphic exactly when A=B mod t^3, by the arrow (B-A)x/t^3.
    # Necessity is detected at x=e_i over F_2[t]/t^3.
    V = range(8)
    t = [[((x*(y&1))^(x*(y&2))^(x*(y&4)))&7 for y in V] for x in V]
    def mul(f,g):
        a,b,c,d = (t[x] for x in f)
        i,j,k,l = g
        return (a[i]^b[k],a[j]^b[l],c[i]^d[k],c[j]^d[l])
    systems('nonflat mod t^3',list(product(V,repeat=4)),(1,0,0,1),mul,lambda f:not any(f))
    # Scalar example: all geometric fibres stabilize after just one step.
    for m in (2,3,8,64,1024):
        x,mask = 1,(1<<m)-1
        for _ in range(m):
            assert x
            x = (x<<1)&mask
        assert not x
    print('nonflat scalar t, geometric B=1, actual B=m for m=2,3,8,64,1024')

def squarefree():
    # H=Q8 x C2^(n+1), acting on the second factor only. A letter moves
    # e_i to e_(i+1) when it matches w_i; every other basis vector dies.
    w = '0'
    for _ in range(10):
        w = ''.join(('012','02','1')[int(c)] for c in w)
    n = len(w)
    assert all(w[i:i+j]!=w[i+j:i+2*j] for j in range(1,n//2+1) for i in range(n-2*j+1))
    masks = {c:sum(1<<i for i,x in enumerate(w) if x==c) for c in '012'}
    last = 1
    for c in w:
        last = (last & masks[c])<<1
    assert last==1<<n and not any(last&m for m in masks.values())
    print('squarefree: 3 loops, max power 2, last nonzero length',n,'min B',n+1)

def outside():
    # Over C take Y = fppf colim(G_m --squaring--> G_m --> ...).
    # On the cyclic group of 2^(B+1)-th roots of unity, squaring is doubling.
    # The generator and 1 agree in the colimit but not at stage B.
    for B in range(1,257):
        m = 1<<(B+1)
        assert (1<<B)%m!=0 and (1<<(B+1))%m==0
    print('outside finite-type Y: G_m squaring, distinct kernel witnesses B=1..256')

def descent():
    # Z = line doubled at 0. P = additive torsor glued by 1/t.
    # F(z,Q)=(e,P_z) on Z x BG_a has F^2 constant. P is trivial after
    # every affine pullback, but 1/t is not the difference of polynomials.
    # Laurent coefficient vector, bit 0 means t^(-1), bit i+1 means t^i.
    for d in range(10):
        polys = range(0,1<<(d+2),2)
        assert 1 not in {a^b for a in polys for b in polys}
    print('doubled line: 1/t not Cech-exact in degrees 0..9, local B=1, global B=2')

if __name__=='__main__':
    artin()
    groups()
    nonflat()
    squarefree()
    descent()
    outside()
```

```text
Artin maps 1024 pairs 524800 single-loop survivors 256 mixed failures after single-loop test 12288
  all-loop survivors 20608 (max power,min B) [((1, 1), 1), ((2, 2), 2235), ((2, 3), 720), ((2, 4), 768), ((3, 3), 3780), ((3, 4), 2304), ((4, 4), 10800)]
  maximal example a,b (0, 0) (2, 4) last nonzero [('bbb', (16, 0))]
Q8 raw maps 1024 split 256 sandwiches checked 16384
BQ8 up to 2-isomorphism maps 256 pairs 32896 single-loop survivors 64 mixed failures after single-loop test 768
  all-loop survivors 1312 (max power,min B) [((1, 1), 136), ((2, 2), 1176)]
  with common p among tested projections 352 [((1, 1), 40), ((2, 2), 312)]
nonflat mod t^3 maps 4096 pairs 8390656 single-loop survivors 1024 mixed failures after single-loop test 196608
  all-loop survivors 328192 (max power,min B) [((1, 1), 1), ((2, 2), 1623), ((2, 3), 1440), ((2, 4), 960), ((3, 3), 34536), ((3, 4), 25152), ((3, 6), 24576), ((4, 4), 43104), ((4, 6), 24576), ((6, 6), 172224)]
nonflat scalar t, geometric B=1, actual B=m for m=2,3,8,64,1024
squarefree: 3 loops, max power 2, last nonzero length 1536 min B 1537
doubled line: 1/t not Cech-exact in degrees 0..9, local B=1, global B=2
outside finite-type Y: G_m squaring, distinct kernel witnesses B=1..256
```

</details>

<details>
<summary>二つの表をつなぐ指定同型の寿命</summary>

[有限計算で支持された予想] §8.2 の $C_2$ を $C_p$ に替え、各出発点での比較を全て動かす。各段で一つの比較が全点に使えるかを調べ、別に $b$ 段後の各桁の差を畳み込みで求める。各寄与の寿命だけを取ると打消しを見落とす。

```python
from itertools import product
from collections import Counter

def square_count(p,N):
    # Represent C_p^c by digits. G multiplies by p modulo p^c as a shift,
    # but the group law uses digitwise addition, not integer addition.
    C=Counter()
    for b,c in product(range(N+1),repeat=2):
        K=p**c
        digits=list(product(range(p),repeat=c))
        add=[[sum(((a+d)%p)*p**j for j,(a,d) in enumerate(zip(x[::-1],y[::-1])))
              for y in digits] for x in digits]
        F=[max(0,j-1) for j in range(b+1)]
        for chi in product(range(K),repeat=b+1):
            vals=[0]*(b+1)
            out=list(range(b+1))
            # R requires a common target, trivial action on Y, and one
            # comparison for all objects. Enumerate the possible comparison.
            for n in range(2*N+1):
                if len(set(out))==1 and (p**n)%K==0 and any(
                      all(d==v for v in vals) for d in range(K)):
                    break
                vals=[add[(p*x)%K][chi[i]] for i,x in zip(out,vals)]
                out=[F[i] for i in out]
            else:raise AssertionError
            # Independent test via the differences at each j. Check all
            # possible times of loss of the contribution chi(F^t(j)).
            def obstruction(j):
                return max([0]+[j-i+c-k+1
                    for i in range(1,j+1) for k in range(c)
                    if (chi[i]//p**k)%p!=(chi[0]//p**k)%p])
            # A convolution including cancellations, as of time b.
            def diff(j,l):
                return sum(chi[i]//p**(l-b+1+j-i)-chi[0]//p**(l-b+1+j-i)
                           for i in range(1,j+1) if l-b+1+j-i>=0)%p
            exact=max([b,c]+[b+c-l for l in range(c)
                       if any(diff(j,l) for j in range(1,b+1))])
            assert exact==n
            last=max(map(obstruction,range(b+1)))
            C['cases']+=1
            assert max(b,c)<=n<=b+c
            if n<last:C['cancel']+=1
            assert n<=max(b,c,last)
            C['sharp']+=int(n==b+c)
            C['beyond_max']+=int(n>max(b,c))
            if b and c and chi==(0,1)+(0,)*(b-1):
                assert n==b+c
    print('p,N=',p,N,C)
for p,N in ((2,3),(3,2),(5,2)):
    square_count(p,N)

# A different measurement: solve a recurrence for a potential on X.
# The image of F^n is {0} after b; at that time and later compare the
# accumulated natural transformation with the one at 0. For n>=b each
# extra round just shifts the difference once more.
def check_long(b,c):
    chi=[0,1]+[0]*(b-1)
    mask=(1<<c)-1
    v=[0]*(b+1)
    for j in range(b):
        v=[((x<<1)&mask)^chi[max(0,i-j)] for i,x in enumerate(v)]
    # The maximum surviving lifetime of a nonzero difference gives n-b.
    assert b+max((c-(x&-x).bit_length()+1 for x in v if x),default=0)==b+c
for b,c in product(range(1,65),repeat=2):
    check_long(b,c)
print("two separate shifts, sharp:",64**2)
```

```text
p,N= 2 3 Counter({'cases': 5054, 'beyond_max': 4262, 'sharp': 2536, 'cancel': 808})
p,N= 3 2 Counter({'cases': 861, 'beyond_max': 726, 'sharp': 579, 'cancel': 54})
p,N= 5 2 Counter({'cases': 16433, 'beyond_max': 15620, 'sharp': 13153, 'cancel': 500})
two separate shifts, sharp: 4096
```

</details>

<details>
<summary>動く加法群商　多項式の各根での展開と比較の合成</summary>

[有限計算で支持された予想] $p>N,\ p\equiv1\bmod N$ の素数を取り、$s=\zeta^j(1+\epsilon)$ として法 $\epsilon^N$ で測る。根 $h$ に対応する補間には $(N^{-1}\sum_{l=0}^{N-1}(s/\zeta^h)^l)^p$ を使う。Frobenius で定数項以外が消える。各位置からの全非零部分語を一文字ずつ四方向へ延ばし、局所での残存次数と重複時の消滅を文字照合と独立に計算する。$u=1,v=y=0$ における $x=1$ と原点の自己同型は別に追う。標数3では $1+2x$ が $x=1$ で消えるため、その点の微分だけの検査は早く合格してしまう。最後に $P,u,v$ も動かし (18) の差商と合成を調べる。

```python
# The square-free tests use actual truncated expansions of q, independently of
# matching a letter on the underlying word. Only the local order model prunes.
from itertools import product
from math import comb
from functools import lru_cache

def parameters(n):
    for p in range(n+1,10000,n):
        if any(p%d==0 for d in range(2,int(p**.5)+1)):
            continue
        for z in range(2,p):
            if next(i for i in range(1,p) if pow(z,i,p)==1)==n:
                return p,z

def check(w):
    n=len(w)+1
    p,z=parameters(n)
    R=[pow(z,j,p) for j in range(n)]
    zero=(0,)*n
    one=(1,)+zero[1:]
    @lru_cache(None)
    def times(a,b):
        return tuple(sum(a[j]*b[i-j] for j in range(i+1))%p for i in range(n))
    def plus(a,b):
        return tuple((x+y)%p for x,y in zip(a,b))
    def scale(a,b):
        return tuple(x*b%p for x in a)
    def val(a):
        return next((i for i,q in enumerate(a) if q),n)
    # On each chart z_input = R[j]*(1+epsilon). q_c(z_input)=
    # sum_h (z_input-R[h]) * ((1/n) sum_l (z_input/R[h])^l)^p
    # with h ranging over positions carrying c.
    E={}
    for h,a in enumerate(R[:-1]):
        for j,b in enumerate(R):
            d=tuple(sum(pow(n,-1,p)*pow(b*pow(a,-1,p),l*p,p)*comb(l*p,i)
                        for l in range(n))%p for i in range(n))
            E[h,j]=times(d,((b-a)%p,b)+(0,)*(n-2))
    q={(c,j):tuple(sum(E[h,j][k] for h,a in enumerate(w) if a==c)%p
                   for k in range(n)) for c in '0123' for j in range(n)}
    # Compare x=1 to the origin, and track two loops g=1, at 0 and 1.
    # The pullback P=0, so the comparison uses the differential 1+2x.
    def propagate(j,u):
        x,g,h,obs=one,one,one,zero
        for i,c in enumerate(u):
            a=q[c,(j+i)%n]
            if int(c)&1: obs=plus(obs,x)
            h=times(a,h)
            g=times(times(a,plus(one,scale(x,2))),g)
            x=times(a,plus(x,times(x,x)))
            if x==g==h==zero:break
        return val(x),val(h),obs,val(g)
    active={''}
    count=0
    bylen=[]
    while active:
        todo=set()
        seen=0
        for u,c in product(active,'0123'):
            u+=c
            for j in range(n):
                t,g,obs,d=propagate(j,u)
                count+=1
                b=len(u) if w[j:j+len(u)]==u else n
                assert (t,g)==(b,b),(p,n,w,j,u,t,g,b)
                assert d==(n if p==3 else b)
                if b<n:
                    seen+=1
                    todo.add(u)
                    assert propagate(j,u+u)[:2]==(n,n)
            if len(u)==1 and (int(c)&1):
                assert propagate(0,u)[2]!=zero
        active=todo
        bylen.append(seen)
    assert bylen==list(range(n-1,-1,-1))
    return p,count

# All short square-free strings on four letters, and ten longer test words.
def extend(w):
    for a in '0123':
        v=w+a
        if all(v[-2*j:-j]!=v[-j:] for j in range(1,len(v)//2+1)):
            yield v
def words(n,w=''):
    if n==len(w):
        yield w
    else:
        for v in extend(w):
            yield from words(n,v)
W=[w for i in range(1,6) for w in words(i)]
W.extend(next(words(i)) for i in range(6,16))
out=[check(w) for w in W]
print('words, primes, chart probes',len(out),sorted(set(a for a,b in out)),sum(b for a,b in out))
print('N, first word, p=',[(len(w)+1,w,p) for w,(p,b) in zip(W[-4:],out[-4:])])

# Verify the full group law, including P != 0. u,v are directions;
# the invariant L is unchanged by translation by P*(u,v)*g.
def test_group(p):
    total=0
    for u,v,x,y,P,g,h in product(range(p),repeat=7):
        L=(v*x-u*y)%p
        def fun(x,y):
            return (x+x*x+(v*x-u*y)**2)%p
        def t(x,l):
            return (u*l*(1+2*x)+P*u*u*l*l)%p
        a,b=(x+P*u*g)%p,(y+P*v*g)%p
        assert (v*a-u*b)%p==L
        assert (fun(a,b)-fun(x,y))%p==(P*t(x,g))%p
        assert (t(x,g)+t(a,h))%p==t(x,(g+h)%p)
        total+=1
    return total
print('full law:',sum(test_group(p) for p in (2,3,5,7)))
```

```text
words, primes, chart probes 422 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 53] 141496
N, first word, p= [(13, '010201030102', 53), (14, '0102010301020', 29), (15, '01020103010201', 31), (16, '010201030102010', 17)]
full law: 903983
```

</details>

<details>
<summary>二つの方針、比較の生成、軌道の最高次の一つ前の係数</summary>

[有限計算で支持された予想] $t_0,t_1$ の Laurent 単項式の指数で二つの二次形式の比較を計算する。校正の原票の順は辺の適用順である。最後は最高次数 $1\le d\le20$ の三角作用で (20) の候補と、第一座標での割り切れ方を比べる。

```python
from itertools import product
from collections import Counter
from math import comb

# Laurent monomials in t_0 and t_1. A presentation is pending (None)
# or an approved coefficient and the exponents of the quadratic form.
gain=((1,0),(0,1))
def step(x,e,keep=False):
    if x is None:return gain[e],gain[e]
    return x if keep else (x[0],(0,0))
def comparable(x,y):
    return (x[0]==y[0] and all((a-b)%2==0 for a,b in zip(x[1],y[1])))
def traces(word):
    approved=(gain[word[0]],(0,0))
    x=y=None
    for n,e in enumerate(word,1):
        x=step(x,e)
        y=step(y,e,True)
        assert x[0]==y[0]==approved[0]
        assert comparable(x,approved)==(n>=2)
        assert not comparable(y,approved)
    return (word[:2],x)
out=Counter(traces(w) for w in product(range(2),repeat=12))
assert set(out.values())=={1024}
print('pairs, calendars, per pair',len(out),sum(out.values()),min(out.values()))
# Physical writes counted in a synchronized and a separate dispatch.
def tariff(groups):
    return sum(1+len(A) for A in groups)
print('tariffs',tariff([(0,1)]),tariff([(0,),(1,)]))

# For (20) use the orbit t -> z^d*(1,t,...,t^d) for the triangular
# additive action Z_i -> sum_{j<=i} binom(i,j)*t^(i-j)*Z_j.
# Translation by a rational a has orbit coefficients z^d*a^i below.
# Prescribe a=z^j, allowing poles but only polynomial targets Z_i.
L=Counter()
for d in range(1,21):
    for j in range(-1,9):
        # Z_i=z^d*a^i, i<=d, so all points are polynomial even when j=-1.
        powers=[d+i*j for i in range(d+1)]
        assert min(powers)>=0
        # Translate the new point by t using the action and compare
        # coefficient of t^(d-1) to d*z^d.
        coeff={d-i:(comb(d,i),powers[i]) for i in range(d+1)}
        a=coeff[d-1]
        assert a[0]==d and a[1]-d==j
        eligible=(a[1]>=d)
        # Independent obstruction comes from the first component:
        # z^d must divide Z_1.
        assert eligible==(powers[1]>=d)
        L['solution' if eligible else 'pole']+=1
print('orbit reconstruction',L)
```

```text
pairs, calendars, per pair 4 4096 1024
tariffs 3 4
orbit reconstruction Counter({'solution': 180, 'pole': 20})
```

</details>


<a id="scope4"></a>

### 11.1　既知の主張との差と証明上の二つの失敗

[紙上証明済み・査読通過] 本節で検討した中心は **(8) の最小窓、局所検査による (13) と二表を接続する (16)、その同じ窓での周期から全運用への復元と規則の完全性**である。

* **各精度での上限をそのまま使う試み。** [G-143][143] §§23.2–23.3 から得られる $m$ に依存した長さは、それだけでは全ての厚みに使う一つの上限にならない。§1 の例は各精度ごとの成功と共通長の差を、§9.2 は全周期まで課した上で低い精度の検査が最小長を過小評価することを示す。これは推論とより強い数値予測の失敗である。周期の仮定の反証ではない。§7.2 は必要な精度を先に固定して比較の一致を得て、§7.5 で一つの付値に沿う次数を抑え、§7.6 で必要な精度を決め直した。
* **一つの読取りの下で分解を貼る試み。** §9.1 の複写ではそのような共通の読取りを選べない。さらに読取りを変えられても、原点二重直線の例が各アフィンで得た比較の直接の貼り合わせを妨げる。前者は追加条件が必要という主張の、後者は段数を増やさずに自然性まで得られるという主張の反証である。これに対し (9) の比較をそのまま運び、(11) で一つの冪を経由した後だけイデアルを固定する。二つの失敗を同じ列の上で処理できる。

[n1039][n39] の北極星候補Ⅰの問題提起と N1、G17、有限対角の G23、gerbe の G28、標数零の簡約群商の G29 は既存のものである。ここで加えたのは (G12)–(G13) の下での一般の十分性の証明、全ての続きの代わりに一語の自然同型を使う最小長と二つの最良の和、許容変更の規則を一つずつの周期で検査する帰結である。正規化、極小シフト、接複体、完備局所環でのイデアルの比較自体は既存の道具である。有限型スキームに対する安定像の議論だけでは、閉包と実際の比較が異なる (19) の入力で比較の降下は得られない。

**他の問いへの含意。** [G-143][143] §23.1 に記された含意を使うと、(21.2) **一行目**の周期・切替え・一度の分岐の条件から $b_{\rm fin}<\infty$ への向きも従う。隣接する窓で $q_w j_{w'}$ が同値であり、$j_w$ に左逆があるので、二つの窓の間の比較の存在とその像の一致を列から読める。一度の分岐を使うのは同報告 §22.4 の木への適用である。固定した係数の換算を含む二行目は別に残る。G-145、G-146 との役割分担は §3.4 の通り。一般の非分離対角、任意の無限宣言、任意の理論拡張の最小性、自己更新する検証器の安定性についての分類はここから主張しない。文献上の優先権の網羅的な調査はしていない。

<a id="review4"></a>

### 11.2　第4回の独立検算と判定

[紙上証明済み・査読通過] §8.2 の $C_2$ を $C_p$ に替えたとき、長さ $n\ge\max(b,c)$ の四角形に解がある指定同型の総数を直接求められる。$\chi_i$ を一段の比較、$\delta_i=\chi_i-\chi_0$ と置く。$j$ と $0$ での累積した比較の差は
$$
 d_j=\sum_{i=1}^j G^{n-1-j+i}\delta_i=G^{b-j}d_b .
$$
右辺で $i>j$ の項は指数が $n$ 以上で消える。従って $d_b=0$ が必要十分。$b>0$ のとき $\delta_1$ の係数 $G^{n-b}$ の像に残りの像が全て入る。階数は $\max(0,b+c-n)$ で、$b=0$ のときもこの値になる。よって総数は $p^{(b+1)c-\max(0,b+c-n)}$。

<details>
<summary>査読1による別計算　部分集合の包含と四角形の階数</summary>

[有限計算で支持された予想] §11 の有限集合の全41,060図で、ちょうどその長さで得られる像のうち包含極大なものだけを頂点ごとに記録し、別に全長にわたる最小濃度を求めた。各像は入力側を延長すると小さくなるので、極大な像の族の生成する下集合は減少する。全ての像が最小濃度に到達すると変化が止まる。各最小窓の度数と不可能の度数が一致した。四角形は順に全件、最大を超える件数、和に達する件数を上の式から印字する。

```python
from collections import Counter
from itertools import combinations_with_replacement as pairs, product

def window(sizes,edges):
    # Act on all nonempty subsets. A rank reduction is permanent.
    step={(i,m):set() for i,n in enumerate(sizes) for m in range(1,1<<n)}
    for v,out in step.items():
        i,m=v
        for a,b,f in edges:
            if i==b:
                out.add((a,sum(1<<u for u in {y for j,y in enumerate(f) if m>>j&1})))
    full={(i,(1<<n)-1) for i,n in enumerate(sizes)}
    layer=full
    # Full words can be arbitrarily prolonged on their input side;
    # keep only inclusion-maximal reachable subsets at each vertex.
    def advance(L):
        T=set.union(*(step[v] for v in L))
        return {(i,m) for i,m in T if not any(i==j and m!=r and m|r==r for j,r in T)}
    W=[full]
    while (L:=advance(W[-1]))!=W[-1]:W.append(L)
    # Separately find minimum reachable rank without discarding smaller sets.
    seen=set()
    todo=list(layer)
    while todo:
        v=todo.pop()
        if v not in seen:
            seen.add(v)
            todo.extend(step[v])
    r=min(m.bit_count() for i,m in seen)
    if max(m.bit_count() for i,m in W[-1])>r:return None
    # Once every image has rank r, the family of maximal images is stable.
    return max(1,len(W)-1)

for n in (2,3,4):
    print(n,Counter(window((n,),[(0,0,f),(0,0,g)]) for f,g in pairs(product(range(n),repeat=n),2)))
N=(2,3)
E=list(product(range(2),repeat=2))
print(N,Counter(window(N,[(i,j,f) for (i,j),f in zip(E,A)])
    for A in product(*(product(range(N[i]),repeat=N[j]) for i,j in E))))
for p,M in ((2,3),(3,2),(5,2)):
    total=beyond=sharp=0
    for b,c in product(range(M+1),repeat=2):
        n=p**((b+1)*c)
        total+=n
        beyond+=n-n//(p**min(b,c))
        sharp+=n-(n//p if b*c else 0)
    print(p,total,beyond,sharp)
```

```text
2 Counter({1: 6, None: 4})
3 Counter({None: 282, 1: 69, 2: 27})
4 Counter({None: 29376, 1: 1666, 2: 1242, 3: 612})
(2, 3) Counter({None: 6720, 2: 372, 3: 360, 1: 324})
2 5054 4262 2536
3 861 726 579
5 16433 15620 13153
```

</details>

<details>
<summary>査読1による別計算　標数零、長さ4、全体の剰余環</summary>

[有限計算で支持された予想] (19) の $N=4$ を $\mathbb Q[i,s]/(i^2+1,(s^4-1)^4)$ で直接計算する。$s^4-1$ の三次までの逆四乗根と四点の離散 Fourier 変換から (17) の冪等元を取る。三つの語ごとに、長さ1–4の全ての語で、$x=1$ の像と $x=0$ の微小自己同型の消滅を比較した。

```python
# Exact global quotient Q[i,s]/(i^2+1,(s^4-1)^4); no roots evaluated.
from fractions import Fraction as Q
from itertools import product
from functools import reduce

def term(a,b=0,c=1):
    return {(a,b%2):Q(c)*(-1 if b%4>=2 else 1)}
def add(*parts):
    A={}
    for p in parts:
        for u,c in p.items():A[u]=A.get(u,0)+c
    for a in range(max([0]+[u for u,v in A]),15,-1):
        for b in (0,1):
            c=A.pop((a,b),0)
            if c:
                for j,r in enumerate((4,-6,4,-1),1):
                    u=(a-4*j,b)
                    A[u]=A.get(u,0)+c*r
    return {u:c for u,c in A.items() if c}
def mul(p,q):
    return add(*(term(a+d,b+e,c*f) for (a,b),c in p.items() for (d,e),f in q.items()))
one,s=term(0),term(1)
def power(p,j):
    return reduce(mul,[p]*j,one)
def rot(p,j):
    return add(*(term(a,b+j*a,c) for (a,b),c in p.items()))

C=add(power(s,4),term(0,0,-1))
# u=s(1+C)^(-1/4), computed to C^3. Idempotents by Fourier inversion.
u=mul(s,add(*(mul(term(0,0,c),power(C,j)) for j,c in enumerate((1,Q(-1,4),Q(5,32),Q(-15,128))))))
assert power(u,4)==one
E=[add(*(mul(term(0,-j*l,Q(1,4)),power(u,l)) for l in range(4))) for j in range(4)]
assert add(*E)==one and all(mul(E[j],E[k])==(E[j] if j==k else {}) for j,k in product(range(4),repeat=2))
assert all(not mul(E[j],power(add(s,term(0,j,-1)),4)) for j in range(4))
for text in ('010','012','323'):
    q={a:add(*(mul(E[j],add(s,term(0,j,-1))) for j,d in enumerate(text) if d==a)) for a in '0123'}
    F={(a,n):rot(q[a],n) for a,n in product('0123',range(4))}
    def run(word):
        x=g=one       # x starts at 1, infinitesimal stabilizer g starts at x=0
        h={}
        for j,a in enumerate(word):
            f=F[a,j%4]
            if int(a)%2:h=add(h,g)
            x,g=mul(f,add(x,mul(x,x))),mul(f,g)
        assert bool(x)==bool(g)
        return bool(x),bool(h)
    counts=[]
    for n in range(1,5):
        live=[w for w in product('0123',repeat=n) if run(w)[0]]
        assert all(not run(w+w)[0] for w in live)
        counts.append(len(live))
    assert run(text)[0] and counts[-1]==0 and run('1')[1] and not run('0')[1]
    print(text,counts,'B=4; repeated words vanish; h differs')
```

```text
010 [2, 2, 1, 0] B=4; repeated words vanish; h differs
012 [3, 2, 1, 0] B=4; repeated words vanish; h differs
323 [2, 2, 1, 0] B=4; repeated words vanish; h differs
```

</details>

[紙上証明済み・査読通過] **部分結果として残すのは §§7–8 の定理と §§9–11 の反例・計算・所定の条件の下での運用上の帰結。** 中心を外したときに採否が変わるかは別に判定した。

| 独立査読 | 中心の認定 | 部分結果 | 所見 |
|---|---|---|---|
| 1　厳密性 | No major findings | No major findings | 極小な閉部分の選択、(11) の固定した茎、(12) の分母の次数と精度を決める順序、(16) の比較を確認。提出時の Python 19 本の出力を再現し、上の別計算を実施 |
| 2　新規性・波及 | No major findings | No major findings | A の (3) ⇒ (2) を全体で扱い、B で各周期から任意の運用の有限規則へ進む。問題E.1 全体への拡張はない |
| 3　工学 | Major finding | No major findings | §10.2 の登録条件だけで (14) や §4 の短い判定、二表の $E$ を使える。全周期から有限窓を得る核心を外しても、同じ保持期限で採否が既に決まる |

[開予想] **第4回の照合。** 第3回から共通の意味への読取りを外し、周期ごとに異なる分解から (8) に進んだ。中心全体による採用保証という説明は退け、次の回へ送る。

| 条件 | 1 反証耐久 | 2 一般性 | 3 壁 | 4 新規性 | 5 波及 | 6 工学 | 7 査読 |
|---|---|---|---|---|---|---|---|
| 第4回 | §11 | 任意の体、一般の辺 | §11.1 | (8)、(11)–(16) | A・B | 不足 | 中心1件差し戻し |

| GOAL §5 固有要件 | 照合 |
|---|---|
| 1 一般性 | 動的な担体、比較のジャンプ、有限段で記述できる異種の変更。自己承認は対象外 |
| 2 未解決課題 | A の北極星候補Ⅰ、B の問題8.10 の運用ごとの完全性と表示 |
| 3 工学 | §10 の二台での出力と費用規則は維持。中心への依存が不足 |

* **残す結果**　周期からの復元と最小窓、二つの最良の和、反復回数だけからの上界への反例。
* **退けた説明**　自然な比較を作れる局所条件を提出済みの事業者で、周期からの復元によって初めて採否が決まるという説明。
* **次に判別する一問**　供給者が比較の選び方や局所解を提出せず、各試験で残る像の大きさだけを保証するとき、全ての版と規則に使える自然な比較を何段で得られるか。
