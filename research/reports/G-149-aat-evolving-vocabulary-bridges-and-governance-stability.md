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
