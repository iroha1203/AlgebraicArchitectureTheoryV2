# G-144　後続の変更が分かる前に、どの修復手段を共有できるか

[研究目標](../goals/G-144-aat-change-containment-and-structural-decoupling.md) ・ [AAT の第 4・7 問](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md)

<a id="overview"></a>
## 同じ変更を最後まで扱えるか、誰が独立に出荷できるか

[開予想] **第 12 回の判定を取り下げた。** [§14.19](#one-time-axis) は日数の上限を扱う。
この日数で実際のデータを格納できるか、発行を始めるまでに計算が終わるかが残った。
[第 13 回](#word-window)からこの二つを同時に問う。以下は第 12 回での比較である。

[開予想] **第 12 回の結論。** 先に約束した修復を、後からどこまで使い回せるか。
各部署の試験に合格していても、次の読取りを知らずに発行する費用と、他者がどの候補に替えるかを知らずに
自分の候補を選び直す費用が残る。[同じ移管で一方ずつが変わる](#orthogonal)。
G-144 の H2 として次の二予想を組にする。どちらも一般形は未証明である。

- **[A　変更が広がる半径 (14.7)](#complete-reserve)。** 非零可換 Noether 環上の [§13.2](#local-response) の補正で、総次元を $D$ とする。
  要求を見て全候補を発行し、次に読む名前は後で決まる。$n\ge2D+1$ 種類のうちどの $D$ 種類に限っても
  正整数 $c_J$ の半径で続けられるなら、全体に保証できる最良の一律半径は $\sum_J c_J$。
  前の段だけから多項式を受け取るときは[前の費用を次数倍し、係数の半径と次の費用を足す](#nonlinear-cost)。
  三成分・七要求での (14.7) は、§14.18 の無期限の二段の集計で[先を知る実装との差の最大値](#foreknowledge)が 77 日になることと同値である。
- **[B　独立承認の費用 (12.1) 第三説](#trace-cost)。** 三部門が各自の記録で許す候補の直積は、元の提出を含み、全ての組が適合する。
  候補ごとに複素行列を割り当てる。成分を一列にしたときの二次モーメントは、全台の基準積分布で単位行列以下とする。
  適合する全組で三行列の積の跡が $\lambda>0$ なら、三者の記録のエントロピー和 $S$ と
  提出分布の基準からの相対エントロピー $L_*$ は $S+2L_*\ge4\log_2\lambda$ を満たす。
  成立すれば X1 の全奇数長で共同率領域が決まる。三角形の共通率は $2/3$ になる。

[紙上証明済み・査読通過] **現在の到達点。** 以下で「予想なら」とした箇所は、含意だけを証明した。

| 照合する条件 | 結果と未解決点 |
| --- | --- |
| 1–2 と固有 1 | [名前付き候補、整数・冪零元、積、閉路](#compare-12)。正の上限、段の順序、許可を同時に使う条件が効く |
| 3–4 | A は[体上の式](#universal-radius)と[二成分の全解](#two-components)。[木・行列式](#barriers-12)では三成分以上が残る。B は階数一などを解き、[符号と許可の重なり](#obstructions-10)が残る |
| 5 と固有 2 | A は n1029 の因果的修復の費用、B は n1033 の X1。一般の A13、B1、C の最適な中間抽象を含めない |
| 6 と固有 3 | [8,192 区画・1,024 件の出荷](#release-12)。両予想なら 35 日と 78 日で引き受け、一部門 1,056 バイトなら管理を移す表は最低 54 枚。無条件では 73 日と 154 日、563 件の移行で足りる。従量費は別 |
| 7 と横断 | [独立三査読と要件別の判定](#round-twelve)。中心・部分とも重大な指摘は解消。第 5・6・8 問、G-143 への範囲も同節に記した |

[反証済み no-go] [第 6 回の達成判定](evidence/G-144-cycles-01-06.md#verdict)は撤回した。
以下の折りたたみはそれぞれ当時の予測と結論である。[第 12 回の出発点へ](#amplification)

<a id="cycles-78"></a>
<details>
<summary>第 7・8 サイクル　観測の順序、局所環の次元と共通実装の幅</summary>

<a id="chronology"></a>
## 9　仕様を知らされる順に共通部品を作る

### 9.1　入力と三つの予測（検算前）

[開予想] 履歴を一つ選ぶのは環境である。見分けられない間は同じ設定を使い、
判明した後で未確定の部分を変えてよい。先に決めるのは変更の値でなく、その値を届ける先である。

| 出発点 | 旧来の観測で一致するもの | 後で差になるもの |
| --- | --- | --- |
| A　[n1029 (101)](../../docs/note/n1029_locality_of_irreversible_change.md) | 各未来で半径 0 の補正がある | 未来のビットを知らずに確定した最初の補正が片方で外れ、距離が伸びる |
| B　[§3](evidence/G-144-cycles-01-06.md#splice) | 各案については許可を得られる | 別の部門の候補が変わっても手元の許可を使えるか |
| C　[n1027 §3.3、§3.5](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) | 撤去後に同じ仕様に戻る。一つの行列には指定以下の階数で分解がある | 以前の選択で次の要求の像が変わる。階数が落ちた行列では中間空間の点は一意でない |

[開予想] 局所環 $R$ と剰余体 $k$、$R_n=R/\mathfrak m^n$ を使う。
有限な根付き木の根で第 1 桁、深さ $n-1$ で第 $n$ 桁を確定する。
各葉 $x$ の指定は $R_{n(x)}^p$ の有限個の列。任意の候補名で区別でき、
多項式の入力を代入して得てもよい。各頂点で階数 $r$ の直和因子 $W_v\subset R_{n(v)}^p$
を取り、子のものを一桁落とすと親と一致し、各葉では全ての指定列を含むことを求める。
共通の設定から独立に係数を変更して列を出せるかを調べる。枝を取り除く試験でも、
観測時点と桁を詰めない。

[開予想] **幅の予想。** 一つの元 $t$ で極大イデアルが生成される離散付値環では、
成立を調べるために一度に残すべき葉数の最小の一様上限は $2^r$ である。
比較するのは次の三つ。各例で全部を扱えるかと、失敗する最小の葉数を測る。

1. 各段で全ての葉の要求をその桁へ落として張る。必要な自由な欄の最大数で十分である。
2. 一次の従属を使って $r+1$ 枚以下を試せば、全体を判定できる。
3. 同じ観測の下で差を取った後に、消えた桁を割り戻して上に渡す。
   この操作を繰り返すと、一つの証拠に最大 $2^r$ 枚が要る。さらに一般の局所環でも同じ葉数でよいかを試す。

[開予想] 二進の枝名 $dc$ を持つ四枚を取る。第二段の二つの節点を経て各葉で三桁まで読めるようにする。
すなわち $d$ を二桁目、$c$ を三桁目で知る。$r=2$ とし、指定列は
$t(e_0+c t e_{1+d})$ とする。$e_i$ は一つの座標だけが 1 である列。
次に枝名 $dcb$ の八枚、$r=3$、四桁で $t(e_0+bt e_1+bct^2 e_{2+d})$ とする。
ここでは $b$ を最後に知る。第一説は両方を許す。第二説は全ての三枚、四枚が通ればそれぞれ全体も許す。
第三説ではそれぞれ全四枚、全八枚で初めて落ちると予測する。
異なる標数と $\mathbb Z/2^n$ でも試す。独立な二種類の一次の冪零元があるときには、
一列を収める最小欄数が列の本数を超えるか、落ちる入力を任意に大きくできるかも調べる。

<a id="common-frame"></a>
### 9.2　直和因子の代わりに、全ての変更を消す読み方を運ぶ

[開予想] **独立に測る量。** 列を消す行を葉から集め、節点では一桁落とした像の共通部分を取る。
根まで来たときの次元を $p$ から引いた数を $d$ とする。
価格を決めず、直和因子も選ばずに計算できる。指定する列を何本に増やしてもよい。
非線形な Law の値を先に代入した列を扱える。列を組み合わせる部分まで勝手な非線形写像に
替えられるとは仮定しない。

[反証済み no-go] **三枚で破れる。** $k=\mathbb F_2,\ R=k[x,y]/(x^2,y^2)$。
二桁目までが共通の三枚で、三桁目に
$(x,0),(y,0),(x+y,xy)$ を一つずつ求める。第一成分の一次部分から、
各直線は $(1,a)$ の形を取る。二桁目までに決めた $a$ だけで三つの積が決まる。
$ax=ay=0$ と $a(x+y)=xy$ は両立しない。二枚ずつなら $0,x,y$ のいずれかでよい。
従って $r=1$ で二枚の試験を破る最小枚数である。
さらに $\mathfrak m/\mathfrak m^2$ に基底 $u_1,\ldots,u_s$、$\mathfrak m^2=kz$、
$\mathfrak m^3=0$、$u_i u_j=\delta_{ij}z$ とした環では、
$(u_i,0)$ 全部と $(\sum_i u_i,z)$ の $s+1$ 枚が極小の失敗になる。
抜いた $i$ に対し $a=u_i$、最後を抜けば $a=0$ でよい。環を動かせば一様な有限数はない。

[開予想] **次の比較（検算前）。** 同じ局所環を固定して深さを伸ばす。候補は
「極大イデアルの最小生成数が一以下」「Krull 次元が一以下」「整域であればよい」。
各 $p,r$ で木によらない有限枚数があるという性質をこの順に予測する。
$k[[x,y]]$ と $k[[x,y]]/(xy)$ では生成数はどちらも 2、次元は 2 と 1、
整域は前者だけである。二つ目の予測では前者で $p=3,r=2$ が既に無界、
後者でどの固定した $p,r$ に対しても有界。$k=\mathbb F_2$ でも同じと予測する。
高い段で生じる一次関係の個数と、差を一桁戻しても区別できる関係の個数を比べる。

<a id="return-rows"></a>
### 9.3　全履歴に通用する最小の欄数

[紙上証明済み・査読通過] **命題と導出。** $R$ を可換 Noether 局所環とし、木は §9.1 のものとする。
節点において使用する $s$ 個の共有欄は $R_n^p$ の階数 $s$ の直和因子で表す。
基底を替えても同じ範囲と数える。葉では対象の列を全て出すために係数を選べる。
その最小の $s$ は、次の行加群で決まる。

$$
 D_x=\{\lambda:\lambda v=0\quad(\text{葉 }x\text{ の各列 }v)\},
 \qquad
 D_a=\bigcap_{c\text{ は }a\text{ の子}}\operatorname{im}(D_c\to R_{n(a)}^{1\times p}),
 \qquad s_{\min}=p-\dim_k D_{\rm root}.                                  \tag{9.1}
$$

実際、求める直和因子を消す $p-s$ 行を選べば、根で独立なまま子に延長できる。
一桁前の消す行が持ち上がるのは、直和分解を剰余環に移したものも直和分解だからである。
逆に根で独立な行を任意に子へ延ばし続ける。同じ兄弟の間で子の選択は独立。
根での独立性により全ての点で単元小行列式があり、共通核が求める直和因子になる。
各親の基底を子で伸ばすこともできる。この逆向きに一度も特定の表示の分解を仮定していない。

[紙上証明済み・査読通過] **なぜ桁を落とすだけでは足りないか。** $E$ を $k$ の移入包、
$E_n=0:_E\mathfrak m^n$ とする。有限長加群での $\operatorname{Hom}_R(-,E)$ は完全な双対である。
実際 $k$ の双対は $k$、移入性が完全性を与え、有限長での二重双対は組成列により従う。
$E_n$ は $R_n$ の双対で、行の直交部分 $M_a=D_a^\perp\subset E_{n(a)}^p$ を使うと、
$$
 M_x=\sum_{v\ \text{指定列}} v E_{n(x)},\qquad
 M_a=\sum_{c\text{ は }a\text{ の子}}\bigl(M_c\cap E_{n(a)}^p\bigr),\qquad
 s_{\min}=\dim_k M_{\rm root}.                                               \tag{9.2}
$$
葉では方程式の転置、途中では行の制限の双対が包含であること、交わりと和の交換を使った。
一つの子から来た項を $J_c$ と書く。
$\operatorname{soc}M=0:_M\mathfrak m=M\cap E_1^p$ は根へ残る。
一方、和を取った後で消去すると、それぞれの子の底にはなかった方向が現れ得る。
離散付値環なら $E_n$ を $R_n$ と同一視でき、$E_{n-1}\to E_n$ は $t$ 倍である。
従って子の**和の中で** $t$ で割れるものを全て割り、一段戻す。
葉の条件をそれぞれ根に戻す方法はこの差を見落とす。

[紙上証明済み・査読通過] **追加の接続先での交換。** 木の任意の節点で、後から決まる他の部品の列を同じ欄で扱う。
$D_a$ が旧部品から新部品へ包含なら、合流する全ての相手で費用は増えない。
実際、式 (9.1) の像と共通部分は包含を保つ。逆に包含がない場合に
全ての費用比較で検出できるかは、単元が一つもない行の扱いに注意が要る。
根の体上では旧側にあって新側にない行が張る直線を、別の子の列の共通核にすればよい。
一般の桁での扱いは後で分ける。

<a id="two-power"></a>
### 9.4　一本の桁で必要な試験数はちょうど $2^r$

[紙上証明済み・査読通過] **上界に用いる補題。** 葉を減らしたときの式 (9.2) の加群を $M'_a$ とする。
その枝の葉を全部捨てたときは 0。第 $n$ 段の $M=M_a$ に対し
$$
 \mathfrak m M\subseteq T\subseteq M\cap E_{n-1}^p,\qquad
 q=\dim_k(M/T)>0,\qquad E_0=0
$$
とする。離散付値環なら高々 $2^{q-1}$ 枚で $M'_a+T=M$ を保てる。

葉では一枚でよい。内部で、$M/T$ における像 $A_i$ が全体を張るように子の集合を
包含に関して極小に選び、個数を $h$ とする。各 $A_i$ は他の全ての和の外にベクトルをもつので、
$q_i=\dim_k A_i\le q-h+1$。子の $N=M_i$ と $J=N\cap E_n^p$ に対し
$U=J\cap T,\ S=U+\mathfrak m N$ とする。$\mathfrak m N\subseteq S\subseteq J$。
$t$ 倍は $N/J$ を $E_n^p/E_{n-1}^p$ に単射で送る。
従って $tN$ の像をさらに $E_n^p/E_{n-1}^p$ で測ると $\dim_k N/J$ 次元あり、
$U\subseteq E_{n-1}^p$ なので
$$
 q'_i=\dim_k N/S=q_i+\dim_k N/J-\dim_k S/U\ \le q_i.                          \tag{9.3}
$$
ここで $N/U$ は長さの加法で計算し、$S/U$ は $J/U$ の部分空間である。
$N'+S=N$ を保てば中山の補題で $N'+U=N$。
$E_n^p$ と交わすと $N'\cap E_n^p$ は $A_i$ を保つ。
$q'_i=0$ の子は不要である。帰納的に必要な枚数の和は
$h2^{q-h}\le2^{q-1}$。これで補題を得た。

[紙上証明済み・査読通過] **$p$ を上限から外す。** $k_0=r+1$ とし、$\dim_k\operatorname{soc}M\ge k_0$
となる最も深い節点を取る。葉なら終わり。離散付値環では
$\dim_k\operatorname{soc}M=\dim_k M/tM$（$t$ 倍の核と余核の長さを比べる）。
各 $J_i$ の最小生成数は高々 $r$。和の最小生成数が $k_0$ 以上となる
極小な子集合を選び直すと、その大きさ $h$ は 2 以上である。
この和を $M$ とし、$M/tM$ での $J_i$ の像を取ると、任意の一個を除いた像の和は
次元 $k_0-1$ 以下である。全ての子が独自の方向をもつため、
一個の像に他の $h-2$ 個を加えてみれば $q_i\le k_0-h+1$。
$T=tM$ に対し (9.3) と補題で高々 $h2^{k_0-h}\le2^r$ 枚を残せばよい。
必要な次元は根まで残る。試験の深さ、分岐数、列数、剰余体の大きさに依存しない。

[紙上証明済み・査読通過] **下界。** $p=r+1$、基底を $e_1,\ldots,e_{r+1}$ とする。
枝名 $b_1,\ldots,b_r$ は全二進列。根から一桁ずつ読ませる。各葉で
$$
 x_1=e_{r+b_1},\qquad
 x_j=e_{r+1-j}+b_j t x_{j-1}\quad(2\le j\le r),\qquad v=t x_r .
$$
$F_a$ は最初の $a$ 本が張る部分加群とする。$j$ 個のビットが見えた部分木が親に渡す項は、
全葉を残すと $F_{r-j}+R x_j$（親の桁まで）である。
一枚欠けば、その項を体に落とした像は $F_{r-j}$ の像に含まれる。

実際、葉では $t$ を割ればよい。$a=r-j$、二つの子から来る項の和は
$F_a+Rt x_j$ で、割ると主張通り。一方、欠けた側からは帰納法と完全時への包含により
$F_{a-1}+Rt(e_a+(1-c)t x_j)$ 以下しか来ない。$c$ は完全な側のビットである。
両方の和は $F_{a-1}+R(e_a+ct x_j)+Rt^2 x_j$ 以下。
ここで $t$ で割れる元の $e_a$ 係数は $t$ の倍数だから、割った像の第一桁には
$F_a$ しか残らない。根では全葉で $r+1$、一枚でも欠けば高々 $r$ となる。
閉じた一点の階数、あるいは $r+1$ 履歴だけを調べる二説はいずれも $r=2$ で破れる。

<details>
<summary>四枚・八枚の全ての部分族、三枚の冪零方向</summary>

[有限計算で支持された予想] 式 (9.2) の消去と別に、指定列を消す行を列挙した。先頭の列に因子 $t$ があるため、最後の一桁は自由である。各行を一桁ずつ切り、共通部分を取る。出力は剰余標数、等標数か混合標数か、欄数、葉数、不可能な部分族のビット表示。最後の三行は部分族 1〜7 の許す $a$ の個数。

```python
from itertools import product
from collections import Counter

# R = F_l[t]/t^n or Z/l^n. Enumerate all covectors, including nonprimitive.
def calc(ell, mixed, r):
    bits = list(product(range(2), repeat=r))
    p, n = r+1, r+1
    cols = []
    for w in bits:
        d = w[0]
        v = [0]*p
        v[r-1+d] = 1
        for j in range(1,r):
            v = [w[j]*ell*a for a in v]
            v[r-j-1] = 1
        cols.append([ell*a for a in v])
    def dot(x,y):
        if mixed:
            return sum(u*v for u,v in zip(x,y)) % ell**n
        # Each nonzero entry of y is a monomial with coefficient 1.
        return any(sum(u//ell**(k-(pow_exp[v])) for u,v in zip(x,y)
                       if v and pow_exp[v]<=k) % ell for k in range(n))
    pow_exp = {ell**k:k for k in range(n)}
    def cut(x,k):
        return tuple(a % ell**k for a in x)
    vals = list(product(range(ell**(n-1)),repeat=p))
    # A digit not occurring in an equation is ignored.
    pool = {w:{a for a in vals if not dot(a,v)}
            for w,v in zip(bits,cols)}
    def test(mask):
        active = {w:pool[w] for i,w in enumerate(bits) if (mask>>i)&1}
        for k in range(n-1,0,-1):
            nxt = {}
            for w,S in active.items():
                D = {cut(a,k) for a in S}
                if w[:-1] in nxt:
                    nxt[w[:-1]] &= D
                else:
                    nxt[w[:-1]] = D
            active = nxt
        return len(active[()])>1
    bad = [i for i in range(1,1<<len(bits)) if not test(i)]
    assert bad == [(1<<len(bits))-1]
    print(ell, "mixed" if mixed else "equal", r, len(bits), bad)
for ell,r in [(2,2),(2,3),(3,2)]:
    for mixed in (False,True):
        calc(ell,mixed,r)

# Three leaves: k[x,y]/(x^2,y^2), a mod (x,y)^2 in order 1,x,y.
for ell in (2,3,5):
    feasible = Counter()
    for a,b,c in product(range(ell),repeat=3):
        sat = [not a and not c, not a and not b, not a and (b+c)%ell==1]
        for m in range(1,8):
            if all(sat[i] for i in range(3) if m>>i&1):
                feasible[m]+=1
    print("two directions",ell,[feasible[m] for m in range(1,8)])
    assert all(feasible[m] for m in range(1,7)) and not feasible[7]
```

```text
2 equal 2 4 [15]
2 mixed 2 4 [15]
2 equal 3 8 [255]
2 mixed 3 8 [255]
3 equal 2 4 [15]
3 mixed 2 4 [15]
two directions 2 [2, 2, 1, 2, 1, 1, 0]
two directions 3 [3, 3, 1, 3, 1, 1, 0]
two directions 5 [5, 5, 1, 5, 1, 1, 0]
```

</details>

<a id="dimension"></a>
### 9.5　任意の深さに通用する有限試験と Krull 次元

[紙上証明済み・査読通過] **判別定理の候補。** 固定した可換 Noether 局所環 $R$ について、
どの $p,r$ に対しても試験する葉数に木と入力によらない上限があることと
$\dim R\le1$ は同値である。二次元以上なら既に $p=3,r=2$、各葉一列で破れる。

[紙上証明済み・査読通過] **有限になる向き。** $G=\operatorname{gr}_{\mathfrak m}R$ とし、
無限剰余体の場合は一次式 $h\in G_1$ を一般に選んで
$$
 \delta_n=\dim_k(G_n/hG_{n-1})\quad(n\ge1),\qquad
 e'=1+\sum_{n\ge1}\delta_n=\dim_k(G/hG)
$$
とする。ここでは $e'$ が有限になるように選べばよい。
$G$ は有限生成の標準次数環で次元は $\dim R$（Hilbert–Samuel の次元定理）。
一次元なら次元一の極小素イデアルに入らない一次式を、有限個の真部分空間を避けて選べる。
零次元なら $h=0$ でもよい。有限剰余体なら $R[T]_{\mathfrak m R[T]}$ に移す。
この平坦拡大で剰余体は $k(T)$、随伴次数環はスカラー拡大となる。
(9.1) の有限回の核、像、共通部分は平坦拡大と可換で、根での次元は変わらない。
従って各部分族の成否も変わらない。

§9.4 の補題を第 $n$ 段で
$$
               2^{q-1+p\sum_{j\ge n}\delta_j}                                \tag{9.4}
$$
枚に変える。$h$ の持ち上げによる
$E_{n+1}/E_n\to E_n/E_{n-1}$ は $G_{n-1}\to G_n$ の双対で核次元 $\delta_n$。
従って子の $N/J$ のうちこの乗法で一段だけ下がる分は少なくとも
$\dim_k N/J-p\delta_n$。$S/U$ がこれを受けるので
$q'_i\le q_i+p\delta_n$。あとは同じ帰納で、子に必要な枚数を足しても (9.4) 以下。
根で $T=0$、$q\le p$ ゆえ上限 $2^{pe'-1}$ を得る。これは最適値の主張ではない。
例えば $k[[x,y]]/(xy)$ では $h=x+y$ で $e'=2$。

[紙上証明済み・査読通過] **無限になる向き。** 最初に $k[[x,y]]$ で機構を見る。
$D_i=x-y^i\ (1\le i\le s)$ と $D_*=x$ を用いる。$s\ge2$、
$N=s(s+1)/2-1$、$c_*=y^N,\ c_i=0$（通常の $i$）とする。
$$
                       A\equiv c_i\pmod{D_i}\qquad(i=1,\ldots,s,*)             \tag{9.5}
$$
は全部では不可能である。最初の $s$ 本を満たすと $A$ は $\prod_{i=1}^sD_i$ の倍数で、
$x=0$ に置けば $y^{N+1}$ の倍数になってしまう。一つだけ抜けば必ず可能。
$*$ を抜けば $A=0$、通常の $j$ を抜けば
$A=y^{j-1}\prod_{1\le i\le s,\,i\ne j}(y^i-x)$ を取る。
これは有限体でも成り立ち、異なる定数の数に頼らない。

[紙上証明済み・査読通過] **任意の二次元以上の環で有限桁の列にする。** 極大イデアルで完備化しても
有限桁の問題は変わらない。完備化の二次元の整域商を取り、正規化の極大イデアルで
局所化した二次元正規局所整域 $B$ に送る。ここでは次の標準事実を用いる。

- Noether 局所環の完備化は次元を保つ。最大長の素イデアル鎖で上から二つ下の素イデアルによる商が使える。
- 完備 Noether 局所整域は優秀環で正規化は有限。整拡大の上昇定理と比較不能定理により、
  長さ二の鎖の上端で局所化できる。$R$ の極大イデアルの像は $B$ の極大イデアル $\mathfrak n$ に入る。
- 二次元正規局所環は Serre の条件 $S_2$ で Cohen–Macaulay である。
  整域商のパラメータ系を完備化に持ち上げて $x,y$ とする。その像は $B$ でもパラメータ系である。
  どの $D_i,y$ も、異なるどの $D_i,D_j$ も $B$ でパラメータ系なので正則列になる。

従って $B$ でも (9.5) の議論が通る。具体的に $\bigcap_{1\le i\le s}D_i B$ が積に等しいことは、
$D_i$ を法としてそれ以前の因子を一つずつ消去すればよい。
$x$ を法とした $y^N$ は $y^{N+1}$ の倍数でない。
$B\to\bigoplus_i B/D_iB$ の余核に Krull の共通部分定理を使えば、
ある $P\ge1$ で $A\equiv c_i\bmod (D_i,\mathfrak n^P)$ も同時には解けない。

$L>P$ とし、第 $P$ 段まで共通の幹を使い、そこから各 $i$ に一本ずつ枝を出す。
各枝の第 $T$ 段で次の一列を要求する。
$$
                          (y^L,D_i,c_i y^L)^\top .                            \tag{9.6}
$$
$T$ は次を満たすまで大きくする。全 $i$ で $D_i\notin(y^L,\mathfrak n^T)$、
また $y^L u\in(D_i,\mathfrak n^T)$ なら $u\in(D_i,\mathfrak n^P)$ とする。
前者は $y$ を法とした $x\ne0$ と Krull の共通部分定理から、
後者は $B/D_iB$ 内の $y^L(B/D_iB)$ に対する Artin–Rees と $y^L$ の単射性から従う。
この $T$ は有限で、全ての列は完備化の第 $T$ 桁を元の環に戻せる。

平面の法線を $(a_i,b_i,-d_i)$ とし、単元座標を一つ持たせる。
$B$ に移して列を消す式を見れば、前者から $b_i$ は非単元、
後者から $a_i-d_i c_i\in(D_i,\mathfrak n^P)$、従って $a_i$ も非単元。
局所準同型なので $d_i$ が元の環で単元である。$d_i=1$ と正規化すると
幹では $a_i$ の第 $P$ 桁までが共通であり、(9.5) の有限桁の不可能性に反する。
逆に一つ抜けば上の多項式 $A$ により
$(A,y^L(c_i-A)/D_i,-1)$ を取れる。この割算は整数多項式として割り切れるので
零因子がある環にも代入でき、第二成分は幹で全て 0 となる。
正規化へ移したのは不可能性だけで、成功する側は元の環の上にある。
以上で任意に大きな極小失敗を得た。

[反証済み no-go] **二つの説明の失敗。** 生成数が二でも一次元の交差なら有限であり、
正則局所整域でも二次元の平面なら無界である。
一枚の見かけの階数だけでなく、照合のたびに落とす桁の方向が問題になる。

<details>
<summary>平面の三〜八枚と二直線の検算</summary>

[有限計算で支持された予想] $k=\mathbb F_2$、(9.6) で $P=N+1,L=P+1,T=2P+1$ とした。$k[[x,y]]/(D_i)$ は $k[[y]]$ であり必要な除法の桁は $P$ まで足りる。斉次式を全て展開し、幹で係数を共有する二つの多項式の連立を消去した。各行に葉数、共通の桁数、深さ、全件の成否、一枚抜いて成功する個数を示す。最後に平面と二直線で $\delta_n$ を直接比較する。

```python
from collections import defaultdict

def equations(leaves,s):
    N=s*(s+1)//2-1
    P=N+1
    L=P+1
    T=P+L
    # Unknowns are the two coefficients in z = a X + b Y, not the
    # interpolating one-variable polynomial. Bit zero is the RHS.
    indices, basis = {}, {}
    def column(i,c,u,v):
        j=i if u+v>=P else -1
        return 1 << indices.setdefault((j,c,u,v),len(indices)+1)
    for i in leaves:
        rows=defaultdict(int)
        if i==0: rows[0,N+L]=1
        for u in range(T):
            for v in range(T-u):
                if u+v+L<T: rows[u,v+L]^=column(i,0,u,v)
                if u+v+1<T: rows[u+1,v]^=column(i,1,u,v)
                if i and u+v+i<T: rows[u,v+i]^=column(i,1,u,v)
        for x in rows.values():
            while x:
                j=x.bit_length()-1
                if not j: return False
                if j not in basis:
                    basis[j]=x
                    break
                x^=basis[j]
    return True

for s in range(2,8):
    full=set(range(s+1))
    P=s*(s+1)//2
    ok=sum(equations(full-{j},s) for j in full)
    print("plane",s+1,P,2*P+1,equations(full,s),ok)
    assert not equations(full,s) and ok==s+1

# Dimensions of G_n/(x+y)G_{n-1} on the plane and on xy=0.
def delta(n,cross):
    def mons(m):
        return [(a,m-a) for a in range(m+1) if not (cross and 0<a<m)]
    out=mons(n)
    span={}
    for a,b in mons(n-1):
        v=sum(1<<j for j,w in enumerate(out) if w in ((a+1,b),(a,b+1)))
        while v:
            j=v.bit_length()
            if j not in span:
                span[j]=v
                break
            v^=span[j]
    return len(out)-len(span)
for cross in (False,True):
    print("cross",cross,[delta(n,cross) for n in range(1,11)])
```

```text
plane 3 3 7 False 3
plane 4 6 13 False 4
plane 5 10 21 False 5
plane 6 15 31 False 6
plane 7 21 43 False 7
plane 8 28 57 False 8
cross False [1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
cross True [1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
```

</details>

<a id="one-path"></a>
### 9.6　一履歴から見た分岐数と、深さを限ったときの最良値

[紙上証明済み・査読通過] **独立な反証探索から得た強化。** 失敗する極小な木では、根から葉へどの道を取っても
道沿いに出る脇枝の総数は $r\,b(R)$ 以下である。ここで
$$
 b(R)=\sup_{I\subseteq R}\mu_R(I),\qquad
 \mu_R(K)=\dim_k K/\mathfrak m K
$$
で、$I$ はイデアルを走る。この上限は出力数 $p$ を含まない。
$p>r$ の場合だけ考える。空の指定の木には配置がある。

葉 $x$ までの道を一つ取る。脇枝 $i$ から分岐点へ戻ってくる (9.1) の行の集合を
さらに $R^{1\times p}$ へ引き戻し $S_i$ とする。$x$ だけ抜いたときには、
道の終わりまで消去行の基底を延ばしてから $R$ へ持ち上げれば、全ての $S_i$ に含まれる
階数 $p-r$ の直和因子 $C$ を得る。空になった道の末尾では任意に延ばせる。
次に $i$ の中の一葉だけ抜く。今度は $x$ の指定を消す行が $p-r$ 本あり、
$j\ne i$ の全 $S_j$ に入る。全部が $S_i$ にも入れば、その枝へ一本ずつ延長できて元の木が通る。
そこで一本 $w_i\notin S_i$ を取る。商 $R^{1\times p}/C\simeq R^r$ で
$\bar w_i$ は他の全てが張る部分加群に入らない。それらは自分で張る加群の極小生成系である。
実際、剰余体に落とした生成系に従属があれば、中山の補題で一つ除ける。
$R^r$ の部分加群の生成数は、一座標への射影とその核に分けて帰納すれば高々 $r b(R)$ である。

[紙上証明済み・査読通過] **前節の数との関係。** $\dim R\le1$ なら $b(R)\le e'$。
§9.5 の平坦拡大では個々の生成数が変わらない。$G$ は $T$ が $h$ として作用する
$k[T]$ 上で $e'$ 元で生成される。$G/hG$ の斉次基底の持ち上げから次数で帰納すればよい。
$I$ の初期イデアルを $M\subseteq G$ とする。$k[T]^{e'}\to G$ によるその逆像は
単項イデアル整域上の自由加群の部分加群なので $e'$ 元以下で生成できる。
従って $\dim_k M/TM\le e'$。再び斉次元を選び、これらの初期形をもつ元で生成したイデアルを $J\subset I$ とする。
最低次数から順に引くと任意の $n$ について $I\subset J+\mathfrak m^n$。
$R/J$ の Krull の共通部分定理で $I=J$ を得る。

[紙上証明済み・査読通過] **深さによる限界。** 極小な木で各節点で子を等確率で選ぶ。
最大の辺数を $d\ge1$ とすると、各葉の確率の逆数は高々
$$
 H_d(r b(R)),\qquad H_d(l)=\max_{\substack{h_j\ge1,\ 1\le j\le d\\ \sum_j(h_j-1)\le l}}\prod_j h_j
 =(a+1)^{d-c}(a+2)^c,\quad l=ad+c,\quad 0\le c<d .                         \tag{9.7}
$$
有限の $l$ で、二つの因子が 2 以上違えば近づけて積を増やせることを使った。
確率の和は 1 なので葉数も同じ数以下。特に $2^{rb(R)}$ で足りる。

[紙上証明済み・査読通過] 離散付値環では $b(R)=1$ で、最良値は $H_d(r)$ そのものである。
$r=0$ なら一枚で決まる。$r>0$ のとき $h_j=1$ の段を省略し、$p=r+1$ で示す。
それ以上の $p$ では列を零で延ばすと (9.1) で同じ値になる。
$a_j=\sum_{\ell>j}(h_\ell-1)$ とし、第 1 分岐の $i$ 番目に $x=e_{a_1+i}$ を渡す。
第 $j$ 分岐（$j\ge2$）では、受け取った $x$ から $h=h_j$ 個の子へ順に
$$
 y_i=e_{a_j+i}\quad(i<h),\qquad y_h=\sum_{i<h} e_{a_j+i}+t x
$$
を渡す。各葉では最後に受け取った列の $t$ 倍を指定する。
全てそろえば、新たな $h-1$ 座標と $tx$ が残る。
一枚を欠くと、その側の列は §9.4 と同じ帰納で $t$ 倍しか寄与できない。
残る $h-1$ 列の新座標部分は単元行列式をもつ。従って $t$ で割れる和では、
そちらの係数も全て $t$ の倍数になり、$x$ の寄与は高々 $t^2x$ の倍数。
§9.4 と同じく親へ戻す際に最初の桁の $x$ が失われる。
根では必要数が $r+1$ から高々 $r$ に下がる。
例えば $r=8$ でも、一回の分岐なら 9 枚、二回に分けるなら 25 枚、
八回に分けると 256 枚を要する。

<details>
<summary>直和因子を直接列挙した独立探索（異なる分岐数・長さ・各葉の任意の列数）</summary>

[有限計算で支持された予想] $q=2,3$、$e=0,1,2$ は順に $\mathbb F_q[[t]],\mathbb Z_q,\mathbb Z_q[t]/(t^2-q)$。最終ループに列記した桁数と出力数・欄数に限る。各葉で全部分加群を列挙する。木には、可能な直和因子の集合および一枚ずつ抜いたときの集合族を記す。後者の中でより大きい集合は、像と共通部分が包含を保つので省ける。どれかが元と一致したら上で極小になれない。同じ状態では最多枚数だけを残す。兄弟を増やすたびに可能な集合が真に減らないと極小になれず、予想の上限を打ち切りに用いていない。段数は根を 1 と数える。

```python
"""Exhaustive finite checks. No tree size bound is assumed. Python stdlib."""
from itertools import product


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


class Level:
    def __init__(self, q, e, p, n, lower):
        # e=0 F_q[[t]], e=1 Z_q, e>1 Z_q[t]/(t**e-q). q prime.
        # Coefficients in base q, t acts by shift.
        self.q, self.p, self.n, self.lower = q, p, n, lower
        B = q**n
        self.N = N = B**p
        coords = [tuple(reversed(z)) for z in product(range(B), repeat=p)]
        pack = lambda z: sum(c*B**j for j,c in enumerate(z))
        mul_t = [pack([x*q%B for x in z]) for z in coords]
        self.tP = sum(1 << i for i in set(mul_t))
        if lower:
            self.red = [sum((x%(B//q))*(B//q)**i for i,x in enumerate(z)) for z in coords]
            self.inject = [pack([(a//((B//q)**i))%(B//q)*q for i in range(p)])
                           for a in range(lower.N)]
        if q == 2 and (e == 0 or e >= n):
            add = [[a^b for b in range(N)] for a in range(N)]
        else:
            def scalar_add(a,b):
                if e == 1:
                    return (a+b)%B
                s,carry = 0,[0]*(e or n)
                for j in range(n):
                    i = j%(e or n)
                    carry[i], c = divmod((a//q**j)%q+(b//q**j)%q+carry[i],q)
                    s += q**j*c
                return s
            tab = [[scalar_add(x,y) for y in range(B)] for x in range(B)]
            add = [[pack([tab[x][y] for x,y in zip(z,w)]) for z in coords] for w in coords]
        # Every finite module admits a composition series with simple quotients.
        modules,seen = [1],{1}
        t_fibers = [0]*N
        for i,x in enumerate(mul_t):
            t_fibers[x] |= 1 << i
        for M in modules:
            candidates = sum(t_fibers[x] for x in bits(M & self.tP)) & ~M
            base = tuple(bits(M))
            while candidates:
                x = (candidates & -candidates).bit_length()-1
                y,A = x,M
                for _ in range(q-1):
                    trans = add[y]
                    A |= sum(1 << trans[i] for i in base)
                    y = add[x][y]
                assert A.bit_count() == q*M.bit_count()
                candidates &= ~A
                if A not in seen:
                    seen.add(A)
                    modules.append(A)
        self.modules = modules
        self.tM = {M:sum(1 << z for z in {mul_t[x] for x in bits(M)}) for M in modules}
        orders = {q**i:i for i in range(n*p+1)}
        self.prim = {M:orders[M.bit_count()]-orders[(M & self.tP).bit_count()] for M in modules}
        if lower:
            self.D = {M:sum(1 << i for i,x in enumerate(self.inject) if M >> x & 1)
                      for M in modules}
            assert set(self.D.values()) == set(lower.modules)

    def summands(self, r):
        # Independent reductions lift to a free summand. Same cardinality gives equality.
        self.W = [M for M in self.modules
                  if self.prim[M] == r and M.bit_count() == self.q**(self.n*r)]
        self.full = (1 << len(self.W))-1
        self.F = {M:sum(1 << j for j,W in enumerate(self.W) if M & ~W == 0)
                  for M in self.modules}
        if not self.lower:
            return 0
        idx = {W:i for i,W in enumerate(self.lower.W)}
        self.pi = [1 << idx[sum(1 << j for j in {self.red[x] for x in bits(W)})]
                   for W in self.W]
        for M in self.modules:
            assert self.project(self.F[M]) == self.lower.F[self.D[M]]
        return len(self.modules)

    def project(self, mask):
        out = 0
        for j in bits(mask):
            out |= self.pi[j]
        return out

    def quotient_checks(self):
        if not self.lower:
            return 0,0
        count,subcount = 0,0
        for N in self.modules:
            D = self.D[N]
            for U in self.lower.modules:
                if U & ~D or self.lower.tM[D] & ~U:
                    continue
                # Includes U with primitive directions provided reductions of N survive.
                if any((U >> self.red[x]) & 1 for x in bits(N & ~self.tP)):
                    continue
                tU = sum(1 << self.inject[x] for x in bits(U))
                base = tU | self.tM[N]
                S = next(L for L in self.modules if not base & ~L)
                assert not S & ~(N & self.tP)
                assert N.bit_count()*U.bit_count() == D.bit_count()*S.bit_count()
                count += 1
                for V in self.modules:
                    if V & ~N:
                        continue
                    if V.bit_count()*S.bit_count() != N.bit_count()*(S & V).bit_count():
                        continue
                    subcount += 1
                    E = self.D[V]
                    assert E.bit_count()*U.bit_count() == D.bit_count()*(E & U).bit_count()
        return count,subcount


# Exact dynamic program using feasible summands only. The state remembers the
# feasible mask and all masks upon deleting one leaf. Keep the maximum size
# for each state. Intersection and projection are monotone, so supersets in
# the deletion family are redundant. Any deletion equal to the intact mask
# rules out minimality even after merging at ancestors.
def profile(f, deleted):
    d = set(deleted)
    if f in d:
        return None
    return f, tuple(sorted(x for x in d if not any(y != x and y & ~x == 0 for y in d)))


def summarize(states, project):
    out,cache = {},{}
    def pi(x):
        if x not in cache:
            cache[x] = project(x)
        return cache[x]
    for (f,d), size in states.items():
        key = profile(pi(f), [pi(x) for x in d])
        if key:
            out[key] = max(out.get(key,0), size)
    return out


def close(children):
    # Arbitrary positive arity. Every appended child must strictly shrink the
    # full feasible mask, so termination is independent of the claimed bound.
    joined,frontier,layers = dict(children),children,[]
    while frontier:
        layers.append(len(frontier))
        after = {}
        for (f,d), size in frontier.items():
            if not f:
                continue
            for (g,e), more in children.items():
                h = f & g
                if h == f or h == g:
                    continue
                a = tuple(x & g for x in d)
                if h in a:
                    continue
                b = tuple(x & f for x in e)
                if h in b:
                    continue
                k = profile(h,a+b)
                if size+more > joined.get(k,0):
                    joined[k] = size+more
                    after[k] = size+more
        frontier = after
    return joined,layers


def all_trees(levels):
    sent,log = {},[]
    for level in reversed(levels):
        states,layers = close(sent) if sent else ({},[])
        for f in set(level.F.values()):
            if f != level.full:
                key = (f,(level.full,))
                states[key] = max(states.get(key,0),1)
        if level.lower:
            sent = summarize(states, level.project)
        log.append((level.n,layers,len(states),len(sent) if level.lower else '-'))
    return max(v for (f,_),v in states.items() if not f),log


def run(q,e,p,depth,tree_ranks):
    levels = []
    for n in range(1,depth+1):
        levels.append(Level(q,e,p,n,levels[-1] if levels else None))
    counts = [0,0]
    for level in levels:
        a,b = level.quotient_checks()
        counts[0] += a
        counts[1] += b
    print(f'q={q} e={e} p={p} depth={depth} modules={[len(x.modules) for x in levels]}',
          'quotients/subchecks=',counts,flush=True)
    for r in range(1,p+1):
        checks = sum(level.summands(r) for level in levels)
        print(f'  r={r} W={[len(x.W) for x in levels]} local_checks={checks}',end='',flush=True)
        if r in tree_ranks:
            largest,log = all_trees(levels)
            print(f' max_minimal_leaves={largest} DP={log}',end='',flush=True)
            assert largest == (r+1 if depth == 2 else 2**r)
        print(flush=True)


if __name__ == '__main__':
    for q,e,p,n,ranks in [
            (2,0,3,3,[1,2]),(2,1,3,3,[1,2]),(2,2,3,3,[1,2]),
            (2,0,2,4,[1]),(2,1,2,4,[1]),(2,2,2,4,[1]),
            (3,0,2,3,[1]),(3,1,2,3,[1]),(3,2,2,3,[1]),
            (3,0,3,2,[1,2]),(3,1,3,2,[1,2]),
            (2,0,4,2,[1,2,3]),(2,1,4,2,[1,2,3])]:
        run(q,e,p,n,ranks)
    print('PASS')
```

```text
q=2 e=0 p=3 depth=3 modules=[16, 129, 802] quotients/subchecks= [3328, 25837]
  r=1 W=[7, 28, 112] local_checks=931 max_minimal_leaves=2 DP=[(3, [], 148, 36), (2, [36, 567], 603, 36), (1, [36], 36, '-')]
  r=2 W=[7, 28, 112] local_checks=931 max_minimal_leaves=4 DP=[(3, [], 673, 113), (2, [113, 5551, 3976], 9640, 148), (1, [148, 21], 148, '-')]
  r=3 W=[1, 1, 1] local_checks=931
q=2 e=1 p=3 depth=3 modules=[16, 129, 802] quotients/subchecks= [3328, 25837]
  r=1 W=[7, 28, 112] local_checks=931 max_minimal_leaves=2 DP=[(3, [], 148, 36), (2, [36, 567], 603, 36), (1, [36], 36, '-')]
  r=2 W=[7, 28, 112] local_checks=931 max_minimal_leaves=4 DP=[(3, [], 673, 113), (2, [113, 5551, 3976], 9640, 148), (1, [148, 21], 148, '-')]
  r=3 W=[1, 1, 1] local_checks=931
q=2 e=2 p=3 depth=3 modules=[16, 129, 802] quotients/subchecks= [3328, 25837]
  r=1 W=[7, 28, 112] local_checks=931 max_minimal_leaves=2 DP=[(3, [], 148, 36), (2, [36, 567], 603, 36), (1, [36], 36, '-')]
  r=2 W=[7, 28, 112] local_checks=931 max_minimal_leaves=4 DP=[(3, [], 673, 113), (2, [113, 5551, 3976], 9640, 148), (1, [148, 21], 148, '-')]
  r=3 W=[1, 1, 1] local_checks=931
q=2 e=0 p=2 depth=4 modules=[5, 15, 37, 83] quotients/subchecks= [318, 1222]
  r=1 W=[3, 6, 12, 24] local_checks=135 max_minimal_leaves=2 DP=[(4, [], 46, 22), (3, [22, 180], 202, 46), (2, [46], 46, 10), (1, [10], 10, '-')]
  r=2 W=[1, 1, 1, 1] local_checks=135
q=2 e=1 p=2 depth=4 modules=[5, 15, 37, 83] quotients/subchecks= [318, 1222]
  r=1 W=[3, 6, 12, 24] local_checks=135 max_minimal_leaves=2 DP=[(4, [], 46, 22), (3, [22, 180], 202, 46), (2, [46], 46, 10), (1, [10], 10, '-')]
  r=2 W=[1, 1, 1, 1] local_checks=135
q=2 e=2 p=2 depth=4 modules=[5, 15, 37, 83] quotients/subchecks= [318, 1222]
  r=1 W=[3, 6, 12, 24] local_checks=135 max_minimal_leaves=2 DP=[(4, [], 46, 22), (3, [22, 180], 202, 46), (2, [46], 46, 10), (1, [10], 10, '-')]
  r=2 W=[1, 1, 1, 1] local_checks=135
q=3 e=0 p=2 depth=3 modules=[6, 23, 76] quotients/subchecks= [214, 758]
  r=1 W=[4, 12, 36] local_checks=99 max_minimal_leaves=2 DP=[(3, [], 53, 17), (2, [17, 108], 125, 15), (1, [15], 15, '-')]
  r=2 W=[1, 1, 1] local_checks=99
q=3 e=1 p=2 depth=3 modules=[6, 23, 76] quotients/subchecks= [214, 758]
  r=1 W=[4, 12, 36] local_checks=99 max_minimal_leaves=2 DP=[(3, [], 53, 17), (2, [17, 108], 125, 15), (1, [15], 15, '-')]
  r=2 W=[1, 1, 1] local_checks=99
q=3 e=2 p=2 depth=3 modules=[6, 23, 76] quotients/subchecks= [214, 758]
  r=1 W=[4, 12, 36] local_checks=99 max_minimal_leaves=2 DP=[(3, [], 53, 17), (2, [17, 108], 125, 15), (1, [15], 15, '-')]
  r=2 W=[1, 1, 1] local_checks=99
q=3 e=0 p=3 depth=2 modules=[28, 445] quotients/subchecks= [1408, 8377]
  r=1 W=[13, 117] local_checks=445 max_minimal_leaves=2 DP=[(2, [], 131, 14), (1, [14, 78], 92, '-')]
  r=2 W=[13, 117] local_checks=445 max_minimal_leaves=3 DP=[(2, [], 417, 27), (1, [27, 273, 234], 534, '-')]
  r=3 W=[1, 1] local_checks=445
q=3 e=1 p=3 depth=2 modules=[28, 445] quotients/subchecks= [1408, 8377]
  r=1 W=[13, 117] local_checks=445 max_minimal_leaves=2 DP=[(2, [], 131, 14), (1, [14, 78], 92, '-')]
  r=2 W=[13, 117] local_checks=445 max_minimal_leaves=3 DP=[(2, [], 417, 27), (1, [27, 273, 234], 534, '-')]
  r=3 W=[1, 1] local_checks=445
q=2 e=0 p=4 depth=2 modules=[67, 1983] quotients/subchecks= [8899, 74155]
  r=1 W=[15, 120] local_checks=1983 max_minimal_leaves=2 DP=[(2, [], 136, 16), (1, [16, 105], 121, '-')]
  r=2 W=[35, 560] local_checks=1983 max_minimal_leaves=3 DP=[(2, [], 1151, 51), (1, [51, 1120, 420], 1591, '-')]
  r=3 W=[15, 120] local_checks=1983 max_minimal_leaves=4 DP=[(2, [], 1916, 66), (1, [66, 1765, 2520, 840], 5191, '-')]
  r=4 W=[1, 1] local_checks=1983
q=2 e=1 p=4 depth=2 modules=[67, 1983] quotients/subchecks= [8899, 74155]
  r=1 W=[15, 120] local_checks=1983 max_minimal_leaves=2 DP=[(2, [], 136, 16), (1, [16, 105], 121, '-')]
  r=2 W=[35, 560] local_checks=1983 max_minimal_leaves=3 DP=[(2, [], 1151, 51), (1, [51, 1120, 420], 1591, '-')]
  r=3 W=[15, 120] local_checks=1983 max_minimal_leaves=4 DP=[(2, [], 1916, 66), (1, [66, 1765, 2520, 840], 5191, '-')]
  r=4 W=[1, 1] local_checks=1983
PASS
```

</details>

<details>
<summary>深さ別の下界の全分岐パターン（欄数 1〜8）</summary>

[有限計算で支持された予想] $\mathbb F_2[[t]]$。共有する行の各桁を大域連立方程式の一変数とし、消去で最初の桁に残る条件を数えた。$h_j\ge2$ の全 255 通り、全一枚削除を検査。コードは各葉の列に $t$ を掛けずに一桁多く条件を課す。最終桁は葉ごとに独立で、列に単元座標があるため最終の一式は常に解け、同じ成否になる。

```python
"""Independent global equation test for all ordered branching patterns.
Equal characteristic two. One primitive covector defines a hyperplane.
An ancestor digit is a shared variable for all paths through that node.
The homogeneous system has a primitive solution iff the constraints
induced on the first (root) digit have rank strictly less than p.
"""
from math import prod


def compositions(n):
    if n == 0:
        yield ()
    for a in range(1,n+1):
        for rest in compositions(n-a):
            yield (a,)+rest


def cases(r,h):
    p = r+1
    next_id = 1
    result = []
    def descend(prefix, path, a, x):
        nonlocal next_id
        if prefix == len(h):
            rows = []
            for exp in range(len(path)):
                row = 0
                for degree,coordinates in enumerate(x[:exp+1]):
                    row ^= coordinates << (p*path[exp-degree])
                rows.append(row)
            result.append(rows)
            return
        b = h[prefix]
        a2 = a-(b-1)
        for i in range(b):
            if not prefix or i < b-1:
                y = [1 << (a2+i)]
            else:
                y = [((1 << (b-1))-1) << a2]+x
            idx = next_id
            next_id += 1
            descend(prefix+1,path+[idx],a2,y)
    descend(0,[0],r,[])
    assert len(result)==prod(h)
    return result


def root_rank(p, rows, drop):
    pivots = {}
    for i,group in enumerate(rows):
        if i == drop:
            continue
        for row in group:
            while row:
                j = row.bit_length()-1
                if j not in pivots:
                    pivots[j] = row
                    break
                row ^= pivots[j]
    return sum(i < p for i in pivots)


if __name__ == '__main__':
    for r in range(1,9):
        maxima,patterns,checks = {},0,0
        for parts in compositions(r):
            h = tuple(x+1 for x in parts)
            rows = cases(r,h)
            assert root_rank(r+1,rows,-1) == r+1
            for i in range(len(rows)):
                assert root_rank(r+1,rows,i) == r
            checks += len(rows)
            patterns += 1
            d = len(h)
            maxima[d] = max(maxima.get(d,0),len(rows))
        for d,f in maxima.items():
            a,b = divmod(r,d)
            assert f == (a+1)**(d-b)*(a+2)**b
        print(f'r={r} patterns={patterns} single_deletions={checks} by_depth={[maxima[d] for d in range(1,r+1)]}',flush=True)
    print('PASS')
```

```text
r=1 patterns=1 single_deletions=2 by_depth=[2]
r=2 patterns=2 single_deletions=7 by_depth=[3, 4]
r=3 patterns=4 single_deletions=24 by_depth=[4, 6, 8]
r=4 patterns=8 single_deletions=82 by_depth=[5, 9, 12, 16]
r=5 patterns=16 single_deletions=280 by_depth=[6, 12, 18, 24, 32]
r=6 patterns=32 single_deletions=956 by_depth=[7, 16, 27, 36, 48, 64]
r=7 patterns=64 single_deletions=3264 by_depth=[8, 20, 36, 54, 72, 96, 128]
r=8 patterns=128 single_deletions=11144 by_depth=[9, 25, 48, 81, 108, 144, 192, 256]
PASS
```

</details>

<details>
<summary>脇枝ごとに独立な行を取り出す探索（混合標数・重複成分・尖点を含む）</summary>

[有限計算で支持された予想] 剰余体は $\mathbb F_2$。前の三環に加え、$x^2=tx=0$ または $x^2=2x=0$ の成分を持つ環、二重直線、$\mathbb F_2[[t^2,t^3]]$ を試す。末尾で指定した 20 条件で乱数種 1440707、各 500 木。失敗した木から一件ずつ落とし、一つの極小族で脇枝の個数と各行を調べる。辞書は極小族の葉数別件数、直後は道上の脇枝数に一を加えた最大値。三段・二出力の三つ組は一枚一列の深さ二の完全二分木での射影核の数、兄弟の状態数、四枚全部を必要とする組数。

```python
"""Finite dual-row search for minimally impossible trees. Python 3.10+, stdlib.
Each bit of an integer is an actual row of (R/m^j)^p. No field Gaussian
elimination is assumed, so these tests also work in mixed characteristic.
"""
from itertools import product
from functools import lru_cache
from random import Random
from collections import Counter
import sys

class Ring:
    # Basis exponents i for elements t^i, order w_i. In 'fat' and 'embedded'
    # the last exponent -1 is a second generator x with x^2=0.
    def __init__(self,kind,n):
        self.kind,self.n = kind,n
        mixed=kind in ('Z2','ram','mixed')
        self.e=2 if kind=='ram' else 1
        if kind in ('Z2','mixed'): self.w={0:0}
        elif kind=='ram': self.w={0:0,1:1}
        elif kind=='cusp': self.w={0:0,**{i:i//2 for i in range(2,2*n)}}
        else: self.w={i:i for i in range(n)}
        if kind in ('mixed','embedded'): self.w[-1]=1
        if kind=='square':
            assert n==3
            self.w={0:0,1:1,-1:1,-2:2}
        if kind=='fat': self.w.update({-1-i:i+1 for i in range(n-1)})
        mods={i:(2**((n-w+self.e-1)//self.e) if mixed and i>=0 else 2)
                    for i,w in self.w.items()}
        self.bits=sorted((w+s*self.e,i,s) for i,w in self.w.items()
                        for s in range(mods[i].bit_length()-1))
        self.f=[0]+[sum(w<j for w,i,s in self.bits) for j in range(1,n+1)]
        self.eprime=1 if kind in ('Z2','ram','DVR') else 2
        size=1<<len(self.bits)
        def decode(a):
            d={i:0 for i in mods}
            for j,(_,i,s) in enumerate(self.bits): d[i]+=((a>>j)&1)<<s
            return d
        def encode(d): return sum(((d[i]>>s)&1)<<j for j,(_,i,s) in enumerate(self.bits))
        def mult(a,b):
            d={i:0 for i in mods}
            for i,u in a.items():
                for j,v in b.items():
                    if not u*v or i<0 and j<0: continue
                    k=i+j
                    if i<0 or j<0:
                        k=min(i,j)-max(i,j)
                    z=u*v
                    if kind=='ram' and k==2: k,z=0,2*z
                    if k in d: d[k]+=z
            return encode(d)
        ds=[decode(i) for i in range(size)]
        self.mul=[[mult(a,b) for b in ds] for a in ds]
        self.add=[[encode({i:a[i]+b[i] for i in mods}) for b in ds] for a in ds]
        self.neg=[a.index(0) for a in self.add]
        # Exhaustive ring identities up through size 32.
        if size<=32:
            m,t=self.mul,self.add
            for a,b,c in product(range(size),repeat=3):
                assert m[m[a][b]][c]==m[a][m[b][c]]
                assert m[a][t[b][c]]==t[m[a][b]][m[a][c]]

class Search:
    def __init__(self,R,p):
        self.R,self.p=R,p
        self.q=[1<<f for f in R.f]
        self.Q=[q**p for q in self.q]
        self.all=[(1<<s)-1 for s in self.Q]
        self.tensor={}; self.kcache={}
        # Rows are encoded by interleaving p coordinate bits. Lower bits
        # record the row at shallower levels, exactly, even over Z/2^n.
        for n in range(1,R.n+1):
            q=self.q[n]
            for axis in range(p):
                t=[0]*q
                for j in range(q):
                    h=sum(((j>>i)&1)<<(axis+i*p) for i in range(R.f[n]))
                    mask=1<<h
                    for i in range(R.f[n]*p):
                        if i%p!=axis: mask|=mask<<(1<<i)
                    t[j]=mask
                self.tensor[n,axis]=t
    @lru_cache(None)
    def term(self,n,i,a):
        q=self.q[n]; z={}
        for v,b in enumerate(self.tensor[n,i]):
            u=self.R.mul[a][v]&(q-1)
            z[u]=z.get(u,0)|b
        return z
    def kernel(self,n,cs):
        key=n,cs
        if key in self.kcache: return self.kcache[key]
        q=self.q[n]; R=self.R; m=q-1
        ts=[self.term(n,i,a) for i,a in enumerate(cs)]
        ts.sort(key=len)
        z=ts[0]
        for t in ts[1:-1]:
            u={}
            for a,v in z.items():
                for b,w in t.items():
                    s=R.add[a][b]&m
                    u[s]=u.get(s,0)|(v&w)
            z=u
        k=0
        for a,v in z.items(): k|=v&ts[-1].get(R.neg[a]&m,0)
        self.kcache[key]=k
        return k
    def project(self,n,v):
        k=self.Q[n]
        while k>self.Q[n-1]:
            k//=2; v|=v>>k
        return v&self.all[n-1]
    def profile(self,t,active,n=1,out=None):
        if isinstance(t,int): k=self.ks[t] if t in active else self.all[n]
        else:
            k=self.all[n]
            for c in t:
                z=self.profile(c,active,n+1,out)
                k&=self.project(n+1,z)
        if out is not None: out[t]=k
        return k
    def minimal(self,t,threshold,rng):
        active=set(range(len(self.ks)))
        if self.profile(t,active).bit_count()>=threshold: return ()
        order=list(active); rng.shuffle(order)
        for i in order:
            if self.profile(t,active-{i}).bit_count()<threshold: active.remove(i)
        return tuple(sorted(active))
    def audit(self,t,active,threshold):
        active=set(active); raw={}; profiles={}
        m=self.profile(t,active,1,raw)
        assert m.bit_count()<threshold
        for i in active:
            profiles[i]={}
            assert self.profile(t,active-{i},1,profiles[i]).bit_count()>=threshold
        @lru_cache(None)
        def sub(v):
            if isinstance(v,int): return set([v])&active
            return set().union(*(sub(c) for c in v))
        maxcost=0
        def visit(v,path,groups):
            nonlocal maxcost
            if isinstance(v,int):
                groups=groups+[(v,len(path)+1,raw[v])]
                maxcost=max(maxcost,len(groups))
                assert len(groups)-1<=(self.p-(threshold.bit_length()-1))*self.R.eprime
                for i,_,_ in groups:
                    row=0
                    for j,node in enumerate(path+[v],1):
                        lift=profiles[i][node]
                        if j==1: lift &=~m
                        else:
                            step=self.Q[j-1]
                            lift &= (self.all[j]//self.all[j-1])<<row
                        assert lift
                        row=(lift&-lift).bit_length()-1
                    for l,n,h in groups:
                        # Private obstruction for i, every other constraint met.
                        assert ((h>>(row%self.Q[n]))&1)==(i!=l)
                return
            for child in v:
                if not sub(child): continue
                k=len(path)+1
                extra=[(min(sub(s)),k,self.project(k+1,raw[s]))
                       for s in v if s!=child and sub(s)]
                visit(child,path+[v],groups+extra)
        visit(t,[],[])
        assert len(active)<=2**(maxcost-1)
        return maxcost
    def sharp(self):
        # Balanced binary tightness example, target row annihilates q.
        assert self.R.eprime==1 and self.R.n>=self.p
        self.ks=[]
        def build(k,q):
            if k==1:
                self.ks.append(self.kernel(self.p,q))
                return len(self.ks)-1
            e=tuple(int(i==k-2) for i in range(self.p))
            z=tuple(self.R.add[a][self.R.mul[2][b]] for a,b in zip(e,q))
            return build(k-1,e),build(k-1,z)
        t=tuple(build(self.p-1,tuple(int(j==i) for j in range(self.p))) for i in (self.p-2,self.p-1))
        assert len(self.ks)==2**(self.p-1)
        assert self.audit(t,range(len(self.ks)),2)==self.p
        return len(self.ks)
    def example(self):
        if self.p!=3 or self.R.n<3: return
        t=((0,1),(2,3))
        self.ks=[self.kernel(3,c) for c in ((1,0,0),(1,2,0),(1,0,0),(1,0,2))]
        assert self.audit(t,range(4),2)==3
    def random(self,loops,rng):
        hist=Counter(); cost=0; best=None
        for trial in range(loops):
            self.ks=[]; cs=[]
            strategy=trial%5; threshold=2 if self.p==2 or trial%7 else 4
            def tree(n):
                if n==self.R.n or (n>=2 and rng.random()<.09):
                    q=self.q[n]
                    z=self.all[n]; cols=[]
                    for _ in range(1+int(rng.random()<.1)):
                        if strategy==0: c=tuple(rng.randrange(q) for i in range(self.p))
                        elif strategy in (1,2):
                            c=(1,)+tuple(2*rng.randrange(q//2) for i in range(self.p-1))
                        elif strategy==3: c=tuple(2*rng.randrange(q//2) for i in range(self.p))
                        else:
                            a=rng.randrange(1,n)
                            c=(1<<self.R.f[a],)+tuple(
                              self.q[a+1]*rng.randrange(q//self.q[a+1]) for j in range(self.p-1))
                        z&=self.kernel(n,c); cols.append(c)
                    cs.append((n,cols)); self.ks.append(z); return len(self.ks)-1
                return tuple(tree(n+1) for _ in range(rng.choice((1,2,2,3))))
            t=tree(1)
            a=self.minimal(t,threshold,rng)
            if not a: continue
            hist[len(a)]+=1; cost=max(cost,self.audit(t,a,threshold))
            if best is None or len(a)>len(best): best=a
        return dict(sorted(hist.items())),cost
    def exhaustive(self):
        # Exactly all trees with two levels of binary splits and a single
        # column per grandchild, quotienting by equality of projected kernels.
        assert self.R.n==3 and self.p==2
        kern={self.project(3,self.kernel(3,c)) for c in product(range(self.q[3]),repeat=2)}
        pairs=set()
        for x in kern:
            for y in kern:
                a=self.project(2,x&y)
                b=self.project(2,x); c=self.project(2,y)
                pairs.add((a,min(b,c),max(b,c)))
        total=0
        for a,b,c in pairs:
            for u,v,w in pairs:
                if a&u!=1: continue
                if b&u!=1 and c&u!=1 and v&a!=1 and w&a!=1: total+=1
        if self.R.eprime==1: assert total==0
        return len(kern),len(pairs),total

if __name__=='__main__':
    rng=Random(1440707)
    loops=int(sys.argv[1]) if len(sys.argv)>1 else 500
    s=Search(Ring("square",3),2)
    s.ks=[s.kernel(3,c) for c in ((0,2),(0,4),(8,6))]
    assert s.audit(((0,1,2),),range(3),2)==3
    print("F2[x,y]/(x^2,y^2) minimal ternary example 3")
    Search.term.cache_clear()
    for kind in ("DVR","Z2","ram"):
        s=Search(Ring(kind,4),4)
        print(kind,"p=4 minimal binary example",s.sharp(),flush=True)
        Search.term.cache_clear()
    for kind,n in [('DVR',3),('Z2',3),('ram',3),('embedded',3),('mixed',3),
                    ('fat',3),('cusp',3),('DVR',5),('Z2',5),('ram',5)]:
        R=Ring(kind,n)
        for p in (2,3):
            s=Search(R,p)
            extra=s.exhaustive() if n==3 and p==2 else ''
            s.example()
            print(kind,n,p,extra,s.random(loops,rng),flush=True)
            Search.term.cache_clear()
```

```text
F2[x,y]/(x^2,y^2) minimal ternary example 3
DVR p=4 minimal binary example 8
Z2 p=4 minimal binary example 8
ram p=4 minimal binary example 8
DVR 3 2 (10, 13, 0) ({1: 85, 2: 254}, 2)
DVR 3 3  ({1: 9, 2: 106, 3: 112, 4: 20}, 3)
Z2 3 2 (10, 13, 0) ({1: 79, 2: 253}, 2)
Z2 3 3  ({1: 8, 2: 101, 3: 106, 4: 24}, 3)
ram 3 2 (10, 13, 0) ({1: 64, 2: 271}, 2)
ram 3 3  ({1: 9, 2: 108, 3: 108, 4: 28}, 3)
embedded 3 2 (26, 18, 0) ({1: 223, 2: 182}, 2)
embedded 3 3  ({1: 84, 2: 217, 3: 37, 4: 10}, 3)
mixed 3 2 (26, 18, 0) ({1: 197, 2: 207}, 2)
mixed 3 3  ({1: 80, 2: 239, 3: 24, 4: 4}, 3)
fat 3 2 (29, 18, 0) ({1: 223, 2: 195}, 2)
fat 3 3  ({1: 85, 2: 247, 3: 37, 4: 7}, 3)
cusp 3 2 (29, 18, 0) ({1: 163, 2: 220}, 2)
cusp 3 3  ({1: 81, 2: 220, 3: 37, 4: 10}, 3)
DVR 5 2  ({1: 91, 2: 384}, 2)
DVR 5 3  ({1: 7, 2: 167, 3: 227, 4: 46}, 3)
Z2 5 2  ({1: 105, 2: 370}, 2)
Z2 5 3  ({1: 17, 2: 161, 3: 231, 4: 49}, 3)
ram 5 2  ({1: 95, 2: 383}, 2)
ram 5 3  ({1: 12, 2: 154, 3: 240, 4: 55}, 3)
```

</details>

<a id="line-case"></a>
### 9.7　一欄だけなら何が違うか

[紙上証明済み・査読通過] **滑らかな平面。** $r=1$ で $G$ が整域なら、一次元でなくても二枚で足りる。
零列だけの葉には制約がない。その他の葉で、まず一葉だけで通るとする。
非零な指定列の最小次数を $j$、その次数をもつ成分を $i$ とすると、直線の生成元では
第 $i$ 成分が単元でなければならない。そこを 1 として、残りは $n-j$ 桁まで一意である。
$G$ が整域なので、次数 $j$ の元を掛けると位数はちょうど $j$ 上がるからである。
それより先の桁は任意に取れる。各葉で最も長く指定する列を使えば、
枝上のある段まで直線の値を指定しただけになる。
二枚ずつ通るなら共通の段への指定が一致し、指定のない先は自由に延長できる。
特に正則局所環では §9.5 の $r=2,p=3$ は最小である。

[紙上証明済み・査読通過] **整域でも一欄が破れる。** 独立探索で得た固定環は
$$
 R=\bigl(\mathbb F_2[x,y,u,v]/(u^2-x^5,v^2-y^5)\bigr)_{(x,y,u,v)} .
$$
$x,y,u,v$ を $s^2,t^2,s^5,t^5$ へ送れば、$1,u,v,uv$ の四種類の項を指数の偶奇で
区別できるので整域である。正規形での全次数が $\mathfrak m$ 進位数になる。
二つの置換は全次数を上げるだけで、局所化で単元を掛けても最低次は変わらない。

$\mathbb F_2[T]$ で互いに素な正次数、定数項 1 の多項式 $f_i$ をいくつでも選び、
特別な $f_*=T$ を足す。通常のものの積の次数を $n\ge2$、全ての最大次数を $d$ とする。
$n+1$ 桁までを幹とし、$N=n+d+3$ 桁でそれぞれ
$$
 \bigl(u y^d f_i(x/y)+v y^{d+1},\, \epsilon_i uv y^{n+d}\bigr),
 \qquad \epsilon_i=[i=*]
$$
を要求する。斉次化した表記は多項式を意味する。第一成分の次数は $d+1$、
第二成分は 0 または次数 $N-1$ なので、直線を $(1,a_i)$ と書ける。
$a_i$ の $u$ 成分のうち $x,y$ 次数 $n-1$ の多項式を $y^{n-1}P(x/y)$、
$v$ 成分の次数 $n$ を $y^n Q_i(x/y)$ とする。前者は共通。積の $uv$ 成分から
$$
                  P+f_i Q_i=\epsilon_i,\qquad \deg P<n
$$
が必要で、全部の $f_i$ では不可能。一つ抜けば、特別な葉を抜いたときは $P=0$、
通常の葉を抜いたときは残る通常の多項式の積でよい。
$Q_i$ を割算で決めて上の二成分だけで $a_i$ を作ると、$u^2,v^2$ から来る項は
次数 $N$ 以上になり、十分性も従う。このように二次元整域の間でも一欄の成否には差がある。


<details>
<summary>一欄・固定整域で 3〜129 枚の極小失敗</summary>

[有限計算で支持された予想] 13 枚までは各葉の全傾きの方程式を消去し、成功する場合の代入も検査。33、65、129 枚は互いに素な多項式と省略ごとの解の検査であり、全消去ではない。

```python
"""One fixed local domain, r=1, p=2, over F2.  Python 3.10+, no dependencies.

R = F2[x,y,u,v]_(x,y,u,v) / (u^2-x^5, v^2-y^5).
Given s ordinary leaves there is one more distinguished leaf (*).
The trunk ends at h=n+1 and all leaves are at N=n+d+3.

The small checks construct the actual multiplication equations for arbitrary
slopes in R/m^N and solve them by binary Gaussian elimination.  The stress
tests check the polynomial obstruction and every single-deletion witness.
"""

from itertools import count, product


def degree(a):
    return a.bit_length() - 1


def divpol(a, b):
    """Euclidean division of bit-packed polynomials over F2."""
    assert b
    q = 0
    while (k := a.bit_length() - b.bit_length()) >= 0:
        q |= 1 << k
        a ^= b << k
    return q, a


def mulpol(a, b):
    result = 0
    while b:
        result ^= a << degree(b & -b)
        b &= b - 1
    return result


def coprime(a, b):
    while b:
        a, b = b, divpol(a, b)[1]
    return a == 1


def polynomials(s):
    # Scan odd monic polynomials in increasing degree, retaining those
    # coprime to all previously retained ones. This also excludes T.
    result, total = [], 1
    for f in count(3, 2):
        if coprime(total, f):
            result.append(f)
            total = mulpol(total, f)
            if len(result) == s:
                return result + [2], total  # distinguished polynomial T last


def monomials(N):
    # Reduce u^2 to x^5 and v^2 to y^5. Neither change lowers total degree.
    for u, v in product(range(2), repeat=2):
        for x in range(N-u-v):
            for y in range(N-u-v-x):
                yield (x, y, u, v)


def mulmon(a, b):
    x, y, u, v = (i+j for i, j in zip(a, b))
    return x+5*(u//2), y+5*(v//2), u % 2, v % 2


def hom(f, d, u, v):
    """Monomials of u^u v^v y^d f(x/y), with exponents supplied as arguments."""
    assert degree(f) <= d
    while f:
        j = degree(f & -f)
        yield j, d-j, u, v
        f &= f - 1


def full_equations(fs, n, d):
    """Pack augmented equations with their right-hand side in bit zero."""
    h, N = n+1, n+d+3
    basis = list(monomials(N))
    common = {m: k+1 for k, m in enumerate(m for m in basis if sum(m) < h)}
    local = [m for m in basis if sum(m) >= h]
    equations, indices = [], []
    for i, f in enumerate(fs):
        idx = common.copy()
        start = 1 + len(common) + len(local)*i
        idx.update({m: j for j, m in enumerate(local, start)})
        indices.append(idx)
        left = list(hom(f, d, 1, 0)) + [(0, d+1, 0, 1)]
        # The first coordinate is nonzero, of order d+1. The second
        # has order N-1 or is zero. This forces a line of form (1,a).
        assert min(map(sum, left)) == d+1 < N-1
        rows = {(0, n+d, 1, 1): 1} if i == len(fs)-1 else {}
        for m, j in idx.items():
            for term in left:
                out = mulmon(m, term)
                if sum(out) < N:
                    rows[out] = rows.get(out, 0) ^ (1 << j)
        equations.append(list(rows.values()))
    return equations, indices


def soluble(blocks, omit=None):
    pivots = {}
    for i, rows in enumerate(blocks):
        if i == omit:
            continue
        for row in rows:
            while row:
                j = degree(row)
                if not j:
                    return False
                if j not in pivots:
                    pivots[j] = row
                    break
                row ^= pivots[j]
    return True


def check(s, direct):
    fs, total = polynomials(s)
    n, d = degree(total), max(map(degree, fs))
    assert n >= 2 and n == sum(map(degree, fs[:-1]))
    assert total & 1 and fs[-1] == 2
    # In the uv component of total x,y-degree n+d, a common polynomial
    # P of degree below n must reduce to 0 at every ordinary f and to
    # 1 modulo T. The ordinary f are coprime and their product has degree n.
    for i in range(s):
        rest, remainder = divpol(total, fs[i])
        assert remainder == 0 and coprime(rest, fs[i])
    if direct:
        blocks, indices = full_equations(fs, n, d)
        assert not soluble(blocks)
    for omit in range(s+1):
        P = 0 if omit == s else divpol(total, fs[omit])[0]
        assert degree(P) < n
        if direct:
            assert soluble(blocks, omit)
            assignment = 1  # augmented RHS bit
        for i, f in enumerate(fs):
            if i == omit:
                continue
            delta = int(i == s)
            Q, rem = divpol(P ^ delta, f)
            assert rem == 0 and degree(Q) <= n
            assert P ^ mulpol(Q, f) == delta
            # The two scalar terms from u^2 and v^2 vanish mod m^N.
            assert min(5+(n-1)+d, 5+n+(d+1)) >= n+d+3
            if direct:
                for m in hom(P, n-1, 1, 0):
                    assignment |= 1 << indices[i][m]
                for m in hom(Q, n, 0, 1):
                    assignment |= 1 << indices[i][m]
        if direct:
            assert all(not ((row & assignment).bit_count() % 2)
                       for i, rows in enumerate(blocks) if i != omit for row in rows)
    print("leaves=%d d=%d n=%d trunk=%d depth=%d full=NO deletions=%d/%d %s" %
          (s+1, d, n, n+1, n+d+3, s+1, s+1,
           "GF2-elimination+witnesses" if direct else "polynomial-certificates"))


if __name__ == "__main__":
    for size in (2, 3, 4, 5, 6, 8, 12, 32, 64, 128):
        check(size, direct=(size <= 12))
```

```text
leaves=3 d=2 n=3 trunk=4 depth=8 full=NO deletions=3/3 GF2-elimination+witnesses
leaves=4 d=3 n=6 trunk=7 depth=12 full=NO deletions=4/4 GF2-elimination+witnesses
leaves=5 d=3 n=9 trunk=10 depth=15 full=NO deletions=5/5 GF2-elimination+witnesses
leaves=6 d=4 n=13 trunk=14 depth=20 full=NO deletions=6/6 GF2-elimination+witnesses
leaves=7 d=4 n=17 trunk=18 depth=24 full=NO deletions=7/7 GF2-elimination+witnesses
leaves=9 d=5 n=26 trunk=27 depth=34 full=NO deletions=9/9 GF2-elimination+witnesses
leaves=13 d=5 n=46 trunk=47 depth=54 full=NO deletions=13/13 GF2-elimination+witnesses
leaves=33 d=7 n=175 trunk=176 depth=185 full=NO deletions=33/33 polynomial-certificates
leaves=65 d=8 n=423 trunk=424 depth=434 full=NO deletions=65/65 polynomial-certificates
leaves=129 d=10 n=995 trunk=996 depth=1008 full=NO deletions=129/129 polynomial-certificates
```

</details>

<details>
<summary>§9.2 の三枚を全探索、最大 17 枚までの別の系列</summary>

[有限計算で支持された予想] 各葉に一列、幹二桁。位数 16 の等標数および混合標数の二環で直線の集合を作り、二枚ずつ通って全体で落ちる三枚を数える。後半は直交する一次の元の個数を変えて全ての傾きを調べた。

```python
"""Exhaustive checks in two local rings of order 16, then a growing family.

Run with Python 3.10+ and the standard library.  No input or output files.
"""

from collections import Counter
from itertools import combinations, product


def char_two_mul(a, b):
    """F2[x,y]/(x^2,y^2). Bit i represents the squarefree monomial i."""
    result = 0
    for i, j in product(range(4), repeat=2):
        if not i & j and a >> i & b >> j & 1:
            result ^= 1 << (i | j)
    return result


def char_four_mul(a, b):
    """(Z/4)[x]/x^2.  a = a0 + 4*a1 represents a0 + a1*x."""
    a1, a0 = divmod(a, 4)
    b1, b0 = divmod(b, 4)
    return (a0 * b0) % 4 + 4 * ((a0 * b1 + a1 * b0) % 4)


def check_small_ring(name, mul):
    # Elements 0..size-1 are representatives of R/m^j for j=1,2,3.
    sizes = (2, 8, 16)
    table = [[mul(i, j) for j in range(16)] for i in range(16)]

    def reduce_set(line, size):
        return frozenset((a % size, b % size) for a, b in line)

    def enumerate_lines(size):
        return {
            frozenset((table[t][a] % size, table[t][b] % size) for t in range(size))
            for a, b in product(range(size), repeat=2)
            if (a | b) & 1  # a unit coordinate
        }

    levels = [enumerate_lines(size) for size in sizes]
    assert [len(lines) for lines in levels] == [3, 12, 24]
    for j in (1, 2):
        assert {reduce_set(line, sizes[j-1]) for line in levels[j]} == levels[j-1]

    parents = {line: reduce_set(line, sizes[1]) for line in levels[2]}
    # The common parent determines the root, so test parent sets exactly.
    allowed = {
        v: frozenset(parents[line] for line in levels[2] if v in line)
        for v in product(range(16), repeat=2)
    }
    columns = [(2, 0), (4, 0), (6, 8)]
    sets = [allowed[v] for v in columns]
    slopes = [
        sorted(b for line in group for a, b in line if a == 1)
        for group in sets
    ]
    assert slopes == [[0, 2], [0, 4], [2, 4]]
    assert not set.intersection(*map(set, sets))
    assert all(len(a & b) == 1 for a, b in combinations(sets, 2))

    # Exhaust all unordered triples of distinct leaf columns.  Repeated
    # columns cannot occur in an inclusion-minimal obstruction.
    frequencies = Counter(allowed.values())
    minimal_triples = sum(
        frequencies[a] * frequencies[b] * frequencies[c]
        for a, b, c in combinations(frequencies, 3)
        if a & b and b & c and a & c and not a & b & c
    )
    assert minimal_triples > 0
    print(name, "lines", [len(level) for level in levels],
          "slopes", slopes, "minimal_triples", minimal_triples)


def check_orthogonal(d):
    # m has basis e_1,...,e_d,z with e_i e_j = [i=j] z and z m = 0.
    # Nonzero first-order leaf components force the (1,a) chart.
    # For a = c + sum a_i e_i mod m^2, multiplication by w in span(e_i)
    # gives c*w + dot(a,w)*z. Encode w by its d-bit mask.
    vectors = [1 << i for i in range(d)] + [(1 << d) - 1]
    chosen = Counter()
    for c, a in product(range(2), range(1 << d)):
        failed = tuple(
            j for j, w in enumerate(vectors)
            if c or (a & w).bit_count() % 2 != int(j == d)
        )
        if len(failed) <= 1:
            chosen[failed] += 1
    assert chosen == {(j,): 1 for j in range(d+1)}
    print("dot d=%d parents=%d full=0 remove_one=%d x 1" %
          (d, 2 << d, len(chosen)))


if __name__ == "__main__":
    check_small_ring("F2[x,y]/(x^2,y^2)", char_two_mul)
    check_small_ring("(Z/4)[x]/x^2", char_four_mul)
    for dimension in (1, 2, 3, 4, 8, 12, 16):
        check_orthogonal(dimension)
```

```text
F2[x,y]/(x^2,y^2) lines [3, 12, 24] slopes [[0, 2], [0, 4], [2, 4]] minimal_triples 96
(Z/4)[x]/x^2 lines [3, 12, 24] slopes [[0, 2], [0, 4], [2, 4]] minimal_triples 96
dot d=1 parents=4 full=0 remove_one=2 x 1
dot d=2 parents=8 full=0 remove_one=3 x 1
dot d=3 parents=16 full=0 remove_one=4 x 1
dot d=4 parents=32 full=0 remove_one=5 x 1
dot d=8 parents=512 full=0 remove_one=9 x 1
dot d=12 parents=8192 full=0 remove_one=13 x 1
dot d=16 parents=131072 full=0 remove_one=17 x 1
```

</details>

<a id="common-frame-application"></a>
### 9.8　何を交換できるか、どこまでを抽象化したか

[紙上証明済み・査読通過] **観測点での全交換。** ある段の前後の木を自由に足せる場合に、
その段で他の部品と照合するものは $D$ のうち単元座標をもつ行の集合 $D^\circ$ でよい。
照合には同じ段への列の追加も許す。
全ての相手・全ての欄数について、旧側で可能なら新側でも可能となる必要十分条件は
$$
                        D^\circ_{\rm old}\subseteq D^\circ_{\rm new}.
$$
十分性は使用中の独立な行をそのまま延ばせることから従う。必要性は差にある行を $\lambda$ とし、
その核の基底を照合する側の指定列とすれば、$p-1$ 欄で通るにはその段で
$\lambda$ の単元倍が必要だからである。照合を追加の子にしたければ、
核の基底を一桁持ち上げればその消去行の像は同じになる。
$D^\circ\ne\varnothing$ ならこれは $D$ を生成する。実際、非単元座標ばかりの行は
固定した単元座標付きの行を足してから引ける。$D^\circ=\varnothing$ なら
$p$ 欄以外はそもそも不可能。
これは時間と桁の共有条件をもつ直和因子に関する比較である。
[n1032 A13](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md)
の任意の有限関係、全案数の上限はここから出ない。

[紙上証明済み・査読通過] **[n1027 定理 3.6](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) との関係。**
各葉で列を横に並べた $p\times q$ 行列を転置する。足りない列は零で補い $q\ge r$ とする。
行列が各履歴に沿って既に確定した桁で一致しているとき、
(9.1) で $s_{\min}\le r$ であることは、まさに同定理の Kempf 解消へ
全履歴を因果的に持ち上げられることと同値である。
各 $R_n$ 点は階数 $r$ の直和因子とその中の $q$ 本の列であり、
前の段の列もその因子に入ることは葉からの制限で従う。
四枚の指定はこの条件を満たす。八枚の指定はそのままでは満たさない。
$d,c$ が同じでも、最後に読む $b$ の違いが $t^2 e_1$ として第三桁に現れるからである。
そこで各葉に分岐しない一段を足し、第五桁で元の指定の $t$ 倍を要求する。
第三桁までの値は一致し、$R_4\to R_5$ の $t$ 倍は単射なので
行を消す条件は元と同じ。第四桁から第五桁への行の延長は自由である。
全ての部分族で欄数を保ち、各行列の小行列式の条件も満たす。
一般に離散付値環では各葉に十分な段数 $l$ を足して $t^l$ 倍すれば
同じ理由ですべての共通部の値を零にできる。

§9.5 の無界性もこの一致条件を保つ。(9.6) の全列に $y^P$ を掛ければ幹の値は零。
末端を $T'\ge T$ まで延長し、$B$ で $y^P u\in\mathfrak n^{T'}$ なら
$u\in\mathfrak n^T$ とする。これは $y^P B$ に対する Artin–Rees と $B$ の整域性から可能である。
従って不可能な側は元の矛盾に戻り、一枚抜いた側は同じ多項式で任意の桁まで解ける。
$\mathbf R\pi_*\mathcal O\simeq\mathcal O$ はこの変換について既知だが、
履歴上の同時持ち上げの十分条件にはならない。

<details>
<summary>先に公開されてしまう桁の検査と一段の延長</summary>

[有限計算で支持された予想] $\mathbb F_2[[t]]$ 上で §9.1 の全ての対を各共有段で比べた。第三数が時期より早く相違する対と段の個数。最後は消去行の大域連立を各部分族で解いたときに失敗する部分族のビット表示である。

```python
from itertools import product, combinations

# F2[[t]]. One independent bit for each coordinate at each vertex.
def rows(r,delay):
    p, n = r+1, r+1+delay
    bits=list(product(range(2),repeat=r))
    cols={}
    for w in bits:
        u=[1 << (r-1+w[0])]
        for i in range(1,r):
            u=[1 << (r-1-i)]+[a*w[i] for a in u]
        cols[w]=[0]*(1+delay)+u
    early=sum(cols[w][:j]!=cols[v][:j]
              for w,v in combinations(bits,2)
              for j in range(1,r+1) if w[:j-1]==v[:j-1])
    vertices={}
    blocks=[]
    for w in bits:
        path=[vertices.setdefault((k,w[:k]),len(vertices)) for k in range(n)]
        blocks.append([sum(a << (p*path[k-i]) for i,a in enumerate(cols[w][:k+1]))
                       for k in range(n)])
    def ok(mask):
        piv={}
        for i,block in enumerate(blocks):
            if not (mask>>i)&1:
                continue
            for z in block:
                while z:
                    j=z.bit_length()-1
                    if j not in piv:
                        piv[j]=z
                        break
                    z^=piv[j]
        return sum(j<p for j in piv)<p
    bad=[i for i in range(1<<len(bits)) if not ok(i)]
    print(len(bits),n,early,bad)
    assert bad==[(1<<len(bits))-1]
for r in (2,3):
    for delay in sorted({0,r-2,r-1}):
        rows(r,delay)
```

```text
4 3 0 [15]
4 4 0 [15]
8 4 4 [255]
8 5 0 [255]
8 6 0 [255]
```

</details>

[反証済み no-go] **片側を自由にしたときの最小の差。** 離散付値環、二出力、一欄、一列。
一葉なら列を共通の $t$ の冪で割って単元座標のある直線に載せられ、一出力なら全体を使える。
第二桁でどちらかを知る二つの変更 $t e_1,t e_2$ は共通の直線には載らない。
両側の分解 $M=UV$ を許せば $U=M,V=1$、根では $U=0$ とできる。
最初の桁に単元が必要かどうかで答えが変わる。二つの因子の情報をいつ誰が
変えられるかも必要になる。直和因子の結果だけでは、最小横断数を下げる最適な
セパレータの存在や、[n1029 (101)](../../docs/note/n1029_locality_of_irreversible_change.md)
の空間伝播の停止を結論できない。

[紙上証明済み・査読通過] **独立反証の範囲と採用判断。** 三つの独立な探索で、一本の桁の上限は
直和因子の直接列挙、一般の環での破れは冪零方向の積、次元による判定は脇枝を除いた
解の差から調べた。後二者からそれぞれ §9.7、§9.6 の強化を得た。
前者の全探索と §9.5 の消去は有限範囲の裏付けに限る。
既存の単元欄を固定し、接合点以後の枝を各チームが独立に選べるなら、
各チームからその点の消去行の生成系を受ければよい。
後の点も共有するなら、その点で交わりを取ってから戻す必要がある。
例えば $\mathbb Z/4$ の $e_1$ と $e_1+2e_2$ は、各々を根へ落とすと同じ条件だが、
第二段を共有すると消去行 $(a,b)$ に $a=2b=0$ が必要で単元座標が消える。
しかし引数、分岐、欄の共用を含む実装全体の選択や費用には、これだけでは答えない。
各期に最適な基底を無償で移し替える判断はしない。

[反証済み no-go] **閉路の情報も落ちる。** $\mathbb F_3$ の三角形で
$x_{i+1}-x_i=d_i$ とする。どの $d_i$ も非零なら各辺の許容組を列にしたときの消去行は零のみ。
二辺ずつなら各三解だが、$(1,1,1)$ と $(1,1,2)$ で三辺は三解と零解に分かれる。
指定された値を出すことと、関係に適合する値をどれか選ぶことを区別する必要がある。

<details>
<summary>閉路の整合、合流の時点、単元の必要性を外した小例</summary>

[有限計算で支持された予想] 前半は三つの消去行集合、各一辺を外した解数、全体の解数。後半は $\mathbb Z/4$ で、各列の消去行を先に制限した共通部分、共通部分を先に取ってから制限した集合。

```python
from itertools import product

A=list(range(3))
def constraints(ds):
    tables=[[(u,(u+d)%3) for u in A] for d in ds]
    ann=[[row for row in product(A,repeat=2)
          if all(sum(x*y for x,y in zip(row,t))%3==0 for t in P)]
         for P in tables]
    num=[sum(all((x[i],x[(i+1)%3]) in P
                 for i,P in enumerate(tables) if i!=j)
             for x in product(A,repeat=3)) for j in range(4)]
    print(ds,ann,num)
constraints((1,1,1))
constraints((1,1,2))

def lines(columns):
    return {(a%2,b%2) for a,b in product(range(4),repeat=2)
            if all((a*x+b*y)%4==0 for x,y in columns)}
for u,v in [((1,0),(1,2)), ((2,0),(0,2))]:
    print(u,v,sorted(lines([u])&lines([v])),sorted(lines([u,v])))
```

```text
(1, 1, 1) [[(0, 0)], [(0, 0)], [(0, 0)]] [3, 3, 3, 3]
(1, 1, 2) [[(0, 0)], [(0, 0)], [(0, 0)]] [3, 3, 3, 0]
(1, 0) (1, 2) [(0, 0), (0, 1)] [(0, 0)]
(2, 0) (0, 2) [(0, 0)] [(0, 0)]
```

</details>

[開予想] **近い理論。** (9.1) の射影と共通部分は木上の制約伝播、(9.2) は有限長の Matlis 双対、
§9.6 の $b(R)$ は有限階数環の理論や
[n1036 (15.5)](../../docs/note/n1036_nonlinear_minimal_realization_and_law_discovery.md)
の Dilworth 数と重なる。ここで追加したのは、極小な失敗を一つの道に戻すと、
脇枝の先までたどらずに道沿いだけで自らが張る加群の極小生成系を取り出せること、
深さ別の一致例、二次元以上で列一つの条件から任意個の照合を強制する構成である。
Fefferman–Shvartsman の Lipschitz 選択の有限性原理にも次元について指数的な試験数が現れる。
ここでは桁を一つも緩められず、選択対象は実線形空間内の凸集合でなく局所環上の直和因子である。
非 Archimedes 空間上の選択の有限性、加群束の Helly 数に関する既存文献を網羅しておらず、
一般の選択原理について優先性は主張しない。

<a id="verdict7"></a>
### 9.9　第 7 サイクルの判定

[紙上証明済み・査読通過] **部分結果**は §9.3–9.8 の直和因子の範囲に限る。
初稿 `7ee7d51af` の八枚の公開時点は誤り。一段の延長を入れた
`9c67a8454` で再査読した。

| 独立査読 | 中心としての判定 | 部分結果としての判定 |
| --- | --- | --- |
| 厳密性 | Major findings。二説の反証と本命の二つの証明の壁は異なる | 初稿 Major findings、訂正後 No major findings。超平面の別列挙と平面の補間で照合 |
| 新規性・波及 | Major findings。各辺の線形包が同じ三角形で整合が分かれる | No major findings。公開順を直し、近い理論と未調査範囲を追記 |
| 工学 | Major findings。両因子を更新できる場合の下界には使えない | No major findings。独立な枝だけを接合できる条件を明記 |

[開予想] **中心は差し戻し。** 前進は、一般の局所環への引き上げと、有限性・最適値の導出に限る。

| 認定条件 | 今回の判定 |
| --- | --- |
| 1　多世界 | 直和因子の部分結果のみ。等・混合標数、特異整域、零因子で独立検算 |
| 2　一般性 | 未達。列を出す役割が固定されている |
| 3　実在根拠・壁 | 部分証明あり。幅の命題自体には証明が付いた |
| 4　新規性 | 一つの道の生成数が深さ・次元の差を説明。一般の Law には届かない |
| 5　波及 | C の既存解消への持ち上げまで。二領域には不足 |
| 6　工学 | 同じ接点の利用可否まで |
| 7　査読 | 部分結果のみ通過 |

| GOAL §5 | 判定と引継ぎ |
| --- | --- |
| 1　一般性 | 整数の桁と一般環は扱う。任意の候補関係を落とす |
| 2　既存未解決課題 | A の波及と A13、B の X1 と B1、C の最適な修復障害の低減は未決 |
| 3①　交換と並列統合 | 独立な枝では (9.1)。後の合流と交差変更を網羅しない |
| 3②　中間抽象の選択 | 単元欄を要する解消への持ち上げと、任意の二因子の分解が異なる |
| 横断 | 第 6 問の因果的持ち上げ、G-143 の桁の損失との接点。第 5 問の費用最小化と第 8 問の移行予算は未判定 |

[開予想] **残す結果**は次元による判別と脇枝が強制する極小生成系。
**退ける説明**は単元欄の不足がそのまま任意の接点の不足になるという説。
**次の一問**は、両側を同時に設計できるときにも、接続先が区別できる変更の数から
必要な欄数を回収できるかである。

<a id="two-factors"></a>
## 10　両側を変更できるとき、接続先の測定から費用を戻せるか

### 10.1　同じ変更を何件通せるか（検算前）

[開予想] 第 8 サイクル。§9.8 の一列はどちらの側を変えるかで費用が異なる。
今度は両側に選択を残す。先に一つの候補を選び、その後で全ての引数に同じ実装を使う。

| 舞台 | 違いが見えない観測 | 比較するもの |
| --- | --- | --- |
| A | 同じ段の一つずつの履歴は一欄で扱える | §9.8 の二葉を共通の履歴上で扱える側はどちらか |
| B | 同じ三頂点で隣接二辺まで通る | 閉路で一つの値を二つの相手に渡したときにも独立な変更を区別できるか |
| C | 同じ小行列式の消滅。外からは一列の変更に見える | 単元を含む直線を選ぶか、二因子の積で出すか。さらに一つの欄に何件同時に載るか |

[開予想] まずセパレータの入出力の間で正確に測れる部分を取り出す。
有限可換局所環 $S$、$p\times q$ 行列 $M$。引数 $x\in S^q$ に対して公開値を $Mx$ とする。
各段の履歴があるときは、各頂点の値を並べて親への制限が一致するもの全体もこのような環になる
（有限剰余体、根で単元なら全点で逆を取れる）。
その上の積 $M=UV$ は両因子がそれぞれ過去の観測を守ることを含む。
$S$ 線形な応答で必要な最小欄数は内的階数 $\iota_S(M)$ である。
とくに $n$ 件分を同時に設計し、入力の区別を保つ率は
$$
                          w_S(M)=\inf_{n\ge1}\frac{\iota_S(M^{\oplus n})}{n}.
$$
既知の [n1034 §14.12](../../docs/note/n1034_universal_limits_of_observation_and_change.md)
の量である。欄の両側を多項式にしても、自由変数の恒等式として実現する場合には
原点での合成の微分が同じ分解を与える。有限集合上の任意の分岐実装にはこの議論は及ばない。

[開予想] **三つの予測。** 有限 $S$ 加群 $N\ne0$ を接続したときに実際に届く
変更を $MN\subseteq N^p$（$N^q$ の像）と書く。$b(N)$ は全部分加群の最小生成数の最大値。

1. 全ての接続先での長さ比 $\ell(MN)/\ell(N)$ の上限で $w$ が分かる。
2. $b(MS)/b(S)$ で分かる。各桁で消える方向を一つずつ扱ってよい。
3. **全接続先の幅**を使うと正確になる。
   $$
                      w_S(M)=\sup_{N\ne0}\frac{b(MN)}{b(N)} .             \tag{10.1}
   $$
   個別に全ての接続先を調べることと、共通の欄の両側を同時に設計することが同じ率を与えるという予測である。

[開予想] **最初の判別。** $S=k[x,y]/(x,y)^2$、$M=x$ に対し、$x^2=0$ より
第一説は $1/2$、第二説も $1/2$、第三説は $S/(y)$ を使って 1 を予測する。
$S=k[x,y]/(x^2,y^2)$、$M=xy$ では自由な一件は一欄だが
[n1035 定理 335](../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md)
による二件一欄を各説が回収できるかを見る。§9.8 での一履歴の結果から予想を作ったので、
次の判別には履歴の木を使わない。

[開予想] **閉路の判別。** 五頂点の環の各頂点を独立な $t$ 個にし、隣接していた組の間に全辺を置く。
新しい各頂点に一次の元 $u_i$ を置き、$u_i^2=z$、辺なら $u_i u_j=z_{ij}$、
それ以外の異なる頂点では積を 0 とする。$z$ と全ての $z_{ij}$ は独立、三重積は零。
$M=z$ とする。これは [n1035 §173](../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md)
の一組版で、三重積の消滅を直接課している。
接続先で $z$ の像を独立に保つには対角が単位、非隣接が零となるブロック行列が必要となり、
第三説なら $w\le 2/(5t)$ と予測する。
反対に一つの積で全ての交差項を打ち消す負担を残すと、同節の (1070) から
$w\ge 1/(2t+10)$ を予測する。$t=21$ では両方は成り立たない。
前者のブロック行列が本当に全接続先に必要か、後者の見積りに両側の単元の選択が含まれるか、
小さい $t$ でもこの差が残るかで判別する。

### 10.2　幅を増やしても閉じない差

[紙上証明済み・査読通過] **一方向。** $b$ は部分商で増えず、直和で加法的である。
部分加群を一方へ射影して像と核の生成元を使えば劣加法、個別の最大を与える
部分加群の直和で逆向きが従う。従って (10.1) の右辺は常に左辺以下である。
長さ比にも同じ片側の不等式がある。最初の例の $S/(y)$ は 1 を実現し、
$M=x$ 自体が幅一なので第一、第二説は破れる。

[反証済み no-go] **第三説も一つの五角形で破れる。** 独立反証で $t=1$ に短縮できた。
任意の有限体で $zI_n$ の分解は少なくとも $2n/5$ 欄を必要とするが、
どの接続先でも $b(zN)/b(N)\le 5/13$ となる。
許容される積を双線形に読む側には、隣り合う二点の積をどちらの順で読んでも
同じ写像が現れる。実装側は異なる二つの交差項を足して零にする。

[開予想] **次の判別（検算前）。** §10.1 の環を任意の単純無向グラフ $H$ で作る。
非空な全誘導部分グラフで (10.1) が成立するという性質を考える。
独立点なら一つの欄でそれぞれ別の入力を通せる。逆にクリークでは、
全てを同じ一方向にしても積を読み取れる。独立数とクリーク分割数が
あらゆる誘導部分で一致する完全性（perfect graph）を試す。

- 説 I は長さ五以上の奇数の誘導閉路が無ければ十分。
- 説 II は補グラフにも同じ禁止が必要十分。
- 説 III は各頂点に任意個の独立な写しを許す試験なら II、元のグラフだけなら II と異なる。

[開予想] 七角形、七角形の補グラフ、偶数の六角形を新しい入力にする。
I と II はこの順に「差、等号、等号」と「差、差、等号」。
III では特に七角形の補グラフで、一頂点一個では等号、大きな反復で差と予測する。
複数の写しについては各頂点同数の場合と個数が違う場合を分ける。
上界で使う写像の連鎖が元の頂点だけで閉じるかを調べる。

<a id="scale8"></a>
### 10.3　32 元で二倍、二次の積だけで任意倍

[反証済み no-go] **小さな反例と無界性。** 独立探索で閉路を使わずさらに縮んだ。
有限体 $k$ と正整数 $r$ で
$$
             T=k[t]/(t^{3r}),\qquad S=k+t^rT,\qquad z=t^{3r-1}
$$
とする。$\mathfrak m^3=0$。任意の $n$ に対し $zI_n=UV$ を $T$ に移し、
両因子を多項式へ持ち上げる。積は $t^{3r-1}(I_n+tH)$ となり、
$k(t)$ 上で階数 $n$。従って $w_S(z)=1$ である。

一方 $ze_i$ が $zN$ の基底なら $t^{r+j}e_i$（$0\le j<r$）の全てが
$\mathfrak mN/\mathfrak m^2N$ で独立である。従属式に
$t^{2r-1},t^{2r-2},\ldots,t^r$ を順に掛けて各係数を消去すればよい。
よって $b(N)\ge r b(zN)$。$N=S$ では任意のイデアル $J$ で
$\mu(J)\le\dim_k J/t^rJ=\dim_k\ker(t^r:J\to J)\le r$ なので等号になる。
(10.1) は任意の倍率で破れる。
$r=2$、$k=\mathbb F_2$ は $x=t^2,y=t^3$ を使って
$\mathbb F_2[x,y]/(x^3,x^2y,y^2)$、$z=xy$ と書ける。
$x^2$ も零にすると同じ $xy$ に対し今度は
$\binom{x}{y}(y,x)=xyI_2$。幅比は $1/2$ のままで必要欄数が半減する。
実際後者は $b(S)=2$、$b(zS)=1$ と分解の上界で挟める。
長さ比は $1/4$ である。$ze_i$ が独立なら $e_i,xe_i,ye_i,ze_i$ は全て独立で、
$xy,x,y$ をこの順に掛ければ分かる。$N=S$ が達成する。

[紙上証明済み・査読通過] **一行一列での最小性。** 32 元未満の有限局所環は長さ四以下。
零と単元は直ちに一致する。極大イデアルが単項なら $b(S)=1$。
$a\in\mathfrak m\setminus\mathfrak m^2$ に対しては、
$\mathfrak m^2$ を含み $a$ を含まない超平面で割って単項の場合に戻せる。
残りは $\dim_k\mathfrak m/\mathfrak m^2=2,\ \dim_k\mathfrak m^2=1$、
$\mathfrak m^3=0,\ \mathfrak m^2=ka$ である。乗法による双線形形式の階数が二なら、
双対基底を持ち上げて $aI_2$ は一欄で作れる。$b(S)=2$ は長さ三の真のイデアルが
$\mathfrak m$ だけであることから従う。階数一なら根基の非零ベクトルの持ち上げ $u$ は
$\mathfrak m u=0$ を満たす。$Su\cap\mathfrak m^2=0$ なので $S/Su$ で $a$ を残して
単項の場合に戻せる。係数体の埋め込みは使っていない。


<details>
<summary>32 元の全巡回商、幅 1〜4 の根基内での全探索、無作為な商</summary>

[有限計算で支持された予想] 二元体。$(x,y)$ の入力係数の空間 $U$ を全列挙した。$xy$ を一に取る積で同一視して、$x^2$ の出力を消すには $(v_x,v_y)\mapsto(0,v_x)$ の像を消す必要がある。最後は乱数種 52397、各千個の自由加群の商である。

```python
"""Exhaustive and randomized checks of the length-five scalar counterexample."""
from itertools import combinations, product
from fractions import Fraction
from random import Random

def rank(rows):
    basis = {}
    for a in rows:
        while a:
            i = a.bit_length()
            if i not in basis:
                basis[i] = a
                break
            a ^= basis[i]
    return len(basis)

def spaces(d):
    for k in range(d+1):
        for pivots in combinations(range(d),k):
            extra=[(i,j) for i,p in enumerate(pivots) for j in range(p+1,d) if j not in pivots]
            for m in range(1<<len(extra)):
                x = [1<<p for p in pivots]
                for q,(i,j) in enumerate(extra):
                    if m>>q&1: x[i]|=1<<j
                yield x

def span(gens):
    v = {0}
    for g in gens:
        v.update([a^g for a in v])
    return frozenset(v)

monomials = [(0,0),(1,0),(0,1),(2,0),(1,1)]
X, Y, XX, Z = 2,4,8,16

def mult(a,b):
    p=0
    for i,(ix,iy) in enumerate(monomials):
        for j,(jx,jy) in enumerate(monomials):
            if a>>i&1 and b>>j&1 and (ix+jx,iy+jy) in monomials:
                p ^= 1<<monomials.index((ix+jx,iy+jy))
    return p

S=range(32)
mul=[[mult(a,b) for b in S] for a in S]
def check_ring():
    for a,b,c in product(S,repeat=3):
        assert mul[a][b]==mul[b][a]
        assert mul[a][b^c]==mul[a][b]^mul[a][c]
        assert mul[mul[a][b]][c]==mul[a][mul[b][c]]
    assert [a for a in S if 1 not in mul[a]]==list(range(0,32,2))
    assert mul[X][Y]==Z and mul[Y][Y]==0 and mul[X][X]==XX
    print('ring, all 32^3 triples verified')

def check_cyclic():
    ideals=[span(g) for g in spaces(5) if all(mul[x][a] in span(g) for x in (X,Y) for a in g)]
    def quotient_width(I):
        widths=[]
        for J in ideals:
            if I<=J:
                mJplusI=span([mul[x][a] for x in (X,Y) for a in J]+list(I))
                widths.append(len(J).bit_length()-len(mJplusI).bit_length())
        return max(widths)
    widths = {I: quotient_width(I) for I in ideals if len(I)<32}
    ratios={I:Fraction(int(Z not in I),b) for I,b in widths.items()}
    assert max(ratios.values())==Fraction(1,2)
    assert ratios[span([XX])]==Fraction(1,2)
    print('cyclic quotients',len(widths),'max RHS',max(ratios.values()),
          'witnesses',sorted(sorted(I) for I,q in ratios.items() if q==Fraction(1,2)))

def check_inner():
    # A single middle generator u in S^n gives the cyclic image S*u.
    # Each listed pair is the image of a column in S^2.
    g1=0
    for a,b in product(S,repeat=2):
        image={(mul[s][a],mul[s][b]) for s in S}
        if {(Z,0),(0,Z)}<=image: g1+=1
    assert g1==0
    print('zI2, all 32^2 single generators excluded')
    # For the radical case in arbitrary d write v in (F2^d)^2
    # and let J(v_x,v_y)=(0,v_x). Maximal independent outputs
    # = dim(im V + im J V) - dim(im J V).
    # Here J comes from x^2 after identifying the xy pairing with I.
    for d in range(1,5):
        best,count=0,0
        for U in spaces(2*d):
            noise=[(v<<d)&((1<<(2*d))-1) for v in U]
            n=rank(U+noise)-rank(noise)
            best=max(n,best)
            count+=1
        assert best==d
        print('radical factors d=%d, all %d spaces, max n=%d'%(d,count,best))

def free_action(a,g,dim):
    return sum(mul[a][g>>(5*i)&31]<<(5*i) for i in range(dim))

def check_random_modules():
    rng=Random(52397)
    for dim in (1,2,3,5,8):
        n=5*dim
        for _ in range(1000):
            R=[rng.getrandbits(n) for _ in range(rng.randrange(2*dim+1))]
            J=[free_action(a,g,dim) for a in (1,X,Y,XX,Z) for g in R]
            m=[1<<i for i in range(n) if i%5!=0]
            m2=[1<<i for i in range(n) if i%5 in (3,4)]
            z=[1<<i for i in range(n) if i%5==4]
            t=rank(z+J)-rank(J)
            mid=rank(m+J)-rank(m2+J)
            assert mid>=2*t
        print('1000 random quotients of S^%d, middle layer >=2t'%dim)

if __name__=='__main__':
    check_ring()
    check_cyclic()
    check_inner()
    check_random_modules()
```

```text
ring, all 32^3 triples verified
cyclic quotients 11 max RHS 1/2 witnesses [[0], [0, 8], [0, 24]]
zI2, all 32^2 single generators excluded
radical factors d=1, all 5 spaces, max n=1
radical factors d=2, all 67 spaces, max n=2
radical factors d=3, all 2825 spaces, max n=3
radical factors d=4, all 417199 spaces, max n=4
1000 random quotients of S^1, middle layer >=2t
1000 random quotients of S^2, middle layer >=2t
1000 random quotients of S^3, middle layer >=2t
1000 random quotients of S^5, middle layer >=2t
1000 random quotients of S^8, middle layer >=2t
```

</details>

<details>
<summary>積の長さと幅の違い、桁を飛ばした部分環</summary>

[有限計算で支持された予想] $\mathbb F_2$ で四次元までの平方零の可換行列対を列挙した。積が零なら $x$、非零なら $xy$ を読み、長さと幅の各比を最大化。後半は三つの標数で $r=1,2,3,4,8,17,40$、最高次の係数を取る乗法の階数と $t^r$ 倍の核を測った。

```python
from itertools import product,combinations
from fractions import Fraction

def rank(rows,p):
    b={}
    for row in rows:
        v=[a % p for a in row]
        for i,x in enumerate(v):
            if not x:
                continue
            if i in b:
                v=[(a-x*c)%p for a,c in zip(v,b[i])]
                continue
            b[i]=[a*pow(x,-1,p)%p for a in v]
            break
    return len(b)

# All commuting square-zero x,y on F2^n, n<=4.
def act(m,v):
    y=0
    for i,a in enumerate(m):
        if v>>i&1: y^=a
    return y
def space(n):
    yield (0,)
    for k in range(1,n+1):
        for P in combinations(range(n),k):
            extra=[(i,j) for i in P for j in range(i+1,n) if j not in P]
            for mask in range(1<<len(extra)):
                vec={i:1<<i for i in P}
                for a,(i,j) in enumerate(extra):
                    if (mask>>a)&1: vec[i]+=1<<j
                yield tuple(act(tuple(vec.values()),v) for v in range(1<<k))
def basic(n):
    rng=range(2**n)
    spaces=list(space(n))
    ss=[m for m in product(rng,repeat=n) if not any(act(m,c) for c in m)]
    M=[[act(m,x) for x in rng] for m in ss]
    sub=[{i: {f[x] for x in U} for i,U in enumerate(spaces)
          if all(f[x] in U for x in U)} for f in M]
    best=[(Fraction(),Fraction())]*2
    total=[0,0]
    for i,f in enumerate(M):
        for j,g in enumerate(M):
            if any(f[x]!=g[y] for x,y in zip(ss[j],ss[i])): continue
            z={f[g[v]] for v in rng}
            kind=int(len(z)>1)
            total[kind]+=1
            size=(z if kind else set(f))
            if len(size)==1: continue
            b=0
            for u in sub[i].keys() & sub[j].keys():
                L={x^y for x in sub[i][u] for y in sub[j][u]}
                b=max(b,len(spaces[u]).bit_length()-len(L).bit_length())
            a=len(size).bit_length()-1
            best[kind]=tuple(map(max,best[kind],(Fraction(a,n),Fraction(a,b))))
    print(n,total,[(str(x),str(y)) for x,y in best])
    assert best[0][0]<=Fraction(1,2) and best[0][1]<=1
    assert best[1][0]<=Fraction(1,4) and best[1][1]<=Fraction(1,2)
for n in (1,2,3,4): basic(n)

# Multiplication on t^r,...,t^(2r-1) followed by reading t^(3r-1).
for p in (2,3,5):
    tests=(1,2,3,4,8,17,40)
    for r in tests:
        basis=[0]+list(range(r,3*r))
        for a in (r,):
            assert len([j for j in basis if j+a>=3*r])==r
        Q=[[int(i+j==3*r-1) for j in range(r,2*r)] for i in range(r,2*r)]
        assert rank(Q,p)==r
    print("truncated",p,tests)
```

```text
1 [1, 0] [('0', '0'), ('0', '0')]
2 [10, 0] [('1/2', '1'), ('0', '0')]
3 [148, 0] [('1/3', '1/2'), ('0', '0')]
4 [8296, 2520] [('1/2', '1'), ('1/4', '1/2')]
truncated 2 (1, 2, 3, 4, 8, 17, 40)
truncated 3 (1, 2, 3, 4, 8, 17, 40)
truncated 5 (1, 2, 3, 4, 8, 17, 40)
```

</details>

<a id="perfect8"></a>
### 10.4　接続して読める倍率と、一つの実装で通せる倍率

[紙上証明済み・査読通過] **判別命題。** 空でない有限単純グラフ $H$ に §10.2 の積を入れた環を $S(H)$ とする。
元のグラフの非空な全誘導部分グラフについて $M=z$ で (10.1) が成り立つことと、
グラフの完全性とは同値である。有限体は一つ固定してもよく、写しを増やす必要もない。

[紙上証明済み・査読通過] **両辺を別の実験で測る。** まず [n1035 (1068)](../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md)
に従い、$L_i$ を $n\times s$、$R_i$ を $s\times n$ として
$$
 \beta(H)=\sup n/s,\qquad \sum_i L_iR_i=I_n,\qquad
 L_iR_j+L_jR_i=0\quad(ij\text{ が辺}).                                   \tag{10.2}
$$
次に $a\times a$ ブロックを持つ行列 $X$ について
$$
 \eta(H)=\inf\frac{\operatorname{rank} X}{a},\qquad
 X_{ii}=I_a,\quad X_{ij}=X_{ji},\quad
 X_{ij}=0\quad(i\ne j,\ ij\text{ が非辺}).                                 \tag{10.3}
$$
全て正整数で変化させる。二番目は分数 Haemers 数にブロックの一致を課したもの。
転置して一致する条件と異なる。答えは
$$
                  w_{S(H)}(z)=1/\beta(H),\qquad
                  \sup_N b(zN)/b(N)=1/\eta(H).                             \tag{10.4}
$$

実装側は n1035 定理 336 の一組版である。因子に単元があれば、欄と入出力の基底変換をして
左因子の一行一列を単位成分だけにする。入力には出力の逆の変換を施して積 $zI_n$ を保つ。
右因子なら転置すればよい。残りは $n-1$ 件、$s-1$ 欄となる。
$\beta\ge1$ なので単元を取り除く過程ではこれ以上の倍率を作れない。
両因子が極大イデアルに入れば一次係数の条件はちょうど (10.2)。逆にその一次式が分解になる。

接続先側は $a=\dim zN>0,\ q=\dim\mathfrak mN/\mathfrak m^2N$ と置く。
$z$ 倍の $k$ 線形切断、$u_i$ 倍、剰余を合成して $B_i:k^a\to k^q$、
中段から $u_i$ 倍して $zN$ に射影する写像を $A_i:k^q\to k^a$ とする。
$X_{ij}=A_iB_j$ は (10.3) を満たす。$q\le b(N)$ で $b(zN)=a$ である。
逆に (10.3) を階数 $q$ で $X_{ij}=A_iB_j$ と分解する。
$N=k^a\oplus k^q\oplus k^a$ に
$$
        u_i(v,w,x)=(0,B_i v,A_i w),\qquad z(v,w,x)=(0,0,v)
$$
とし、各辺の元を積で作用させる。(10.3) はまさにこの作用が両順で一致する条件である。
任意の頂点 $i$ と部分加群 $Y$ について
$\mu(Y)\le\dim Y/u_iY\le\dim\ker(u_i:N\to N)=q$。
中の段と最後の段の和で $q$ に届く。従って (10.4) が成り立つ。

[紙上証明済み・査読通過] **実装側の一つの単項式。** (10.2) を満たす実装について
$$
               \det\left(\sum_i x_i L_iR_i\right)
$$
は全て 1 の点で 1 である。非零係数の単項式の指数 $a_i$ を一組取ると、
$\sum_i a_i=n$、どのクリーク $C$ でも $\sum_{i\in C}a_i\le s$ である。
実際、形式変数で $x_i=y_i^2$ とすれば $C$ の項の和は
$(\sum_{i\in C}y_i L_i)(\sum_{i\in C}y_i R_i)$ で階数は高々 $s$。
$C$ の元の $x_i$ だけに一斉に変数 $T$ を掛けると、行列式の $T$ の次数は
列展開で高々 $s$ となる。標数二でも単項式は合流しない。
これは各辺の交差項を別々に零とする強い仮定を使わない。
独立集合とクリーク分割に対しては
$$
              \alpha(H)\le\beta(H)\le\eta(H)\le\theta(H)                   \tag{10.5}
$$
となる。左端は独立集合の各座標での包含と射影を一欄にまとめればよく、中央は §10.2、
右端はクリークごとに 1 の行列を置けばよい。
ここで $\alpha$ は独立数、$\theta$ は最小クリーク分割数。
グラフが perfect なら全誘導部分で両端が同じである。

### 10.5　奇数閉路とその補グラフの双方で差を出す

[紙上証明済み・査読通過] **定量形。** $m=2d+1,\ d\ge2$ とする。
$$
 \begin{aligned}
 \beta(C_m)&\le m/2 < d+1-d/m \le \eta(C_m),\\
 \beta(\overline C_m)&\le m/d < 2+5/(5d-1) \le \eta(\overline C_m).
 \end{aligned}                                                           \tag{10.6}
$$
実装側は §10.4 の単項式の不等式を、前者では全辺、後者では連続しない
$d$ 点からなるクリークの全巡回移動で足せばよい。
接続側は (10.3) を $A_iB_j$ と分け、$I_i=\operatorname{im}B_i\subset k^q$ とする。
$\dim I_i=a$ で $A_i$ は $I_i$ 上で $B_i$ の逆である。
以下の添字は $m$ で巡回する。

[紙上証明済み・査読通過] **奇数閉路。** $I_i,I_{i+1}$ は $i+3,i+5,\ldots,i+2d-1$ の
$d-1$ 個の $A$ の共通核に入る。この $d-1$ 点は独立集合なので核の余次元は $(d-1)a$。
従って $s_i=\dim(I_i\cap I_{i+1})\ge(d+1)a-q$。
$$
 S_i=B_i^{-1}I_{i+1},\qquad T_i=B_{i+1}^{-1}I_i,\qquad
 X_i=A_iB_{i+1}=A_{i+1}B_i,\qquad K_i=\ker X_i,\quad r_i=\operatorname{rank} X_i .
$$
$B_i v=B_{i+1} w$ なら $X_i v=w,\ X_i w=v$ である。
$S_i$ と $T_i$ が等しいとまではいえない。両者は $\operatorname{im}X_i$ に入り、
$S_i\subset K_{i-1}$、$T_i\subset K_{i+1}$ である。後者二つは二つ隣との積が零のため。
従って $W_i=S_i\cap T_i$ は $K_{i-1}\cap K_{i+1}$ に入り、次元は $2s_i-r_i$ 以上。

$W_i,W_{i+2},\ldots,W_{i+2(d-1)},S_{i+2d}$ をこの順に交わすと、
初めと最後の交わりだけで既に零である。$W_i\subset K_{i-1}$ で
$X_{i-1}$ は $S_{i-1}$ に単射だからである。連続する二つを入れる共通の核を使えば
$$
 0\ge \sum_{j=0}^{d-1}(2s_{i+2j}-r_{i+2j})+s_{i+2d}
                 -\sum_{j=0}^{d-1}(a-r_{i+2j+1}).
$$
$i$ で足すと階数が消えて $m\sum_i s_i\le md a$。これが第一行を与える。

[紙上証明済み・査読通過] **補グラフ。** 元の閉路で二つずつ進む順に並べ直すと、非辺は距離 $d$ の対である。
$\delta=q-2a$ と置く。$I_i,I_{i+1}\subset\ker A_{i+d+1}$ より
$\dim(I_i\cap I_{i+1})\ge a-\delta$。
$$
 P_i=\bigcap_{j=0}^{d-1} I_{i+j},\quad
 W_i=A_i P_i,\quad W'_i=A_{i+d-1}P_i,\quad E_i=W_i\cap W'_i .
$$
各段で高々 $\delta$ 次元失うので $\dim W_i=\dim W_i'\ge h=a-(d-1)\delta$。
$W_i,W'_i$ は同じ $X_{i,i+d-1}$ の像に入る。
$A_i$ が $I_{i+d}$ を消すのでこの像は高々 $\delta$ 次元、
従って $\dim E_i\ge 2h-\delta$ である。

一方、$W_i,W'_{i-d}$ はともに $\ker X_{i,i-1}$ に入る。
実際、$W_i$ を $B_i$ で戻すと $I_{i+d-1}$ にも入り $A_{i-1}$ が消し、
$W'_{i-d}$ を $B_{i-1}$ で戻すと $I_{i-d}$ にも入り $A_i$ が消す。
この核は高々 $\delta$ 次元である。$X_{i,i-1}$ は
$B_i^{-1}I_{i-1}$ 上単射だからである。
そこで
$$
               W_i,\qquad E_{i-d},\qquad E_{i-2d}=E_{i+1}
$$
を順に交わす。隣同士は今の型の共通核に入る。最初と最後は
$X_{i,i+1}$ が一方で単射、他方で零なので交わりが零である。
従って $0\ge h+2(2h-\delta)-2\delta=5a-(5d-1)\delta$。
これが第二行を与える。二つの像を交換する写像を恒等写像とみなす必要はなかった。

[紙上証明済み・査読通過] **結論。** Chudnovsky–Robertson–Seymour–Thomas の強完全グラフ定理により、
完全でなければ誘導部分に今のどちらかが現れる。
従って説 II が残り、七角形の補グラフだけで説 I と III の指定した予測が破れる。
Lovász の複製補題を補グラフに使えば、完全なグラフの各頂点を
異なる個数の独立な写しに替えても性質は保たれる。
この結論は **全誘導部分** への量化に依存する。
五角形に、その全点と隣接する独立な三頂点を加えると、全体では独立数もクリーク分割数も 3、
五角形だけ抜き出すと差がある。

[開予想] **さらに鋭い予測（検算前）。** 五角形の独立探索で得た次元評価から、
全ての奇数閉路で実装側だけをもっと強く試せる。
(10.2) の分子は $s$ 欄当たり、単項式なら $\lfloor ms/2\rfloor$ まで可能性が残る。
交差項を相殺できることに着目しても、実は独立集合だけで得る $ds$ が最良だと予測する。
二番目の説を破る最初の候補は $s=2$ の七角形で七件、九角形で九件である。
逆に一つの欄に複数の要素を選んだ全ての線形結合でも、空間の重なりを測って
それぞれ六件、八件以下になればこの強化を支持する。
独立な写しを $t$ 個に増やした五角形についても、$2t+10$ の余分が残るか $2t$ で止まるかを調べる。

<a id="packing8"></a>
### 10.6　交差項を相殺しても奇数閉路の倍率は増えない

[紙上証明済み・査読通過] **強化。** 任意の体で $m=2d+1\ge5$ とする。§10.4 の量について
$$
                       \beta(C_m)=d,\qquad \beta(C_m(t))=td                  \tag{10.7}
$$
である。特に五角形で $zI_n$ の内的階数は $\lceil n/2\rceil$。
$n=2$ の上界は隣り合わない二つを使い、余った一件は一欄で通す。

[紙上証明済み・査読通過] **下からの導出。** 五角形で独立探索が得た議論を長い閉路にも延ばす。
(10.2) で $n>ds$ となる反例のうち $s$ 最小のものを取る。
任意の零でない部分空間 $T\subseteq k^s$ について
$$
                         \dim\sum_i L_i T>d\dim T.                          \tag{10.8}
$$
さもなければ出力を $\sum_i L_i T$ で割り、入力はその商への線形切断に制限する。
中間を $T$ で割っても全ての積をこの商で計算でき、より小さな反例になる。
中間が零なら正の次元の単位行列を作れない。転置した系にも同じことがいえる。

[紙上証明済み・査読通過] **中間の重なり。** 以下では $a,b$ は個々の階数の総和である。
$$
 \begin{gathered}
 U_i=\operatorname{im}R_i,\quad b=\sum_i\dim U_i,\quad a=\sum_i\dim\operatorname{im}L_i,
 \quad T=\bigcap_i U_i,\quad h=\dim T,\\
 F_i=U_i\cap(U_{i-1}+U_{i+1}),\quad f=\sum_i\dim F_i,\qquad
 G_i=\bigcap_{j=0}^{d}U_{i+2j}.
 \end{gathered}
$$
$U_i$ から二つずつ進み交わりを取る。$U_{l+2}$ を足すときに失う次元は
$\dim U_l-\dim(U_l\cap U_{l+2})$ 以下で、これは
$s-\dim U_{l+1}-\dim U_{l+2}+\dim F_{l+1}$ 以下である。
三つの和の次元が $s$ 以下であることを使った。
$d$ 回進むと $i$ 以外の全ての添字を一度ずつ引く。
また $G_i,G_{i+1}$ は双方とも $F_i$ に入り、その交わりは $T$。
従って
$$
 m(b-ds)\le d f+\sum_i\dim G_i,\quad
 2\sum_i\dim G_i\le f+mh,\quad
                     2b\le2ds+f+h.                                        \tag{10.9}
$$

[紙上証明済み・査読通過] **出力での重なり。**
$Y_i=\operatorname{im}L_iR_{i+1}=\operatorname{im}L_{i+1}R_i$、
$r=\dim\sum_i Y_i,\ c=\sum_i\dim Y_i,\ w=\sum_i\dim(Y_{i-1}\cap Y_i)$ とする。
$L_iF_i\subseteq Y_{i-1}+Y_i$ なので $n\le b-f+r$。
一方 $\operatorname{im}L_i$ は $Y_{i-1}+Y_i$ を含み、全ての像の和は全出力を覆う。
従って $n\le r+a-2c+w$。
$Y_i$ を周に沿って一つずつ加えれば、最初と最後の一対を除き、各交わりの分は必ず失う。
始点を動かして平均を取ると $r\le c-(1-1/m)w$。
さらに $L_iT\subseteq Y_{i-1}\cap Y_i$ より (10.8) で $w\ge dh$。
ゆえに
$$
 n\le a-r-(1-2/m)w\le a-r-h,\qquad n\le b-f+r\le 2ds-b+h+r .
$$
最後の二式を足して $2n\le 2ds+a-b$。転置すると $a,b$ が入れ替わるので、
$n\le ds$ となり矛盾する。非隣接の $d$ 点で等号にできる。

[紙上証明済み・査読通過] **同数の写し。** 頂点ごとに $t$ 個の左因子を横に、右因子を縦に並べると
元の閉路の (10.2) を $ts$ 欄で満たす。逆に独立集合の $td$ 点が同時に通る。
測定側では (10.3) の同じ頂点から来た $t$ 個をまとめると、
対角は $at$ 次の単位行列。両向きのブロックが一致するとは限らないが、
五角形では隣同士の像の交わりが各々 $3at-q$ 次元以上である。
同じ点の左右との交わりは直和なので $2(3at-q)\le at$。
よって $\eta(C_5(t))\ge 5t/2$。§10.1 の $t=21$ なら、
実装は一件当たり $1/42$、測定値は高々 $2/105$ である。

<details>
<summary>実装側の全 374 部分空間と、5 点以下の全グラフ</summary>

[有限計算で支持された予想] 実装側では $R_i$ を縦に並べた像を $U$ とする。辺 $ij$ ごとに二座標を交換して他を消す作用素を $H_{ij}$ とし、$\sum H_{ij}U$ を消す必要から、$U$ が送れる独立な件数は $\dim(U+\sum H_{ij}U)-\dim\sum H_{ij}U$。逆にその商の基底へ入力を制限し双対行を取れば実現できる。二元体で一欄を全探索、二、三、五、十欄は乱数種 151 で各 6,000 個と等号例。測定側は出力に指定したスカラーと二次の全ブロックを試した。

```python
"""Independent standard-library checks for the five-cycle scalar example."""
from itertools import combinations, product
from random import Random

def rank2(rows):
    pivots = {}
    for x in rows:
        while x:
            p = x.bit_length()
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return len(pivots)

def rankp(rows, p):
    pivots = {}
    for x in rows:
        a = [j % p for j in x]
        for i in range(len(a)):
            j = a[i]
            if not j: continue
            if i not in pivots:
                pivots[i] = [(k * pow(j, -1, p)) % p for k in a]
                break
            a = [(z-j*y) % p for z, y in zip(a, pivots[i])]
    return len(pivots)

def multiply(x, y):
    """F2 basis 1,x_0,...,x_4,z,w_0,...,w_4."""
    q = ((x & 1)*y) ^ ((y & 1)*x) ^ (x & y & 1)
    for i in range(5):
        xi = x >> (i+1) & 1
        yi = y >> (i+1) & 1
        j = (i+1)%5+1
        q ^= (xi & yi) << 6
        q ^= ((xi & (y >> j)) ^ (yi & (x >> j))) << (7+i)
    return q

def ring_check():
    basis = [1<<i for i in range(12)]
    for a, b, c in product(basis, repeat=3):
        assert multiply(a,b) == multiply(b,a)
        assert multiply(a,multiply(b,c)) == multiply(multiply(a,b),c)
    for x in range(4096):
        assert multiply(1,x) == x
        if x&1:
            assert multiply(multiply(x,x),multiply(x,x)) == 1
        else:
            assert multiply(multiply(x,x),x)==0
    p = [basis[1],basis[3]]
    assert [[multiply(i,j) for j in p] for i in p] == [[64,0],[0,64]]
    print('ring size=4096, radical^3=0, zI2 via x0,x2 verified')

def scalar_check():
    edges = [(i,(i+1)%5) for i in range(5)]
    for p in (2,3,5):
        optimum = 5
        for w in product(range(p), repeat=5):
            a = [[int(i==j) for j in range(5)] for i in range(5)]
            for x,(i,j) in zip(w,edges):
                a[i][j]=a[j][i]=x
            optimum = min(optimum,rankp(a,p))
        assert optimum == 3
        print('C5 scalar minrank over F%d = %d'%(p,optimum))

def spaces2(d):
    """Canonical RREF rows, represented as bitmasks."""
    for k in range(d+1):
        for roots in combinations(range(d),k):
            positions = [(i,j) for i,r in enumerate(roots) for j in range(r+1,d) if j not in roots]
            for mask in range(1<<len(positions)):
                rows = [1<<r for r in roots]
                for index,(i,j) in enumerate(positions):
                    if mask >> index & 1: rows[i] |= 1<<j
                yield rows

def left_capacity(cols,d,edges):
    """Maximal n with the specified column space before discarding interference."""
    mask=(1<<d)-1
    noise = [(((x >> (i*d)) & mask) << (j*d)) ^ (((x >> (j*d)) & mask) << (i*d))
             for i,j in edges for x in cols]
    return rank2(cols+noise)-rank2(noise)

def left_check():
    edges = [(i,(i+1)%5) for i in range(5)]
    all_spaces = list(spaces2(5))
    assert len(all_spaces)==374
    assert max(left_capacity(x,1,edges) for x in all_spaces) == 2
    print('d=1, all 374 spaces, max n=2')
    rng=Random(151)
    for d in (2,3,5,10):
        best=left_capacity([1<<j for j in list(range(d))+list(range(2*d,3*d))],d,edges)
        for _ in range(6000):
            cols=[rng.getrandbits(5*d) for j in range(rng.randrange(1,2*d+3))]
            best=max(best,left_capacity(cols,d,edges))
        assert best==2*d
        print('d=%d, 6000 random spaces and witness, max n=%d'%(d,best))

def block_check():
    """For t=2, exhaustive 16^5 choices. Reduce by a Schur complement on vertices 0,2."""
    def mul2(a,b):
        return sum((((b & 3) if a >> (2*i) & 1 else 0)^((b >> 2) if a >> (2*i+1) & 1 else 0))<<(2*i) for i in (0,1))
    def concat(a,b,c):
        return ((a&3) | ((b&3)<<2) | ((c&3)<<4), (a>>2) | ((b>>2)<<2) | ((c>>2)<<4))
    vals=range(16)
    mul=[[mul2(a,b) for b in vals] for a in vals]
    rows=[[[concat(a,b,c) for c in vals] for b in vals] for a in vals]
    diffs=[9^mul[x][x] for x in vals]
    hist=[0]*11
    for a,b,c,d,e in product(vals,repeat=5):
        rr=rows[diffs[a]^mul[b][b]][mul[b][c]][mul[a][e]]
        ss=rows[mul[c][b]][diffs[c]][d]
        tt=rows[mul[e][a]][d][diffs[e]]
        hist[4+rank2(rr+ss+tt)] +=1
    assert sum(hist)==16**5
    print('C5 symmetric blocks F2, t=2, rank histogram',dict(enumerate(hist)))
    assert min(i for i,x in enumerate(hist) if x)==6

def graph_check():
    """Verify gap for scalar symmetric minrank vs independence first appears at order five."""
    for n in range(1,6):
        pairs=list(combinations(range(n),2))
        gaps=0
        for mask in range(1<<len(pairs)):
            edges=[e for j,e in enumerate(pairs) if mask>>j&1]
            independent=max(v.bit_count() for v in range(1<<n) if not any((v>>i & v>>j)&1 for i,j in edges))
            possible=[1<<i for i in range(n)]
            opt=n
            for x in range(1<<len(edges)):
                rows=possible.copy()
                for k,(i,j) in enumerate(edges):
                    if x>>k & 1:
                        rows[i] ^= 1<<j
                        rows[j] ^= 1<<i
                opt=min(opt,rank2(rows))
                if opt == independent: break
            assert opt>=independent
            if opt>independent:
                gaps+=1
                assert n==5 and len(edges)==5
                assert all(sum(j in e for e in edges)==2 for j in range(n))
        print('simple labeled graphs order %d, %d with scalar symmetric F2 minrank > independence'%(n,gaps))
        assert gaps==(12 if n==5 else 0)

if __name__=='__main__':
    ring_check()
    scalar_check()
    left_check()
    graph_check()
    block_check()
```

```text
ring size=4096, radical^3=0, zI2 via x0,x2 verified
C5 scalar minrank over F2 = 3
C5 scalar minrank over F3 = 3
C5 scalar minrank over F5 = 3
d=1, all 374 spaces, max n=2
d=2, 6000 random spaces and witness, max n=4
d=3, 6000 random spaces and witness, max n=6
d=5, 6000 random spaces and witness, max n=10
d=10, 6000 random spaces and witness, max n=20
simple labeled graphs order 1, 0 with scalar symmetric F2 minrank > independence
simple labeled graphs order 2, 0 with scalar symmetric F2 minrank > independence
simple labeled graphs order 3, 0 with scalar symmetric F2 minrank > independence
simple labeled graphs order 4, 0 with scalar symmetric F2 minrank > independence
simple labeled graphs order 5, 12 with scalar symmetric F2 minrank > independence
C5 symmetric blocks F2, t=2, rank histogram {0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 1142, 7: 14430, 8: 179460, 9: 541560, 10: 311984}
```

</details>

<details>
<summary>七角形、補グラフ、九角形、拡大体の独立検算</summary>

[有限計算で支持された予想] (10.3) の評価を直接検査した。出力の真偽値は補グラフかどうか。全列挙は二元体上の五角形の二次ブロック、七角形の補グラフと九角形のスカラー、三・四・五元体上の五角形および四元体上の七角形のスカラー。二元体上のより大きな非可換ブロックは乱数種 8 の標本。

```python
from itertools import product,combinations
from fractions import Fraction
from random import Random
from math import gcd
rng=Random(8)
def graph(m,anti):
    v=2*m+1
    return [(i,j) for i,j in combinations(range(v),2) if (min(j-i,v-j+i)!=1)==anti]
def brank(rows):
    lead={}
    for a in rows:
        while a:
            p=a.bit_length()
            if p not in lead:
                lead[p]=a
                break
            a ^= lead[p]
    return len(lead)
def lb(m,anti):
    return 2+Fraction(5,5*m-1) if anti else m+1-Fraction(m,2*m+1)
def binary(m,anti,d,samples=None):
    n=(2*m+1)*d
    edges=graph(m,anti)
    low=(m+1 if not anti else 3)*d
    key=(1<<(d*d))-1
    def block(rows,i,j,t):
        for a in range(d):
            rows[d*i+a]^=((t>>(a*d))&((1<<d)-1))<<(d*j)
    def walk(k,rows):
        nonlocal low
        if k==len(edges):
            low=min(low,brank(rows))
            return
        i,j=edges[k]
        for mask in range(key+1):
            t=mask^(mask>>1)
            if mask:
                bit=mask&-mask
                block(rows,i,j,bit)
                block(rows,j,i,bit)
            walk(k+1,rows[:])
    rows=[1<<i for i in range(n)]
    if samples is None:
        low=n
        walk(0,rows)
    else:
        low=n
        for _ in range(samples):
            r=rows[:]
            for i,j in edges:
                t=rng.randint(0,key)
                block(r,i,j,t)
                block(r,j,i,t)
            low=min(low,brank(r))
    assert low>=d*lb(m,anti)
    print(('exhaustive' if samples is None else 'sample'), 'binary',2*m+1,anti,d,'min rank',low,'bound',d*lb(m,anti),flush=True)
def scalar(m,anti,p):
    v=2*m+1
    edges=graph(m,anti)
    def add(a,b):
        return a^b if p==4 else (a+b)%p
    def mul(a,b):
        if p==4:
            return ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))[a][b]
        return a*b%p
    def rank(rows):
        lead={}
        for row in rows:
            while any(row):
                k=next(i for i,x in enumerate(row) if x)
                if k not in lead:
                    lead[k]=row
                    break
                t=next(a for a in range(1,p) if add(row[k],mul(a,lead[k][k]))==0)
                row=[add(x,mul(t,y)) for x,y in zip(row,lead[k])]
        return len(lead)
    best=v
    for weights in product(range(p),repeat=len(edges)):
        rows=[[int(i==j) for i in range(v)] for j in range(v)]
        for w,(i,j) in zip(weights,edges):
            rows[i][j]=rows[j][i]=w
        best=min(best,rank(rows))
    assert best>=lb(m,anti)
    print('exhaustive scalar',v,anti,p,'min rank',best,flush=True)
for m in (2,3,4,5,16,503,1000000):
    v=2*m+1
    assert gcd(v,m)==1 and 3*m%v==m-1
    assert lb(m,False)>Fraction(v,2) and lb(m,True)>Fraction(v,m)
for p in (3,4,5):
    scalar(2,False,p)
scalar(3,False,4)
for args in ((3,True,1),(4,False,1),(3,False,3,5000),(4,True,4,3000),(2,False,2)):
    binary(*args)
```

```text
exhaustive scalar 5 False 3 min rank 3
exhaustive scalar 5 False 4 min rank 3
exhaustive scalar 5 False 5 min rank 3
exhaustive scalar 7 False 4 min rank 4
exhaustive binary 7 True 1 min rank 3 bound 33/14
exhaustive binary 9 False 1 min rank 5 bound 41/9
sample binary 7 False 3 min rank 17 bound 75/7
sample binary 9 True 4 min rank 33 bound 172/19
exhaustive binary 5 False 2 min rank 6 bound 26/5
```

</details>

<details>
<summary>式 (10.9) と交差項の消去を別々に検算</summary>

[有限計算で支持された予想] 二元体で $s=2$、長さ五と七では全ての部分空間の組。さらに長さ五、七、九で四つの欄数それぞれ 500 通りを乱数種 9440 で取り、第三数に交差項を消した後の標本最大値、末尾に独立集合による達成値を示す。ランダムな部分空間は最適な配置をほとんど拾わない。

```python
from random import Random
from itertools import combinations,product
rnd=Random(9440)
def dim(X):
    return len(X).bit_length()-1
def sub(g):
    X={0}
    for a in g:
        X.update([a^x for x in X])
    return X
def lattice(s):
    S={frozenset({0})}
    for x in range(1,1<<s):
        S.update([U|frozenset(a^x for a in U) for U in S])
    return list(S)
def check(U,s):
    m=len(U); d=m//2
    T=set.intersection(*(set(X) for X in U))
    b=sum(dim(X) for X in U)
    f,g=0,0
    for i,X in enumerate(U):
        W=sub(U[i-1]|U[(i+1)%m])
        f+=dim(X&W)
        Y=set(X)
        for j in range(1,d+1):
            Y.intersection_update(U[(i+2*j)%m])
        g+=dim(Y)
    assert m*(b-d*s)<=d*f+g and 2*g<=f+m*dim(T)
    assert 2*b<=2*d*s+f+dim(T)
def rank(V):
    piv={}
    for z in V:
        while z:
            j=z.bit_length()
            if j not in piv:
                piv[j]=z
                break
            z ^= piv[j]
    return len(piv)
def packed(m,s,columns):
    mask=(1<<s)-1
    err=[]
    for x in columns:
        blocks=[(x>>(s*i))&mask for i in range(m)]
        for j in range(m):
            i=(j+1)%m
            err.append((blocks[i]<<(s*j))^(blocks[j]<<(s*i)))
    return rank(columns+err)-rank(err)
for m in (5,7,9):
    if m<=7:
        small=lattice(2)
        for U in product(small,repeat=m): check(U,2)
        print("all spaces",m,len(small)**m)
    for s in (2,3,4,6):
        best=0
        for _ in range(500):
            U=[sub(rnd.getrandbits(s) for _ in range(rnd.randrange(s+2))) for i in range(m)]
            check(U,s)
            columns=[rnd.getrandbits(m*s) for _ in range(rnd.randrange(1,m*s+1))]
            best=max(best,packed(m,s,columns))
        assert best<=s*(m//2)
        witness=[1<<(i*s+j) for i in range(0,m-1,2) for j in range(s)]
        assert packed(m,s,witness)==s*(m//2)
        print("mixed",m,s,best,"packing",len(witness))
```

```text
all spaces 5 3125
mixed 5 2 2 packing 4
mixed 5 3 3 packing 6
mixed 5 4 3 packing 8
mixed 5 6 5 packing 12
all spaces 7 78125
mixed 7 2 2 packing 6
mixed 7 3 3 packing 9
mixed 7 4 4 packing 12
mixed 7 6 5 packing 18
mixed 9 2 3 packing 8
mixed 9 3 3 packing 12
mixed 9 4 4 packing 16
mixed 9 6 5 packing 24
```

</details>

### 10.7　この分解で説明できない変更

[紙上証明済み・査読通過] **既知結果との差。** §10.4 の実装側は n1035 §173 の積、測定側は
分数 Haemers 数の制約を強くしたものである。強完全グラフ定理を用いた。
本稿で追加したのは、全有限加群での測定を (10.3) に戻せること、
両側を最適化してなお残る差の (10.6)、(10.7)、32 元の反例と倍率の無界性である。
単純な奇数閉路では [n1035 §11](../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md)
のように辺に沿う積を両方向で零と課さなくても同じ倍率になる。
ブロックを転置せずに一致させる分数最小階数の文献や、
行列空間の圧縮に関する全ての既存評価は調査し切れていない。

[反証済み no-go] **実装を替えるとどうなるか。** 32 元の例で、任意の条件分岐と逆引きを許し、
入力語と出力語だけを数えるなら $zx$ は $x$ の定数項一ビットで決まる。
一欄に五件入れて取り出せる。必要な容量は出力の全 $2^n$ 通りを区別することから
$\lceil n/5\rceil$ 欄であり、多項式恒等式での $n$ 欄とは異なる。
引数を増やしたり実装を変えたりできる通常の開発の下界に §10.3 を使うことはできない。
この比較は欄数だけを測ったものなので、使用メモリ、実行手順や変更箇所の価格を含む
採否の例にも数えない。

[開予想] **元の問いへ戻る。** §10.4–6 で、全ての誘導部分グラフにおける一致を完全性で判定できた。
しかし B の承認で相手の値を知らずに選ぶ表を、ここで作った環に替えてはいない。
従って X1 の率や一般の交差変更の証明書の長さにはならない。
A の任意の接続先での交換が比べるのは変更案からの選択操作全体であり、
加群への作用を個別に数えるだけでは足りない。
C の両側分解も、指定された全ての値の間に入る欄の最小化であり、
元の仕様上の修復費用を下げる表現変換の選択はまだ残る。

<details>
<summary>独立反証による二元体の行空間全探索（主列による枝刈り）</summary>

[有限計算で支持された予想] 長さ 5 から 15 の奇数で一欄、5 と 7 で二欄、5 で三欄。$T=\operatorname{im}(R_i)_i$ と $\sum H_{ij}T$ が独立であることを直接調べる。主列の隣の位置は、頂点番号を逆順、頂点内の番号を昇順としたとき、ある交換後の行の先頭になる。従ってそのような相異なる位置の数が $ms-n$ を超える候補は除ける。末尾二数は伸長を試した回数と通った回数。

```python
"""Exact binary independent-subspace search, with RREF prefix pruning.

Let R be the vertical stack of R_i, L the horizontal stack of L_i,
and M_i swap i,i+1 and zero other coordinates.  A solution exists
iff T=im R has dimension n and T intersects sum_i M_i T trivially.
This property is inherited by every subspace. Hence it suffices to test
dimension floor(m/2)*s+1, rejecting partial RREF bases immediately
upon a nontrivial intersection. We enumerate rows in decreasing pivot
order, with pivot = least nonzero bit. Each subspace occurs once in
the unpruned recursion. No randomization, no assumptions of symmetry.
"""
from itertools import combinations


def shifts(x,s,m):
    mask=(1<<s)-1
    for k in range(m):
        a=s*k
        b=s*((k+1)%m)
        y=((x>>a&mask)<<b)|((x>>b&mask)<<a)
        if y:
            yield y


def append_to_basis(basis,x):
    while x:
        k=x.bit_length()-1
        if not basis[k]:
            basis[k]=x
            return True
        x^=basis[k]
    return False


def search(m,s,n):
    D=m*s
    visited=[0]*(n+1)
    surviving=[0]*(n+1)
    # If a pivot occurs at lane u of block i then for either neighbour
    # j, M_{ij} applied to its row leads at lane u of block j under
    # the order "decreasing block, increasing lane": a possible entry
    # in block i appears only when i<j, hence comes later. Thus rank MT
    # is at least the number of distinct such neighbour positions.
    full=(1<<D)-1
    allowed=set()
    total=eligible=patterns=0
    for pivots in combinations(range(D),n):
        free_entries=sum(D-1-p for p in pivots)-n*(n-1)//2
        total+=1<<free_entries
        bits=sum(1<<p for p in pivots)
        neighbors=(((bits<<s)|(bits>>(D-s))|(bits>>s)|(bits<<(D-s)))&full)
        if neighbors.bit_count()>D-n:
            continue
        eligible+=1<<free_entries
        patterns+=1
        prefix=0
        for p in reversed(pivots):
            prefix|=1<<p
            allowed.add(prefix)
    num=den=1
    for k in range(n):
        num*=(1<<(D-k))-1
        den*=(1<<(n-k))-1
    assert total*den==num
    print('Gaussian count =',total,'after pivot bound =',eligible,'patterns =',patterns)
    cache=[tuple(shifts(x,s,m)) for x in range(1<<D)]

    def extend(rows,ceiling,used,mt,r):
        h=len(rows)+1
        for p in range(ceiling-1,n-h-1,-1):
            pivot=1<<p
            if used|pivot not in allowed:
                continue
            free=full^((2*pivot-1)|used)
            sub=free
            while True:
                visited[h]+=1
                x=pivot|sub
                b=mt.copy()
                nr=r
                for v in cache[x]:
                    if append_to_basis(b,v):
                        nr+=1
                        if nr>D-n:
                            break
                else:
                    test=b.copy()
                    if append_to_basis(test,x) and all(append_to_basis(test,t) for t in rows):
                        surviving[h]+=1
                        new=rows+[x]
                        if h==n:
                            return new
                        result=extend(new,p,used|pivot,b,nr)
                        if result is not None:
                            return result
                if not sub:
                    break
                sub=(sub-1)&free
        return None
    result=extend([],D,0,[0]*D,0)
    return result,visited[1:],surviving[1:]



for m,s in [(i,1) for i in range(5,16,2)]+[(5,2),(7,2),(5,3)]:
    for n in [m//2*s,m//2*s+1]:
        result,visited,surviving=search(m,s,n)
        print(m,s,n,bool(result),sum(visited),sum(surviving))
        assert bool(result)==(n==m//2*s)
```

```text
Gaussian count = 155 after pivot bound = 62 patterns = 5
5 1 2 True 3 2
Gaussian count = 155 after pivot bound = 0 patterns = 0
5 1 3 False 0 0
Gaussian count = 11811 after pivot bound = 1016 patterns = 7
7 1 3 True 7 3
Gaussian count = 11811 after pivot bound = 0 patterns = 0
7 1 4 False 0 0
Gaussian count = 3309747 after pivot bound = 32704 patterns = 9
9 1 4 True 15 4
Gaussian count = 3309747 after pivot bound = 0 patterns = 0
9 1 5 False 0 0
Gaussian count = 3548836819 after pivot bound = 2096128 patterns = 11
11 1 5 True 31 5
Gaussian count = 3548836819 after pivot bound = 0 patterns = 0
11 1 6 False 0 0
Gaussian count = 14877590196755 after pivot bound = 268402688 patterns = 13
13 1 6 True 63 6
Gaussian count = 14877590196755 after pivot bound = 0 patterns = 0
13 1 7 False 0 0
Gaussian count = 246614610741341843 after pivot bound = 68717379584 patterns = 15
15 1 7 True 127 7
Gaussian count = 246614610741341843 after pivot bound = 0 patterns = 0
15 1 8 False 0 0
Gaussian count = 53743987 after pivot bound = 6882744 patterns = 85
5 2 4 True 13 4
Gaussian count = 109221651 after pivot bound = 33792 patterns = 2
5 2 5 False 81 10
Gaussian count = 955841412523283 after pivot bound = 2813516986112 patterns = 259
7 2 6 True 57 6
Gaussian count = 1919209135381395 after pivot bound = 270532608 patterns = 2
7 2 7 False 273 14
Gaussian count = 61291693863308051 after pivot bound = 1261187908031936 patterns = 1805
5 3 6 True 34 6
Gaussian count = 246614610741341843 after pivot bound = 871851753472 patterns = 30
5 3 7 False 117272 2146
```

</details>

<details>
<summary>査読時の別法（核の数え上げと動的計画法）</summary>

[有限計算で支持された予想] 32 元と 16 元で二件の全因子、五角形で二次までの核、さらに二欄で (10.9) の左辺を変形した $2b-f-h$ の最大値を閉路の長さ 21 までの表示した五例で測る。

```python
from itertools import product,combinations
from collections import Counter
# Truncated polynomial arithmetic with t^1 forbidden, t^4 optionally killed.
for kill in [0,1<<4]:
    ring=[i for i in range(64) if not (i & (2 | kill))]
    def times(a,b):
        e=0
        while a:
            bit=a&-a
            e^=b<<(bit.bit_length()-1)
            a^=bit
        return e & (63^kill)
    z=32
    # Enumerate every pair of column and row factors, with all units.
    solutions=sum(times(a,c)==z and times(a,d)==0 and times(b,c)==0 and times(b,d)==z for a,b,c,d in product(ring,repeat=4))
    # Enumerate the lattice and find width via intervals annihilated by m.
    ideals={frozenset([0])}
    for u in ring:
        U={times(u,v) for v in ring}
        ideals|={frozenset(x^y for x in I for y in U) for I in ideals}
    def socle(I):
        return {a for a in ring if all(times(a,v) in I for v in ring if not v&1)}
    widths={I:max((len(socle(J))//len(J)).bit_length()-1 for J in ideals if I<=J) for I in ideals if len(I)<len(ring)}
    print('size,outer solutions,quotients,b(S),min b(S/I) preserving z',len(ring),solutions,len(widths),widths[frozenset([0])],min(b for I,b in widths.items() if z not in I))
    assert bool(solutions)==bool(kill)
    assert min(b for I,b in widths.items() if z not in I)==2
# Compute all kernel sizes simultaneously. Each bit represents one assignment of the blocks.
def kernel_hist(m,a,anti=False):
    edges=[(i,j) for i,j in combinations(range(m),2) if ((j-i in [1,m-1]) != anti)]
    n=m*a
    N=2**(a*a*len(edges))
    one=(1<<N)-1
    coeff=[(one//((1<<(2**i))+1))<<(2**i) for i in range(a*a*len(edges))]
    def masks(i):
        labels=[(j,e) if i==h else (h,e) for e,(h,j) in enumerate(edges) if i in [h,j]]
        table={}
        for v in range(1<<n):
            key=tuple((v>>(j*a)) % (1<<a) for j,_ in [(i,None)]+labels)
            if key not in table:
                good=one
                for r in range(a):
                    rhs=one if v>>(i*a+r)&1 else 0
                    for j,e in labels:
                        for c in range(a):
                            if v>>(j*a+c)&1: rhs^=coeff[e*a*a+r*a+c]
                    good &= one^rhs
                table[key]=good
            yield table[key]
    count=[0]*(n+1)
    for terms in zip(*(masks(i) for i in range(m))):
        yes=one
        for t in terms: yes&=t
        i=0
        while yes:
            yes,count[i]=yes&count[i],yes^count[i]
            i+=1
    assert sum(v.bit_count() for v in count)==N
    hist={n-k:v.bit_count() for k,v in enumerate(count) if v}
    print('kernel',m,a,anti,hist)
    return hist
for m,anti,expected in [(5,0,3),(6,0,3),(7,0,4),(7,1,3),(9,0,5)]:
    assert min(kernel_hist(m,1,anti))==expected
assert kernel_hist(5,2)=={6:1142,7:14430,8:179460,9:541560,10:311984}
# For s=1 over F2, remove indices contributing zero to I. Edge cancellation then forces
# equality of nonzero rank-one matrices on each connected component. Test all active sets.
for m in (5,6,7,9):
    opt=0
    for a in product([0,1],repeat=m):
        sizes=[]
        j=0 if all(a) else a.index(0)
        for s in range(1,m+1):
            if a[(j+s)%m]:
                if (s==1 or not a[(j+s-1)%m]): sizes.append(0)
                sizes[-1]+=1
        opt=max(opt,sum(z%2 for z in sizes))
    assert opt==m//2
    print('outer, s=1',m,opt)
# Verify the combined inequality 2b-f-h <= 2ds directly on all input tuples by DP,
# maximizing scores on paths with fixed initial/final pairs and common intersection.
def bound(m):
    # F2^2 lattice as sets of nonzero vectors encoded by indicator masks.
    sub=[0,1,2,4,7]
    def dim(A):return A.bit_length() and min(2,A.bit_count())
    def score(a,b,c):
        return 2*dim(b)-dim(b&((a|c) if (a|c) in sub else 7))
    D={(a,b,a,b,a&b):0 for a,b in product(sub,repeat=2)}
    for i in range(2,m):
        E={}
        for (a,b,x,y,H),n in D.items():
            for z in sub:
                k=a,b,y,z,H&z
                E[k]=max(E.get(k,-1),n+score(x,y,z))
        D=E
    return max(n+score(x,y,a)+score(y,a,b)-dim(H) for (a,b,x,y,H),n in D.items())
for m in (5,7,9,11,21):
    v=bound(m)
    print('2b-f-h, s=2',m,v)
    assert v==4*(m//2)
```

```text
size,outer solutions,quotients,b(S),min b(S/I) preserving z 32 0 11 2 2
size,outer solutions,quotients,b(S),min b(S/I) preserving z 16 96 6 2 2
kernel 5 1 0 {5: 12, 4: 15, 3: 5}
kernel 6 1 0 {6: 22, 5: 30, 4: 10, 3: 2}
kernel 7 1 0 {7: 44, 6: 49, 5: 28, 4: 7}
kernel 7 1 1 {7: 6976, 6: 6804, 5: 2268, 4: 315, 3: 21}
kernel 9 1 0 {9: 112, 8: 207, 7: 136, 6: 48, 5: 9}
kernel 5 2 False {10: 311984, 9: 541560, 8: 179460, 7: 14430, 6: 1142}
outer, s=1 5 2
outer, s=1 6 3
outer, s=1 7 3
outer, s=1 9 4
2b-f-h, s=2 5 8
2b-f-h, s=2 7 12
2b-f-h, s=2 9 16
2b-f-h, s=2 11 20
2b-f-h, s=2 21 40
```

</details>

### 10.8　第 8 サイクルの判定

[紙上証明済み・査読通過] **部分結果。** 線形な応答のセパレータに関する
§10.2 の下界と §§10.3–6 を残す。査読は `30edf812d` を固定して行った。

| 独立査読 | 中心としての判定 | 部分結果としての判定 |
| --- | --- | --- |
| 厳密性 | Major findings。(10.1) は偽。新しい判定には証明がある | No major findings。32 元の全因子、核の全列挙、(10.9) の別法 |
| 新規性・波及 | Major findings。整数の一素数の桁では Smith 標準形に戻る。積の条件から X1 は出ない | No major findings。全加群による判別と強完全グラフ定理の間の二つの倍率を確認 |
| 工学 | Major findings。分岐を許せば二件一欄不可が五件一欄可になる | No major findings。出力の区別数の表記を修正 |

[反証済み no-go] **三説とも差し戻し。** 幅を全接続先で測り直した後のずれを
分類できたことが前進である。

| 認定条件 | 今回の判定 |
| --- | --- |
| 1　多世界 | (10.1) は 32 元で破れる。部分結果は異なる体・零因子・閉路で検査 |
| 2　一般性 | 未達。線形な応答に依存 |
| 3　実在根拠・壁 | 奇環の厳密値まで証明。本命の未決の壁は残らない |
| 4　新規性 | 測定と実装の差に一つの判定。一般の候補には不足 |
| 5　波及 | n1035 の積に帰結。二領域への帰結はない |
| 6　工学 | 通常の分岐の費用を判定できない |
| 7　査読 | 部分結果のみ通過 |

| GOAL §5 | 判定と引継ぎ |
| --- | --- |
| 1　一般性 | 一般の有限局所環を扱うが任意の非線形な応答を落とす |
| 2　既存未解決課題 | A13 の選択、B の X1・B1、C の修復障害の低減には届かない |
| 3①　交換と並列統合 | 同時に通せる件数と独立に選び直せる範囲が異なる |
| 3②　中間抽象の選択 | 両側の役割の固定は除けたが、表現を変えた後の費用の保証は残る |
| 横断 | 第 6 問の持ち上げとの比較。第 5 問の最適値、第 8 問の退路、G-143 の変更列は未判定 |

[開予想] **残す結果**は接続先ごとの試験と共通実装の差を与える (10.4)–(10.7)。
**退ける説明**は測定する相手を増やすだけで実装が決まるという説。
**次の一問**は、同じ局所規則で全地点に承認と復元手段を配るとき、
個々の点での測定から何を増やせば、任意の分岐を許す共通実装の費用を決められるかである。

</details>

<a id="local-choices"></a>
<details>
<summary>第 9 回　固定系の記録率と承認量の無条件下界</summary>

## 11　記録を配ってから、各部門が独立に選び直す

### 11.1　どこで同じ記録を使うか（第 9 サイクル、検算前）

[開予想] 一つの案に対する変更を選ぶのは複数の部門である。
記録を作る側は全部門の値を同時に見てよい。**同じ記録から読める候補は、
他部門や隣の地点で何を選んでも使える**ことを要求する。ここから先は、
有限な入力に対する条件分岐、引数、相手ごとに異なる値、同じ値の重複登録を全て許す。

| 舞台 | 同じに見える観測 | 観測から落ちるもの |
| --- | --- | --- |
| A　[n1034 §9.9](../../docs/note/n1034_universal_limits_of_observation_and_change.md) | 同じ文字数、一つの窓で可能な全ての回答を保存できる | 移動先で、どの二地点が常に同じ記録を持つか |
| B　[n1033 §7](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md) | 一部門と残りに切った表がどれも非対角関係の反復 | 位置付きの禁止を避ける辞書を全員分同時に作るときの再利用 |
| C　[n1026 Lab 4・5](../../docs/note/n1026_archsig_v0_6_0_technical_debt_first_principles.md) | 同じ公開入出力を与える移行経路 | 旧値を戻す相手、次の変更で一緒に直す場所、追加の管理費 |

[開予想] **一つの仕様。** 有限生成群 $\Gamma$。$X\subset A^\Gamma$ は空でない閉な左移動不変集合。
$A$ は有限。実現 $x\in X$ に対し、有限半径の同じ規則で位置 $v$ から $vg$ の値を読んで
$u=\Phi(x)\in Y\subseteq U^\Gamma$ を得る。$U=\prod_j U_j$ は各部門が所有する Atom の候補の直積。
変更後の Law $Y$ は有限個の有限台の禁止とその左移動で与える。
各 $U_j$ に許された空でない集合の族がある。全ての単点を含む。
各部門は自分の元の値を含む許可集合を受け、**全部門、全地点での独立な再選択**が $Y$ を保つ。
別に指定した旧値 $f_\ell(u(v))$ を各地点で復元してもよい。各読者が読む記録の種類は、
$1,\ldots,k$ の空でない部分集合 $J$ で指定する。読者の間で重なってよい。

[開予想] **局所実装。** $b$ 件の任意の入力 $X^b$ に対して、作成側は各地点に
$k$ 種の文字を一つずつ置く。各読者は指定の種類の文字だけを近くで読み、
各件の許可集合または旧値を出す。作成も読み出しも原点の印のない共通の有限半径の規則であり、
半径は仕様と実装と $b$ に依存できる。第 $i$ 種の文字集合を $S_i$ として、
一地点一件のビット数 $(\log_2|S_i|/b)_i$ の上方閉包を全実装で合わせて閉じたものを
$\mathcal R$ とする。同じ内容を別に渡す引数も、その種類の文字に含める。
固定したプログラムを置く費用や実行時間はこの率と分ける。

[開予想] **有限な試験。** $H\le\Gamma$ とその左移動で不変な入力全体 $X^H\ne\varnothing$ を取る。
$H\backslash\Gamma$ の有限非空部分 $F$ で実際に出る応答を $V_{H,F}=\Phi(X^H)|_F$ とする。
台の像が $F$ に入る Law だけを課す。許可集合と旧値は同じ剰余類で同じだが、
その許可からの選び直しは同じ剰余類に入った別の地点でも独立である。

窓の中では全地点を一つにまとめ、各種類につき一つの記録を置く。読者の種類の指定は変えない。
$V_{H,F}$ 上の分布 $p$ から独立に $n$ 件取る。
記録 $Z_i$ と、読める記録からの決定的な応答を選ぶ。台の上で必ず正しく解く。
このとき
$$
 \begin{aligned}
 \mathcal E(p)&=\overline{\bigcup_{n\ge1}
       \{s\ge0:\ \exists Z,\ H_p(Z_i)\le n s_i\ (\forall i)\}},\\
 \mathcal D(H,F)&=\bigcap_p\mathcal E(p).
 \end{aligned}
$$
$H_p$ はエントロピー。$Z$ は入力ごとに相関した乱数を使ってもよい。
$H$ を固定しても $F$ は任意。空でない有限窓列で各有限 $D\subseteq\Gamma$ に対し
$|FD\setminus F|/|F|\to0$ になるものを使う。有限商では全体の定数列も含める。
各 $p$ は一つの窓の実現の分布であり、全部門に共通である。

[開予想] **三つの予測。**

1. 各地点だけでなく、同じ役目を持つ地点を群の正規部分群でまとめて、全ての窓列を測れば十分。
2. **全ての部分群**で次が成り立つ。$\mathbf1$ は全て 1 のベクトル。
   $$
     r\in\mathcal R\quad\Longleftrightarrow\quad
       \forall H,\ \forall(F_m),\ \forall\epsilon>0,\quad
       |F_m|(r+\epsilon\mathbf1)\in\mathcal D(H,F_m)
       \quad\text{が十分大きな全ての }m\text{ で成立}.                 \tag{11.1}
   $$
   ここでは $\Gamma$ は有限生成な従順群とする。有限集合に対する相対的な増加がいくらでも小さい
   有限集合を群の中で取れるという条件である。
3. 窓でまとめられても、同じ剰余類を全地点で同じ仕方で選べないときは共有できない。
   二地点を区別する観測があれば、各地点で全候補を個別に扱う費用が要る。

[開予想] **最初の判別。** 整数 Heisenberg 群を 2 で還元した 8 元群 $P$ で、
中心にない位数 2 の元が生成する部分群を $K$ とし、$P$ は左から $P/K$ に作用する。
商写像を $\pi$ とし、$x(v)=(\pi(v)^{-1}i,a)$ と置く。$i\in P/K,\ 1\le a\le4$。
一種類で元の値を正確に戻す。第一説なら $1/2$、第二説なら $3/4$、第三説なら 4 ビット。
一つの実装に最初の二つの間の率で済むものがあるか、全入力で $3/4$ に近づくかで分ける。
同じ 16 個の候補を正則作用の 8 点と二つの値で作り直して比較する。

[開予想] **独立な判別。** 位数 3 の加法で $u_1+u_2+u_3=0$。
単一地点で部門 $i$ が自分の記録だけを読む場合と、三角形の両隣の辺の記録を読む場合を比べる。
各許可は単点を強制される。各読者の値を別に数えると共通率はどちらも $\log_2 3$。
(11.1) では辺の共通率は $\frac23\log_2 3$。読者が重なっても一分布から同時に作れるかを試す。
さらに整数の積の表、非可換な積、端をまたぐ禁止、同じ剰余類に落ちる複数の地点で試す。

### 11.2　三角形で何を測るか（検算前）

[開予想] (11.1) の一地点で、各部門は自分の文字だけを読む。各許可は任意の非空部分集合とする。
一件で許された関係を $R$ とすると、$n$ 件分の一部門の許可を $n$ 個の集合の直積にしてよい。
[n1033 §7.1](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md)
の任意の辞書項を各座標への射影の直積に広げても、各件での安全性が保たれるからである。
各部門の記録をその項自体にできる。ここでは変更前の復元は要求しない。

[開予想] 一つの窓で実現の分布を選ぶと、三つの値 $X_i$ と、対応する許可の記録 $Z_i$ の間に
三つの条件付き分布ができる。一つの記録を他の二つに突き合わせたとき、
自分の値のどの方向が分かりやすくなったかも測る。記録同士だけを残した §6.5 の形式的な分布ではこの測定ができない。

[開予想] **新しい予測。** 有限非自明群 $G$ の非自明な複素既約表現の最小次元を $D$、
$n$ 件の各列で $x_1 x_2 x_3\ne1$ を満たす組の上の一様分布を使う。
$A=n\log_2 D,\ L=-n\log_2(1-1/|G|)$ と書く。必ず安全な許可を選ぶ任意の共同記録について
$$
                       \sum_i H(Z_i)\ \ge\ \frac{11A-8L}{7} .              \tag{11.2}
$$
$n$ に応じた重複は無制限。既知の二部門の試験だけなら $\frac32(A-L)$、
(7.1) が与えようとした値は $2A$ に損失を加味したもの。
$\mathrm{SL}_2(\mathbb F_q)$、偶標数での [X1](evidence/G-144-cycles-01-06.md#reach) では $\log_2 q$ 単位で
$3/2,\ 11/7,\ 2$ を区別する。
三つの二部門記録が全て独立で $H(Z_i)=(A-L)/2$ のとき、
三つを同時に作る条件を突き合わせる。二部門の全ての下界が通るという説明ならこれを許す。
(11.2) は $A>L$ ならこれを許さない。三者間の相関だけがある場合も含め、
条件付き分布の行列を用いた不等式で判別する。
群の試験が何も返さない場合は (11.1) 自体が何を返すかを別に試す。

### 11.3　群の外で何を検査するか（検算前）

[開予想] (11.2) の候補を一つの窓での一般の Law に上げる。
部門ごとの有限な文字、禁止を除いた関係 $R$、$R$ 上の任意の分布 $p$ を固定する。
$X=(X_1,X_2,X_3)$ はこの分布に従う。$p_i$ は各周辺分布、
$L=\sum_i H(X_i)-H(X)$。各部門が自分の記録 $Z_i$ だけから自分の許可を出す。
任意の共同分布でよく、実際に出る三つの許可の積は $R$ に含まれ、各 $X_i$ を許すものとする。

[開予想] 各文字 $x$ に有限の複素行列 $W_i(x)$ を置く。行列の大きさは部門で揃え、巡回積で跡が取れるものとする。
行列を一列に並べたものを $w_i$ と書く。以下の二つを直接検査する。
$$
 \mathbb E_{p_i} w_i w_i^*\preceq I,\qquad
 \operatorname{tr}(W_1(x_1)W_2(x_2)W_3(x_3))=\lambda>0
                              \quad ((x_1,x_2,x_3)\in R).                    \tag{11.3}
$$
全ての点を使う二番目の試験は $p$ の台だけで済ませられない。
$A=2\log_2\lambda$。$R$ と $p$ だけからこの試験の上限を定められる。
行列の積は三つの許可の突き合わせを測る側が使う。実装にこの計算を要求しない。

[開予想] **予測。** $S=\sum_i H(Z_i),\ J=H(Z_1,Z_2,Z_3)$、
$B=\sum_i I(X_i;Z_i),\ K=\sum_{i<j} I(Z_i;Z_j)$ として
$$
 A\le S-J+\tfrac12 B,\qquad A\le\tfrac56 B+\tfrac13 K .                      \tag{11.4}
$$
同じ測定から (11.2) が従うと予測する。
$R$ が等号 $x_1=x_2=x_3$、$m$ 値一様のとき、
各行列に $\sqrt m$ 倍の対角行列単位を使うと $A=3\log_2 m$、$L=2\log_2 m$。
三部門の全記録が同一で相関するとき、第一式の右辺は $\frac72\log_2 m$ である。
相関を捨てて $B/2$ だけで足りるとする強化はこの例で破れる。
判別には、ほかに三値の積、非単射な整数の多項式、行の追加で記録量が増える例、
許可に重複のある例を使う。定数値の試験と一緒に、どの項が消えるかを調べる。

### 11.4　許可を重複させたまま測る二つの不等式

[紙上証明済み・査読通過] **(11.4) の紙上導出。** 第一式で三つの記録の相関を、第二式で
二つずつの相関を測る。各記録を、出たときにあり得る値の条件付き分布へ移す。
別々の記録から独立に値を引き直せることをここで使う。
以下 $\log=\log_2$、$d_i=I(X_i;Z_i)$、$k_{ij}=I(Z_i;Z_j)$。
$\|\cdot\|_2$ は Hilbert–Schmidt ノルム、$\|\cdot\|_{\rm op}$ は作用素ノルム。

[紙上証明済み・査読通過] **反復して文字ごとのばらつきをなくす。**
与えた共同分布を $m$ 回独立に反復する。合同の経験分布が
元の分布の各確率から $m^{-1/4}$ 以内の列を取る（零確率のものは出さない）。
大数の法則の分散評価からこの範囲の確率は $1-o(1)$ で、型の数は多項式以下。
範囲内で最大確率の一つの型になる事象を $E$ とすれば確率は多項式の逆数以上である。
以下 $Q$ はその型に条件付けた分布。
$W_i^{\otimes m}(x)$ は各文字に対応する行列のテンソル積。
$$
 F_i(z)=\mathbb E_Q[W_i^{\otimes m}(X_i^m)\mid Z_i^m=z],\qquad
 M_i=\mathbb E_{Q_i}\operatorname{vec}(F_i)\operatorname{vec}(F_i)^* ,
$$
$Q_i$ は $Z_i^m$ の $Q$ での分布である。許可の積の条件から、$Q$ で出る全ての記録について
$$
               |\operatorname{tr}(F_1 F_2 F_3)|^2=2^{mA}.                 \tag{11.5}
$$
これは記録に条件付けた $X$ の三成分が独立だと仮定する操作を含まない。
(11.3) の半正定値順序はテンソル積で保たれ、条件付き平均と $E$ への制限で
$\|M_i\|_{\rm op}\le1/\Pr(E)$。

[紙上証明済み・査読通過] 使う指数評価は
$$
 \operatorname{tr} M_i\le2^{m(d_i+o(1))},\quad
 \frac{Q_Z}{\prod_i Q_i}\le2^{m(S-J+o(1))},\qquad
 \frac{Q_{ij}}{Q_i Q_j}\le2^{m(k_{ij}+o(1))}.                          \tag{11.6}
$$
後二式は各台上である。本数方向の置換で不変なのでどの周辺でも一つの型上で一様であり、
後二式は多項係数の対数から従う。$\|M_i\|_{\rm op}$ は $2^{o(m)}$ である。
第一式では、$z$ に条件付けた $X_i^m$ は条件付き型で一様なので、
$p_i^{\otimes m}$ に対する確率比が $2^{m(d_i+o(1))}$ 以下。
(11.3) のテンソル積より、任意の単位ベクトルと $\operatorname{vec}(F_i(z))$ の内積の絶対値は
この確率密度の $L^2$ ノルム以下である。二乗して第一式を得る。

[紙上証明済み・査読通過] **三部門の相関。** 独立な $Q_i$ の下で (11.5) の左辺を平均すると、
$M_i$ の行と列の対を組み替えた行列の巡回積の跡になる。
実際、元の行添字二つを行に、列添字二つを列に集めれば二本分の縮約そのものになる。
組み替えは二乗和を変えない。跡の絶対値は三つの二乗和ノルムの積以下。
$\|M_i\|_2^2\le\|M_i\|_{\rm op}\operatorname{tr} M_i$ を使えば
$$
            2^{mA}\le 2^{m(S-J+o(1))}\prod_i\|M_i\|_2
                       \le 2^{m(S-J+B/2+o(1))}.
$$
$m$ を増やすと第一式が出る。

[紙上証明済み・査読通過] **二部門ずつの相関。** ここが全記録のエントロピーだけを使う方法との違いである。
独立反証から得た短い導出を使う。
$R_i=\mathbb E_{Q_i} F_i^* F_i$ の固有ベクトルを固有値の降順に並べる。
第 $l_i$ 番から第 $2l_i-1$ 番までの射影を $P_i$ とする。
$l_i$ は 2 の冪で最後の区間だけ短くする。区分数は元の列数の $m$ 乗の対数の定数倍以下
（列数 1 のときは一区分）。$V_i=P_{i-1} F_i P_i$、$D_i=2^{md_i}$ とすると
$$
 \begin{aligned}
 \|V_i(z)\|_2^2&\le 2^{o(m)}D_i,\\
 \|\mathbb E V_i^* V_i\|_{\rm op}&\le 2^{o(m)}D_i/l_i,\qquad
 \mathbb E\|V_i\|_2^2\le2^{o(m)}\min(D_i,l_{i-1}l_i).                     \tag{11.7}
 \end{aligned}
$$
第一の評価は (11.6) の導出で各 $z$ に対して示した。
第二の評価は $\operatorname{tr}R_i$ を $l_i$ で割り、第三の評価では
ベクトル化した行列の二次モーメント $M_i$ を高々 $l_{i-1}l_i$ 次元の空間へ圧縮した。

[紙上証明済み・査読通過] $i,j,k$ を巡回順として、一組の区分ごとに
$$
 \begin{aligned}
 \mathbb E_{Q_Z}|\operatorname{tr}(V_iV_jV_k)|^2
 &\le2^{m k_{ij}+o(m)}D_k\,\mathbb E_{Q_i Q_j}\|V_iV_j\|_2^2\\
 &\le2^{m k_{ij}+o(m)}D_k (D_i/l_i)\min(D_j,l_i l_j).
 \end{aligned}
$$
最初に $V_k$ を点ごとの二乗和ノルムで外し、(11.6) で二者を独立分布に移した。
残りの平均は $(\mathbb E V_i^*V_i)(\mathbb E V_jV_j^*)$ の跡である。
三通りの右辺の幾何平均を取り $\min(D_j,l_i l_j)\le\sqrt{D_j l_i l_j}$ を用いると、
$l_i$ が全て消え、$2^{mK/3+o(m)}\prod_i D_i^{5/6}$ が残る。
(11.5) の跡は各結合に $\sum_{P_i}P_i=I$ を入れればこれら多項式個の跡の和である。
二乗和の三角不等式で合わせても $2^{o(m)}$ 倍の差なので第二式が従う。

[紙上証明済み・査読通過] **記録総量への帰結。** $B\le J+L$ は
$\sum_i H(X_i\mid Z_i)\ge H(X\mid Z)$ から従う。また二部門の記録を固定すると、
両許可と残る部門の取り得る値の直積が $R$ に入る。
(11.3) で、各文字をその部分集合に条件付けた $p_i$ に従い独立に平均すれば、
各行列の二乗和ノルムの二乗が各部分集合の確率の逆数以下。
従って直積の $\prod p_i$ による確率は $2^{-A}$ 以下。
この直積に載る条件付き入力の $\prod p_i$ からの相対エントロピーを平均すれば
$A\le I(X;Z_i,Z_j)+L\le H(Z_i,Z_j)+L$ となる。以上より
$$
             B\le 2(S+L-A),\qquad K\le 2S-3(A-L).
$$
第一の評価に (11.4) の第一式を使った。第二式に両者を代入すると
$$
                     \boxed{7S+8L\ge11A}.                              \tag{11.8}
$$

[紙上証明済み・査読通過] **X1 への直接の適用。** 一件で
$W_i(g)=\bigoplus_{\rho\ne1}(D/d_\rho)^{1/6}\sqrt{d_\rho}\rho(g)$
とし、一つの部門で全体の符号を反転する。$\rho$ はユニタリ既約表現を同型ごとに一つ、
$d_\rho$ はその次元。各周辺は一様で、行列係数の直交関係から (11.3) の最初の条件を満たす。
積の跡は $-\sqrt D\sum_{\rho\ne1}d_\rho\chi_\rho(x_1x_2x_3)$ で、正則指標により
許可組では $\sqrt D$。$n$ 件のテンソル積を取れば $A=n\log D$ で
$L=-n\log(1-1/|G|)$。これで (11.2) が出る。
$G=\mathrm{SL}_2(\mathbb F_q)$ の偶標数では [n1033 §7.4](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md)
により $D\ge q-1$。$H(Z_i)\le\log M_i$ なので、同じ X1 の順に極限を取って
**総和 $11/7$、共通率 $11/21$** が下界となる。構成値 $2,\ 2/3$ との差は残る。
重複数の二次モーメントの仮定も、追加の集計先も使っていない。

### 11.5　一分布ごとの試験を最悪入力の記録に直す

[紙上証明済み・査読通過] **有限窓の等式。** どの有限窓でも $\mathcal D(H,F)$ は、
全入力で成功する決定的な記録の文字数の対数を件数で割ったベクトルの、閉じた上方領域である。
従って凸でもある。連結して件数を混ぜればよい。
一方向はエントロピーが対数文字数以下であることから従う。

[紙上証明済み・査読通過] **逆向き。** $V=V_{H,F}$、$s\in\mathcal D(H,F)$、$\delta>0$ とする。
任意の $p$ である長さ $n$ の条件付き分布と決定規則を選び、記録ごとに $H(Z_i)/n<s_i+\delta$ とできる。
台外では印を付けた別の文字で真の応答を各記録に丸ごと渡す。これで同じ規則を近くの分布にも使える。
エントロピーの連続性から、$p$ の近傍で、$n$ 件の入力分布がその独立積に十分近ければ、
さらに記録の頻度に十分小さな誤差があっても、上界 $s_i+2\delta$ を保つ。
分布の単体のコンパクト性から有限個の選択で足りる。

[紙上証明済み・査読通過] これらの $n$ の共通倍数 $b$ を十分大きく取る。
任意の $b$ 件の入力列について、その型 $q$ に合う選択を用いる。
一様な順列を施して $n$ 件ずつに分けると、組の経験分布が $q^{\otimes n}$ に一様に近い確率は 1 に近づく。
実際、一組と二組の位置抽出は復元抽出と $O(n^2/b)$ の確率の違いで結合でき、各頻度の分散は $O_n(1/b)$。
さらに各組で独立に記録を抽出すればその頻度も所要の範囲に入る。
従って良い記録が存在する順列の割合は少なくとも半分である。
$|V|^b$ 列全てに使える順列のリストは独立抽出と和集合評価で $O(b)$ 個で足りる。
各種類に選択番号と順列番号を付け、存在する記録列を一つ選んで送る。
記録列は型の個数を除き高々 $2^{b(s_i+2\delta)}$ 個。
どの読者も使った順列と自分の読める記録を知るだけでよい。
共有乱数や、読めない部門の記録をまとめる追加の文字は要らない。

[紙上証明済み・査読通過] **局所実装への下界。** $X^H$ への制限で記録も $H$ 固定である。
各応答について実現を一つ取っておき、読み出しに使う有限近傍 $D$ の分だけ $F$ を広げる。
一件当たり $|FD|\log|S_i|/b$ で全ての窓の試験を解ける。
従って (11.1) の右辺が必要である。$H$ ごとの収束速度の違いはこの向きには影響しない。
次の二節では右辺から一つの実装を作る。

### 11.6　部分群が動いても窓の大きさをそろえる

[紙上証明済み・査読通過] $D$ は単位元を含む有限対称集合。
$\partial_D F=\{v\in F:vD\not\subseteq F\}$。
各禁止の台の二点 $s,t$ について $s^{-1}t$ を全て集めた集合に単位元を加えて $E$ とする。
$\partial_E F$ で真の応答を全記録に追加し、全ての許可を単点にできる。
実際に現れる応答 $U_{\rm obs}=\{\Phi(x)(1):x\in X\}$ は、有限集合 $A$ 上の
有限半径の規則で決まるので有限である。左移動不変性によりどの地点でも同じ集合で足りる。
この集合内の番号を使えば、一地点一件につき各記録に
$c=\max(1,\lceil\log_2|U_{\rm obs}|\rceil)$ ビット以下を足せばよい。
複数の部分にまたがる禁止に現れる地点は全てこうして固定される。
同じ部分内でも許可を縮めることは安全性を保つ。
以下の貼り合わせでは、全部分に共通の本数を取り、必要なら各符号を反復する。

[紙上証明済み・査読通過] **有限直径の分割。** 任意の有限な $D$ と $\eta>0$ に対し、
左からの $d\in D$ による移動で $|dL\mathbin\triangle L|\le\eta |L|$ となる有限非空集合 $L\subset\Gamma$ を取る。
任意の商で各地点 $v$ の候補を
$$
        C_v=\{(u,j):\ 1\le j\le |\{l\in L:vl=u\}|\}
$$
とする。この番号は重なった回数まで振る。従って全商で $|C_v|=|L|$ かつ
$|C_v\mathbin\triangle C_{vd}|\le\eta|L|$ である。
候補に独立同分布の連続な優先度を付け、最小の候補を共有する地点を同じ区画に入れる。
$v$ の区画は $vLL^{-1}$ に含まれ、$vd$ が外に出る確率は高々 $\eta$。
これは二つの候補の和集合で先頭が対称差に入る確率である。
各点が自分の区画の $\partial_D$ に入る確率は $|D|\eta$ 以下となる。

[紙上証明済み・査読通過] **一様性。** (11.1) の右辺から、任意の $\delta>0$ に対し共通の $D\supseteq E,\ \xi>0$ が存在して
$$
 \frac{|\partial_D F|}{|F|}\le\xi
 \quad\Longrightarrow\quad |F|(r+\delta\mathbf1)\in\mathcal D(H,F)
               \quad\text{が全ての }H,F\text{ で成立}.                        \tag{11.9}
$$
ここで以後も $X^H\ne\varnothing$ を要する。
固定した $H$ なら $D_m\uparrow\Gamma,\ \xi_m=1/m$ を使って従う。
否定すれば、反例となる窓を各 $m$ で選んだ列が (11.1) の窓列になる。

[紙上証明済み・査読通過] **導出。** 一様性が偽なら、同様に $H_j$ を動かして悪い窓 $F_j$ の列を取れる。
$F_j$ の一様な点 $H_js$ で見た部分群 $s^{-1}H_j s$ の分布を考える。
ここで $H_js$ から $H_jsg$ への移動が、新しい商では単位元から $g$ への移動になる。
入力も $x(s\,\cdot)$ に替えればよい。
部分群を $\{0,1\}^\Gamma$ 内の所属表として見る。群公理と $X^H\ne\varnothing$ は閉条件である。
部分列で分布を弱収束させ、その極限を $\mu$ とする。

[紙上証明済み・査読通過] 有限個のずれで書ける一つの窓について、所定の費用で足りるという条件は開である。
実際、窓内の同一視もどの禁止を検査するかも有限個の所属で決まり、
実現する応答は近くの部分群では増えない。増えれば $X$ のコンパクト性で極限にも出る。
大きな表の符号はどの部分表にも使える。このため、各 $m$ で全ての
$\partial_{D_m}$ の割合が $1/m$ 以下の窓に費用 $r+\delta\mathbf1/3$ が通用するという条件は
可算個の開閉条件および開条件からなり可測である。
固定部分群での結論から、任意に小さい $\zeta>0$ に対して、
この条件の $\mu$ による確率を $1-\zeta$ 以上にする一つの $m$ を取れる。

[紙上証明済み・査読通過] この $m$ について先の分割を $\eta |D_m|<\zeta/m$ となるように取る。
先の全窓の条件を、今度は単位元の像を含み $LL^{-1}$ の像内に収まる窓だけに限る。
これは有限個の開条件であり、従って十分大きい $j$ でも $F_j$ の少なくとも $1-2\zeta$ の割合の根で成り立つ。
$F_j$ 上に分割を制限すると、各区画の $\partial_{D_m}$ の大きさの和の期待値は
$\zeta|F_j|/m+|\partial_{D_m}F_j|$ 以下。
よってその和が $2\zeta|F_j|/m$ 以下の分割がある。
割合が $1/m$ より大きい区画にいる地点は全部で $2\zeta |F_j|$ 以下。
他の区画は一つでも先の開条件を満たす根があれば、その根で見た窓として符号を使える。
使えない地点は全体の $4\zeta$ 以下で、真の値を直接送れる。
端を含めて加わる一地点当たりの費用は $6c\zeta$ 以下。
$\zeta$ を初めから十分小さくすると悪い窓であったことに反する。
この議論は $H$ が正規であることも、共役の個数が有限であることも使わない。

### 11.7　一つの局所実装にそろえる

[紙上証明済み・査読通過] **端に多く書く。** $\delta>0$ に対し (11.9) で $D$ と $0<\xi\le1$ を選ぶ。
$c(1+1/\xi)|D|\eta<\delta$ となるように $\eta$ を取り $L$ を固定する。
まず真の商上で上の分割が与えられたとする。

- $\partial_D$ の割合が $\xi$ 以下の区画は、§11.5 で真の応答の表を
  一地点一件 $r_i+2\delta$ 以内で記録する。区画の文字をほぼ等分して置き、
  $\partial_D$ の各点にはさらに自分の真の応答を置き、そこでの許可を単点にする。
- 割合が $\xi$ を超える区画は、全員分の真の応答を **その区画の $\partial_D$ の地点だけ** にほぼ等分して置く。
  一件当たり各点 $c/\xi$ ビット以下に丸め誤差を足せばよい。この区画は全地点で単点を返す。

[紙上証明済み・査読通過] 全分片に届き、どの読者にも少なくとも一種類の記録があるので読み戻せる。
端の多い区画に属する確率は、ある地点では大きいかもしれない。しかし追加費用を払うのは
**その地点自身が端に入ったときだけ** であり、各地点の追加の期待値は $\delta$ 以下である。

[紙上証明済み・査読通過] **有限範囲での実装。** 必要な近さの範囲で異なる地点に異なる色を付ける。
候補の比較には（色、番号）の全順序を等しく使う。各 $v,vd$ の比較は先の確率と同じ。
区画内の順は色順にする。各点から自分の区画の候補を $LL^{-1}$ でたどり、
各候補の選択先をさらに $L$ だけたどって決められる。
区画の中で課す禁止は、台の一点から他の点へのずれ $E$ で調べられる。
必要な表は **実際の全 $b$ 件で区画に現れた応答の集合** と区画内の禁止だけから選ぶ。
真の固定系の表の一部で足りるからである。
区画の大きさは $|LL^{-1}|$ 以下なので、表も規則も有限通り。
費用内で解ける表ごとに一つの符号を決め、長さの共通倍数を使う。
どれにも当たらない場合は暫定的に空の報告を出す。

[紙上証明済み・査読通過] **商を知らずに同じ計算をする。**
各位置には、色で区別した位置への相対的な道筋、表の番号、分片の配置などの
有限な指示を置く。同じ色の位置には同じ分片を置く。
各種類に読み出しに必要な指示を付ける。読み手は区画内から分片を各一個ずつ集める。
複数の道筋があれば決めた順序で一つ使う。
仮に入力の近くで同じ色を同じ位置として計算してから、
各点での許可、旧値、禁止の試験に要る近隣の復元までを実行する。
調べるずれは有限である。例えば $D\cup L\cup L^{-1}$ の 30 回までの積を集めれば、
禁止の台を一点からたどり、各点の読み出し、各分片の作成、同一区画・端・禁止の照合までを含む。
この有限範囲を $B_0$ とし、単位元を含める。
この中での色の一致と応答の値が一つの真の商と整合する限り、各報告で同じ順番・同じ表が使われる。
道筋が異なっても真の商で同じ位置なら同じ計算結果が得られる。
この部分に群上での原点や代表の一意な選択は要らない。

[紙上証明済み・査読通過] **同一視の補題。** 各件の入力窓を有限個の色に縮め、その色で位置を区別する。
原点を任意の点に移して考える。$B_0$ 上の各同値関係について
$$
                         H=\langle h g^{-1}:g\sim h\rangle
$$
を作る。$H$ の左作用による軌道が $Hg=Hh$ を満たす $g,h\in B_0$ の各対に対し、
$hg^{-1}\in H$ だから、これを生成元とその逆元で表す式を一つ用意する。
表示は存在だけでよく、群の語の問題を解く手続きは必要としない。
$g$ から左に順にこれらの生成元を掛ける道を取る。
各段階は $a\sim a'$ から $at\sim a't$ を推論する形である。
$t$ を群の固定した生成系でつづり、右から一字ずつ進む点を全て含め、
全ての関係に共通な有限の大きい球 $B_1\supseteq B_0$ を取る。

[紙上証明済み・査読通過] $B_0$ 上で $g\sim h$ のとき全入力で
$x(gt)=x(ht)$ が十分大きい固定半径内の $t$ で成立すれば、
各件の $B_0$ での応答は $\Phi(X^H)$ から来る。
そうでなければ、一つの関係と応答を固定してこの半径をいくらでも増やせる。
一件を取って極限に移れば全生成元での一致と元の応答が残り矛盾。
関係も応答も有限個なので最初の半径は件数に依存しない。

[紙上証明済み・査読通過] 色 $C_0$ はこの半径での全 $b$ 件の入力模様。段 $j\ge1$ では
前段の自分と生成系の隣の色を、方向ごとに並べた列を作る。
$B_1^{-1}B_1$ のずれにある二点で列が違うなら別の色になるように、
最大近隣数に 1 を足した固定個数の色で塗って $C_j$ とする。
例えば列の辞書順に、近くで先に使われた色を避けて最小の色を振る。
同じ列の点は同時に処理できる。段ごとに列の種類は有限であり有限半径で終わる。
この実装では最初の段の半径が非常に大きくなり得る。

[紙上証明済み・査読通過] 根の $B_1$ 内で色の一致は段が増えると細かくなる。
一致関係が前段から変わるのは高々 $|B_1|-1$ 段。
変わらなかった段では、二点の色が一致すれば、生成系の同じ字で進んだ先も、
双方が球内に留まる限り同じ色である。前段での一致をこの段に戻せるからである。
従って先の有限の道の推論が全て使え、$B_0$ 内の $g,h$ が同じ色を持つことと $Hg=Hh$ が同値になる。
かつ $C_0$ での一致から全件の応答がこの $H$ で実現できる。
これで根を動かすたびに $H$ が変わっても、必要な計算だけは一つの商の中で行われる。

[紙上証明済み・査読通過] **全ての点での成功。** $1$ から $N$ までの各段と、各（色、番号）の全順序に
$b$ 件を等分する。色の計算はいつも全件で行う。
各点ごとに、安定しなかった段の割合は $|B_1|/N$ 以下。
暫定報告には各点一件当たり $r_i+2\delta+c(1+1/\xi)$ と丸め分だけの制限を設け、
収まらないときや指示の不整合のときは仮の既定値を返す。
作成側が復元まで模擬し、次の操作を行う。

1. 許可の形式、真の値の包含、旧値の復元で一つでも失敗した点に印を付ける。
2. ある禁止に当たり得る許可の組があれば、その台の全点にも印を付ける。
   暫定値の形式が不正なときは仮に真の単点を使って調べる。
3. 印を付けた点は、その組の件数分の真の値を各記録に追加して、そこでだけ全ての答えを単点と旧値で上書きする。
   暫定報告自体は他の点からも読めるように残す。

[紙上証明済み・査読通過] 1 で許可が元の値を欠く点は、2 の試験でも単点を仮に使う。
従って 2 で通る台では選択肢が減るだけであり、通らなかった台は全点が真の値になる。
安定段の根を含む全試験は商の中で正しく終わり、根はどの順序でも上書き不要。
安定段での平均費用は $r_i+3\delta$ と丸め分以下。
不安定段の分は定数に $|B_1|/N$ を掛けたもの以下なので $N$ を大きくすれば $\delta$ 以下。
先に $\delta,D,\xi,L,B_1,N$ と全順序の個数を固定し、その後で各組の件数を必要な共通倍数に取って増やす。
指示、印、長さ、丸めの費用は有限で、一件当たり任意に小さくなる。
各点でこの上限まで詰めて固定長の一文字にすればよい。これで (11.1) の逆向きが従う。

### 11.8　どの部分群の試験が要るか（追加検算前）

[開予想] (11.9) の背理法の極限にはさらに性質がある。
$H$ を $s^{-1}Hs$ に替えると根を変えたことになる。窓で一様に取った根を
右から固定の $g$ で動かしても、その分布の変化は窓列に沿って消える。
従って極限の $\mu$ は部分群の共役で不変な確率測度である。

[開予想] **強化の予測。**

- 全ての共役不変な確率測度について、ほとんど全ての $H$ で (11.1) の右辺を課せば十分。
  とくに部分群が可算個なら共役が有限個の $H$ に限ってよい。
- 有限生成で交換子が全て中心に入る群では、$H$ ごとの試験値は $H$ の所属表で上半連続。
  従順性だけではこの連続性は破れる。
- さらに正規なものだけ、または有限指数のものだけで足りるという予測と比べる。
  §11.1 の 8 元商以外に、ランプ点灯群で、動く窓と元の根とで異なる予測を出す。
  ある区間の偶数位置のランプだけを同一視する。区間を無限遠へ移動すると
  元の根での極限は自明な部分群であり、点灯を反転した対で一ビットを共用する費用は $1/2$。
  窓内で根を選び直すと $3/4$。片側の半直線全てで同一視した場合にもこの差があるかを見る。

### 11.9　固定した群と動かした根

[紙上証明済み・査読通過] **試験対象の削減。** 上の第一の予測は (11.9) の証明から従う。
必要な固定群ごとの結論を使ったのは、極限 $\mu$ に対して、ある一つの $m$ の条件が
大きな確率で成り立つときだけである。よって $X^H\ne\varnothing$ の部分群上の
全ての共役不変確率測度について、それぞれほとんど至る所で成り立てば足りる。
可測性は §11.6 の可算個の条件による。
部分群が可算個なら、無限個の共役を持つ各点の質量は零だから、有限個の共役を持つ点だけでよい。

[紙上証明済み・査読通過] **上半連続性。** $w_i\ge0,\ \sum w_i=1$ とし、
$$
 q(H,F;w)=\inf_{s\in\mathcal D(H,F)}\frac{w\cdot s}{|F|},\qquad
 p_H(w)=\sup_{(F_m)}\limsup_m q(H,F_m;w).
$$
(11.1) の右辺は全ての $H,w$ で $w\cdot r\ge p_H(w)$ と同値。
実際、ある窓列で正の余裕を足しても通らないなら、閉凸な上方領域から各回分離し、
分離する非負の価格に収束部分列を取ればよい。価格についての等連続性は次のように確保する。
どの窓の記録も一件当たり $c|F|$ より大きな一種類は、窓の真の値へ置き換えられる。
その種類を読む者は自分の許可を単点にして旧値も手元で読める。
他の読者の許可と元から両立するので全員分の値を使用してよい。
従って価格の $\ell^1$ 距離に対して $c$ が共通の Lipschitz 定数となる。

[紙上証明済み・査読通過] $\Gamma$ の交換子が中心に入るとする。交換子群は有限生成系の二元ずつの
交換子で生成される有限生成アーベル群。アーベル化も有限生成なので、
各部分群は両方における交わりと像の生成元を持ち上げて有限生成。従って部分群は可算個。
$H_j\to H$ なら十分大きい $j$ で $H\subseteq H_j$ である。
$X^{H_j}\ne\varnothing$ として、$H_j\backslash\Gamma$ 上の窓を動かし、
各有限集合に対して相対的な増加が零へ行く列 $F_j$ を考える。
次の比較を示す。
$$
                 \limsup_j q(H_j,F_j;w)\le p_H(w).                      \tag{11.10}
$$

[紙上証明済み・査読通過] **商の間で位置を戻す。** 固定した有限の近傍について、$F_j$ で
割合 $1-o(1)$ の点では $H\backslash\Gamma\to H_j\backslash\Gamma$ で
新たな同一視が起きない。二点の差を $g$ とし
$sgs^{-1}\in H_j$ だが $sgs^{-1}\notin H$ となる点 $H_js$ を調べる。
$C_g=\{tgt^{-1}g^{-1}:t\in\Gamma\}$ は中心の部分群である。
$C_g/(C_g\cap H)$ が有限なら、全ての共役について所属はやがて一致する。
実際、有限個の代表だけを比べればよい。
無限なら、任意の $l$ に対し $t_1,\ldots,t_l$ で共役した $g$ が
$C_g\cap H$ を法として全て異なるように選べる。
相違を与える有限個の中心元は十分大きい $j$ で $H_j$ にも入らない。
このとき各 $H_js$ に対して $H_jst_i$ で $g$ が固定されるのは高々一つである。
二つあれば相違を与える中心元が $H_j$ に入る。
各 $t_i$ は窓の一様分布を $o(1)$ しか変えないので、固定される割合の上極限は $1/l$ 以下。
この議論では代表 $s$ の選び方で悪い点が増えることもない。

[紙上証明済み・査読通過] $p_H(w)+\epsilon$ が上限となる $D,\xi$ を固定 $H$ に対し §11.6 と同様に取り、
同節の分割で $F_j$ を切る。$LL^{-1}D$ 上で新しい同一視のない根を持つ区画は
一つずつ $H\backslash\Gamma$ に持ち上げられ、$D$ での端も内部の禁止も同じ。
$X^{H_j}\subseteq X^H$ だから応答は増えず、端の割合の小さい区画にこの上限が使える。
大きな割合の区画と端の追加費は §11.6 と同様に任意に小さく、
新たな同一視しかない区画も全体の $o(1)$。これで (11.10) が出る。
各 $j$ で $p_{H_j}(w)-1/j$ 以上かつ第 $j$ 段までの相対増加が $1/j$ 以下の窓を取れば上半連続性が従う。
価格が同時に動いても先の等連続性でよい。

[紙上証明済み・査読通過] **n1034 §9.9 への代入。** 整数 Heisenberg 群では
$(a,b,c)(x,y,z)=(a+x,b+y,c+z+ay)$。
$|a|,|b|\le m,\ |c|\le m^2$ の箱で従順性が分かり、交換子は中央の第三座標に入る。
n1034 の公開承認一つに全部門をまとめ、各復元者は公開と各自の専用の二種類を読むとする。
この場合は [同 §7 の固定容量の比較と §9.3 (24)](../../docs/note/n1034_universal_limits_of_observation_and_change.md)
により、窓での領域が $|F|(r_0+\theta\cdot r)\ge\log\tau_{\theta,H,F}$、
$0\le\theta_i\le1$ と非負性で尽きる。価格ごとの右辺が固定長で達成できる最小加重費用と等しいことまでは要らない。
各右辺を $|F|$ で割ると価格に関して等連続であり、端を単点にした上側の値との差は
$c|\partial_E F|/|F|$ 以下。同 §9.3 の端を固定した表での劣加法性と入力制限での単調性があるから、
(11.10) の導出はこの上側の値にもそのまま適用できる。
窓列で正の余裕を足しても不等式が破れ続けるなら価格に収束部分列を取る。
従って同 §9.9 の窓列の上極限の上限を用いた (23) とその上半連続性がともに従う。
ここでは担当名を変える外部の群は同節どおり自明である。

### 11.10　どの仮定を削ると何が壊れるか

[反証済み no-go] **正規な部分群に限る予測と、点ごとに全て置く予測。**
§11.1 の 8 元群で四点への作用は忠実で、点の安定化群は位数 2、共役は二つ。
各々は二点を固定する。核に入る部分群では 16 配置と指数 8 以上、
それ以外で配置を固定するにはこの安定化群の一つへの射影が要り、8 配置と指数 4 以上。
最大は $3/4$、正規だけなら $1/2$。無限指数のときは窓が大きくなるので零。
正則作用の比較例には自明な安定化群しかなく $1/2$ である。
これは (11.1) を使わずにも確認できる。有限群で完全復元するときは
安定化群がちょうど $H$ である入力の個数を、同じ安定化群の記録の個数が
全 $H$ について上回るか等しければよい。軌道を一つずつ同変に割り当てられる。
逆に完全復元できるなら単射で安定化群を保つ。
$M$ 文字では、指数 $d$ の $H$ に固定される記録 $M^d$ のうち、
より大きい安定化群を持つものは部分群数の定数倍の $M^{d-1}$ 以下。
従って極限では各群の固定点数の対数を指数で割った最大値になる。

[反証済み no-go] **有限件数での等号。** 位数 2 の群で入れ替わる二点を二組取る。
$b$ 件で $4^b$ 点全てが自由なので $M^2-M\ge4^b$ が必要十分。
$M=2^b$ では足りず $M=2^b+1$ で初めて足りる。閉包を外せない。
また、同じ剰余類の異なる地点で同じ値を選び直すと誤る。
二地点で二値が等しい Law、両方の定数配置を許すだけで、
正しくは単点を要し率 1、同一視すると全群の試験値 0、自明群の値 $1/2$ である。

[反証済み no-go] **単点を省く。** 整数上で定数応答 $o$、許可は $\{o,a\},\{o,b\}$ の二つ、
隣り合う $aa,bb$ を禁止する。入力は無理回転を長さ $1/2$ の二区間で符号化した列の軌道閉包とする。
どの列にも周期はない。実際、極限に取った回転の初期値で読むと端の高々二位置を除いて同じ列であり、
非零の移動で二つの区間がずれる開区間を軌道は無限回通る。
どの有限窓も交互の許可だけで通り、率は零と出る。
しかし出力は必ず交互である。両端に当たらない回転点の一列を全件同じにして入れる。
どの有限の入力模様にも奇数歩進んで同じ模様が現れる。二歩ずつの回転の軌道も稠密だからである。
有限半径の規則では交互に出せない。
二つの異なる許可のどちらにも $o$ 以外の値が要るのでこの型では三値で最小となる。

[反証済み no-go] **変更後の禁止の距離を無制限にする。** 整数上で各点に印とデータを一ビットずつ持つ。
印は二つ以下。$s,s+d$ に印があれば $s+2d,s+3d$ のデータを等しくする。$d>0$ とする。
$X=Y$、応答はそのまま、許可は全単点と、印を保ってデータを任意にする二点集合。
自明な部分群の窓では印の場所を高々二つ記し、台の収まる等号の二点だけデータを添えれば足りる。
他の部分群では印はなく全データを自由にできる。従って窓列の条件での率は零。
局所実装では印のない全配置で全データを区別しなければならない。
任意の有限半径で、ある一点を $s+2d$ とし、十分遠くに印二個と同じデータの相手を置ける。
各件で独立にでき、限った範囲の入力が同じでもこの点には単点が必要である。
従って印なしの定数入力だけでも率 1 以上。
印への制約を加えたことで、目の前のデータを伏せてよいかが遠方の二点に依存している。

[反証済み no-go] **従順性を外す。** 二生成自由群で、有限指数正規部分群の真に減少する列
$\Gamma=\Gamma_0\supset\Gamma_1\supset\cdots$、交わりが自明なものを使う。
存在は自由群の残余有限性による。単位元以外の深さを所属する最大番号とし、
その偶奇を文字にした配置 $c_0$ を作る。単位元では 0 とする。
この軌道閉包の全点で安定化群は自明である。
深さ $n$ の元 $g$ に対し、どの移動 $s$ でも $sv$ の深さを $n+1$ とする $v$ を
$\Gamma_{n+2}$ の有限個の剰余類代表から選べる。
$sgv=(sgs^{-1})sv$ の深さは $n$ なので、$v$ と $gv$ で一致しない。
有限個の代表での不一致は極限でも残る。

[反証済み no-go] この軌道閉包と自由なデータビットの全配置の積を入力とし、データだけを完全復元する。
自明な部分群では四正則木の展開により窓列が存在せず、他の固定系は空。試験は率零を許す。
しかし任意の実装で作成と復元を合成した有限範囲を取る。
十分深い $\Gamma_n$ でその範囲が商に単射になる。
$\Gamma_n$ の中だけを全て 0 に置き換えた $c_0$ は有限商から来る。
どの位置でもその範囲の模様は真の入力で実現できる。範囲内で $\Gamma_n$ に入る点は高々一つで、
あればその点を単位元へ左移動すればよい。ほかの点の深さは変わらない。
よってこの商で全データを復元でき、文字数の比較から率 1 以上。直接記録で達する。

[反証済み no-go] **有限指数への制限と、従順性だけでの上半連続性。**
独立反証の例を半直線にも延ばす。ランプ点灯群
$(\bigoplus_{\mathbb Z} C_2)\rtimes\mathbb Z$ の点を $(M,n)$ で書く。
右からの $a$ は高さ $n$ の点灯反転、$t$ は一段の上昇。
高さと点灯の台を同じ長い区間に入れた全点で、$a$ は集合を保ち $t$ による増加率は区間長の逆数である。
入力には次の値を置く。

- 全体で定数の $p,c'\in\{0,1\}$ を任意に取り、
  各点に $e=(n+p)\bmod2$、$h=c'+|\{i\in M:i+p\text{ は奇数}\}|\bmod2$ を置く。
- 高さのみに依存する先の無理回転の列を添える。
- 応答はビット $u(v)=u(va)$。この等式のもとで任意とし、変更後も同じ等式を課す。
  全ての許可が単点に強制されるものとして、ここでは復元そのものも要求する。

左移動で $p,c'$ と回転の列が替わるだけなので閉な不変集合である。
入力を固定する部分群の元は高さが零であり、点灯の上記の偶奇が零となる $p$ が必要十分。
従って有限指数では一つも試験できない。
商上で窓 $F$ が会う $a$ 軌道の個数 $d$ が必要ビット数になる。
各軌道に自由に一ビット置け、対応を知ると復元できるからである。
$a$ の不動点数を $f$ とすると
$$
             2d=|F|+f+|Fa\setminus F|,\qquad
             2f\le |F|+|Ft\setminus F|.
$$
不動点は $e=0$ に限られ、$t$ で $e$ が反転することを使った。
従って窓列の試験値は $3/4$ 以下。全ての偶数位置での反転が生成する部分群では、
高さを $2m$ 個の連続した整数とし、その間の奇数位置の点灯を全通り動かして $3/4$ に達する。

[反証済み no-go] $2m^2$ 以上の偶数位置だけを同一視した部分群でも、
その先の窓を使えば各 $m$ で $3/4$ になる。元の根でこれらの群は自明な部分群へ収束し、
そこでは $f=0$ で値は $1/2$。上半連続ではない。
同一視を $[2m^2,2m^2+2m)$ に限ると、各固定 $m$ では不動点の高さは有限種類なので
値は $1/2$ になる（各高さの点数は $|Ft\setminus F|$ 以下）。
それでも区間とともに窓を動かせば $3/4$ である。§11.6 で一つの根だけを極限に取れない理由がここにある。

[紙上証明済み・査読通過] **局所実装の別計測。** $b$ を 4 の倍数とし、一件目の $e,h$ だけを使う。
$e=0$ の地点は応答の先頭 $3b/4$ ビットを置く。$e=1$ の地点は一段下の残り $b/4$ と、
自分の応答のうち $h$ が指定する半分を置く。
後者は反転した相手と補い合う。二ビットの指示を含めて $3/4+2/b$ である。

### 11.11　独立計測と再現用の検算

[紙上証明済み・査読通過] **読み手が重なる場合。** §11.1 の三値の和で、読者が自分だけの記録を見るなら、
全ての値を別に出せる必要があり、一部門 $\log 3$。辺を読める場合は全記録で
$3^{2b}$ 通りの入力を区別する必要がある。
一部門を選び、その両隣の二つの辺にそれぞれ他端の部門の値を載せる。
選んだ部門は二つの値から自分の値が分かる。三通りを交互に使えば共通率は
$\frac23\log3$。ここで共用されるのは引数として読める値である。

<details>
<summary>8 元商の全ての部分群による試験と、三部門の 729 入力</summary>

[有限計算で支持された予想] 安定化群がちょうど各部分群である点を大きい群から順に引き、実装の必要文字数を整数二分探索した。表示は件数、最小文字数、丸めた率。末尾は辺の文字数と入力数。

```python
from itertools import product
from math import log2,prod
P = list(product(range(2), repeat=3))
e = P[0]
def mul(g,h):
    a,b,c=g
    x,y,z=h
    return a^x,b^y,c^z^(a&y)
def sub(H):
    return all(mul(g,h) in H for g in H for h in H)
hs=[frozenset(g for i,g in enumerate(P) if not i or (m>>(i-1))&1)
    for m in range(128)]
hs=sorted(filter(sub,hs), key=lambda x:(-len(x),sorted(x)))
def normal(H):
    return all({mul(g,h) for h in H}=={mul(h,g) for h in H} for g in P)

def exact(count):
    values=[]
    for i,H in enumerate(hs):
        strict=sum(values[j] for j in range(i) if H<hs[j])
        values.append(count[i]-strict)
    assert min(values)>=0
    return values

def test(t,tags):
    K={e,t}
    cosets=sorted({tuple(sorted(mul(g,k) for k in K)) for g in P})
    action=[[cosets.index(tuple(sorted(mul(g,k) for k in C))) for C in cosets]
            for g in P]
    fixed=[sum(all(action[P.index(h)][i]==i for h in H) for i in range(len(cosets)))
           *tags for H in hs]
    idx=[8//len(H) for H in hs]
    rate=[(log2(n)/i if n else 0) for i,n in zip(idx,fixed)]
    print('points, fixed, normal, all', len(cosets),fixed,
          max(v for v,H in zip(rate,hs) if normal(H)),max(rate))
    for b in (1,2,3,4,5,8,12,16,32,64):
        need=exact([n**b for n in fixed])
        def enough(m):
            return all(x>=y for x,y in zip(exact([m**i for i in idx]),need))
        lo,hi=0,1
        while not enough(hi):
            lo,hi=hi,2*hi
        while hi-lo>1:
            mid=(lo+hi)//2
            if enough(mid): hi=mid
            else: lo=mid
        assert all(hi**i >= n**b for i,n in zip(idx,fixed))
        print(b,hi,round(log2(hi)/b,6))
test((1,0,0),4)
test(e,2)

# One copy of each edge is read by its endpoints. Rotate the absent edge.
edges=((0,1),(1,2),(2,0))
choices=[t for t in product(range(3),repeat=3) if sum(t)%3==0]
maps=[((0,2),(1,1)),((1,0),(2,2)),((2,1),(0,0))]
outputs=[{} for _ in edges]
seen=[set() for _ in edges]
for rows in product(choices,repeat=3):
    msg=[[] for _ in edges]
    for x,plan in zip(rows,maps):
        for owner,edge in plan:
            assert owner in edges[edge]
            msg[edge].append(x[owner])
    msg=list(map(tuple,msg))
    for i in range(3):
        seen[i].add(msg[i])
        key=msg[i-1],msg[i]
        answer=tuple(x[i] for x in rows)
        assert outputs[i].setdefault(key,answer)==answer
print('joined',list(map(len,seen)),len(choices)**3)
assert prod(map(len,seen))==len(choices)**3
```

```text
points, fixed, normal, all 4 [0, 0, 0, 0, 0, 0, 0, 8, 8, 16] 0.5 0.75
1 2 1.0
2 3 0.792481
3 5 0.773976
4 9 0.792481
5 14 0.761471
8 65 0.752796
12 513 0.750235
16 4097 0.750022
32 16777217 0.75
64 281474976710657 0.75
points, fixed, normal, all 8 [0, 0, 0, 0, 0, 0, 0, 0, 0, 16] 0.5 0.5
1 2 1.0
2 3 0.792481
3 3 0.528321
4 5 0.580482
5 6 0.516993
8 17 0.510933
12 65 0.501864
16 257 0.500352
32 65537 0.500001
64 4294967297 0.5
joined [9, 9, 9] 729
```

</details>

<details>
<summary>有限群 8 種、入力位相と剰余類の衝突</summary>

[有限計算で支持された予想] 完全復元一種類。表示した群と文字数で全配置の軌道を固定点数の型でまとめ、型ごとの選択個数を全列挙した。1–4 件で 372,724 件を比較。追加の $S_3$ では剰余類内で選び直す規則を交換し、$C_3$ では出力で消えた入力の位相を使っている。

```python
from collections import Counter
from itertools import product
from math import prod, log2


def cyclic(n):
    return [[(i + j) % n for j in range(n)] for i in range(n)]


def dihedral(n):
    # (i,j) = r^i s^j を i + nj で表す。
    return [[(i + (-1)**(i//n) * j) % n + n*((i//n + j//n) % 2)
             for j in range(2*n)] for i in range(2*n)]


class Marks:
    def __init__(self, group):
        self.group = group
        self.G = range(len(group))
        size = len(group)
        subgroups = []
        for subset in range(1, 1 << size, 2):
            H = frozenset(g for g in self.G if (subset >> g) & 1)
            if all(group[g][h] in H for g in H for h in H):
                subgroups.append(H)
        self.Hs = sorted(subgroups, key=len, reverse=True)
        self.indices = tuple(size//len(H) for H in self.Hs)
        self.supers = tuple(tuple(i for i, K in enumerate(self.Hs) if H < K)
                            for H in self.Hs)
        self.cache = {}

    def fixed(self, X):
        return tuple(sum(all(x[self.group[h][v]] == x[v]
                             for h in H for v in self.G) for x in X)
                     for H in self.Hs)

    def exact(self, fixed):
        ans = []
        for value, upper in zip(fixed, self.supers):
            ans.append(value - sum(ans[j] for j in upper))
        assert min(ans) >= 0
        return tuple(ans)

    def alphabet_marks(self, q):
        if q not in self.cache:
            self.cache[q] = self.exact(tuple(q**d for d in self.indices))
        return self.cache[q]

    def check(self, fixed, b):
        wanted = tuple(x**b for x in fixed)
        exact = self.exact(wanted)
        q = 1
        while any(q**d < x for d, x in zip(self.indices, wanted)):
            q += 1
        floor_q = q
        while any(a < x for a, x in zip(self.alphabet_marks(q), exact)):
            q += 1
        # 取り除いた上位固定点は高々 |Sub(G)| q^(d-1) 個。
        # q >= floor_q + |Sub(G)| なら q^d - |Sub(G)| q^(d-1) >= floor_q^d。
        assert floor_q <= q <= floor_q + len(self.Hs)
        return floor_q, q

    def orbit_counts(self, colors):
        words = set(product(range(colors), repeat=len(self.G)))
        types = Counter()
        while words:
            x = min(words)
            orbit = {tuple(x[v] for v in self.group[g]) for g in self.G}
            types[self.fixed(orbit)] += 1
            words.difference_update(orbit)
        return types


def exhaustive():
    total = strict = 0
    for name, group, colors in [('C2', cyclic(2), 3), ('C3', cyclic(3), 3),
                                ('C4', cyclic(4), 3), ('V4', dihedral(2), 3),
                                ('C5', cyclic(5), 2), ('C6', cyclic(6), 2),
                                ('S3', dihedral(3), 2), ('D8', dihedral(4), 2)]:
        marks = Marks(group)
        types = marks.orbit_counts(colors)
        assert sum(c*k[-1] for k,c in types.items()) == colors**len(group)
        assert tuple(sum(k[j]*c for k,c in types.items())
                     for j in range(len(marks.Hs))) == tuple(
                         colors**d for d in marks.indices)
        cases = prod(x+1 for x in types.values()) - 1
        mult = (range(x+1) for x in types.values())
        checked = gaps = maxgap = 0
        for counts in product(*mult):
            if not any(counts):
                continue
            fixed = tuple(sum(v*c for v,c in zip(column, counts))
                          for column in zip(*types))
            checked += 1
            for b in (1, 2, 3, 4):
                q0, q = marks.check(fixed, b)
                gaps += q > q0
                maxgap = max(maxgap, q - q0)
        print(name, 'A', colors, '固定点数の型の組合せ', checked, '/', cases,
              '厳密な差の件数', gaps, '最大差', maxgap)
        total += 4*checked
        strict += gaps
    print('全検査数', total, '厳密な差の件数', strict)
    # 3 文字で二つの自由な C2 軌道。q=2^b だと定数符号が使えず常に不足。
    marks = Marks(cyclic(2))
    fixed = marks.fixed([(0,1), (1,0), (0,2), (2,0)])
    for b in range(1, 13):
        assert marks.check(fixed, b) == (2**b, 2**b+1)
    print('C2 自由な 4 点、b=1..12 で必要文字数はすべて 2^b+1')


def collision():
    # S3 上で Y は x(g)=x(gs)。X は一つの g<s> に正の値 a を持ち、
    # 他では 0。許可は全単点または全集合。復元要求はない。
    # s が右に掛かる両地点で独立に選ぶので、全許可は単点に限る。
    m = Marks(dihedral(3))
    s = 3
    pairs = {frozenset((v, m.group[v][s])) for v in m.G}
    assert len(pairs) == 3
    L = 4
    X = {tuple(a if v in edge else 0 for v in m.G)
         for edge in pairs for a in range(1, L+1)}
    assert {tuple(x[v] for v in row) for row in m.group for x in X} == X
    fixed = m.fixed(X)
    correct = []
    mistaken = []
    for H, d, n in zip(m.Hs, m.indices, fixed):
        if n == 0:
            continue
        cosets = sorted({tuple(sorted(m.group[h][v] for h in H))
                         for v in m.G})
        pos = [next(i for i,C in enumerate(cosets) if v in C) for v in m.G]
        V = {tuple(x[C[0]] for C in cosets) for x in X
             if all(len({x[v] for v in C}) == 1 for C in cosets)}
        assert len(V) == n
        edge_image = {(pos[v], pos[m.group[v][s]]) for v in m.G}
        masks = [set() for _ in range(2)]
        universe = tuple(range(L+1))
        # 全 V について元の値を含む許可だけを列挙。重複する決定は一度で足りる。
        decisions = {P for x in V for P in product(*(((a,), universe) for a in x))}
        for P in decisions:
            for tie in range(2):
                safe = all((tie and u == v) or
                           all(a == b for a in P[u] for b in P[v])
                           for u,v in edge_image)
                if safe:
                    masks[tie].add(frozenset(x for x in V if all(
                        a in allowed for a,allowed in zip(x,P))))
        # この例では単点被覆しかないか、全体を一つで覆えるかの二択。
        for dst, family in zip((correct, mistaken), masks):
            if frozenset(V) in family:
                dst.append(0)
            else:
                assert family == {frozenset((x,)) for x in V}
                dst.append(log2(n)/d)
        print('S3 衝突 H', sorted(H), '商の大きさ', d, '|V|', n, '独立・同一',
              round(correct[-1],6), round(mistaken[-1],6))
    assert max(correct) == log2(L)/3 > max(mistaken) == log2(3*L)/6
    qs = [m.check(fixed,b) for b in (1,2,3,6,9,12)]
    print('S3 b=1,2,3,6,9,12 の固定点下限・実装文字数', qs)
    print('独立な選び直しの必要率', round(max(correct),6),
          '誤って同一化した場合', round(max(mistaken),6))


def phase():
    # X の r は t 方向の位相。応答には定数の古いビットだけを残す。
    # 入力を読めば b 文字を 3 点に分散できる。応答だけを見る場合は常に定数。
    G = cyclic(3)
    marks = Marks(G)
    X = {tuple(((r+i) % 3, a) for i in range(3))
         for r in range(3) for a in range(2)}
    Y = {tuple(a for _,a in x) for x in X}
    assert marks.fixed(X) == (0,6) and marks.fixed(Y) == (2,2)
    b = 6
    outputs = {}
    for rows in product(sorted(X),repeat=b):
        encoded = tuple(tuple(rows[i][v][1] for i in range(b)
                              if i % 3 == rows[0][v][0]) for v in range(3))
        assert len({len(z) for z in encoded}) == 1
        # 位相を第一行から別途各点に書く。復元はそこから並べ直す。
        code = tuple((rows[0][v][0], encoded[v]) for v in range(3))
        expected = tuple(row[0][1] for row in rows)
        decoded = tuple(next(z for j,z in code if j == i % 3)[i//3]
                        for i in range(b))
        assert expected == decoded
        outputs[code] = expected
    assert len(outputs) == 3*2**b
    print('C3 入力位相付き', len(X)**b, '束で復元。極限率は 1/3、応答だけなら 1')


if __name__ == '__main__':
    exhaustive()
    collision()
    phase()
```

```text
C2 A 3 固定点数の型の組合せ 15 / 15 厳密な差の件数 20 最大差 1
C3 A 3 固定点数の型の組合せ 35 / 35 厳密な差の件数 23 最大差 1
C4 A 3 固定点数の型の組合せ 303 / 303 厳密な差の件数 305 最大差 1
V4 A 3 固定点数の型の組合せ 4095 / 4095 厳密な差の件数 5003 最大差 1
C5 A 2 固定点数の型の組合せ 20 / 20 厳密な差の件数 0 最大差 0
C6 A 2 固定点数の型の組合せ 179 / 179 厳密な差の件数 62 最大差 1
S3 A 2 固定点数の型の組合せ 335 / 335 厳密な差の件数 114 最大差 1
D8 A 2 固定点数の型の組合せ 88199 / 88199 厳密な差の件数 33596 最大差 1
全検査数 372724 厳密な差の件数 39123
C2 自由な 4 点、b=1..12 で必要文字数はすべて 2^b+1
S3 衝突 H [0, 3] 商の大きさ 3 |V| 4 独立・同一 0.666667 0
S3 衝突 H [0, 4] 商の大きさ 3 |V| 4 独立・同一 0.666667 0
S3 衝突 H [0, 5] 商の大きさ 3 |V| 4 独立・同一 0.666667 0
S3 衝突 H [0] 商の大きさ 6 |V| 12 独立・同一 0.597494 0.597494
S3 b=1,2,3,6,9,12 の固定点下限・実装文字数 [(2, 2), (3, 3), (4, 5), (16, 17), (64, 65), (256, 257)]
独立な選び直しの必要率 0.666667 誤って同一化した場合 0.597494
C3 入力位相付き 46656 束で復元。極限率は 1/3、応答だけなら 1
```

</details>

<details>
<summary>ランプ点灯群の動く根と窓</summary>

[有限計算で支持された予想] 三つの高さ、位相別の全部分群、12 点までの全非空部分窓、それ以上では個数を両端付近に限る。動く窓を $m=1,2,3,4,6,8,10$ で比較。局所実装は $b=4$、二通りの位相内の印と三つの独立な応答列で全 8,192 件。無理回転の列は部分群の制限だけに使い、数値で近似していない。

```python
from fractions import Fraction
from itertools import combinations, product


def subspaces(mask, size):
    valid = {x for x in range(1 << size) if (x & mask).bit_count() % 2 == 0}
    found = {frozenset((0,))}
    for x in sorted(valid):
        found.update([H | frozenset(h^x for h in H) for H in found])
    return sorted(found,key=lambda H:(len(H), sorted(H)))


def windows(points):
    if len(points) <= 12:
        lengths = range(1,len(points)+1)
    else:
        lengths = [1,2,3,len(points)-3,len(points)-2,len(points)-1,len(points)]
    for k in lengths:
        for us in combinations(points,k):
            yield set(us)


def finite_checks():
    groups = tested = equality = 0
    size = 3
    for phase in (0,1):
        mask = sum(1 << i for i in range(size) if (i+phase)%2)
        for H in subspaces(mask,size):
            groups += 1
            rep = {x:min(x^h for h in H) for x in range(1 << size)}
            points = list(product(sorted(set(rep.values())), range(size)))
            a = {(x,i):(rep[x^(1<<i)],i) for x,i in points}
            t = {(x,i):(x,i+1) for x,i in points}
            assert all(a[a[v]]==v for v in points)
            orbits = {v:min(v,a[v]) for v in points}
            for F in windows(points):
                tested += 1
                n = len(F)
                bits = len({orbits[v] for v in F})
                loops = sum(a[v]==v for v in F)
                da = len({a[v] for v in F}-F)
                dt = len({t[v] for v in F}-F)
                assert 2*bits == n + loops + da
                assert 2*loops <= n + dt
                assert 4*bits <= 3*n + 2*da + dt
                equality += 4*bits == 3*n + 2*da + dt
            # 全窓では、全 2^|points| 列挙が小さい場合の別検算。
            if len(points) <= 12:
                j = {v:r for r,v in enumerate(points)}
                V = sum(all(row[j[v]]==row[j[a[v]]] for v in points)
                        for row in product((0,1),repeat=len(points)))
                assert V == 2**len(set(orbits.values()))
    print('長さ 3 の位相・部分群', groups, '部分窓', tested,
          '上界で等号', equality)


def moving():
    # H_m は遠い区間 I_m の偶数ランプだけ。各固定 H_m の不動点は有限の高さに
    # 限られ、任意の Følner 列における比率は 0 (各高さの点数 <= |Ft-F|)。
    # 局所極限も自明群。I_m の中央に根を移すと極限は偶数又は奇数ランプ全体。
    for m in (1,2,3,4,6,8,10):
        start = 2*m*m
        I = range(start,start+2*m)
        H = set(I[::2])
        free = [i for i in I if i not in H]
        F = {(x,n) for x in range(1 << len(free)) for n in I}
        flip = {n:0 if n in H else 1 << free.index(n) for n in I}
        Fa = {(x^flip[n],n) for x,n in F}
        Ft = {(x,n+1) for x,n in F}
        # 直接、会う a 軌道の代表を列挙する。
        bits = len({(min(x,x^flip[n]),n) for x,n in F})
        assert Fa == F
        assert Fraction(len(Ft-F),len(F)) == Fraction(1,2*m)
        assert Fraction(bits,len(F)) == Fraction(3,4)
        assert min(H) > m
        print('移動 m',m,'|F|',len(F),'δ_t',Fraction(len(Ft-F),len(F)),
              'D/|F|',Fraction(bits,len(F)))


def local_code():
    # b が 4 の倍数。第 1 件の位相と h を各点に 2 ビットで添える。
    # 位相 0 の v は u(v) の先頭 3/4 を記録。
    # 位相 1 の w は u(w t^-1) の末尾 1/4 と u(w) の h 側の半分を記録。
    # 位相 0 は t 先の記録から、位相 1 は a 先の記録から残りを読む。
    # v, vt, vta, vta t^-1 に必要なデータを全列挙する。
    b = 4
    W = list(product(range(2),repeat=b))
    tested = 0
    for h in (0,1):
        codes = set()
        for left,mid,right in product(W,repeat=3):
            first,second = mid[:b//2],mid[b//2:]
            lo,hi = (first,second) if h==0 else (second,first)
            records = (left[:3],left[3:]+lo,right[3:]+hi,right[:3])
            l1,l2,r2,r1 = records
            assert l1+l2[:1] == left and r1+r2[:1] == right
            assert (l2[1:]+r2[1:] if h==0 else r2[1:]+l2[1:]) == mid
            assert all(len(z)==3 for z in records)
            codes.add(records)
            tested += 1
        assert len(codes)==len(W)**3
    print('局所実装 b=4 の全データ',tested,'一般の率 3/4+2/b')


if __name__=='__main__':
    finite_checks()
    moving()
    local_code()
```

```text
長さ 3 の位相・部分群 10 部分窓 33994 上界で等号 72
移動 m 1 |F| 4 δ_t 1/2 D/|F| 3/4
移動 m 2 |F| 16 δ_t 1/4 D/|F| 3/4
移動 m 3 |F| 48 δ_t 1/6 D/|F| 3/4
移動 m 4 |F| 128 δ_t 1/8 D/|F| 3/4
移動 m 6 |F| 768 δ_t 1/12 D/|F| 3/4
移動 m 8 |F| 4096 δ_t 1/16 D/|F| 3/4
移動 m 10 |F| 20480 δ_t 1/20 D/|F| 3/4
局所実装 b=4 の全データ 8192 一般の率 3/4+2/b
```

</details>

<details>
<summary>一つの窓で一様分布・一件を仮定するとどうなるか</summary>

[有限計算で支持された予想] 4 値までの一部門の単点を含む全許可族、5 値の非一様な例。分数被覆の主双対を有理数で解き、1、2 件の整数被覆と比較。分数被覆数 $t$ なら双対解を $t$ で割った分布でどの許可列も確率は $t^{-b}$ 以下。逆に主問題の解から引いた許可を独立に並べて、$O(bt^b)$ 本で全列を覆える。

```python
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import log2


def solve(rows):
    a = [list(map(Q,row)) for row in rows]
    for i in range(len(a)):
        p = next((j for j in range(i,len(a)) if a[j][i]),None)
        if p is None:
            return None
        a[i],a[p] = a[p],a[i]
        a[i] = [x/a[i][i] for x in a[i]]
        for j in range(len(a)):
            if i!=j and a[j][i]:
                a[j] = [x-a[j][i]*y for x,y in zip(a[j],a[i])]
    return tuple(row[-1] for row in a)


def fractional(n,edges):
    # 双対の頂点。制約は各辺の重み和 <= 1、および非負性。
    A = [tuple((e>>j)&1 for j in range(n)) for e in edges]
    equations = [row+(1,) for row in A]
    equations += [tuple(int(i==j) for j in range(n))+(0,) for i in range(n)]
    dual = Q(0)
    for rows in combinations(equations,n):
        w = solve(rows)
        if w and min(w)>=0 and all(sum(x*y for x,y in zip(row,w))<=1 for row in A):
            if sum(w)>dual:
                dual,witness = sum(w),w
    # 主問題の頂点。s 本の正の辺に対し s 行の被覆不等式が等号。
    primal = Q(n+1)
    for s in range(1,min(n,len(A))+1):
        for selected in combinations(A,s):
            rows = list(zip(*selected))
            for active in combinations(rows,s):
                x = solve([row+(1,) for row in active])
                if x and min(x)>0 and all(
                        sum(u*v for u,v in zip(row,x))>=1 for row in rows):
                    primal = min(primal,sum(x))
    assert primal == dual
    return primal,tuple(x/dual for x in witness)


def integral(n,edges,b):
    # 枚数の直接探索。未被覆のうち候補の少ない点から分岐する。
    V = list(product(range(n),repeat=b))
    boxes = [sum(1<<i for i,v in enumerate(V)
                 if all((e>>j)&1 for e,j in zip(es,v)))
             for es in product(edges,repeat=b)]
    covering = [[box for box in boxes if (box>>i)&1] for i in range(len(V))]
    order = sorted(range(len(V)),key=lambda i:len(covering[i]))

    @lru_cache(None)
    def cover(uncovered):
        if not uncovered:
            return 0
        i = next(i for i in order if (uncovered>>i)&1)
        return 1+min(cover(uncovered & ~box) for box in covering[i])
    result = cover((1<<len(V))-1)
    cover.cache_clear()
    return result


@lru_cache(None)
def compare(n,edges):
    t,p = fractional(n,edges)
    q1,q2 = (integral(n,edges,b) for b in (1,2))
    assert t<=q1 and t*t<=q2<=q1*q1
    return t,p,q1,q2


def all_families():
    for n in range(1,5):
        mandatory = [1<<i for i in range(n)]
        optional = [e for e in range(1,1<<n) if e not in mandatory]
        distinct = set()
        gap = improved = 0
        for mask in range(1<<len(optional)):
            edges = mandatory+[e for i,e in enumerate(optional) if (mask>>i)&1]
            maximal = tuple(sorted(e for e in edges if all(
                e==f or e&f!=e for f in edges)))
            distinct.add(maximal)
            t,p,q1,q2 = compare(n,maximal)
            gap += t<q1
            improved += q2<q1*q1
        print('n',n,'全許可族',1<<len(optional),'極大元の族',len(distinct),
              '分数被覆と1件の差',gap,'2件で改善',improved)


def extremes():
    t,p,q1,q2 = compare(3,(3,5,6))
    assert (t,q1,q2)==(Q(3,2),2,3) and len(set(p))==1
    print('三角形',t,p,'1件・2件',q1,q2,
          '一様分布の1件最小エントロピー',round(log2(3)-2/3,6),
          '極限率',round(log2(t),6))
    t,p,q1,q2 = compare(5,(3,5,6,8,16))
    assert (t,q1,q2)==(Q(7,2),4,15)
    assert p == (Q(1,7),)*3+(Q(2,7),)*2
    # 一様なら各行を三角形、単点、単点のどの成分かで先に符号化し、
    # 三角形成分の内部だけを上記の被覆で処理する。
    uniform = log2(5)-(3/5)*log2(3)+(3/5)*log2(1.5)
    assert uniform < log2(t)
    print('非一様な極値分布',p,'1件・2件',q1,q2,
          '一様の上限',round(uniform,6),'必要率',round(log2(t),6))


if __name__=='__main__':
    all_families()
    extremes()
```

```text
n 1 全許可族 1 極大元の族 1 分数被覆と1件の差 0 2件で改善 0
n 2 全許可族 2 極大元の族 2 分数被覆と1件の差 0 2件で改善 0
n 3 全許可族 16 極大元の族 9 分数被覆と1件の差 1 2件で改善 1
n 4 全許可族 2048 極大元の族 114 分数被覆と1件の差 548 2件で改善 516
三角形 3/2 (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)) 1件・2件 2 3 一様分布の1件最小エントロピー 0.918296 極限率 0.584963
非一様な極値分布 (Fraction(1, 7), Fraction(1, 7), Fraction(1, 7), Fraction(2, 7), Fraction(2, 7)) 1件・2件 4 15 一様の上限 1.721928 必要率 1.807355
```

</details>

[紙上証明済み・査読通過] **別の読み方では、二部門ずつの容量に加えて係数 2 が出る。**
二つのビット $A,B$ が入力。三値の二部門にそれぞれ $A,B$ を渡し、
変更後は $(2,2)$ だけを禁じる。許可は各単点か全集合。
それぞれ $Z_1,Z_2$ から許可を出す。旧値 $P=A\oplus B$ と $1-P$ を
$(Z_1,Z_3)$ と $(Z_2,Z_3)$ からそれぞれ復元する。非負の率で必要十分なのは
$$
        r_i+r_j\ge1\quad(i\ne j),\qquad r_1+r_2+2r_3\ge3 .
$$
一様な独立入力で、各件でどちらかの実ビットを単点として出す。
従って $P^b$ を与えれば $Z_1,Z_2$ から全部分かり、
$H(Z_1,Z_2\mid P^b)\ge b$。さらに $I(Z_i;P^b)\ge b-H(Z_3)$ を $i=1,2$ で加える。
逆には割合 $\min(1,r_3)$ の $P$ は $Z_3$、残りは $Z_1,Z_2$ の両方に置く。
残る容量で一件ずつ $A$ か $B$ を各自の記録に入れられる。
最後の面を落とすと $(1,1,0)$ が誤って通る。

<details>
<summary>決定的な分割と相関した三記録の許可</summary>

[有限計算で支持された予想] 一件。3,375 通りの決定的な分割と、二値三記録で各記録組を一つの入力に割り当てるか使わないかの $5^8$ 通り。異なる入力が同じ記録組に入れないことは旧値と一方のビットで分かる。各台で入力一様かつ条件付き一様な場合を検査した。

```python
from collections import Counter
from itertools import product
from math import lcm, prod

inputs = list(product(range(2), repeat=2))
triples = list(product(range(2), repeat=3))
bounds = [((1,1,0),1), ((1,0,1),1), ((0,1,1),1), ((1,1,2),3)]


def feasible(support):
    """support の元は (x の番号, 記録三組)。各出力の台を直接比較。"""
    old = {}
    seen = {}
    for i,z in support:
        a,b = inputs[i]
        for j,x in enumerate((a,b)):
            key = (j,z[j],z[2])
            value = (a^b)^j
            if old.setdefault(key,value) != value:
                return False
            seen.setdefault((j,z[j]),set()).add(x)
    # 対応する入力値が一つなら単点が最も厳しい。二つなら全集合に限る。
    return all(any(len(seen[(j,z[j])]) == 1 for j in range(2))
               for _,z in support)


def partitions(word=(0,)):
    if len(word)==len(inputs):
        yield word
    else:
        for j in range(max(word)+2):
            yield from partitions(word+(j,))


def deterministic():
    parts = tuple(partitions())
    valid = Counter()
    for choice in product(parts, repeat=3):
        table = list(enumerate(zip(*choice)))
        if feasible(table):
            valid[tuple(max(x)+1 for x in choice)] += 1
    front = sorted(q for q in valid if not any(
        u!=q and all(a<=b for a,b in zip(u,q)) for u in valid))
    assert front == [(1,2,2), (2,1,2), (2,4,1), (3,3,1), (4,2,1)]
    print('決定的な分割の三組', len(parts)**3, '有効', sum(valid.values()),
          '極小の文字数', front)
    assert (2,2,1) not in valid  # 各対の和、三つ全部の和だけなら通る。


def entropy_test(support):
    # 各 x が一様、与えた x の台でも一様。浮動小数点を使わない。
    sizes = Counter(i for i,z in support)
    batch = lcm(*sizes.values())
    total = len(inputs)*batch
    scaled = []
    for j in range(3):
        c = Counter()
        for i,z in support:
            c[z[j]] += batch//sizes[i]
        assert sum(c.values()) == total
        scaled.append(prod(x**x for x in c.values()))
    for weights, bound in bounds:
        # 2^(total*H) = total^total / product(c_i^c_i)
        assert total**(total*sum(weights)) >= 2**(bound*total)*prod(
            n**w for n,w in zip(scaled, weights))


def correlated():
    # 記録三組から x は確定。各三組につき未使用、または四入力のどれか。
    all_sources = valid = randomizable = dependent = 0
    for owners in product(range(-1,4),repeat=8):
        if any(i not in owners for i in range(4)):
            continue
        all_sources += 1
        support = [(i,z) for i,z in zip(owners,triples) if i >= 0]
        if not feasible(support):
            continue
        valid += 1
        randomizable += len(support)>4
        for i in range(4):
            fiber = [z for x,z in support if x==i]
            if len(fiber) < prod(len(set(c)) for c in zip(*fiber)):
                dependent += 1
                break
        entropy_test(support)
    assert valid and randomizable
    print('二値三記録の全割当', 5**8, '全入力を含む', all_sources,
          '有効な台', valid, '非決定的にできる台', randomizable,
          '条件付き独立にできない台', dependent)


def correlated_extra():
    # 二値で真の相関を要しない場合に備え、各点で共通の乱数を二種類に追加。
    support = [(i,(a+2*r,r,a^b)) for i,(a,b) in enumerate(inputs) for r in range(2)]
    assert feasible(support)
    entropy_test(support)
    # 部分的な複製を含める。左に送る単点の位置を乱数で変更。
    support = [(i, (a,2,a^b)) for i,(a,b) in enumerate(inputs)]
    support += [(i, (2,b,a^b)) for i,(a,b) in enumerate(inputs)]
    assert feasible(support)
    assert not feasible(support + [(0,(2,2,0))])
    entropy_test(support)
    print('三値・三値・二値の相関選択で成立。独立な組合せへの拡大は失敗')


if __name__=='__main__':
    deterministic()
    correlated()
    correlated_extra()
```

```text
決定的な分割の三組 3375 有効 819 極小の文字数 [(1, 2, 2), (2, 1, 2), (2, 4, 1), (3, 3, 1), (4, 2, 1)]
二値三記録の全割当 390625 全入力を含む 166824 有効な台 672 非決定的にできる台 520 条件付き独立にできない台 0
三値・三値・二値の相関選択で成立。独立な組合せへの拡大は失敗
```

</details>

<details>
<summary>一般の複素行列、重複する許可、対独立な三つの記録</summary>

[有限計算で支持された予想] 二値の重み表 6,560 個と、許可に隠れた成分がある表 6,606 個。異なる 2,323 個の Gram 入力で各 49 補完、二乗の有理区間で (11.4) を照合した。後半に直和での等号例、位相の積と、分割を省く補助評価が破れる例を含む。

```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import isqrt, log2, prod

BITS = (0, 1)
BOX = ((0,), (1,), (0, 1))
TRIPLES = tuple(product(BITS, repeat=3))
ZTRIPLES = tuple(product(range(3), repeat=3))
PAIRS = ((0, 1), (1, 2), (2, 0))
DEN = 4
COMPLETIONS = tuple(product(
    [(x, 0) for x in range(-DEN, 1)] + [(-2, 2), (-2, -2)], repeat=2
))


def entropy_exp(counts, n):
    """2^{n H}。ゼロ頻度の項を省く。"""
    return Q(n**n, prod(c**c for c in counts.values() if c))


def costs(law):
    """law は (X,Z) から正の整数重みへの辞書。"""
    n = sum(law.values())

    def hist(g):
        cnt = Counter()
        for (x, z), w in law.items():
            cnt[g(x, z)] += w
        return cnt

    def h(g):
        return entropy_exp(hist(g), n)

    xcounts = [hist(lambda x, z: x[i]) for i in range(3)]
    zi = [h(lambda x, z: z[i]) for i in range(3)]
    s = prod(zi)
    j = h(lambda x, z: z)
    b = s * prod(entropy_exp(c, n) for c in xcounts) / prod(
        h(lambda x, z: (x[i], z[i])) for i in range(3))
    k = s**2 / prod(h(lambda x, z: (z[i], z[t])) for i, t in PAIRS)
    return n, xcounts, (s / j)**2 * b, b**5 * k**2


@cache
def completion(n0, n1, both, only0, only1):
    """行列の自由成分を格子上で選ぶ。Gram の最大固有値は二次式で挟む。"""
    n = n0 + n1
    d = DEN
    scale = 1 << 60
    least_hi = least_lo = None
    for (a, b), (c, e) in COMPLETIONS:
        # M_0 が自由な only1 では (a+ib)/d、M_1 が自由な only0 では (c+ie)/d。
        u = n0 * (d*d*(both + only0) + (a*a + b*b)*only1)
        v = n1 * (d*d*(both + only1) + (c*c + e*e)*only0)
        re = d*d*both + d*(c*only0 + a*only1)
        im = d*(b*only1 - e*only0)
        rad = ((u-v)**2 + 4*n0*n1*(re*re + im*im)) * scale**2
        root = isqrt(rad)
        lo = (u + v) * scale + root
        hi = lo + int(root*root != rad)
        least_lo = lo if least_lo is None else min(least_lo, lo)
        least_hi = hi if least_hi is None else min(least_hi, hi)
    num = 2*n**3*d*d*scale
    return Q(num, least_hi), Q(num, least_lo)


def rectangular(law, counts):
    """1×2, 2×2, 2×1。強制成分以外では複素数で相殺を試す。

    W_1(a)=√(n/n_a)e_a^T、W_3(c)=√(n/n_c)e_c。頻度 0 では零。
    W_2(y)_{ac}=√(n_a n_c) M_y(a,c)。箱内では M_y=1 を強制し
    トレース n を得る。W_2 の共分散の非零固有値は列
    √(n_y/n) vec(W_2(y)) の 2×2 Gram のもの。最大固有値の平方根で
    W_2 を割る。completion は正規化後の λ² の最大値を上下から挟む。
    """
    left, middle, right = counts
    forced = set()
    for x, z in law:
        box = tuple(BOX[t] for t in z)
        assert all(a in s for a, s in zip(x, box))
        forced.update(product(*box))
    weights = Counter()
    for a, c in product(BITS, repeat=2):
        key = ((a, 0, c) in forced, (a, 1, c) in forced)
        weights[key] += left[a]*right[c]
    return completion(middle[0], middle[1], weights[True, True],
                      weights[True, False], weights[False, True])


def binary():
    for counts in product(range(3), repeat=8):
        if any(counts):
            yield {(t, t): w for t, w in zip(TRIPLES, counts) if w}


def hidden():
    # z=2 は二値の両方を許す。隠れた三成分の独立性を仮定しない。
    for size in range(1, 4):
        for support in combinations(ZTRIPLES, size):
            for correlated in BITS:
                law = {}
                for j, z in enumerate(support):
                    if correlated:
                        for h in BITS:
                            x = tuple(h if a == 2 else a for a in z)
                            law[x, z] = law.get((x, z), 0) + (h+1)*(j+1)
                    else:
                        for x in product(*(BOX[a] for a in z)):
                            law[x, z] = 8 >> z.count(2)
                yield law


def exhaustive(name, laws):
    total = positive = 0
    equal = [0, 0]
    nearest = [float('inf')]*2
    for law in laws:
        n, counts, r1, r2 = costs(law)
        low, high = rectangular(law, counts)
        total += 1
        positive += low > 1
        for i, (power, rhs) in enumerate(((2*n, r1), (6*n, r2))):
            if high**power > rhs:
                verdict = '反例' if low**power > rhs else '上下界の精度不足'
                raise AssertionError((verdict, i+1, law, low, high, rhs))
            if low**power == rhs and low > 1:
                equal[i] += 1
            elif low > 1:
                nearest[i] = min(nearest[i], log2(rhs / low**power) / power)
    print(name, '重み表数', total, 'A>0', positive, 'A>0 で等号', equal,
          'A>0 で等号以外の最小差 (bit)', nearest)


def equality(dims):
    """各結合の添字 a_i は独立一様。X_i=((a_{i-1},a_i),h_{i+1})、
    Z_i=((a_{i-1},a_i),h_i)。h は独立一様な三ビット。各箱は二元集合。
    W_i は √(d_{i-1}d_i) E_{a_{i-1},a_i} と (-1)^h E_{01} の直和。
    後者は二乗零、符号平均零で共分散の交差項も零。
    """
    law = {}
    for a in product(*(range(d) for d in dims)):
        for h in TRIPLES:
            x = tuple((a[i-1], a[i], h[(i+1) % 3]) for i in range(3))
            z = tuple((a[i-1], a[i], h[i]) for i in range(3))
            law[x, z] = 1
    n, counts, r1, r2 = costs(law)
    for i, c in enumerate(counts):
        assert all(2*dims[i-1]*dims[i]*v == n for v in c.values())
    lam2 = prod(dims)**2
    assert lam2**(2*n) == r1 and lam2**(6*n) == r2
    print('直和・非自明な箱、両式等号', dims, 'λ²', lam2)


def pauli(d, m):
    """d は 2 の冪。m=2 は符号付き二進 Pauli、m=d=4 は複素 Weyl。
    P(a,b,c)e_j = ω^(c+<b,j>)e_{a+j}。W=√d P。g,h 独立一様、
    k=(gh)^(-1) で X=Z=(g,h,k)。すべての対が独立。
    """
    assert m == 2 or d == m == 4
    add = (lambda a, b: a ^ b) if m == 2 else (lambda a, b: (a+b) % d)
    dot = (lambda a, b: (a & b).bit_count() % 2) if m == 2 else (lambda a, b: a*b % m)
    roots = (1, -1) if m == 2 else (1, 1j, -1, -1j)
    group = tuple(product(range(d), range(d), range(m)))

    def mul(g, h):
        a, b, c = g
        u, v, w = h
        return add(a, u), add(b, v), (c+w+dot(b, u)) % m

    def inv(g):
        a, b, c = g
        return a if m == 2 else -a % d, b if m == 2 else -b % d, (dot(b, a)-c) % m

    for j, k in product(range(d), repeat=2):
        assert sum(roots[(dot(b, j)-dot(b, k)) % m] for b in range(d)) == d*(j == k)
    for g, h in product(group, repeat=2):
        k = inv(mul(g, h))
        assert mul(g, mul(h, k)) == (0, 0, 0)
        assert mul(h, mul(k, g)) == (0, 0, 0)
    # 両右辺は (5/2) log₂|G|。λ²=d^5。
    assert len(group)**5 == m**5 * (d**5)**2
    print('対独立 d,m', d, m, '対の数', len(group)**2,
          '両式の差 (bit)', 2.5*log2(m))


def cross():
    """固有空間を分割しない補助評価の反例。添字三つのうちちょうど
    一つだけ 1..d-1、残りは零として一様抽選。X_i=Z_i は隣接する対。
    W_i(x)=E_x/√p_i(x)。全ての台で λ²=27(d-1)^2。R=E W*W と
    L=E WW* はともに diag(d,1,...,1)。D=max||W||_F²=3(d-1)。
    """
    for d in range(2, 300):
        D = 3*(d-1)
        c = d*d + d-1
        if c*c > D**3:
            law = {}
            for t in range(3):
                for a in range(1, d):
                    v = [0]*3
                    v[t] = a
                    x = tuple((v[j-1], v[j]) for j in range(3))
                    law[x, x] = 1
            n, _, r1, r2 = costs(law)
            lam2 = 27*(d-1)**2
            assert lam2**(2*n)*3**n == r1
            assert lam2**(6*n)*3**(3*n) == r2
            print('補助評価 tr(RL) ≤ D^(3/2) の族内最小反例 d,D,c',
                  d, D, c, '両本式の差 (bit)', log2(3)/2)
            return
    raise AssertionError()


if __name__ == '__main__':
    exhaustive('二値、各重み 0/1/2', binary())
    exhaustive('箱、台の大きさ 1..3、二通りの分布', hidden())
    print('Gram の異なる入力数と各入力の補完数', completion.cache_info().currsize,
          len(COMPLETIONS))
    for dims in ((1, 1, 2), (2, 3, 5), (1, 2, 37)):
        equality(dims)
    for d in (2, 4, 8, 16):
        pauli(d, 2)
    pauli(4, 4)
    cross()
```

```text
二値、各重み 0/1/2 重み表数 6560 A>0 6144 A>0 で等号 [16, 16] A>0 で等号以外の最小差 (bit) [0.4591479170272448, 0.4591479170272448]
箱、台の大きさ 1..3、二通りの分布 重み表数 6606 A>0 4860 A>0 で等号 [12, 12] A>0 で等号以外の最小差 (bit) [0.2344538297564781, 0.19988187830635398]
Gram の異なる入力数と各入力の補完数 2323 49
直和・非自明な箱、両式等号 (1, 1, 2) λ² 4
直和・非自明な箱、両式等号 (2, 3, 5) λ² 900
直和・非自明な箱、両式等号 (1, 2, 37) λ² 5476
対独立 d,m 2 2 対の数 64 両式の差 (bit) 2.5
対独立 d,m 4 2 対の数 1024 両式の差 (bit) 2.5
対独立 d,m 8 2 対の数 16384 両式の差 (bit) 2.5
対独立 d,m 16 2 対の数 262144 両式の差 (bit) 2.5
対独立 d,m 4 4 対の数 4096 両式の差 (bit) 5.0
補助評価 tr(RL) ≤ D^(3/2) の族内最小反例 d,D,c 22 63 505 両本式の差 (bit) 0.792481250360578
```

</details>

<details>
<summary>群の指標による検査の独立反証</summary>

[有限計算で支持された予想] 交代群、線形群と、二件を連動させる例。$A_5$ の許可入力 212,400 個で 6,912,000 候補を調べ、周辺確率による再割当てを試す。$D$ は既知の指標表の値を入力。大きい交代群は個数でまとめている。全辞書の最適化ではない。末尾の行列試験は指数の数値条件だけで、元の群の承認の実現を示さない。

```python
from array import array
from collections import Counter
from itertools import permutations, product
from math import factorial, log2, fsum


def alternating(m):
    return [g for g in permutations(range(m))
            if sum(g[i] > g[j] for i in range(m) for j in range(i + 1, m)) % 2 == 0]


def linear3():
    # GL(3,2) の非零ベクトルへの作用。点番号は 0,...,6。
    out = []
    for a, b, c in permutations(range(1, 8), 3):
        if a ^ b != c:
            out.append(tuple(v - 1 for v in (a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)))
    return out


def special_linear2():
    # SL(2,5) の非零ベクトルへの忠実な作用。中心の -I も区別する。
    pts = list(product(range(5), repeat=2))[1:]
    return [tuple(pts.index(((a*x + b*y) % 5, (c*x + d*y) % 5)) for x, y in pts)
            for a, b, c, d in product(range(5), repeat=4) if (a*d - b*c) % 5 == 1]


def entropy(freq):
    total = sum(freq.values())
    return -fsum(p * log2(p) for n in freq.values() if (p := n/total))


def check(name, N, D, n, h, joint=None):
    rhs = n*(11*log2(D) + 8*log2(1 - 1/N))/7
    print(f"{name:34} n={n} sumH={h:.8f} rhs={rhs:.8f} excess={h-rhs:.8f}",
          "" if joint is None else f"joint={joint:.8f}")
    assert h > rhs + 1e-8


def group_check(group, N):
    m = len(group[0])
    S = set(group)
    assert len(S) == len(group) == N and tuple(range(m)) in S
    assert all(tuple(x[y[j]] for j in range(m)) in S for x in S for y in S)
    assert all(sorted(g) == list(range(m)) for g in group)
    assert all(Counter(g[t] for g in group) == Counter(dict.fromkeys(range(m), N//m))
               for t in range(m))


def first_bit(a, c, m):
    j = (a ^ c) & -(a ^ c)
    return sum(1 << i for i in range(m) if (i & j) == (a & j))


def act(name, G, N, D):
    """F=xyz に対し F(t)≠t，a=x^-1(t)，c=x^-1 F(t)，b=z(t)。
    記録は (t,S), (S,b), (b,t)。復号集合は x^-1(t)∈S，y(b)∉S，z(t)=b。
    三つの条件で xyz(t)≠t。任意の (F,x,z) から y は一意。
    b は (F,x) に独立な一様分布なので z の全走査を集約する。
    """
    group_check(G, N)
    m = len(G[0])
    ts = Counter()
    for f in G:
        t = next((j for j in range(m) if f[j] != j), None)
        if t is None:
            continue
        for inv_x in G:
            a, c = inv_x[t], inv_x[f[t]]
            s = first_bit(a, c, m)
            assert s >> a & 1 and not s >> c & 1
            ts[t, s] += 1
    assert sum(ts.values()) * N == N*N*(N - 1)
    T, S = Counter(), Counter()
    for (t, s), w in ts.items():
        T[t] += w
        S[s] += w
    cost = entropy(ts) + entropy(T) + entropy(S) + 2*log2(m)
    # この方式では第2、第3記録のそれぞれが b を含む。整数でも下界と比較。
    assert m**14 * N**8 >= D**11 * (N - 1)**8
    check(name, N, D, 1, cost, entropy(ts) + log2(m))
    return ts, cost


def optimize_a5(G, baseline):
    """A5 の全 212400 入力に対し、動く点・有向切断の全選択を許す。
    直前の三周辺確率の積が最大の記録を採る。最小値の保証はない。
    """
    m, N = 5, 60
    size = 1 << m
    labels = [(t*size + s, s*m + b, b*m + t)
              for t, s, b in product(range(m), range(size), range(m))]
    candidates = {}
    for t, b, a, c in product(range(m), repeat=4):
        if a != c:
            candidates[t, b, a, c] = [((t*size + s)*m + b)
                                       for s in range(1, size) if s >> a & 1 and not s >> c & 1]
    rows, start = [], Counter()
    for inv_x, y, z in product(G, repeat=3):
        row = array("H")
        for t, b in enumerate(z):
            a, c = inv_x[t], y[b]
            if a != c:
                if not row:
                    start[(t*size + first_bit(a, c, m))*m + b] += 1
                row.extend(candidates[t, b, a, c])
        if row:
            rows.append(row)
    assert len(rows) == N*N*(N - 1) == sum(start.values())
    assert sum(map(len, rows)) == N**3 * (m - 1) * 2**(m - 2)
    print("A5 入力数", len(rows), "候補総数", sum(map(len, rows)))
    counts = start
    last = float("inf")
    for step in range(9):
        freqs = [Counter() for _ in range(3)]
        for key, w in counts.items():
            for i, label in enumerate(labels[key]):
                freqs[i][label] += w
        h = fsum(map(entropy, freqs))
        if step == 0:
            assert abs(h - baseline) < 1e-10
        elif abs(h - last) < 1e-11:
            break
        assert h <= last + 1e-10
        check(f"A5 周辺確率による再割当て {step}", N, 3, 1, h, entropy(counts))
        last = h
        u, v, w = freqs
        weights = [u[a]*v[b]*w[c] for a, b, c in labels]
        counts = Counter(max(row, key=weights.__getitem__) for row in rows)
    return h


def greedy(source, sets):
    """重みつきの有限集合被覆。各時点で未被覆の質量が最大の集合を取る。"""
    rem, answer = dict(source), Counter()
    while rem:
        best = max(sets, key=lambda s: sum(rem.get(x, 0) for x in sets[s]))
        answer[best] += sum(rem.pop(x, 0) for x in sets[best])
        assert answer[best] > 0
    return answer


def block_a5(G, n=2):
    """二座標の選択を連動させる。各座標で A5 は 2 重推移的なので、
    (t1,t2) 決定後の (a_i,c_i) は相異なる点の一様な順序対で座標間独立。
    さらに b ベクトルが独立一様。入力は R^2 上で全数を重み付き集約。
    """
    m = 5
    moves = Counter(tuple(i for i in range(m) if g[i] != i) for g in G)
    assert moves.pop(()) == 1
    pairs = list(permutations(range(m), 2))
    for a, c in pairs:
        assert Counter((g[a], g[c]) for g in G) == Counter(dict.fromkeys(pairs, 3))
    mass = Counter({(a, c): u*v for a, u in moves.items() for c, v in moves.items()})
    t_sets = {t: [p for p in mass if all(i in s for i, s in zip(t, p))]
              for t in product(range(m), repeat=n)}
    T = greedy(mass, t_sets)
    cuts = {s: [(a, c) for a, c in pairs if s >> a & 1 and not s >> c & 1]
            for s in range(1, 2**m - 1)}
    s_sets = {(i, j): list(product(a, b)) for i, a in cuts.items() for j, b in cuts.items()}
    S = greedy(Counter(product(pairs, repeat=n)), s_sets)
    assert sum(S.values()) == 20**n and sum(T.values()) == 59**n
    assert sum(T.values()) * sum(S.values()) * m**n * (3*12)**n == (60**2*59)**n
    B = n*log2(m)
    check("A5 二座標の同時選択", 60, 3, n, 2*(entropy(T)+entropy(S)+B), entropy(T)+entropy(S)+B)
    # 共有乱数で、二つの座標を同時に反転するかを選択。復号に乱数は不要。
    # 入力の座標順を交換して上記の選択を行い、結果を元の順に戻す操作。
    ts = Counter()
    for t, u in T.items():
        for s, v in S.items():
            ts[t, s] += u*v
            ts[t[::-1], s[::-1]] += u*v
    t_mix, s_mix = Counter(), Counter()
    for (t, s), w in ts.items():
        t_mix[t] += w
        s_mix[s] += w
    check("A5 二座標の共有乱数", 60, 3, n, entropy(ts)+entropy(t_mix)+entropy(s_mix)+2*B,
          entropy(ts)+B)


def extreme(degree):
    """A_m。最初に動く点と最下位の相違ビットで分離する。m は 2 の冪。
    A_m の非自明複素既約表現の最小次元 m-1 を使用 (m>=8)。
    先頭 j 点を固定する偶置換は (m-j)!/2 個 (m-j>=2)。
    相違ビット j と向きごとに、指定された a に対応する c は m/2^(j+1) 個。
    """
    m = degree
    assert m >= 8 and m.bit_count() == 1
    N = factorial(m)//2
    fixed, total = N, 0
    terms = []
    for j in range(m-2):
        after = fixed//(m-j)
        w = fixed - after
        total += w
        if p := w/(N-1):
            terms.append(-p*log2(p))
        fixed = after
    S = Counter({(j, side): (m//2)*(m >> (j+1))
                 for j in range(m.bit_length()-1) for side in (0, 1)})
    assert total == N-1 and sum(S.values()) == m*(m-1)
    cost = 2*(fsum(terms)+entropy(S)+log2(m))
    check(f"A_{m}", N, m-1, 1, cost, cost/2)
    print("  sumH/log2 D", cost/log2(m-1))


def matrix_test(q, r):
    """抽象行列の反証試験。実群の記録ではない。
    M=q sqrt(r) E_ab ⊗ W_uv。W_uv e_j = (-1)^(v・j) e_(j xor u)。
    三つの (a,b) は有向三角形を作り、(u,v) の xor 和は 0。
    各行列のベクトル化の二次モーメントは単位行列。符号は絶対値で扱う。
    """
    assert r.bit_count() == q.bit_count() == 1
    keys = list(product(range(r), repeat=2))
    W = {(u, v): [(j ^ u, (-1)**((j & v).bit_count() % 2)) for j in range(r)]
         for u, v in keys}
    for a, b in product(keys, repeat=2):
        hs = sum(s*t for (i, s), (j, t) in zip(W[a], W[b]) if i == j)
        assert hs == r*(a == b)
    nonzero = sum_sq = 0
    for a, b, c in product(keys, repeat=3):
        trace = 0
        for j, (k, s) in enumerate(W[c]):
            l, t = W[b][k]
            i, u = W[a][l]
            trace += (j == i)*s*t*u
        assert abs(trace) == r * (a[0] ^ b[0] ^ c[0] == a[1] ^ b[1] ^ c[1] == 0)
        nonzero += bool(trace)
        sum_sq += trace**2
    assert nonzero == r**4
    dim = q*r
    plate = q*q*r
    assert (plate*r) == dim**2
    assert sum_sq * q**3 * plate**3 == dim**3 * (dim**2)**3
    Q, R = q.bit_length()-1, r.bit_length()-1
    L = 6*Q + 5*R
    A = 6*(Q + R)
    pair_sum = 3*Q
    T = 3*Q + 2*R
    assert 2**L == r*r*plate**3
    assert 2*pair_sum + 5*A == 6*L and 2*T + A == 2*L
    if r == q**3:
        H = A + T
        assert 2*H == 3*L + pair_sum and 7*H == 11*L
    print(f"行列のみ q={q} r={r} L={L} A={A} 三対の和={pair_sum} 全相関={T}")


if __name__ == "__main__":
    A5 = alternating(5)
    _, base = act("A5", A5, 60, 3)
    act("GL(3,2)", linear3(), 168, 3)
    act("SL(2,5)", special_linear2(), 120, 2)
    act("A6", alternating(6), 360, 5)
    optimize_a5(A5, base)
    block_a5(A5)
    for degree in (8, 64, 1024, 16384):
        extreme(degree)
    for q, r in ((1, 1), (8, 1), (1, 8), (2, 8)):
        matrix_test(q, r)
```

```text
A5                                 n=1 sumH=10.87777699 rhs=2.46294388 excess=8.41483312 joint=5.43888850
GL(3,2)                            n=1 sumH=11.68264770 rhs=2.48081178 excess=9.20183592 joint=5.84132385
SL(2,5)                            n=1 sumH=15.12258677 rhs=1.55763105 excess=13.56495572 joint=7.56128440
A6                                 n=1 sumH=11.40569094 rhs=3.64415779 excess=7.76153314 joint=5.70284547
A5 入力数 212400 候補総数 6912000
A5 周辺確率による再割当て 0                   n=1 sumH=10.87777699 rhs=2.46294388 excess=8.41483312 joint=5.43888850
A5 周辺確率による再割当て 1                   n=1 sumH=10.79499327 rhs=2.46294388 excess=8.33204939 joint=5.39563576
A5 周辺確率による再割当て 2                   n=1 sumH=10.75132109 rhs=2.46294388 excess=8.28837721 joint=5.37467873
A5 周辺確率による再割当て 3                   n=1 sumH=10.73483971 rhs=2.46294388 excess=8.27189583 joint=5.36550186
A5 周辺確率による再割当て 4                   n=1 sumH=10.72897874 rhs=2.46294388 excess=8.26603487 joint=5.36180588
A5 二座標の同時選択                        n=2 sumH=19.98688853 rhs=4.92588775 excess=15.06100077 joint=9.99344426
A5 二座標の共有乱数                        n=2 sumH=20.95188853 rhs=4.92588775 excess=16.02600077 joint=10.47594426
A_8                                n=1 sumH=12.01986638 rhs=4.41147595 excess=7.60839043 joint=6.00993319
  sumH/log2 D 4.28156279122452
A_64                               n=1 sumH=18.00004871 rhs=9.39286845 excess=8.60718026 joint=9.00002435
  sumH/log2 D 3.011411367371745
A_1024                             n=1 sumH=26.00000002 rhs=15.71207068 excess=10.28792934 joint=13.00000001
  sumH/log2 D 2.6003665418026705
A_16384                            n=1 sumH=34.00000000 rhs=21.99986162 excess=12.00013838 joint=17.00000000
  sumH/log2 D 2.428586704001411
行列のみ q=1 r=1 L=0 A=0 三対の和=0 全相関=0
行列のみ q=8 r=1 L=18 A=18 三対の和=9 全相関=9
行列のみ q=1 r=8 L=15 A=18 三対の和=0 全相関=6
行列のみ q=2 r=8 L=21 A=24 三対の和=3 全相関=9
```

</details>

<details>
<summary>二段冪零群で同じ剰余類の持ち上げが一致しない場合</summary>

[有限計算で支持された予想] 整数 Heisenberg 群の 2, 3, 4 による還元と、2 での還元二つの直積で全ての部分群、真包含、方向を検査。新しい同一視に関しては一つの代表だけでは判別できない。

```python
from collections import deque
from itertools import product


def heis(n):
    pts = list(product(range(n), repeat=3))

    def op(g, h):
        a, b, c = g
        x, y, z = h
        return (a+x) % n, (b+y) % n, (c+z+a*y) % n

    return pts, op, [(1, 0, 0), (0, 1, 0)]


def cartesian(group, other):
    a, op, gens = group
    b, oq, others = other
    return (list(product(a, b)), lambda g, h: (op(g[0], h[0]), oq(g[1], h[1])),
            [(x, b[0]) for x in gens] + [(a[0], y) for y in others])


def bits(mask):
    while mask:
        t = mask & -mask
        yield t.bit_length() - 1
        mask ^= t


def all_subgroups(table):
    """単位元を 0 に置いた有限群。部分群をビット集合で返す。"""
    n = len(table)
    found = {1: ()}
    waiting = deque([1])
    while waiting:
        h = waiting.popleft()
        gens = found[h]
        left = (1 << n) - 1 - h
        while left:
            x = (left & -left).bit_length() - 1
            # Hx の全元は H とともに同じ部分群を生成する。
            left &= ~sum(1 << table[g][x] for g in bits(h))
            newgens = gens + (x,)
            closure = 1
            todo = [0]
            for g in todo:
                for s in newgens:
                    k = table[g][s]
                    if not (closure >> k & 1):
                        closure |= 1 << k
                        todo.append(k)
            if closure not in found:
                found[closure] = newgens
                waiting.append(closure)
    return sorted(found, key=int.bit_count)


def experiment(label, group):
    pts, op, gens = group
    n = len(pts)
    idx = {x: i for i, x in enumerate(pts)}
    table = [[idx[op(g, h)] for h in pts] for g in pts]
    inv = [row.index(0) for row in table]
    steps = [idx[s] for s in gens] + [inv[idx[s]] for s in gens]
    dist = [n] * n
    dist[0] = 0
    todo = [0]
    for g in todo:
        for x in steps:
            gx = table[g][x]
            if dist[gx] == n:
                dist[gx] = dist[g]+1
                todo.append(gx)
    assert len(todo) == n
    conj = [[table[table[g][q]][inv[g]] for g in range(n)] for q in range(n)]
    subgroups = all_subgroups(table)
    memberships = {j: [sum(1 << g for g, c in enumerate(row) if j >> c & 1)
                        for row in conj] for j in subgroups}
    pairs = tests = mixed = 0
    witness = None
    for j in subgroups:
        cosets = {sum(1 << table[g][x] for g in bits(j)) for x in range(n)}
        assert len(cosets) * j.bit_count() == n
        for q, cj in enumerate(memberships[j]):
            if not cj:
                continue
            m, rem = divmod(n, cj.bit_count())
            assert rem == 0
            translates = {sum(1 << table[g][x] for g in bits(cj)) for x in range(n)}
            assert len(translates) == m
            assert sum(t.bit_count() for t in translates) == n
            assert all((k & cj) in (0, k) for k in cosets)
            assert min(dist[x] for x in bits(cj)) <= m - 1
        for h in subgroups:
            if h == j or h & ~j:
                continue
            pairs += 1
            radius = min(dist[x] for x in bits(j & ~h))
            for q, (ch, cj) in enumerate(zip(memberships[h], memberships[j])):
                tests += 1
                assert not ch & ~cj
                bad = cj & ~ch
                if not bad:
                    continue
                proj = sum(k for k in cosets if k & bad)
                m = n // cj.bit_count()
                assert proj.bit_count() * m <= n
                assert min(dist[g] for g in bits(bad)) <= 3*m - 2
                assert radius <= dist[q] + 6*m - 4
                if proj != bad:
                    mixed += 1
                    if witness is None and j.bit_count() < n:
                        # 同じ Jg に良い持ち上げと悪い持ち上げが混在する。
                        k = next(k for k in cosets if k & bad and k & ch)
                        witness = ([pts[x] for x in bits(h)], [pts[x] for x in bits(j)],
                                   pts[q], pts[next(bits(k & ch))], pts[next(bits(k & bad))])
    print(label, "部分群", len(subgroups), "真包含", pairs, "検査", tests,
          "持ち上げで差", mixed)
    if witness is not None and label == "Heis(4)":
        print("H, J, q, 良い代表, 悪い代表", witness)
    return tests


if __name__ == "__main__":
    tests = sum(experiment(f"Heis({n})", heis(n)) for n in [2, 3, 4])
    tests += experiment("Heis(2)×Heis(2)", cartesian(heis(2), heis(2)))
    print("全検査数", tests)
```

```text
Heis(2) 部分群 10 真包含 24 検査 192 持ち上げで差 8
Heis(3) 部分群 19 真包含 51 検査 1377 持ち上げで差 72
Heis(4) 部分群 77 真包含 689 検査 44096 持ち上げで差 1052
H, J, q, 良い代表, 悪い代表 ([(0, 0, 0), (2, 0, 0)], [(0, 0, 0), (0, 0, 2), (0, 1, 0), (0, 1, 2), (0, 2, 0), (0, 2, 2), (0, 3, 0), (0, 3, 2), (2, 0, 0), (2, 0, 2), (2, 1, 0), (2, 1, 2), (2, 2, 0), (2, 2, 2), (2, 3, 0), (2, 3, 2)], (2, 0, 0), (0, 0, 1), (0, 1, 1))
Heis(2)×Heis(2) 部分群 389 真包含 6249 検査 399936 持ち上げで差 12056
全検査数 445601
```

</details>

<details>
<summary>窓の最小費用と、端を固定せずに配った場合の失敗</summary>

[有限計算で支持された予想] $n$ 点の円で二値列 $z$ から各地点で $(z_i,1-z_{i+d},z_i\oplus z_{i+d})$。初めの二つの値は別々の記録から許可を読み、第二の値と $d$ 先の第一の値がともに 1 になることを禁止。第三は三値で 2 を禁じ、許可は単点か全体。二記録から第三の許可と第一の旧値を読む。76 条件で記録を全列挙。別に 3,438 組で端の固定を試した。

```python
from functools import lru_cache
from itertools import product


@lru_cache(None)
def partitions(m):
    if not m:
        return ((),)
    return tuple(prefix + (i,) for prefix in partitions(m - 1)
                 for i in range(max(prefix, default=-1) + 2))


def words(n, d, window, b):
    single = sorted({tuple((z[i], 1-z[(i+d) % n], z[i] ^ z[(i+d) % n])
                           for i in window) for z in product(range(2), repeat=n)})
    return [sum(samples, ()) for samples in product(single, repeat=b)]


def edges(n, d, window, b):
    index = {v: j for j, v in enumerate(window)}
    return [(offset+i, offset+index[(v+d) % n])
            for offset in range(0, b * len(window), len(window))
            for i, v in enumerate(window) if (v+d) % n in index]


def one_record(samples, pairs, side):
    # 片方の記録を全情報と仮定しても成立しない候補だけを先に除く。
    good = []
    for rec in partitions(len(samples)):
        ones = [0] * (max(rec) + 1)
        for x, key in zip(samples, rec):
            ones[key] |= sum(t[side] << i for i, t in enumerate(x))
        if all(not ((ones[key] >> (j if side == 0 else i) & 1) and
                    (x[i][1] if side == 0 else x[j][0]))
               for x, key in zip(samples, rec) for i, j in pairs):
            good.append((len(ones), rec, tuple(ones[k] for k in rec)))
    return sorted(good)


def brute(n, d, window, b):
    samples = words(n, d, window, b)
    if len(samples) > 8:
        return None
    pairs = edges(n, d, window, b)
    rlist = one_record(samples, pairs, 0)
    slist = one_record(samples, pairs, 1)
    best = [10**10, 10**10]
    ac = [tuple((a, c) for a, _, c in x) for x in samples]
    for nr, r, aset in rlist:
        for ns, s, bset in slist:
            costs = nr * ns**2, ns
            if all(x >= y for x, y in zip(costs, best)):
                break
            # 許可は A,B では真値の和集合に縮小できる。
            if any((u >> j & 1) and (v >> i & 1)
                   for u, v in zip(aset, bset) for i, j in pairs):
                continue
            # C の単点出力と旧値 A の決定性を同時に検査。
            out = {}
            if any(out.setdefault((u, v), x) != x for u, v, x in zip(r, s, ac)):
                continue
            best = [min(x, y) for x, y in zip(costs, best)]
    assert best == [2**(2*len(window)*b + len(pairs)), 2**len(pairs)]
    return best


def verify_gluing(n, d, window, labels):
    nbr = {v: (v+d) % n for v in window}
    tile = dict(zip(window, labels))
    cross = [(i, j) for i, j in nbr.items() if j in tile and tile[i] != tile[j]]
    pieces = [{i for i in window if tile[i] == t} for t in range(max(labels)+1)]
    coords = [(sorted(f | {nbr[i] for i in f}), sorted(f & {nbr[i] for i in f}))
              for f in pieces]
    internal = {j for _, sc in coords for j in sc}
    raw_bits = sum(len(r) + 2*len(s) for r, s in coords)
    global_bits = 2*len(window) + sum(j in tile for j in nbr.values())
    assert raw_bits + len(cross) == global_bits
    for z in product(range(2), repeat=n):
        # 各復元器の入力は指定された記録だけを使う。
        r = {i: z[i] for rc, _ in coords for i in rc}
        s = {i: z[i] for _, sc in coords for i in sc}
        for i, j in nbr.items():
            if j in tile:
                may_a1 = j not in internal or r[j] == 1
                may_b1 = j not in s or s[j] == 0
                assert (may_a1 and may_b1) == ((i, j) in cross)
        s.update({j: z[j] for i, j in cross})
        for i, j in nbr.items():
            a = {r[i]} if i in nbr.values() else {0, 1}
            b = {1-s[j]} if j in tile else {0, 1}
            c = {r[i] ^ r[j]}
            assert z[i] in a and 1-z[j] in b and z[i] ^ z[j] in c and 2 not in c
            assert r[i] == z[i]
            if j in tile:
                assert not (1 in b and r[j] == 1)
    return bool(cross)


def run():
    trials = cuts = violations = 0
    for n in range(1, 7):
        for d in sorted({1, min(2, n), n}):
            for mask in range(1, 1 << n):
                f = tuple(i for i in range(n) if mask >> i & 1)
                if n <= 4:
                    for b in (1, 2, 3):
                        if brute(n, d, f, b) is None:
                            break
                        trials += 1
                for labels in partitions(len(f)):
                    cuts += 1
                    violations += verify_gluing(n, d, f, labels)
    print("全記録列挙による最小費用の検算", trials, "条件×2種類の重み")
    print("窓と分割", cuts, "補修前の禁止違反", violations, "補修後 0")
    print("n=2,d=1、単点の最小費用×2 は 4、全体では 6")
    assert brute(2, 1, (0,), 1) == [4, 1]
    assert brute(2, 1, (0, 1), 1) == [64, 4]


if __name__ == "__main__":
    run()
```

```text
全記録列挙による最小費用の検算 76 条件×2種類の重み
窓と分割 3438 補修前の禁止違反 1937 補修後 0
n=2,d=1、単点の最小費用×2 は 4、全体では 6
```

</details>

<details>
<summary>非正規部分群での 665 商と、禁止 11 を含む費用の検査</summary>

[有限計算で支持された予想] 整数 Heisenberg 群の点を $(a,b,c)$ とし、
$b\equiv0,\ c\equiv ta\bmod n$ を課した部分群を使う。
$x=(1,0,0)$ 方向の右移動は $(b,c-ab-ta)$ の第二成分を $-(b+t)$ だけ動かす。
入力は次の四部門の安全な配置全体。

| 部門 | 候補と Law | 許可と記録 |
| --- | --- | --- |
| A | 二値で $x$ 方向の一致 | 全ての非空集合から $R$ だけで選ぶ |
| B | 二値で $x$ 方向の連続した 1 を禁止 | 全ての非空集合から $S$ だけで選ぶ |
| C | 自由な三値 | 単点・二元集合から $T$ だけで選ぶ |
| D | 自由な二値 | 全体を許可し $RS,RT,ST$ の各対で元の値を復元 |

一地点当たりの $x$ 軌道数を $a'$、極大独立集合数の対数を全点数で割ったものを $h$、
$c'=\log(3/2)$ とする。A は単点を強制される。B の各許可は 1 を許す点が独立集合なので
極大独立集合を二つ含めない。C は二元集合を独立に引く被覆で $c'$ に漸近する。
記録率を $r,s,u$ とすると、二種類ずつ読んで数えれば
$r+s\ge a'+h+1,\ r+u\ge a'+c'+1,\ s+u\ge h+c'+1$。
三式を順に $1/2,1/2,3/2$ 倍して足し、D を二分して各半分とその排他的論理和を別々の記録に載せると
$r+2s+2u$ の下限 $a'+2h+2c'+5/2$ を得る。
長さ $j$ の閉路の極大独立集合数は $j=1,2,3,4$ で $1,2,3,2$、$j\ge5$ で二つ前と三つ前の和。
実際 $j\ge2$ なら $11$ と $000$ を禁じた巡回列であり、$00,01,10$ の順で
直近二文字を覚える遷移行列の $j$ 乗の跡である。特性多項式は $t^3-t-1$。
長さ 1 は自己ループがあるため空集合だけになり、漸化式の初期値には入れない。
$\rho^3=\rho+1,\rho>1$ とするとこの数は $\rho^j$ の半分以上二倍以下（初期値と帰納法）。
これより $|h-\log\rho|\le a'$。閉路の総数を数えると
$a'=\sum_{s\bmod n}\gcd(n,s)/n^2\le2/\sqrt{n}$（約数ごとに $n$ 以下）。

```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, log2, prod

COST_C = log2(1.5)


def mul(g, h):
    a, b, c = g
    u, v, w = h
    return a + u, b + v, c + w + a * v


def inv(g):
    a, b, c = g
    return -a, -b, a * b - c


def in_group(n, t, g):
    a, b, c = g
    return b % n == (c - t * a) % n == 0


def coset(n, t, g):
    a, b, c = g
    return b % n, (c - a * (b + t)) % n


def direct_orbits(n, t):
    points = set(product(range(n), repeat=2))
    histogram = Counter()
    while points:
        first = v = next(iter(points))
        size = 0
        while True:
            points.remove(v)
            step = mul((0, *v), (1, 0, 0))
            v = coset(n, t, step)
            assert in_group(n, t, mul(step, inv((0, *v))))
            size += 1
            if v == first:
                break
        histogram[size] += 1
    return histogram


def gcd_orbits(n, t):
    hist = Counter()
    for row in range(n):
        step = gcd(row + t, n)
        hist[n // step] += step
    assert sum(m * v for m, v in hist.items()) == n * n
    assert hist[1] == n
    return hist


def perrin(m):
    if m == 1:
        return 1
    a, b, c = 3, 0, 2
    for _ in range(m):
        a, b, c = b, c, a + b
    return a


def paths(m):
    a, b, c = 1, 1, 2
    for _ in range(m):
        a, b, c = b, c, a + b
    return a


def brute_robust(m, cycle, equality):
    """全3^m個の許可を独立選択で検査する。同じ点の重複を統合しない。"""
    edges = [(i, (i + 1) % m) for i in range(m if cycle else m - 1)]

    def ok(box):
        return all((x == y if equality else not (x and y))
                   for i, j in edges for x in box[i] for y in box[j])

    boxes = [box for box in product(((0,), (1,), (0, 1)), repeat=m) if ok(box)]
    covered = {frozenset(product(*box)) for box in boxes}
    maximal = [b for b in covered if not any(b < big for big in covered)]
    # 極大の許可直積ごとに、その直積だけに含まれる入力があれば
    # 任意の件数 b でちょうど len(maximal)^b 個が必要。
    counts = Counter(word for box in maximal for word in box)
    assert all(any(counts[w] == 1 for w in box) for box in maximal)
    return len(maximal)


def covers_c(length):
    """C の許可直積の最小被覆数。各候補をビット集合で表す。"""
    words = list(product(range(3), repeat=length))
    masks = [sum(1 << j for j, w in enumerate(words)
                 if all(u != v for u, v in zip(w, omission))) for omission in words]
    by_word = [[mask for mask in masks if mask >> i & 1] for i in range(len(words))]

    def solve(rest, remaining):
        if not rest:
            return True
        if remaining * (2 ** length) < rest.bit_count():
            return False
        i = (rest & -rest).bit_length() - 1
        return any(solve(rest & ~mask, remaining - 1) for mask in by_word[i])

    # 各座標の色の対称性で最初の直積は固定できる。
    for size in range(1, len(masks) + 1):
        if solve(((1 << len(words)) - 1) & ~masks[0], size - 1):
            return size
    raise AssertionError


def plastic_bits():
    lo, hi = 1.0, 2.0
    for _ in range(60):
        x = (lo + hi) / 2
        if x ** 3 > x + 1:
            hi = x
        else:
            lo = x
    return log2((lo + hi) / 2)


def check_shared():
    # D の2件分について各一種類を消しても復元できる。
    triples = [(i, j, i ^ j) for i, j in product(range(2), repeat=2)]
    assert all(len({r[:k] + r[k+1:] for r in triples}) == 4 for k in range(3))
    # 件数1、単点で D のどの二種類からも復号可能な費用を全探索。
    best = min(a * b**2 * c**2 for a, b, c in product((1, 2), repeat=3)
               if min(a*b, a*c, b*c) >= 2)
    assert best == 8 and log2(best) > 2.5


def exact_counts(n, t):
    hist = gcd_orbits(n, t)
    return sum(hist.values()), prod(perrin(m) ** v for m, v in hist.items())


def run():
    for m in range(1, 11):
        assert brute_robust(m, True, True) == 2
        assert brute_robust(m, False, True) == (1 if m == 1 else 2)
        assert brute_robust(m, True, False) == perrin(m)
        assert brute_robust(m, False, False) == paths(m)
    counts = [covers_c(m) for m in (1, 2, 3)]
    assert counts == [2, 3, 5]
    check_shared()
    print("許可直積の全探索は長さ1〜10の道・閉路、Cの最小被覆数", counts)
    print("D だけの費用は1件で3、2件で件当たり2.5")
    for n in range(2, 37):
        for t in range(n):
            assert direct_orbits(n, t) == gcd_orbits(n, t)
    print("直接軌道検算", sum(range(2, 37)), "商")
    h_inf = plastic_bits()
    limit = 2 * h_inf + 2 * COST_C + 2.5
    print(f"極限での理論値  A=0 B={h_inf:.10f} 合成={limit:.10f}")
    # Bだけで極限を上回る最小の n を丸め誤差なしで探索。
    # 1.324717 < ρ < 1.324718 は整数演算で確認する。
    lo = Fraction(1324717, 1000000)
    hi = Fraction(1324718, 1000000)
    assert lo**3 - lo < 1 < hi**3 - hi
    above = []
    for n in range(2, 16):
        _, count = exact_counts(n, 0)
        assert count < lo ** (n * n) or count > hi ** (n * n)
        if count > hi ** (n * n):
            above.append(n)
    assert above == [15]
    print("Bで上回る最初の n=15, 極大独立集合数", exact_counts(15, 0)[1])
    print("n, t, 自己ループの行, A, B, 合成, 合成と極限の差")
    for n in [2, 3, 5, 6, 15, 30, 60, 210, 997, 2310, 30030, 510510]:
        t = isqrt(n*n // 2)
        hist = gcd_orbits(n, t)
        assert hist == gcd_orbits(n, 0)
        a = sum(hist.values()) / (n*n)
        h = sum(v * log2(perrin(m)) for m, v in hist.items()) / (n*n)
        val = a + 2 * h + 2 * COST_C + 2.5
        assert abs(val - limit) <= 3 * a <= 6 / n**0.5
        print(n, t, -t % n, *(f"{p:.10f}" for p in [a, h, val, val - limit]))


if __name__ == "__main__":
    run()
```

```text
許可直積の全探索は長さ1〜10の道・閉路、Cの最小被覆数 [2, 3, 5]
D だけの費用は1件で3、2件で件当たり2.5
直接軌道検算 665 商
極限での理論値  A=0 B=0.4056852314 合成=4.4812954642
Bで上回る最初の n=15, 極大独立集合数 6590584018137744000000000000
n, t, 自己ループの行, A, B, 合成, 合成と極限の差
2 1 1 0.7500000000 0.2500000000 4.9199250014 0.4386295372
3 2 1 0.5555555556 0.3522138890 4.9299083351 0.4486128709
5 3 2 0.3600000000 0.3715084952 4.7729419918 0.2916465276
6 4 2 0.4166666667 0.3884362831 4.8634642344 0.3821687702
15 10 5 0.2000000000 0.4107220661 4.6913691337 0.2100736695
30 21 9 0.1500000000 0.4105090812 4.6409431638 0.1596476996
60 42 18 0.1000000000 0.4028510000 4.5756270015 0.0943315373
210 148 62 0.0397959184 0.4062279766 4.5221768729 0.0408814087
997 704 293 0.0020050120 0.4052783254 4.4824866643 0.0011912001
2310 1633 677 0.0069067296 0.4057332981 4.4882983272 0.0070028630
30030 21234 8796 0.0010217056 0.4056892828 4.4823252726 0.0010298084
510510 360985 149525 0.0001166653 0.4056854663 4.4814125994 0.0001171352
```

</details>

<details>
<summary>商で重なる位置の順序と、復元後の局所検査</summary>

[有限計算で支持された予想] 8 元群の全部分群と位置、三つの候補集合と二方向で、二つの候補列の全順序を調べた。復元検査は隣り合う 1 の禁止を課した三角形で全提案を試した。

```python
from itertools import product,permutations
from fractions import Fraction
from collections import Counter
# The two choices of symmetric neighborhoods in the mod-2 Heisenberg group.
P=list(product(range(2),repeat=3))
def mul(i,j):
    a,b,c=P[i]
    u,v,w=P[j]
    return P.index((a^u,b^v,c^w^(a&v)))
G=range(len(P))
hs=[{g for g in G if m>>g&1} for m in range(1,256,2)]
hs=[H for H in hs if all(mul(g,h) in H for g in H for h in H)]
def test(H,L):
    rep=[min(mul(h,g) for h in H) for g in G]
    Q=sorted(set(rep))
    def act(v,g):
        return rep[mul(v,g)]
    C={v:{(w,j) for w,n in Counter(act(v,g) for g in L).items()
              for j in range(n)} for v in Q}
    D=(2,4)
    # Enumerate relative priorities on the union of each pair.
    pairs=0
    for v,d in product(Q,D):
        A,B=C[v],C[act(v,d)]
        fail=Fraction(len(A^B), len(A|B))
        exact=sum(next(t for t in order if t in A)!=
                  next(t for t in order if t in B)
                  for order in permutations(sorted(A|B)))
        from math import factorial
        assert fail==Fraction(exact,factorial(len(A|B)))
        assert fail<=Fraction(len(L^{mul(d,g) for g in L}),len(L))
        pairs+=1
    return pairs
print('subgroups, pairs',len(hs),sum(test(H,L) for H in hs
   for L in ({0,2,4},{0,2,4,6},{0,1,2,3})))

# Local checks of raw proposals violating the rule. 3-cycle at most one adjacent active.
opts=({0},{1},{0,1})
total=forced=0
for x in product(range(2),repeat=3):
    if sum(x)>1: continue
    for y in product(opts,repeat=3):
        clean=[y[i] if x[i] in y[i] else {x[i]} for i in range(3)]
        flag={i for i in range(3) if x[i] not in y[i]}
        for i in range(3):
            j=(i+1)%3
            if 1 in clean[i] and 1 in clean[j]:
                flag.update((i,j))
        out=[{x[i]} if i in flag else y[i] for i in range(3)]
        assert all(sum(v)<=1 for v in product(*out))
        assert all(x[i] in out[i] for i in range(3))
        total+=1
        forced+=bool(flag)
print('proposals, corrected',total,forced)
```

```text
subgroups, pairs 10 210
proposals, corrected 108 98
```

</details>

<a id="routing-choices"></a>
### 11.12　三段の経路を共同で切り替える（採否の検算前）

[開予想] **設計上の入力。** 以下の数字は容量計画の例で、実測や特定製品の既定値ではない。
仮想区画に配送する入口、再配分器、出口を別チームが管理する。各段は 32 ビットの番地を変換する。
上位 16 ビットの区画を一対一に振り替え、下位 16 ビットの位置には区画別の巡回加算を行う。
区画の消失・重複を禁じ、全単射はどれでも使える。変更前の出口の番号で正規化しておく。
段階移行で、各対象について **実際に一つ以上の区画が別の出口へ動く** ことを確認してから
旧経路の監視を縮小する。三段の変更が相殺して試験中のトラフィックが全て旧経路に戻れば違反となる。
どの区画を動かすかは供給者や顧客から来る各変更案が決める。承認側では固定しない。

[開予想] **操作順。** 変更前の共通状態から、適合する三表 $A,B,C$ の任意の組を承認に出せる。
審査時にはその三表を読める。後から切り離した三つの開発環境で各者は
自分の変更候補を選び直せる。審査から渡った記録と手元の新しい候補だけで各者は判定でき、
元の案を含む任意の独立な選び直しが同時に通る必要がある。
全体を読み直す権限が不要な一括の変更単位を選ぶ。事前の受理印だけを各者に渡して
一つずつ全体を再審査する方式は、このサービス水準を満たさない。
悪意ある虚偽報告の検出や別のバッチの記録を混ぜた再利用は別問題である。

[開予想] **二種類の分担。** 同じ三表の全ての組が対象である。

- 直結では、独立な配布単位がそのまま $A,B,C$ である。
  一部門内のラッパー、条件分岐、関数引数、圧縮表、索引、任意の共同作成法を許す。
  一つの部門が読める審査結果から、その部門だけで許可された表の集合が定まる。
- 共有では、独立な配布単位を $U=A,\ V=BA,\ P=CBA$ とし、
  稼働時には順に $U,\ VU^{-1},\ PV^{-1}$ を使う。積は右の写像を先に適用する。
  入口は $U$、再配分器は $U,V$、出口は $V,P$ を参照する。
  同じ版の複数の参照先を一つの目録で切り替える。
  何を独立に選び直すかが変わるため、導入には所有分担を変える権限が要る。
  他者の値を引数で共用して隣の実変換も自動で変える案には、直結の下界を使わない。
  費用順位はここで指定した直結と累積三表の二案の間で比べる。別の共用法については §11.18 で補う。

[開予想] **判定規則を先に固定する。** $b=1024$ 件一括。審査結果は一部門当たり
1 KiB と付帯情報 32 バイトまでの固定枠。付帯情報の全ビットも符号化に使ってよい。
本体の予算を 4 KiB に広げた場合も比べる。
これは現場での展開データと、切断しておく審査先への配布量を分ける設計である。
直前の特定の案に依存する状態・引数・共通番号・鍵・表の差分は、
どの経路で届いても読める部門の枠に全て入れる。
既に各部門が元の案の控えを持ち続ける運用にはこの下界を使わない。
判定対象の新しい候補自体は手元にあり、与えられた候補の可否を計算するコードを自由に選べる。

[開予想] ほかの価格も次のように定める。

1. 一つの展開環境で新旧二版の表と複製、承認表、逆引き、索引、作業領域に計 4 GiB。
   表の一行は区画番号と加算量の 4 バイト。欄の数、配置した複製数を掛けて課金する。
   生成する場合はプログラムも保管し、その大きさと作業領域を数える。
   各環境に計算手順・小表等で 16 MiB を確保し、全列挙した表をこの定額だけで置けるとはしない。
   変換の全行の参照・書込み・検査は一回の準備で $100\,b\,2^{16}$ 回まで。
   展開後も一回の通過で表の直接参照は 6 回までとする。計算時間の実測値には換算しない。
2. 整合した切替えを可能とする。途中の混在は認めず、旧版を戻せる。
   中間の番地を振り直して最終経路を保つ要求を、一回に変更元となる設定表二つまでの変更で扱う。
3. 以上を満たす方式の中で、最初の 1,024 回の振り直しまでの人による表の発行・移行審査件数を最小化する。
   既存の直結は既に管理中。共有案は少なくとも各件の $V,P$ を新しい管理対象として審査する。
   自動生成した派生表の再構築には上の計算・容量を課し、人の審査を別に要する場合はその件数も足す。
   費用の単位は担当者が別々に検査して確定する表であり、ファイルの書換え回数とは区別する。

[開予想] **二つの予測。** 三組の二者試験の下界だけなら小さい枠でも直結を排除できない。
新しい (11.8) なら小さい枠で全ての直結を排除し、共有案が採用可能になると予測する。
大きい枠なら動いた一区画を示す実装があり、短い運用では直結を残す。
採否には全権限での任意の分岐実装の下界と、記録以外の費用を含む実装の両方を必要とする。

### 11.13　小さい枠では移行し、大きい枠なら直結を残す

[紙上証明済み・査読通過] **独立性の意味。** 独立に承認する三表を保つ全ての実装で、各部門の
検証器に渡す現在案に依存した全ビット列を $Z_i$ とする。
そのとき読める共通の設定やプログラムがどれだけ大きくても、現在案と独立なら先に固定できる。
事前の乱数は全入力で成功を要求する限り固定できる。
事後の各部門の検証器に全ての候補を入れて受理するものを集めると一つの許可になる。
この列挙は証明にだけ使い、実行させない。部署内で件をまたぐ分岐や候補そのものを引数にした演算も含む。
従って §11.4 の対象である。

[紙上証明済み・査読通過] **小さい枠での不可能性。** $q=65536$ で、加算量が全て零、各表の置換が偶置換の入力だけでも
受理できなければならない。許可もその範囲に制限する。
交代群 $A_q$ の非自明複素既約表現の次元は $q-1$ 以上である。
実際、16 ビットの平行移動は偶数個の互換、可逆線形変換の生成元である一行の他行への加算も
偶数個の互換である。交代群の単純性により非自明な表現は平行移動の群を自明に写せない。
従ってその制限で一つの非自明指標が現れ、線形変換で移せば $q-1$ 個の全てが現れる。

[紙上証明済み・査読通過] $D\ge65535$、$|G|=65536!/2$ なので $\log D>15.999$、
$-\log(1-1/|G|)<0.001$。(11.8) より一件当たりの記録の総和は
$$
            \frac{11\cdot15.999-8\cdot0.001}{7}>25.14
              \quad\text{ビットを超える。}
$$
小さい枠は三者合計で $3\cdot1056\cdot8/1024=24.75$ ビット。
$D\le q-1$ でもある（置換表現の定数を除いた部分）から、従来の各対の
$\log D+\log(1-1/|G|)$ だけなら各対の枠 16.5 に反しない。
重複を除く実装に限定していない。保管した審査結果が一つでも、
生成し得る別の多数の許可が同じ候補を含むことはある。
プログラムのサイズ上限は生成できる重複数の同じ上限にはならない。
一部門側のラッパーを何層足しても小さい枠は通らない。

[紙上証明済み・査読通過] **二つの実装。**

1. 共有案では各表が全単射であることを手元で確認し、$P$ を発行する部門だけが
   動く区画の存在を検査する。任意の $U,V$ に対して三つの実変換の合成は $P$。
   許可の種類は一つで、採用の通知と版の情報に 32 バイトを使っても小さい枠に収まる。
   元の全ての案は可逆な計算でこの形にできる。承認の範囲を縮めて入力を捨てていない。
2. 大きい枠の直結では区画の置換を小文字で書いて、$cba(s)\ne s$ の一区画を探す。
   $u=a(s),v=b(u)$ を求め、三者に $(s,u),(u,v),(v,s)$ を順に渡す。
   各者は $a(s)=u,b(u)=v,c(v)\ne s$ のうち自分の一つだけを調べる。
   加算量は全て自由。他区画も全単射の範囲で自由で、各部門が別々に取り替えてよい。
   一件二つの 16 ビット値なので、付帯情報込みで $4\cdot1024+32=4128$ バイト。

[紙上証明済み・査読通過] **公開値と修復。** 下位の加算を可換環の加法に広げ、
置換ごとに $q$ 個の量を持つ $\mathbb G_a^q\rtimes S_q$ を考える。
実装は環を $\mathbb Z/65536\mathbb Z$ にしたもの。
合成と逆は各置換成分上で整数多項式であり、
$(A,B,C)\leftrightarrow(U,V,P)$ は公開値 $P$ 上の同型である。
どちらも公開要求の一次の像は $q$ 次元である。
例えば一部門内の加算値を設定値と補正値の和に分けて
その和だけを使うラッパーでは、加算値の射影に切断がある。
[n1027 定理 3.8](../../docs/note/n1027_shigure_v2_mathematical_foundations.md)
の $\Delta E=0$、一組の $q$ 欄を増やせば $\Delta G=q$ である。
共有案も $\Delta E=0$。差は次に述べる変更の台と独立承認の容量に現れる。

[紙上証明済み・査読通過] 中間の番地を非恒等な変換 $T$ で振り直し、入口の変換を $TA$ とし、
公開値 $P$ を保つ要求を取る。直結では $A$ を替えない限り不能。
$B,C$ を両方とも替えなければ、全単射の消去で $T=1$ が強制されてやはり不能。
$B$ を $BT^{-1}$ にすれば達成できる。従って変更を要求する集合
$\{A\},\{B,C\}$ を両方とも打つ最小数、すなわちこの要求での $\tau$ は 2。
一部門の中だけで加算を分けてもこの二つは残る。共有案は $U$ だけで済み、
変化があるので $\tau=1$ である。
共有した版への依存を価格に入れる必要がある。
例えば $U$ の変更中に旧 $U^{-1}$ を使う処理があればこの相殺は失われる。

[紙上証明済み・査読通過] **価格と採否。** 一表の一括分は 256 MiB。
直結の新旧六表は 1,536 MiB。共有では $U,V,P$ と $U^{-1},V^{-1}$ の五表を二版で
2,560 MiB。元の三表も変換用に同時に残すと 3,328 MiB。
各々に 16 MiB を足しても枠内である。
この計算は一環境でこの個数だけ物理的に保つ場合で、複製を追加すれば分も加算する。
索引は上位値での配列参照。各段の全単射検査には区画数ビットの作業領域を再利用できる。
三表の走査、二回の合成、二回の逆表作成、動く点の検索、
出力の再検査を含めても、例えば各走査につき一行の読書きと検査を 6 回として
14 走査以内である。全承認組を格納する表は使わない。
実行時は直結で 3 参照、共有で $1+2+2=5$ 参照。
版を指定して旧表を読む間に新版を組み立て、切替え後も旧版を戻せるようにする。

[紙上証明済み・査読通過] 直結は最初の 1,024 回の振り直しに 2,048 表を発行する。
共有では最初の二部門分の移行審査と以後の変更で少なくとも 3,072 表。
採用案では $U$ に既存の $A$ を使い、逆表の正しさは自動検査する。
従って広い枠で直結を維持する。小さい枠では採用順位が逆転し、共有を選ぶ。
$\tau\le2$ はどちらも満たす。ただし、初めの見通しに誤りがあった。
小さい枠での全件成功の否定には次節の別証があるため、この判断だけを
(11.8) 固有の工学上の波及とは認めない。
現在の価格で、ほかの容量に余裕がある場合の発行件数の同点は 2,048 回。
異なる原価に当てはめるときは保管、計算、審査と版管理をそれぞれ見積もり直す。

<details>
<summary>小さい表の全列挙と 16 ビット表の実装検査</summary>

[有限計算で支持された予想] 2–5 区画の全ての三表の組、16 ビット表 1,024 件の三つの配布枠。
再実行時間を抑えるため掲載した版では先頭と末尾の各 16 件で 65,536 区画の全行を復元する。
表は奇数倍と加算で作り、出口で末尾二行しか動かないものと全行が動くものを半々に入れる。
途中の加算一行を振り直し、直結で二表が必要なこと、共有で $V,P$ が不変なことを検査。
同じループで中間の件も検査するには最初の分岐条件を False にする。
その条件でも実行し、末尾は `shard rows, per team, edits 67108864 [4096, 4096, 4096] 1024`。全ての置換を試したのは小さい方だけである。

```python
from array import array
from itertools import permutations, product
from math import factorial

k=16
q,b=1<<k,1024
D=q-1
# Dimension lower bound; the following integer checks avoid logarithm rounding.
lower_log_ok = D**1000 > 2**15999
loss_ok = (1<<20)*2 < factorial(16)
assert lower_log_ok and loss_ok
# (1-2^-20)^1000 >= 1-1000*2^-20 > 1/2
assert 1-1000/2**20 > .5
for cap in (1056,4128):
    total=3*8*cap
    print('bytes/team, bits, old cut test, excluded, witness bytes',cap,total,
          total>=3*k*b//2,7000*total < b*(11*15999-8),4*b)
print('integer certificate',b*(11*15999-8)-7000*(3*8*1056))
print('resident MiB, including 16 MiB',[(n,n*b*q*4//2**20+16) for n in (6,10,13)])


# Separate check of all approvals allowing a moved shard, including all recombinations.
for n in range(2,6):
    P=tuple(permutations(range(n)))
    tests=hits=0
    for A,B,C in product(P,repeat=3):
        seen=False
        for s in range(n):
            u=A[s]
            v=B[u]
            if C[v]!=s:
                seen=True
                hits+=1
        tests+=seen
    m=factorial(n)
    assert tests==m*m*(m-1)
    assert hits==n*m*m*(m-m//n)
    print('size, accepted, allowed witnesses',n,tests,hits)

# Each row packs a 16-bit shard and a 16-bit rotation into one unsigned 32-bit cell.
mask=q-1
assert array('I').itemsize==4
def table(a,c,d):
    assert a&1
    return array('I',((((a*i+c)&mask)<<16) | ((d-i)&mask) for i in range(q)))

def inv(X):
    Y=array('I',[0])*q
    for i,v in enumerate(X):
        Y[v>>16]=(i<<16)|((-v)&mask)
    return Y

def compose(Y,X):
    ans=array('I',[0])*q
    for i,v in enumerate(X):
        w=Y[v>>16]
        ans[i]=(w&~mask)|((v+w)&mask)
    return ans

def check(X):
    return len({v>>16 for v in X})==q

def batch():
    rotations=0
    issued=[bytearray() for _ in range(3)]
    U=table(1,0,0)
    for j in range(b):
        if 16<=j<b-16:
            s=0 if j%2 else q-2
            u=s
            v=((2*j+1)*s+j)&mask
            for out,a,d in zip(issued,(s,u,v),(u,v,s)):
                out.extend(a.to_bytes(2,'little')+d.to_bytes(2,'little'))
            continue
        A=U
        B=table(2*j+1,j,3*j)
        V=compose(B,A)
        # Include a last pair transposition and a dense migration.
        P=table(1,0 if j%2==0 else j+1,j)
        if j%2==0:
            P[-2],P[-1]=P[-1],P[-2]
        IV=inv(V)
        C=compose(P,IV)
        assert check(B) and check(C)
        assert compose(V,inv(U))==B and compose(C,V)==P
        s=0 if j%2 else q-2
        u=A[s]>>16
        v=B[u]>>16
        assert C[v]>>16 != s
        for out,a,d in zip(issued,(s,u,v),(u,v,s)):
            out.extend(a.to_bytes(2,'little')+d.to_bytes(2,'little'))
        # Authoritative edit U'=L U. V and P stay byte-identical.
        i=(17*j)&mask
        old=U[i]
        U[i]=(old&~mask)|((old+1)&mask)
        B2=compose(V,inv(U))
        assert B2[old>>16]!=B[old>>16] and compose(B2,U)==V
        assert compose(B,U)!=V
        rotations+=1
    print('shard rows, per team, edits',rotations*q,list(map(len,issued)),rotations)
batch()
```

```text
bytes/team, bits, old cut test, excluded, witness bytes 1056 25344 True True 4096
bytes/team, bits, old cut test, excluded, witness bytes 4128 99072 True False 4096
integer certificate 2796544
resident MiB, including 16 MiB [(6, 1552), (10, 2576), (13, 3344)]
size, accepted, allowed witnesses 2 4 8
size, accepted, allowed witnesses 3 180 432
size, accepted, allowed witnesses 4 13248 41472
size, accepted, allowed witnesses 5 1713600 6912000
shard rows, per team, edits 2097152 [4096, 4096, 4096] 32
```

</details>

### 11.14　ほぼ恒等な経路に集中すると、全件の否定には別の下界がある

[反証済み no-go] **全件の可否だけで新下界の必要性が分かるという説明。**
独立反証は各者 1,056 バイトでの全件成功を、記録の再利用を使わずに排除した。
この反例が変えるのは採否の理由である。

[紙上証明済み・査読通過] **別証。** 交代群で $a,b$ を独立一様にし、$r$ を三巡回の全体から独立一様に選び、
$c=r(ba)^{-1}$ とする。$m=21844,\ D'=2m$。非自明な $d$ 次元既約表現について、
三巡回の作用の平均を $(1-\delta)I$ とすると
$$
                d\ge D',\qquad 0\le\delta\le\frac3{D'}\sqrt{\frac d{D'}} .
$$
互いに素な $m$ 個の三巡回の群に制限する。
同時に対角化し、非自明な指標の現れる組数が最大のものを $s$ とする。
三巡回は交代群を生成するので $s\ge1$。組どうしの交換と向きの反転の偶奇は
残る四点で調整でき、重さ $s$ の全ての指標が現れる。
従って $d\ge\binom ms 2^s\ge D's^2$。後半は下で全ての整数 $s$ について確認した。
各三巡回と逆の和の平均で、重さ $j$ のベクトルでは単位からの差が $3j/D'$ となる。
跡を取れば $\delta\le3s/D'$。同じ議論で、四点ごとの Klein の四元群を使い二互換の積を選ぶと、
$m=16384,D'=3m$、上の 3 を 4、$2^s$ を $3^s$ に替えられる。
各四点内の三巡回で非自明な指標を移し合え、組の交換も偶置換である。

[紙上証明済み・査読通過] **一つの安全な直積の確率。** 三者の部分集合の指示関数による
正規化畳み込み行列を $F_a,F_b,F_c$、密度を $x,y,z$ とする。
$F_a(u,v)=\mathbf1_{\{uv^{-1}\ \text{が第一集合に入る}\}}/|G|$ などとし、
$\|F_a\|_2^2=x$。$P_0$ を定数の直交補への射影、$R$ を $r$ による移動の平均とする。
各非自明成分で $F_a$ の特異値は少なくとも $d$ 回繰り返すので
$\|F_a P_0\|_{\rm op}\le\sqrt{x/D'}$、
$\|F_a(I-R)\|_{\rm op}\le(3/D')\sqrt{x/D'}$。
$\operatorname{tr}(F_c F_b F_a)=0$ から
$xyz\le\sqrt{xyz/D'}$、次に
$$
  \Pr(\text{直積に入る})=\operatorname{tr}(F_c F_b F_a R)
       \le (3/D')\sqrt{xyz/D'}\le 3/(D')^2 .
$$
各件の射影は安全だから、件をまたいで相関した許可でも一つの直積の確率はこの $b$ 乗以下。
三記録の組の数を掛ければ、全件成功には各者同枠で少なくとも 1,248 バイトが要る。
この分布では、変わるのは毎回 $65,536$ 区画中の三つだけである。

<details>
<summary>区画数が大きくてもごく一部しか動かない例の独立検算</summary>

[有限計算で支持された予想] 三巡回と二互換の積に関する全重さの整数比較、長さも使える可変長の上界。低位 1 ビットを含む三つの区画、二件で部門内が直積でない例、小群で二者の許可を固定したときの残る一者の全許可、実寸で各件八通りの独立変更。

```python
from fractions import Fraction
from itertools import permutations, product
from struct import pack, iter_unpack


def check_constants(p):
    m = (65536 - (2 if p == 3 else 0)) // p
    d = (p - 1) * m
    orbit = 1
    for s in range(1, m + 1):
        orbit, rem = divmod(orbit * (m - s + 1) * (p - 1), s)
        assert not rem and orbit >= d * s * s
    assert orbit == (p - 1) ** m
    num, den = p ** 1024, d ** 2048

    def mass_numerator(size):
        # 0 バイトから size バイトまでの全バイト列。長さも手掛かりにしてよい。
        return ((256 ** (size + 1) - 1) // 255) ** 3 * num

    covered = mass_numerator(1056)
    gap = ((den - 1) // covered).bit_length() - 1
    assert gap > 4500 and covered << gap < den <= covered << (gap + 1)
    first = 1056 + gap // 24
    while mass_numerator(first) < den:
        first += 1
    assert mass_numerator(first - 1) < den <= mass_numerator(first)
    print(f"p={p} m={m} D={d} 全重さ検査済 1件上界={Fraction(p,d*d)} "
          f"1056B被覆率<2^-{gap} 必要バイト数>={first}")


def compose(a, b):
    return tuple(a[x] for x in b)


def inverse(a):
    return tuple(a.index(x) for x in range(len(a)))


def all_boxes(n, even):
    """両端を付け替えて A,B が単位元を含む形に正規化し、C を最大まで広げる。

    a'=ua, b'=vbu^-1, c'=cv^-1 なら全積が不変。u=a0^-1, v=(b0 a0)^-1。
    C を広げると全事象の確率は非減少。S3、A4 の全直積で最大確率を求める。
    """
    group = [a for a in permutations(range(n))
             if not even or sum(x > y for i, x in enumerate(a) for y in a[i+1:]) % 2 == 0]
    size = len(group)
    index = {a: i for i, a in enumerate(group)}
    steps = [r for r in group if sum(y != x for x, y in enumerate(r)) == n]
    whole = (1 << size) - 1
    possible = range(1, 1 << size, 2)
    elements = [[j for j in range(size) if mask >> j & 1] for mask in range(1 << size)]
    bad = [[inverse(compose(b, a)) for b in group] for a in group]
    hit = [[sum(1 << index[compose(r, c)] for r in steps) for c in row] for row in bad]
    mask_table = [[1 << index[c] for c in row] for row in bad]
    valid = max_hit = max_size = 0
    unions = [0] * (1 << size)
    for ia in possible:
        single = [0] * size
        for a in elements[ia]:
            for b, mask in enumerate(mask_table[a]):
                single[b] |= mask
        unions[1] = single[0]
        for ib in possible:
            if ib > 1:
                top = ib.bit_length() - 1
                unions[ib] = unions[ib ^ (1 << top)] | single[top]
            ic = whole ^ unions[ib]
            if not ic:
                continue
            valid += 1
            max_size = max(max_size, ia.bit_count() * ib.bit_count() * ic.bit_count())
            hits = sum((ic & hit[a][b]).bit_count() for a in elements[ia] for b in elements[ib])
            max_hit = max(max_hit, hits)
    print(f"{'A' if even else 'S'}{n} 正規化後 A,B 全{len(possible)**2}組 "
          f"Cあり={valid} 最大体積={Fraction(max_size,size**3)} "
          f"全点を動かす合成に限定した最大確率={Fraction(max_hit,size**2*len(steps))}")


def correlated_rows():
    """各部門が 2 行の巡回置換を任意の部分集合で受理。射影による拡大を検査。"""
    rows = list(product(range(3), repeat=2))
    masks = range(1, 1 << len(rows))
    subsets = [[p for i, p in enumerate(rows) if mask >> i & 1] for mask in range(512)]
    projected = [list(map(set, zip(*sub))) for sub in subsets]
    forbidden = {(a, b): sum(1 << k for k, c in enumerate(rows)
                             if any((a[j]+b[j]+c[j]) % 3 == 0 for j in range(2)))
                 for a in rows for b in rows}
    valid = correlated = 0
    for ia, ib in product(masks, repeat=2):
        ic = 511
        for a, b in product(subsets[ia], subsets[ib]):
            ic &= ~forbidden[a, b]
        if not ic:
            continue
        for x, y, z in zip(projected[ia], projected[ib], projected[ic]):
            assert all((a+b+c) % 3 for a, b, c in product(x, y, z))
        valid += (1 << ic.bit_count()) - 1
        if any(i.bit_count() != len(projected[i][0])*len(projected[i][1]) for i in (ia, ib)):
            correlated += (1 << ic.bit_count()) - 1
    assert correlated
    print(f"巡回3区画×2行 全{511**3}直積 安全={valid} AまたはBが行間非直積={correlated}")


def shifts():
    """3 区画、低位 1 bit の全変換を 6 点の実際の置換として検算する。"""
    tables = [tuple(2*p[x]+(lo ^ add[x]) for x in range(3) for lo in range(2))
              for p in permutations(range(3)) for add in product(range(2), repeat=3)]
    high = {a: tuple(a[2*x] // 2 for x in range(3)) for a in tables}
    success = low_only = 0
    for a, b, c in product(tables, repeat=3):
        actual = compose(c, compose(b, a))
        ok = any(t // 2 != i // 2 for i, t in enumerate(actual))
        witnesses = [(x, y, z) for x, y in enumerate(high[a])
                     for z in [high[b][y]] if high[c][z] != x]
        assert ok == bool(witnesses)
        success += ok
        low_only += not ok and actual != tuple(range(6))
    # 記録を固定し、各者が受理する全ての代替表を独立に組み合わせる。
    for x, y, z in product(range(3), repeat=3):
        sets = [[a for a in tables if high[a][u] == v] for u, v in ((x, y), (y, z))]
        sets.append([a for a in tables if high[a][z] != x])
        assert all(c[b[a[2*x]]] // 2 != x for a, b, c in product(*sets))
    assert (success, low_only) == (92160, 16128)
    print(f"3区画×低位1bit 全{len(tables)**3}件 許可={success} 低位だけの移動={low_only}")


def extreme_records():
    """実寸で端点だけ動かす合成。端点から異なる経路へ独立に差し替える。"""
    n = 1 << 16
    records = [bytearray() for _ in range(3)]
    plans = []
    for j in range(1024):
        x = (0, n-1, n-3, n-2)[j % 4]
        t = n-1 if x == 0 else x-1 if x == n-1 else x+1
        u, v = 2*j+1, n-1-2*j
        iu, iv = pow(u, -1, n), pow(v, -1, n)

        def a(i, u=u, j=j):
            return (u*i+j) % n

        def b(i, v=v, j=j):
            return (v*i-j) % n

        def c(i, x=x, t=t, iu=iu, iv=iv, j=j):
            w = ((i+j)*iv-j)*iu % n
            return t if w == x else x if w == t else w

        y, z = a(x), b(a(x))
        if j < 4:
            assert {i for i in range(n) if c(b(a(i))) != i} == {x, t}
        for buf, pair in zip(records, ((x, y), (y, z), (z, x))):
            buf.extend(pack(">HH", *pair))
        plans.append(((a, lambda i, y=y, x=x: (y+x-i) % n),
                      (b, lambda i, z=z, y=y: (z+y-i) % n),
                      (c, lambda i, z=z, x=x: (i-z+x+1) % n)))
    for side, buf in enumerate(records):
        assert len(buf) == 4096
        for plan, (u, v) in zip(plans, iter_unpack(">HH", buf), strict=True):
            assert all((f(u) == v) == (side != 2) for f in plan[side])
    for plan, (x, _) in zip(plans, iter_unpack(">HH", records[0]), strict=True):
        assert all(c(b(a(x))) != x for a, b, c in product(*plan))
    print("実寸1024行 4096B/者 各行2^3通りの独立差替え済 先頭4行は全区画照合")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assert を有効にして実行してください")
    for p in (4, 3):
        check_constants(p)
    shifts()
    correlated_rows()
    all_boxes(3, False)
    all_boxes(4, True)
    extreme_records()
```

```text
p=4 m=16384 D=49152 全重さ検査済 1件上界=1/603979776 1056B被覆率<2^-4525 必要バイト数>=1245
p=3 m=21844 D=43688 全重さ検査済 1件上界=3/1908641344 1056B被覆率<2^-4602 必要バイト数>=1248
3区画×低位1bit 全110592件 許可=92160 低位だけの移動=16128
巡回3区画×2行 全133432831直積 安全=3483 AまたはBが行間非直積=972
S3 正規化後 A,B 全1024組 Cあり=218 最大体積=1/8 全点を動かす合成に限定した最大確率=1/9
A4 正規化後 A,B 全4194304組 Cあり=386640 最大体積=2/27 全点を動かす合成に限定した最大確率=1/12
実寸1024行 4096B/者 各行2^3通りの独立差替え済 先頭4行は全区画照合
```

</details>

### 11.15　例外処理を買える運用でも分担を変えるか（追加検算前）

[開予想] **主判断を変え得る選択肢の追加。** §11.12 では全件を同じ枠で処理するとした。
§11.14 の差は、**全員の案がほぼ取り消し合う異例の変更だけに多く払う**方式を
見落とすと採否の根拠を誤るということでもある。
次は中央での再審査と長い記録を残す案も、追加費用を払って使えるようにする。
全件を通す義務、分岐の自由、番地を振り直す要求、版管理、審査件数の順序は同じとする。

[開予想] 動く区画数の小さい変更は事前に移行先を確定しやすい。
一方、広い範囲の再配置に伴う更新では多数の所有者が並行作業する。
この違いに対して、下記の二つの運用を比較する。動く数を $d$ とし、しきい値 $h$ を外から指定する。

- どれか一件でも $d<h$ なら、その一括分は予約枠で一部門 4,128 バイトを使ってよい。
  中央で全体を再検査してよい。その場合は追加一回の全体審査を課す。
  4,128 バイトで独立承認できれば再検査は不要。
- 全件 $d\ge h$ の一括分は、各 1,056 バイトでの独立承認を要する。
  承認後は小さな変更に戻してよく、全ての変更が取り消し合うことだけは引き続き禁じる。
  予約枠への振り分けは最初の提出時に行い、その判定だけは各部門に既知としてもよい。
  比較するもう一つの運用ではどちらの枠も 4,128 バイトとする。

[開予想] **判別。** まず全体の半分を分け目とし、さらに $h$ を 1 から全区画数まで動かす。
$h>4$ では §11.14 の二分布は全て予約枠に入り、そのままでは移行の要否が決まらない。
そのうえ $h\ge q/2$ なら、三者のビット枠を合算して一つの記録を共通に読める場合の被覆数なら
小さい枠で足りると予測する。二者ずつの評価とこの被覆数だけで決まるという説と、
別々に記録を作る効果が残るという説を比べる。
後者なら三者同時の下界でこの直結を排除し、所有分担の変更が初めて必要と分かる。
動く区画が少ない提出物も元の選択肢に残る。
判別したいのはこの **二種の枠を使える直結の採否** である。

### 11.16　通常枠での採用不能は、予約枠へ回す量を増やしても残る

[紙上証明済み・査読通過] **任意の部分被覆への強化。** (11.3) の一つ目の試験を
実分布の周辺 $p_i$ の代わりに、測定者が決めた各基準分布 $\mu_i$ について行う。
実際の分布は各基準分布に関して絶対連続とする。
$L_i=D_{\rm KL}(p_i\Vert\mu_i)$、$L_*=D_{\rm KL}(p\Vert\prod_i\mu_i)=L+\sum_i L_i$ とおく。
(11.4) の両式で $A$ を $A-\sum_i L_i$ に替えられる。
§11.4 の一つの型上で、各周辺列の確率と $\mu_i^{\otimes m}$ の確率の比は
$2^{m(L_i+o(1))}$。従って各 $F_i$ に $2^{-mL_i/2}$ を掛ければ、
(11.6) の導出を同じ二次モーメント上限で行える。
また二記録固定の直積では基準分布の下での確率が $2^{-A}$ 以下だから
$H(Z_i,Z_j)\ge A-L_*$。従って
$$
       7S+8L_*+3\sum_i L_i\ge11A,\qquad
                         S\ge \tfrac{11}7(A-L_*).                         \tag{11.11}
$$
例えばある記録方式で通せる入力集合の基準積確率が $\alpha>0$ なら、
その集合に条件を付けると $L_*=-\log\alpha$ となる。
記録の有無を決める前の入力について無条件に成功するという仮定を外している。

[紙上証明済み・査読通過] **しきい値を一つに調整する必要はない。** $1\le h\le q-2$ とする。
全ての指定を満たすなら、加算量を零とし、三つの区画の置換を
独立に偶置換から選んでから全件 $d\ge h$ に条件を付けたときも通る。
これは可否を調べる入力の部分集合であり、実装は通常の置換と加算の全てを選べる。
積の置換も一様な偶置換になる。一件の固定点数 $N$ について
$\mathbb E\binom Nj=1/j!$（$1\le j\le5$）である。相異なる五点までの指定像を均等に取ることによる。
$N\ge3$ の指示関数は $\binom N3-3\binom N4+6\binom N5$ 以下なので
$$
                p_h=\Pr(d\ge h)\ \ge\ 1-1/6+3/24-6/120=109/120 .
$$
この条件での成功割合を $\gamma$ とすれば $\alpha=p_h^b\gamma$ である。
$S\le3\cdot8\cdot1056$ として (11.11) から
$$
        \log\gamma\le 7S/11-b\log((q-1)p_h)<-113.                         \tag{11.12}
$$
成功する入力が零なら結論は同じ。全件保証は不可能である。
さらに、この試験分布において例外として通常枠の失敗を一部追加で中央へ返してよい場合も、
少なくとも $1-2^{-113}$ の割合の一括分がその対象になる。
この割合を実運用での入力頻度とはみなさない。$h=q-1,q$ まではこの評価から主張しない。

[紙上証明済み・査読通過] **比較する二つの旧評価。** $h\ge q/2$ なら、全員が一つの記録を読める場合の
被覆数の下界では (11.12) の代用にならない。実際、一件で一様な $s$ と、
各点を確率 $1/2$ で独立に入れた部分集合 $W$ を取る。
$u=a(s)$ とし、三者でそれぞれ $a(s)=u,\ b(u)\in W,\ c^{-1}(s)\notin W$ を検査する。
同時に通れば恒等にはならない。元の案が通る確率は $1/8$ 以上。
$b$ 件の抽選を独立に行い、$8^b(1+3bq\cdot16)$ 通りのリストを取れば、
$(q!)^{3b}$ 以下の全ての置換入力を通すものがある。加算量は自由である。
リスト番号と $u$ の列の合計は 19,488 ビット、三者合計の枠は 25,344 ビット。
これは被覆数に対する反例であり、巨大なリストを実装の候補として無償で置く手順ではない。
また $d\ge h$ の上では §11.14 の集中分布は使えず、§11.13 の二者ずつの下界は枠内に留まる。

[紙上証明済み・査読通過] **採否。** しきい値が半分のとき、通常枠を要する大きな変更の
独立承認に失敗するので、直結と各者内のラッパーを退け、$U,V,P$ を採る。
共有案の許可は動く区画を一つ以上確保するので、提出時だけのしきい値が替わっても通る。
両方とも長い枠を使えるときには §11.13 の通り直結を残す。
どちらの選択でも予約対象を含め独立に変更でき、全体を再審査する費用は発生しない。
通常枠の入力に条件を付けても三つの周辺は一様だから、採用不能だけなら (11.8) で足りる。
(11.11) がさらに与えるのは任意の部分被覆の保証である。

<details>
<summary>二つの記録枠、例外にできる範囲、共同被覆との比較</summary>

[有限計算で支持された予想] 固定点数 0–65,536 の二項式と (11.12) は整数比較。小さい置換では動く点の割合による抽選確率を全列挙した。末尾の五行は、区画数を変えたときの (i) 二者試験の総和換算で使える上端、(ii) (11.8) を全件条件付きの一様分布に用いた下界（各周辺が一様）、(iii) 予算、(iv) (11.11) で $11/7$ を $2$ に上げられた場合の予測。最後の列は未証明。

```python
from fractions import Fraction as F
from math import log2
from itertools import product,permutations
# Upper envelope of the indicator that there are >=3 fixed points.
# Evaluate the polynomial exactly.
q,b=1<<16,1024
def envelope(x):
    # C(x,3) - 3 C(x,4) + 6 C(x,5)
    return (x*(x-1)*(x-2)*(6*x*x-57*x+137))//120
from math import comb
assert all(envelope(x)==comb(x,3)-3*comb(x,4)+6*comb(x,5)
           and envelope(x)>=int(x>=3) for x in range(q+1))
p=1-F(1,6)+F(3,24)-F(6,120)
S=3*1056*8
assert (2**(7*S+1243))*p.denominator**(11*b)<((q-1)*p.numerator)**(11*b)
print('p, old pair cap, conditional log success upper',p,2*1056*8/b,
      round(7*S/11-b*log2((q-1)*float(p)),4))
# 1+b log(|S_q|^3) <= 1+3*b*q*16. L=8^b times this upper bound.
L=8**b*(1+3*b*q*16)
bits=(L*q**b-1).bit_length()
print('common bits, budget, bits per team on wide lane',bits,S,4128*8)
assert bits<=S
for n in range(2,5):
    P=list(permutations(range(n)))
    hits=plans=0
    for a,bb,c in product(P,repeat=3):
        moved=sum(c[bb[a[s]]]!=s for s in range(n))
        if 2*moved<n: continue
        plans+=1
        # draw a point and a subset, send a(point) with their common index
        marks=sum(1 for s in range(n) for mask in range(1<<n)
                  if mask>>bb[a[s]]&1 and not(mask>>c.index(s)&1))
        assert marks==moved*(1<<(n-2))
        assert 8*marks >= n*(1<<n)
        hits+=marks
    print(n,plans,hits)
for q in (4096,8192,16384,32768,65536):
    d=log2(q-1)
    print(q,'pair, (11.8), fee, double',
          *(round(t,4) for t in [1.5*d,(11*d+8*log2(float(p)))/7,S/b,2*(d+log2(float(p)))]))
```

```text
p, old pair cap, conditional log success upper 109/120 16.5 -113.9422
common bits, budget, bits per team on wide lane 19488 25344 33024
2 4 8
3 180 864
4 13248 165888
4096 pair, (11.8), fee, double 17.9995 18.6981 24.75 23.7219
8192 pair, (11.8), fee, double 19.4997 20.2698 24.75 25.7222
16384 pair, (11.8), fee, double 20.9999 21.8413 24.75 27.7224
32768 pair, (11.8), fee, double 22.4999 23.4128 24.75 29.7225
65536 pair, (11.8), fee, double 24.0 24.9843 24.75 31.7225
```

</details>

[開予想] **独立反証で残った別証の候補。** さらに、しきい値が半分のときさえ
交代群に固有の評価で採否を決められる可能性がある。以下は外部の次数評価と
四次までのモーメント評価に依存する別の経路で、(11.12) の導出には使わない。
独自の不等式が初めてこの採否を決めたという主張を保留する。

<details>
<summary>一つの安全な直積の確率に定数を掛けた場合の影響</summary>

[開予想] $n=65536,\ d=n-1$。$A_n$ の任意の非空部分集合 $E$ について、
一様な置換行列 $P$、全成分 1 の行列 $J_n$、$a=\Pr(P\in E)$ とし
$$
 M=\mathbb E[P\mid E]-J_n/n,\quad X=\sqrt{da}\,M,\quad
 u=\|X\|_F^2,\quad s=\|X^-\|_F^2
$$
と置く。$X^-$ は負の成分だけを残す。候補は $u+0.55s\le1.024$。
$w=da M,\ W=\langle w,P\rangle$ とすると各行和・列和は零、成分は $[-a,1-a]$ に入り、
$\mathbb EW=0,\ \mathbb EW^2=au,\ \mathbb E[W\mid E]=u,\ u\le1-a$。
$N_j=n(n-1)\cdots(n-j+1)$、$S_j$ を $w$ の成分ごとの $j$ 乗の和とすると
$\mathbb EW^3=(1/n+3/N_2+4/N_3)S_3$。
四次の添字型 $4,31,22,211,1111$ の寄与の上限として順に
$$
 S_4/n,\quad 4S_4/N_2,\quad 3(S_2^2+S_4)/N_2,\quad
 6(S_2^2+4S_4)/N_3,\quad (9S_2^2+36S_4)/N_4
$$
を用いる。$211$ は重複点の行と列を除き、残り二成分の行・列の重複を包除する。
$1111$ は行と列の各々で包除する。単独の添字は消え、$22$ 同士の九項は
各々 Cauchy の不等式で $S_2^2$ 以下、$4$ と $22$ は非正、$4$ 同士は $36 S_4$。
$R=\mathbf1_E-a-W$ の二乗平均は $a(1-a-u)$。
$R$ と $1,W$ の直交性、条件付き Jensen の不等式、
$2\lambda R(W^2-au-tW)\le\lambda^2 R^2+(W^2-au-tW)^2$ を用い、
$L'=2\lambda=2.8,\ t=0.75-a,\ k=1.0001(L'-2t)(1-a)$ として
$$
 L'u(u-a)\le k(u-s)+2.001au^2+1.001((1-a)^2u-(1-2a)s)
                  +t^2u+\lambda^2(1-a-u)
$$
を使う。下の検算はこの不等式からの定数を調べる。

[開予想] 安全な直積の三集合から $X,Y,Z$ を作る。
各行列の負の成分の絶対値を $\sqrt{1.55}$ 倍し、正の成分をそのまま残す。
元の積の跡の負の寄与は、こうして得た積の跡を $\sqrt{1.55}$ で割った値以下。
従って $-\operatorname{tr}(ZYX)\le\sqrt{1.024^3/1.55}<0.833$。
非自明で標準表現以外の既約表現の次数が全て $n(n-3)/2$ 以上と仮定して、
§11.14 の畳み込みを定数・標準表現・残りに分けると、三集合の密度を $a,b',c$ として
$$
 \sqrt{dab'c}\le-\operatorname{tr}(ZYX)+\sqrt{2d/(n(n-3))}<0.839.
$$
二記録固定で両立する第三集合の合併を取り、各件の射影にこの評価を用いれば、
独立な偶置換入力の被覆率は $(2^{16.5}\,0.839^2/d)^{1024}<0.01$。
半数以上動く事象は全件で確率 $0.9$ 以上（固定点数が 10 以上の確率は $1/10!$ 以下）。
この別証案では定数の改善が必要で、しきい値を全区画に近づけたときの (11.12) は出ない。

</details>

<details>
<summary>別の確率評価の定数、共同被覆の別構成と小群での極値</summary>

[有限計算で支持された予想] 四次までの評価を仮定する有理数での 3,500 区間の検算。別の抽選での共同被覆の上界。三つの小群で二集合の全探索、さらに 65,536 点で指定した集合を避ける方式の探索。表示する最大値は各探索範囲内のもの。

```python
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial, log2, prod

n = 65536
d = n - 1
N = [prod(range(n-i+1, n+1)) for i in range(5)]
assert d*(F(1,n)+F(3,N[2])+F(4,N[3])) <= F(10001,10000)
assert d*(F(1,n)+F(7,N[2])+F(24,N[3])+F(36,N[4])) <= F(1001,1000)
assert d*d*(F(3,N[2])+F(6,N[3])+F(9,N[4])) <= F(3001,1000)

def weighted():
    # s<=u<=1-a だけで a>=0.35 は十分。残りの区間を有理数で全被覆。
    L = F(14,5)
    worst = 0
    for i in range(3500):
        x, y = F(i,10000), F(i+1,10000)
        low_t, high_t = F(3,4)-y, F(3,4)-x
        lower_k = F(10001,10000)*(L-2*high_t)*(1-y)
        upper_k = F(10001,10000)*(L-2*low_t)*(1-x)
        D = lower_k + F(1001,1000)*(1-2*y)
        assert D > 0
        # 全ての実現可能な u,s について u+0.55s <= A*u^2+B*u+C
        scale = F(11,20)/D
        A = scale*(F(2001,1000)*y - L)
        B = 1 + scale*(upper_k+F(1001,1000)*(1-x)**2+high_t**2-(L/2)**2+L*y)
        C = scale*(L/2)**2*(1-x)
        assert A < 0
        u = min(1-x,max(0,-B/(2*A)))
        worst = max(worst,A*u*u+B*u+C)
    print('weighted norm squared upper',float(worst))
    assert worst < F(1024,1000)
    assert F(1024,1000)**3/F(155,100) < F(833,1000)**2
    assert F(2*d,n*(n-3)) < F(6,1000)**2
    ratio_squared = 2**33*F(839,1000)**4/d**2
    # 各積が半数以上の点を固定する確率を 1/(n/2)! で抑える。
    assert ratio_squared**512 < F(1,10)
    assert 1024*10 < factorial(10)
    print('pair union upper',float(ratio_squared**512))

def finite():
    # 非可換小群で全ての二集合を調べ、第三集合を最大に拡張。
    # S3 とその偶置換部分群では符号や可換商により大きな直積が存在。
    for size, even in ((3,False),(3,True),(4,True)):
        G=[p for p in permutations(range(size)) if not even or
           sum(p[i]>p[j] for i in range(size) for j in range(i+1,size))%2==0]
        m=len(G)
        rows=[[1<<G.index(tuple(b[a[i]] for i in range(size))) for b in G] for a in G]
        best=0
        for mask in range(1,1<<m):
            cols=[sum(rows[i][j] for i in range(m) if mask>>i&1) for j in range(m)]
            covered=[0]*(1<<m)
            for t in range(1,1<<m):
                low=t&-t
                covered[t]=covered[t-low]|cols[low.bit_length()-1]
                best=max(best,mask.bit_count()*t.bit_count()*(m-covered[t].bit_count()))
        print('order, pairs, max volume',m, (2**m-1)**2,F(best,m**3))
    # 全 n の二集合回避型の極端例。A(x) in S, B(S) disjoint T, C^-1(x) in T。
    # 固定 s のとき t*binom(n-t,s) は t≈(n+1)/(s+1) で最大。
    best = (F(0),0,0)
    for s in range(1,257):
        t=(n+1)//(s+1)
        v=F(s*t*comb(n-t,s),n*n*comb(n,s))
        best=max(best,(v,s,t))
    print('avoidance s,t,n*volume',best[1:],float(n*best[0]))
    assert n*best[0] < F(37,100)

def shared():
    # x,y を一様、T を一様半集合とする。A(x)=y, B(y) notin T, C^-1(x) in T。
    # 動く x が半数の極端例でも一件成功確率 >=1/(8n)。
    p=F(1,2*n)*F(1,2)*F(n//2,n-1)
    assert p >= F(1,8*n)
    # 2^(19*1024+34) 個の独立な箱で特定入力の未被覆確率 <=exp(-2^34)。
    assert 2**34 > 3*1024*n*16
    print('shared sufficient bits',19*1024+34, 'budget',3168*8)
    assert 19*1024+34 <= 3168*8

if __name__=='__main__':
    weighted()
    shared()
    finite()
```

```text
weighted norm squared upper 1.0209733877735188
pair union upper 0.009968721432804278
shared sufficient bits 19490 budget 25344
order, pairs, max volume 6 3969 1/8
order, pairs, max volume 3 49 2/27
order, pairs, max volume 12 16769025 2/27
avoidance s,t,n*volume (256, 255) 0.36644708991449076
```

</details>

### 11.17　禁止の形を替えたときの非退化

[紙上証明済み・査読通過] **一般の可換環と名前。** 任意の可換環上の有限個の名前付き候補に
有限個の位置を読む多項式の等式、不等式の判定やその否定を課しても、
値ではなく名前ごとの許可をそのまま §11.1 に入れられる。
例えば同じ値の二つの版があれば、どちらを元に戻すかを別々に要求できる。
無限個の候補の全てを有限の表に落とせるという意味ではない。
§10 の 32 元の例で $x\mapsto zx$ を完全復元するときも、$x$ 自体を完全復元するときも、
一地点で一様な出力を選べば (11.1) の率はそれぞれ 1 ビットと 5 ビットになる。

[紙上証明済み・査読通過] **三つの実測方法。** 一地点で部門ごとの独立な記録を費用とする。
全非空部分集合を許可の候補にする。

1. 二部門の $m$ 値の等号と一定の第三成分。等号の両側に
   $\sqrt m\,e_x^{\mathsf T},\sqrt m\,e_y$、第三に 1 を使えば、一様入力で (11.3) が通る。
   $A=2\log m,\ L=\log m$ より (11.8) は $2\log m$ を返す。
   単点で達し、§7.2 の外部の群への写像は要らない。
2. 三値の合同式、または整数で $-2\le x,y\le2,\ z=x^2+y^2$。
   前者は $a=x,b=y$、後者は $a=x^2,b=y^2$ で $z=f(a,b)$ と書く。
   $a,b$ を独立一様とし、後者は各符号を均等に選ぶ。
   順に $\sqrt3 e_a^{\mathsf T},\ (\lambda/3)(\mathbf1_{f(i,j)=z})_{ij},\ \sqrt3 e_b$
   を使うと $\lambda=9/\max_z|f^{-1}(z)|$ が通る。
   実際、真ん中の行列を一列にしたものは相異なる $z$ で直交する。
   $A=2\log\lambda$、$L=H(z)$ なので、下界は順に約 3.17 と 3.96 ビット。
   (11.1) 自体では $a,b,z$ はそれぞれに許可の中で一定でなければならず、
   各記録に必要な率は値域の大きさの対数である。平方の符号は独立に変更できる。
3. $R=\{0,1\}^2\times\{0\}\cup\{(2,2,1)\}$ に $(0,2,0)$ を加える。
   第一部門の必要な率は $1$ から $\log 3$ へ増える。
   追加前は二つの直積、追加後は三つで覆える。
   $(1,0,0),(2,2,1)$ と追加した行のどの二つも、第一成分の交換の片方が通らない。
   この二行または三行から独立に一様に取ると第一記録だけで元の列が決まる。
   これは全件数と任意の乱択に対する下界である。
   この例では許容行の増加で既存の名前の区別が必要になり、部門の候補数は一つも増えていない。

<details>
<summary>整数・三値・行の追加の全許可</summary>

[有限計算で支持された予想] 表示する三例で許可の候補を全列挙し、行の交換と行列の試験を別々に調べた。合同式の列順は必要に応じ並べ替える。

```python
from itertools import product,combinations
from math import log2
from collections import Counter

def boxes(R):
    def options(i):
        points=sorted({x[i] for x in R})
        return [frozenset(S) for t in range(1,len(points)+1)
                for S in combinations(points,t)]
    return [Z for Z in product(*(options(i) for i in range(3))) if set(product(*Z))<=R]

m=3
for desc,R,M in [
 ('equality',{(x,x,0) for x in range(m)},(m,m,1)),
 ('mod 3',{(x,y,(-x-y)%m) for x,y in product(range(m),repeat=2)},(m,m,m)),
 ('integer',{(x,x*x+y*y,y) for x,y in product(range(-2,3),repeat=2)},(3,6,3))]:
    rows=boxes(R)
    def values(i,t):
        return t*t if desc=='integer' and i!=1 else t
    for B in rows:
        for i in range(3):
            assert len({values(i,t) for t in B[i]})==1
    print(desc,len(R),len(rows),M)
for name,f in [('mod 3',lambda x,y:(-x-y)%3),
               ('integer',lambda x,y:x*x+y*y)]:
    cnt=Counter(f(x,y) for x,y in product(range(m), repeat=2))
    L=sum(n/9*log2(9/n) for n in cnt.values())
    A=2*log2(9/max(cnt.values()))
    assert all((9/max(cnt.values()))**2*(n/9)**2<=1 for n in cnt.values())
    print(name,sorted(cnt.values()),'A, L, (11.8)',*(round(x,7) for x in [A,L,(11*A-8*L)/7]))

R=set(product(range(2),range(2),[0]))|{(2,2,1)}
for j in (2,3):
    if j==3:
        R.add((0,2,0))
    S=[(1,0,0),(2,2,1),(0,2,0)][:j]
    B=boxes(R)
    assert not any(x[0] in A[0] and y[0] in A[0] and
                   x[1] in A[1] and x[2] in A[2] and y[1] in A[1] and y[2] in A[2]
                   for x,y in combinations(S,2) for A in B)
    for x,y in combinations(S,2):
        assert (x[0],*y[1:]) not in R or (y[0],*x[1:]) not in R
    print('rows, boxes, first reader',len(R),len(B),len(S))
```

```text
equality 3 3 (3, 3, 1)
mod 3 9 9 (3, 3, 3)
integer 25 49 (3, 6, 3)
mod 3 [3, 3, 3] A, L, (11.8) 3.169925 1.5849625 3.169925
integer [1, 1, 1, 2, 2, 2] A, L, (11.8) 4.33985 2.5032583 3.9588976
rows, boxes, first reader 5 10 2
rows, boxes, first reader 6 14 3
```

</details>

### 11.18　どこまで一つの量で説明できたか

[開予想] **現在の候補。** 全ての許可と旧値をいっしょに読める記録の同時分布を
どの観測の後でも作れるかを見る。(11.1) で固定入力に現れる窓全体にこの条件を課し、
(11.4) で、同時分布を持たない費用の範囲を取り出す。
二部門の試験なら通る欄数でも、全員に同じ許可を使えるとは限らない。
また、同じ規則を使う地点の組が違えば、同じ許可表に足りる平均費用が違ってくる。

[開予想] **片方だけを使ったとき。**

- 有限窓での全ての不等式を知っていても、正規部分群だけを使うと §11.1 の $1/2$ と $3/4$ が分かれない。
  逆に同じ非可換な配線でも、単独の旧値を戻す例は分布のエントロピーだけで測れる。
  (11.4) は局所実装の構成には使わない。
- 全ての固定系を使っても、一地点で §11.13 の次数 $D$ だけを使う二者下界と
  §11.16 の共通被覆数だけでは同節の採否を判定できない。
  一地点の (11.1) の右辺を正確に知れば足りるが、一括件数を無限に増やした同時分布の条件が残る。
  (11.4) はそこで件数によらない新しい下界を与える。
  反対に (11.4) から従順群の上での一つの実装は得ていない。
- 両方が同時に要るときの使い方は、窓で区別される応答全体を各部門の一つの変数として
  その許可を測ること。例えば原地点で、許可の中にどれを選んでもよいという条件を
  同じ剰余類に来た別地点で同じ選択をする条件に緩めると、§11.10 の二地点ですでに下界が落ちる。
  ただし、これだけで二つの結果を最適な等式に統合したとはいえない。

[開予想] **比較と未調査範囲。**
有限な承認の分数被覆、情報理論の型の方法、相対エントロピー、
群の行列係数の直交関係は既知の道具である。
[n1033 X4](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md)
は合成した入力分布を部門別に最大化する。§11.5 は有限な一つの共通分布の独立反復に移し、
どの記録を読み合わせるかも指定した。独立反復を一件に戻してはいない。
同 X2 の射影では全承認の重複が残る。(11.4) は各記録のもとでの入力の分布で
行列を作り直すので、重複を減らす処理をせずに (11.8) が出る。
(11.7) の分割を省いた直接の二次モーメントの積の評価は §11.11 の十字形で破れている。
これは一つの証明法への反例である。

[開予想] [n1034 §9](../../docs/note/n1034_universal_limits_of_observation_and_change.md)
で使われた端の固定、有限彩色、順序を変えて均等に使う操作を引き継いだ。
可換商で箱を並べる方法は、非正規部分群では商の同じ部分を平行移動できない。
必要なのは、全件を用いた近傍の一致を有限個の色で照合することと、
部分群が動くときの窓全体の費用を全地点それぞれの費用に移す操作である。
従順作用の分割、記号力学の埋込み、複数記述符号化、行列積テンソルに関する
文献全体での優先性までは確認できていない。

[開予想] **格上げの余地。** (11.8) の係数は三つの条件の組合せから得た。
$11/7$ が最良とは示していない。
全ての有限関係と全ての基準積分布で (11.11) の $11/7$ を $2$ にできれば、X1 の三角形と、
§11.16 の 8,192 区画でも採否を決められる可能性がある。
ここにはなお自然な強化がある。紙上導出がある部分と、その強化とを分けて扱う。

[反証済み no-go] **共有方法の範囲を広げたときの費用順位。** 独立査読で指摘された例を残す。
別の案では四つ目の表 $T$ を足し、実変換を $TA,BT^{-1},C$ とする。
$T$ は最初は共通の恒等変換でよい。$T$ と逆を入れても一版五表、通過五参照。
公開値は $CBA$、大きい枠では §11.13 の直結の記録をそのまま使える。
既存表を移さず振り直しが一表で済む。初期審査を一件の共通設定として課すと
発行は計 1,025 表まで減る。$T$ の初期の審査を案件ごとに課すと計 2,048 表になる。
従って大きい枠で直結が最安という結論を全ての分担に広げられない。
ただし $A,B,C$ は独立のままなので、$T$ を固定できる全入力について直結の不可能性は残る。
二つの異なる利点、振り直しの費用の節減と並列承認の記録の節減は互いを含意しない。

<details>
<summary>恒等表を初期値として残す案</summary>

[有限計算で支持された予想] 2–4 区画で許容された三表と全ての振り直しを調べ、大きい枠の証拠に使う点と積の不変性を検査する。

```python
from itertools import permutations, product
for q in range(2,5):
    P=list(permutations(range(q)))
    mul=lambda g,f: tuple(g[t] for t in f)
    count=checks=0
    for a,b,c in product(P,repeat=3):
        p=mul(c,mul(b,a))
        if p==P[0]:continue
        count+=1
        s=next(i for i,x in enumerate(p) if i!=x)
        u=a[s]
        v=b[u]
        assert c[v]!=s
        for t in P:
            ti=tuple(t.index(j) for j in range(q))
            assert mul(c,mul(mul(b,ti),mul(t,a)))==p
            checks+=1
    print(q,count,checks)
```

```text
2 4 8
3 180 1080
4 13248 317952
```

</details>

<details>
<summary>独立査読での軌道、色の安定、閉路の数、交代群の行列の別計測</summary>

[有限計算で支持された予想] 8 点の分割 4,140 通り、1–3 件の全軌道、点灯の全点での照合。長さ 1–17 の極大集合を列挙し、長さ 4 から漸化式を使う誤り（修正前の説明）と 5 から使う正しい値を比較。$A_5$ では行列の直交性、21 万件以上の適合入力の全てと各々で動いた点を乱択した記録を調べた。

```python
from itertools import product, permutations
from collections import Counter
from math import prod, factorial, fsum, log2, lcm, sqrt, comb

def compose(a,b):
    return tuple(a[t] for t in b)

def square():
    # D4 as vertex permutations. Count actual input/output orbits by type, without subgroup enumeration or mark inversion.
    G=sorted(tuple((s*i+b)%4 for i in range(4)) for s in (-1,1) for b in range(4))
    assert len(G)==8 and G[0]==tuple(range(4))
    regular=[tuple(G.index(compose(g,h)) for h in G) for g in G]
    def type_of(stab):
        return min(tuple(sorted(regular[g][regular[h][inv[g]]] for h in stab)) for g in range(8))
    inv=tuple(row.index(0) for row in regular)
    def count_orbits(inputs,act):
        hist=Counter()
        done=set()
        for x in inputs:
            if x in done: continue
            moves=tuple(act(i,x) for i in range(len(G)))
            done.update(moves)
            stab=tuple(i for i,y in enumerate(moves) if y==x)
            assert len(set(moves))*len(stab)==len(G)
            hist[type_of(stab)]+=1
        return hist
    caps={}
    for m in range(1,6):
        caps[m]=count_orbits(product(range(m),repeat=8),lambda i,x:tuple(x[t] for t in regular[i]))
        assert sum(k*8//len(H) for H,k in caps[m].items())==m**8
    for name,act,tags,expect in [('square',G,4,[2,3,5]),('regular',regular,2,[2,3,3])]:
        answers=[]
        for b in (1,2,3):
            hist=count_orbits(product(range(16),repeat=b), lambda i,x:tuple(act[i][v//tags]*tags+v%tags for v in x))
            answers.append(min(m for m,c in caps.items() if hist<=c))
        assert answers==expect
        print('orbit injections 1,2,3:',name,answers)
    # Local rule in §11.7. Test every equivalence relation on all of D4.
    def parts(w):
        if len(w)==8: yield w
        else:
            for v in range(max(w)+2):
                yield from parts(w+(v,))
    def canon(w):
        t={}
        return tuple(t.setdefault(u,len(t)) for u in w)
    NB=[G.index(p) for p in [(1,2,3,0),(3,0,1,2),(0,3,2,1)]]
    steps=Counter()
    for word in parts((0,)):
        start=word
        k=0
        while True:
            new=canon((word[g],*(word[regular[g][s]] for s in NB)) for g in range(8))
            if new==word:break
            word=new
            k+=1
        H={t for t in range(8) if all(start[x]==start[regular[t][x]] for x in range(8))}
        for g,h in product(range(8), repeat=2):
            assert (word[g]==word[h])==(regular[h][inv[g]] in H)
        steps[k]+=1
    print('color refinements on 4140 partitions:',dict(steps))
    assert sum(steps.values())==4140

def lamps():
    # Check by building right-action matching of all cosets directly. No uniform-window arguments.
    for levels in (2,4,6,8):
        for mode in (0,1,2):
            mask=sum(1<<j for j in range(levels) if j%2==mode)
            All={(lights,n) for n in range(levels) for lights in range(1<<levels) if not lights&mask}
            flip=lambda lights,n: ((lights^(1<<n))&~mask,n)
            pairs={frozenset(((m,n),flip(m,n))) for m,n in All}
            assert sum(map(len,pairs))==len(All)
            assert 4*len(pairs)==(3 if mode!=2 else 2)*len(All)
            if levels==8:print('lamp toggle orbits per site',mode,len(pairs),len(All))
    # No tie imposed at distinct physical positions even if source is constant.
    permits=((0,),(1,),(0,1))
    ok=lambda p: all(x==y for x in p for y in p)
    assert [p for p in permits if ok(p)]==[(0,),(1,)]

def cycles():
    # Independent Boolean maximality, loops included. A loop forbids its one endpoint.
    total={}
    for k in range(1,18):
        full=(1<<k)-1
        def good(x):
            return not x&(((x<<1)|(x>>(k-1)))&full)
        rows=[x for x in range(1<<k) if good(x) and all(x>>i&1 or not good(x|1<<i) for i in range(k))]
        total[k]=len(rows)
        if k==4: print('C4 maximal:',[f'{r:04b}' for r in rows])
    print('times 1..17:',list(total.values()))
    assert [k for k in range(4,18) if total[k]!=total[k-2]+total[k-3]]==[4]
    # Count closed walks in a two-character automaton; forbidden factors 11 and 000.
    vertices=['00','01','10']
    A=tuple(tuple(int(u[1]==v[0] and u+v[1]!='000') for v in vertices) for u in vertices)
    M=A
    for k in range(2,18):
        M=tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in zip(*A)) for row in M)
        assert sum(M[i][i] for i in range(3))==total[k]
    # Count quotient by column orbits using explicit BFS of one-dimensional translations.
    bad={1:1,2:2,3:3}
    for k in range(4,18):bad[k]=bad[k-2]+bad[k-3]
    for ver,T in [('start at 4',bad),('start at 5',total)]:
        vals=[]
        for n in range(2,16):
            count=1
            for step in range(n):
                left=set(range(n))
                while left:
                    i=min(left);a=0
                    while i in left:
                        a+=1;left.remove(i);i=(i+step)%n
                    count*=T[a]
            if count*(10**6)**(n*n)>1324718**(n*n): vals.append(n)
            if n==4: print('n=4',ver,'count',count)
        print(ver,'above limit',vals)
        if ver=='start at 5':assert vals==[15]

def entropy(hist):
    n=sum(hist.values())
    return fsum(x/n*log2(n/x) for x in hist.values() if x)

def a5():
    # Build exact convolution projection kernels from the 4-point and symmetric/exterior square characters.
    G=tuple(g for g in permutations(range(5)) if sum(a>b for i,a in enumerate(g) for b in g[i+1:])%2==0)
    table=[[G.index(compose(g,h)) for h in G] for g in G]
    inv=[row.index(0) for row in table]
    c4=[sum(a==i for i,a in enumerate(g))-1 for g in G]
    c33=[(c4[i]**2-c4[table[i][i]])//2 for i in range(60)]
    c5=[(c4[i]**2+c4[table[i][i]])//2-1-c4[i] for i in range(60)]
    kernels={d:[[d*ch[table[u][inv[v]]] for v in range(60)] for u in range(60)] for d,ch in [(3,c33),(4,c4),(5,c5)]}
    # Scaled Gram = sum (3/d)^(1/3) K_d/60. K_d/60 pairwise orthogonal projections.
    for d,K in kernels.items():
        assert K==list(map(list,zip(*K)))
        assert sum(K[i][i] for i in range(60))//60==({3:18,4:16,5:25}[d])
        for e,B in kernels.items():
            for i,row in enumerate(K):
                for j,col in enumerate(B):
                    assert sum(a*b for a,b in zip(row,col))==(60*K[i][j] if d==e else 0)
    trace=[-3*x-4*y-5*z for x,y,z in zip(c33,c4,c5)]
    assert trace==[-59]+[1]*59
    # Correlated random approval; choose a moved vertex uniformly and transmit its route. No min-cut proxy.
    hs=[Counter() for _ in range(3)]
    joint,pairs,xz=Counter(),[Counter() for _ in range(3)],[Counter() for _ in range(3)]
    N=choices=0
    for a,b,c in product(range(60),repeat=3):
        r=table[c][table[b][a]]
        if r==0: continue
        assert trace[r]==1
        N+=1; w=60//(4-c4[r])
        for s,t in enumerate(G[r]):
            if s==t:continue
            u=G[a][s];v=G[b][u]
            z=((s,u),(u,v),(v,s))
            joint[z]+=w;choices+=1
            for i,x in enumerate((a,b,c)):
                hs[i][z[i]]+=w
                pairs[i][z[i-1],z[i]]+=w
                xz[i][x,z[i]]+=w
    assert sum(joint.values())==60*N
    A=log2(3);L=3*log2(60)-log2(N)
    S=sum(map(entropy,hs));J=entropy(joint);B=S+3*log2(60)-sum(map(entropy,xz));K=2*S-sum(map(entropy,pairs))
    assert A<=min(S-J+B/2,5*B/6+K/3,(7*S+8*L)/11)
    print('A5 Gram ranks 18,16,25; inputs, choices, A, bounds:',N,choices,A,S-J+B/2,5*B/6+K/3,(7*S+8*L)/11)

def scalars():
    q=65536;b=1024;S=3*8*1056
    # Direct comparison against 2^-113 using the exact 11th power.
    for t in (113,114):
        ok=2**(7*S+11*t)*120**(11*b)<((q-1)*109)**(11*b)
        assert ok==(t==113)
    assert all(comb(i,3)-3*comb(i,4)+6*comb(i,5)>=int(i>=3) for i in range(q+1))
    print('success bound using 109/120 crosses -113, not -114',7*S/11-b*log2((q-1)*109/120))

if __name__=='__main__':
    square();lamps();cycles();a5();scalars()
```

```text
orbit injections 1,2,3: square [2, 3, 5]
orbit injections 1,2,3: regular [2, 3, 3]
color refinements on 4140 partitions: {0: 10, 2: 548, 1: 3582}
lamp toggle orbits per site 0 96 128
lamp toggle orbits per site 1 96 128
lamp toggle orbits per site 2 1024 2048
C4 maximal: ['0101', '1010']
times 1..17: [1, 2, 3, 2, 5, 5, 7, 10, 12, 17, 22, 29, 39, 51, 68, 90, 119]
n=4 start at 4 count 36
start at 4 above limit [12, 15]
n=4 start at 5 count 16
start at 5 above limit [15]
A5 Gram ranks 18,16,25; inputs, choices, A, bounds: 212400 864000 1.584962500721156 9.448676426993128 6.4600816654390965 8.883178214112966
success bound using 109/120 crosses -113, not -114 -113.94223638645053
```

</details>

<details>
<summary>二値全関係の行列による別の検査</summary>

[有限計算で支持された予想] 非空関係 255 種、極大な許可の全列挙、三つの重み、二つの基準積分布、許可外の複素数 36 組。確率零の文字は対応する基準分布の検査から除く。順に (11.4) の二式、(11.11) の第一式、$S\ge2(A-L_*)$ への試算。浮動小数点で $10^{-10}$ 以内を等号と数え、$A>10^{-8}$ のものを表示。

```python
from collections import Counter
from itertools import product
from math import sqrt, log2, fsum
import cmath
def H(p):
    total=sum(p.values())
    return fsum((v/total)*log2(total/v) for v in p.values())
def experiment():
    bits=(0,1)
    alphabet=list(product(bits,repeat=3))
    rectangles={z:set(product(*(tuple(b for b in bits if m>>b&1) for m in z))) for z in product((1,2,3),repeat=3)}
    tested=overlap=0
    gaps=[float('inf')]*4
    exact=[0]*4
    for m in range(1,256):
        R={x for i,x in enumerate(alphabet) if m>>i&1}
        boxes={z:S for z,S in rectangles.items() if S<=R and not any(S<T<=R for T in rectangles.values())}
        pairs=[(z,x) for z,S in boxes.items() for x in S]
        has_overlap=len(pairs)>len(R)
        for kind in (0,1,2):
            if kind==0:
                weights={p:1 for p in pairs}
            elif kind==1:
                weights={(z,x):1+((z[0]*7+z[1]*11+z[2]*3+x[0]*5+2*x[1]+9*x[2])%7) for z,x in pairs}
            else:
                weights={(z,x):12//sum(x in T for T in boxes.values()) for z,x in pairs}
            def ent(f):
                c=Counter()
                for p,n in weights.items():c[f(*p)]+=n
                return H(c)
            Hz=[ent(lambda z,x:z[i]) for i in range(3)]
            X=[ent(lambda z,x:x[i]) for i in range(3)]
            S=sum(Hz);J=ent(lambda z,x:z);L=sum(X)-ent(lambda z,x:x)
            B=S+sum(X)-sum(ent(lambda z,x:(z[i],x[i])) for i in range(3))
            K=2*S-sum(ent(lambda z,x:(z[i],z[i-1])) for i in range(3))
            for uniform in (False,True):
                mu=[(.5,.5)]*3 if uniform else [tuple(sum(v for (z,x),v in weights.items() if x[i]==b)/sum(weights.values()) for b in bits) for i in range(3)]
                loss=3-sum(X) if uniform else 0
                T=L+loss
                # C_y=vec(M_y) sqrt(mu_2(y)); W_2(y)=M_y / ||C||; (y is the second input)
                # Use arbitrary complex phase outside the permitted triples. W_1, W_3
                # are scaled coordinate vectors. Gram normalized by two-column operator norm.
                allowed=[0, -0.5, -1, -.5+.5j, -.5-.5j, 1j]
                best=-float('inf')
                for phase in product(allowed,repeat=2):
                    cols=[[sqrt(mu[0][a]*mu[1][b]*mu[2][c])*(1 if (a,b,c) in R else phase[b]) for a,c in product(bits,repeat=2)] for b in bits]
                    u,v=[sum(abs(x)**2 for x in col) for col in cols]
                    w=sum(a.conjugate()*c for a,c in zip(*cols))
                    eta=(u+v+sqrt((u-v)**2+4*abs(w)**2))/2
                    best=max(best,-log2(eta))
                tested+=1; overlap+=int(has_overlap)
                for i,delta in enumerate((S-J+B/2+loss-best,5*B/6+K/3+loss-best,(7*S+8*T+3*loss)/11-best,S/2+T-best)):
                    if delta< -1e-10:raise AssertionError((m,kind,uniform,i,delta))
                    if abs(delta)<1e-10:
                        exact[i]+=int(best>1e-8)
                    elif has_overlap and best>1e-8:
                        gaps[i]=min(gaps[i],delta)
    print('matrix laws, with genuine overlap',tested,overlap,'positive equalities',exact,'positive gaps with overlap',gaps)
if __name__=='__main__':experiment()
```

```text
matrix laws, with genuine overlap 1530 1032 positive equalities [116, 116, 116, 116] positive gaps with overlap [0.5935238290430415, 0.22435686214674433, 0.6191386354458016, 0.41503749927884426]
```

</details>

<a id="round-nine"></a>
### 11.19　第 9 サイクルの判定と第 7–9 サイクルの整理

[紙上証明済み・査読通過] **部分結果の認定。** 判定対象は `7701fc100` の §§11.1–18。
三つの査読はそれぞれ中心としての認定に拒否権を行使し、部分結果は認めた。
(11.1) の両方向、(11.4)、(11.8)、(11.10)–(11.12) を残す。
§11.16 の四次モーメントによる別証案は認定に含めない。

| 独立査読 | 中心予想 | 部分結果 |
| --- | --- | --- |
| 厳密性 | Major findings。係数 2 への自然な二つの証明の壁はまだ特定していない | No major findings。§11.11 の解説で漸化式を使う最初の長さを 4 から 5 に訂正。§11.16 の整数比較を 113 ビットまで強化 |
| 新規性・波及 | Major findings。強化を外しても A の結論は残り、二領域の条件は満たさない | No major findings。根を動かす一様化と端への分担、二種の相関の検査。二者下界の比較を次数のみの評価に明確化 |
| 工学 | Major findings。65,536 区画の採否は (11.8) だけで決まり、係数 2 を要しない | No major findings。二案での価格比較。別の共有方法を加えた場合は順位を見直し、§11.18 に記載 |

[反証済み no-go] **系譜。** 第 7 回は観測を共有する木での打切りを局所環の次元まで追った。
第 8 回では全ての加群で測定しても実装の幅を失い、最小の環は 32 元だった。
第 9 回で実装を任意の分岐へ広げ、同じ読者がどの候補を独立に取り直せるかを評価した。
正規部分群だけの説、各点に全てを置く説を退け、(11.1) が残る。
三者では二者の費用だけを組み合わせた値を超えた。この二つの前進を足して一つの達成とはしない。

| 認定条件 | 今回の判定 |
| --- | --- |
| 1　多世界 | 部分結果は従順・非従順な配線、閉路、一般の整数多項式の有限候補、重複した記録で検査 |
| 2　一般性・鋭さ | §11.10 の条件除去、§11.17 の非退化。係数 2 での検査は残る |
| 3　実在根拠・壁 | 二つの部分定理。係数の強化は未達 |
| 4　新規性 | 一地点の同時分布から固定系までの比較と三者下界。真の直交性は未確認 |
| 5　波及 | A・B に直接の部分結果。強化に依存する二領域は未達 |
| 6　工学 | 費用を含む採否あり。未証明部への依存は未達 |
| 7　査読 | 部分結果のみ通過 |

| GOAL §5 | 今回の照合 |
| --- | --- |
| 1　一般性 | 任意の値数・候補名・非線形な有限関係・非単調な変更、環上の有限候補を直接検査 |
| 2　既存未解決課題 | A は n1034 §9.9 を解決。A13 と (101) の一般化は残る。B は X1 の総和下界を $3/2$ から $11/7$ へ。C は個別の同型まで |
| 3①　交換と並列統合 | 分離した開発環境で全候補を相手の表なしに再検査できるかを二つの枠で判定。未知接続先一般の交換ではない |
| 3②　中間抽象 | $\Delta E=0$ が同じでも、修復する表の数を減らす案と承認記録まで減らす案が異なる。係数 2 での主判断は残る |
| 横断 | 第 5 問は特定の要求の $\tau$、第 6 問は合成を保つ同型、第 8 問は二版の混在禁止と復帰費用。G-143 §29.2 の将来の変更列は一回の承認を反復しても保証されず、§35.7 の桁損失は §9 の逆像の計算だけでは測れない |

[開予想] **残す結果**は固定系の式と、重複に制限を置かない三部門の下界。
**退ける説明**は、それらを並べれば未証明の強化にも二領域への帰結があるという説。
**次の一問**は、全ての有限な Law で行列の検査が測った値の二倍を、同時に出せる記録の
総量と入力の偏りだけで支払う必要があるかである。

</details>

<details>
<summary>第 10 回　設定 B の中心予想、全ての奇数長の閉路、発行単位を変える条件</summary>

<a id="trace-cost"></a>
## 12　Law で通せる領域の大きさと、承認に使う最小記録量

### 12.1　三つの量を競わせる（第 10 サイクル、検算前）

[開予想] **出発点。** 同じ位置の集合を読み取れるときにも、どの選択が同時に可能かが残る。
第 9 回の結果で無条件に決まった範囲を引いた上で調べる。

| 依存するもの | 同じ観測を返す組 | 変わる結果と誰の選択か |
| --- | --- | --- |
| A | (101) の二つの履歴は時刻零の観測が等しい | 未来が見えない時点で決めた補正が一方で毎期伝わる |
| B | 三者の許可を一つ固定したときの確率が等しい | 全案を見てからどの三許可を配れるかは、許可を再利用する位置による |
| C | 直結に振替表を足す方法と累積表はともに一表だけで振り直せる | 承認後に各者が一人で選び直すとき、前者には三者の障害が残る |

[開予想] **候補。** 一つの窓でも一つの変更履歴でも、一部門が選び直す対象を一文字とする。
三つの有限な候補集合 $X_i$ と、任意の許容関係 $R\subseteq\prod_i X_i$ を固定する。
候補の名前を保ち、各者の記録 $Z_i$ ごとに決まる許可集合を $B_i(Z_i)$ とする。
選び直す前の候補 $X=(X_1,X_2,X_3)$ と記録は、以下では集合と確率変数を文脈で区別し、
$$
                   X\in\prod_i B_i(Z_i)\subseteq R
$$
を確率 1 で満たす任意の有限な共同分布を許す。
一つの候補が幾つの許可に入ってもよい。集計量が同じでも候補ごとの選択肢は変わり得る。
$\mu=\prod_i\mu_i$ は測る側の決める任意の全台の積確率、
$L_*=D_{\rm KL}(p_X\Vert\mu)$、$S=\sum_i H(Z_i)$ とする。

[開予想] 三説とも、許可を登録する前に $R,\mu$ だけを見て $Q$ を計算し
$$
         \boxed{\qquad S+2L_*\ \ge\ 2\log Q .\qquad}                          \tag{12.1}
$$
と主張する。左辺の対数の単位は 2 とする。右辺を次の順に弱める。

1. **最大直積。** $Q$ は $R$ 内の直積が占める最大確率の逆数。
2. **一組ずつの三重積。** 各候補に実 Hilbert 空間のベクトルを割り当て、
   $\mathbb E_{\mu_i} w_iw_i^\mathsf T\preceq I$。単位ベクトル三つに絶対値 1 以下を返す
   三重線形形式で、$R$ 上の全ての組に同じ $\lambda>0$ を返す。$Q$ は $\lambda^2$ の上限。
3. **三つの接点での縮約。** 有限な複素行列で (11.3) を課し、各二次モーメントは $\mu_i$ で測る。
   $Q$ はその $\lambda^2$ の上限。三行列は長方形でよく、隣接する行列が一つずつ添字を共有する。
   **これが本命である。** 一件での選び方が何件一括でもテンソル積で残る。

[開予想] 二番目で実数を使うのは実ベクトル空間における三重積そのものの制約を試すためである。
複素行列を実部と虚部の対にし、跡の実部を使えば三番目の試験は二番目に入る。
一番目はどの許可の直積でも各ベクトルを条件付き平均して得られる上限である。
$R$ は空でないとする。どれも (11.11) の再記述ではない。
三番目が通れば X1 の総和は $2$、共通率は $2/3$ で決まる。

### 12.2　検算前の判別予測

[開予想] 次の入力では $p_X$ は $R$ 上一様、$\mu$ は全候補上の一様積とする。
全候補を単点で登録すれば各部門の候補数を $m$ として $\sqrt{\prod_i M_i}=m^{3/2}$ で足りる。
$\mu(R)Q$ がこれを超えた説はこの実装だけで反証される。

| 判別入力 | 最大直積 | 一組ずつの三重積 | 三接点 |
| --- | --- | --- | --- |
| 5 値で $x+y=z\bmod 5$ | 25 で破れる | 12 未満で単点の費用以内と予測（正確には $5^{3/2}$ 以下を検査） | 通る |
| 四元数の基底 $1,i,j,k$ で $xy=+z$ のみ許可 | 10 で破れる | 10 で破れる。積のノルムを使う | 8 以下 |
| 各辺の値が三値で、各部門が接続する二辺の名前を返し、両端の名前は一致 | 27 | 27 | 27。対角行列では不足 |

[開予想] 判別点は候補数よりも、異なる組に対して一度決めた比較法を使えるかにある。
第三行で三番目を対角行列に制限した値も測る。最初の二行の比較には使わなかった
八元数の乗法、整数の積、零因子、行の増減、許可が重複する関係も試す。
さらに採否には §11.15 の二種の配布枠で、上位 13 ビットの 8,192 区画を使う。
残りの下位は 19 ビット、他の容量は同じ一行 4 バイトとする。
通常枠は半数以上動く場合、予約枠はそれ以外。
(11.8) では直結の採否が決まらず、(12.1) なら直結と共有した振替表の案がともに落ちると予測する。
ここでは二つの判断、**既存の分担のまま運用できるか、独立に発行する部分を替える必要があるか** を調べる。

### 12.3　最初の二説の反証と三説の違い

[反証済み no-go] いずれの入力でも任意の二成分が残る一成分を決める。
従って許可は全て単点になる。全点での最大直積の逆数を使うと $\mu(R)Q=|R|$。
5 値の和では $25>5^{3/2}$。この説は単点での実装を排除する。

[紙上証明済み・査読通過] **実三重積を数値最適化せずに測る。**
$m$ を奇素数とする。一様積での $m$ 値の和に対し、第二説の値は
$$
                 \mu(R)Q=\frac{(1+(m-1)\sqrt{2})^2}{m}.
$$
実際 $R$ 上で 1 を取る三重配列 $T$ で、通常のユークリッド単位ベクトル三つに適用した
絶対値の最大を最小にする。最小値を $s$ とすると $Q=m^3/s^2$。
一方は $\sqrt m$ 倍の座標ベクトルを使い、他方は二次モーメントの条件で
各列を $1/\sqrt m$ 倍して作った作用素が縮小写像であることによる。
加算の平行移動と零でない同時乗算で平均してよい。従って $T$ は外である定数 $c$ を取る。
正規直交な Fourier 基底で定数の係数が $\sqrt m(1+(m-1)c)$、
ほかの各周波数の係数は $\sqrt m(1-c)$。実ベクトルでは逆符号の二周波数は複素共役になり、
その対の三重積のノルムは係数の絶対値の $1/\sqrt2$ 倍である。
実際対の中で両成分の長さは等しく、同位相の余弦で等号になる。
直交する組の和のノルムは各組の最大値に等しいので、この二つの絶対値を等しくして結論を得る。
$m=5$ で約 $8.863$。単点の費用 $\sqrt{125}$ 以内に留まる。

[反証済み no-go] **第二説も破れる。** 四元数の四つの基底元に 2 を掛ける。
三重積 $(x,y,z)\mapsto\langle xy,z\rangle$ は実単位ベクトル上で絶対値 1 以下、
選んだ 10 組では $\lambda=8$。これで $\mu(R)Q=10>8$。
同じ係数の作用素でも、組ごとにノルム 1 以下であることだけでは、
三つの接点で同じ添字を共有することを表せない。
独立の確認として八元数では $36>\sqrt{512}$。さらに小さくするには実二次元の
$1,i$ だけでよく $3>\sqrt8$。一値の同数の候補では反例がない。

[紙上証明済み・査読通過] **三接点の値。** 二辺の名前を持つ部門で、対が $(a,b)$ なら
$mE_{ab}$ を使う。$E_{ab}$ は一つの行列単位。巡回の向きに取れば許可組上の跡は $m^3$、
$\mu(R)Q=m^3$ に達し $m=3$ で 27。最大直積による上限に一致する。
対角行列に限ると $m^2$ 以下。この上限と一般の単点の場合の第三説を次節で導く。

<details>
<summary>二重化した乗法、奇素数の加法、接点の名前</summary>

[有限計算で支持された予想] 次元 1, 2, 4, 8, 16 で積の二乗ノルムの係数を全列挙して積性の有無を調べた。次元 16 では同じ反証を主張しない。奇素数 3–13 の比較には平方根の有理上界を使う。最後は 2–5 値の接点を調べる。

```python
from itertools import product
from collections import Counter
from fractions import Fraction as F
from math import sqrt

# Cayley-Dickson basis multiplication: (a,b)(c,d)=(ac-d*b,da+bc*)
def mul(d,x,y):
    if d==1:return 1,0
    h=d//2
    a=x%h
    b=y%h
    if x<h and y<h:return mul(h,a,b)
    if x<h:
        s,t=mul(h,b,a)
        return s,h+t
    if y<h:
        s,t=mul(h,a,b)
        return (-s if b else s),h+t
    s,t=mul(h,b,a)
    return (s if b else -s),t

def check(d):
    D=range(d)
    c=Counter()
    R=[]
    for i,j in product(D,repeat=2):
        a,k=mul(d,i,j)
        if a==1:R.append((i,j,k))
        for u,v in product(D,repeat=2):
            b,l=mul(d,u,v)
            if k==l:
                c[tuple(sorted([i,u])+sorted([j,v]))]+=a*b
    multiplicative=+c==Counter({(i,i,j,j):1 for i,j in product(D,repeat=2)}) and not -c
    assert multiplicative==(d<=8)
    assert all(len(set((x[i],x[(i+1)%3]) for x in R))==len(R) for i in range(3))
    print('basis, norm product, positive rows, square, singleton cost squared',
          d,multiplicative,len(R),len(R)**2,d**3)
for d in [1,2,4,8,16]:check(d)

for m in [3,5,7,11,13]:
    R=[(a,b,(a+b)%m) for a,b in product(range(m),repeat=2)]
    assert all(len(set((x[i],x[(i+1)%3]) for x in R))==len(R) for i in range(3))
    hi=F(1415,1000)
    assert hi**2>2 and ((hi*(m-1)+1)**2/m)**2<m**3
    print('sum',m,len(R),round((sqrt(2)*(m-1)+1)**2/m,6),round(m**1.5,6))

for m in [2,3,4,5]:
    D=list(product(range(m),repeat=2))
    # E_ab E_cd E_ef has trace δ_bc δ_de δ_fa.
    R=[(x,y,z) for x,y,z in product(D,repeat=3)
       if x[1]==y[0] and y[1]==z[0] and z[1]==x[0]]
    assert len(R)==m**3 and all(len(set((x[i],x[(i+1)%3]) for x in R))==len(R) for i in range(3))
    print('cycle',m,'diagonal upper, rows, sqrt product',m*m,len(R),m**3)
```

```text
basis, norm product, positive rows, square, singleton cost squared 1 True 1 1 1
basis, norm product, positive rows, square, singleton cost squared 2 True 3 9 8
basis, norm product, positive rows, square, singleton cost squared 4 True 10 100 64
basis, norm product, positive rows, square, singleton cost squared 8 True 36 1296 512
basis, norm product, positive rows, square, singleton cost squared 16 False 136 18496 4096
sum 3 9 4.885618 5.196152
sum 5 25 8.862742 11.18034
sum 7 49 12.852938 18.520259
sum 11 121 20.844025 36.482873
sum 13 169 24.841625 46.872167
cycle 2 diagonal upper, rows, sqrt product 4 8 8
cycle 3 diagonal upper, rows, sqrt product 9 27 27
cycle 4 diagonal upper, rows, sqrt product 16 64 64
cycle 5 diagonal upper, rows, sqrt product 25 125 125
```

</details>

### 12.4　分布、被覆、三つの接点

[紙上証明済み・査読通過] **同値な測定。** 以後は第三説だけを扱う。各部門で $M_i$ 個の許可を登録し、
組の集合 $D$ を任意に選ぶ。$U=\bigcup_{z\in D}\prod_i B_i(z_i)\subseteq R$ とすると、
全ての問題について (12.1) が成立することと、次のそれぞれは同値である。
$$
 \lambda^2\mu(U)\le\sqrt{M_1M_2M_3}, \tag{12.2}
$$

$$
 \lambda^2 \sum_x\mu(x)
    \max_{z\in D:\,x_i\in B_i(z_i)\ \forall i}
         \sqrt{q_1(z_1)q_2(z_2)q_3(z_3)}\le1. \tag{12.3}
$$
ここで $q_i$ は任意の確率分布であり、空の最大は零である。
(12.3) の左辺の対数は、各 $x$ で最大を与える組を取り、その値と $\mu(x)$ の積に
比例する入力分布を使うと
$2\log\lambda-L_*+\tfrac12\sum_i\mathbb E\log q_i(Z_i)$ になる。
各期待値は $-H(Z_i)$ 以下。逆に任意の入力と許可に対し $q_i$ を実際の記録の分布に取り、
対数和不等式を用いると (12.3) の左辺の対数は $2\log\lambda-L_*-S/2$ 以上である。
全項が零の試験は自明。一様な $q_i$ を選べば (12.2) が出る。

[紙上証明済み・査読通過] **被覆から分布へ戻す。** 共同分布の独立な $b$ 件で、
入力の $\mu^{\otimes b}$ に対する対数尤度比が $b(L_*+\epsilon)$ 以下、
各記録列の負の対数確率が $b(H(Z_i)+\epsilon)$ 以下の組に限る。
その確率は 1 に近づく。これらの記録列による被覆は $\mu^{\otimes b}$ の下で
少なくとも $(1-o(1))2^{-b(L_*+\epsilon)}$。各部門の許可は対応する $b$ 個の直積、
記録数は $2^{b(H(Z_i)+\epsilon)}$ 以下。各行列のテンソル積で試験は
$\lambda^b$ になるので、(12.2) の対数を $b$ で割って $b$ を増やし $\epsilon$ を零に近付ければよい。
固定した大きさでの同値とは主張しない。

[紙上証明済み・査読通過] **一つの接点からの上限。** $i,j,k$ を巡回順に取り、$W_j,W_k$ が共有する次元を $d$ とする。
次の三つの式は直接に従う。
$$
 \begin{aligned}
  \lambda^2\mu(U)&\le d M_i,\qquad \lambda^2\mu(U)\le M_jM_k,\\
  2\log\lambda-L_*&\le \min\{\log d+H(Z_i),\,H(Z_j,Z_k)\}.                       \tag{12.4}
 \end{aligned}
$$
$B_i$ を一つ固定すると、これと両立する他の二部門の組の合併 $V$ 全体に対し
$B_i\times V\subseteq R$。$F=\mathbb E[W_i\mid B_i]$ とおく。
確率零の集合は除く。$\mu_i(B_i)\|F\|_2^2\le1$。
二つの行列のベクトル化に対する双線形形式 $\operatorname{tr}(F W_j W_k)$ の
係数の二乗和は $d\|F\|_2^2$。二次モーメントの二つの条件で二乗平均はそれ以下なので、
$\lambda^2\mu_i(B_i)(\mu_j\times\mu_k)(V)\le d$。和を取れば第一式が出る。
第二式は二記録を固定して残りを合併する §11.4 の評価である。
上の反復を各々に用い、第二式では出現した記録対の個数で数えれば最後の行を得る。

[紙上証明済み・査読通過] **係数 2 に達する範囲。** $I(Z_j;Z_k)\ge\log d$ となる接点が一つでもあれば、
(12.4) の最小値を平均値で抑えて (12.1) を得る。特に行列の積を一か所で切って
行ベクトル、任意の行列、列ベクトルにできる場合は一切の重複制限が要らない。
全て対角なら、先の係数の二乗和はどの軸で見ても $\|F\|_2^2$ なので
$\lambda^2\mu(U)\le\min M_i$。§12.3 の $m^2$ の上限はここから出る。

[紙上証明済み・査読通過] **許可の直積が交わらない場合。** $A_i$ の第 $x$ 列を
$\sqrt{\mu_i(x)}\,\operatorname{vec} W_i(x)$ とし、各 $\sqrt{\mu_i}\,\mathbf1_{B_i(z)}$
の張る空間への直交射影を $P_i$ とする。この部分空間は複素共役で不変。
$P_i$ を各文字側に施した跡の配列は、$\prod_i P_i$ の記法をテンソル積と読んで、
元の配列の射影である。二乗和は $A_iP_i A_i^*$ を §11.4 のように組み替えた
巡回積の跡で、各二乗和ノルムの積以下。
$A_i$ は縮小写像、$P_i$ の階数は $M_i$ 以下だからこの上限は $\sqrt{\prod_i M_i}$。
選んだ直積どうしが交わらなければ $\sqrt\mu\,\mathbf1_U$ 自体が射影の像にある。
このベクトルとの内積を取れば (12.2) を得る。
一つ一つの直積内で任意に多数の点があってよく、各部門だけ見ると許可が重なってもよい。
特に単点の記録には有効で、§12.2 の全入力に対して第三説が残る。
(12.1) では、記録の台となる相異なる組の直積が交わらないとき、独立反復で同じ性質が保たれる。

<a id="obstructions-10"></a>
### 12.5　二通りの証明の壁

[反証済み no-go] **相関を全てエントロピーの表に移す試み。**
(11.4) の二式、$B\le J+L$、二記録固定、(12.4) はいずれも無条件に使えた。
(11.4) の二つの行列評価を終えてから、記録のエントロピー不等式をどれだけ増やしても
$11/7$ を上げられない。次の例では、エントロピーは全て実際の確率変数から取るが、
$A$ と次元は不等式に入れる数値であり、この $A$ を返す行列は与えない。

各部門に独立な 8 ビット $X_i$ を置く。$Z_i$ は $X_i$ と、隣の二部門の
$(0,0),(1,3),(2,4)$ 番目のビットをそれぞれ排他的論理和にした三つの値である。
添字は零からとし、隣を $i+1,i+2$ の順に取る。
$H(Z_i)=11,\ H(Z_i,Z_j)=21$。二人を固定すると残りの 8 ビット中
$0,1,2,3,4$ の五つが分かる。よって
$$
 S=33,\quad J=B=24,\quad K=3,\quad L=0,\quad
 S-J+B/2=5B/6+K/3=7S/11=21 .
$$
$A=21$、三つの接点の次元 $2^{10}$ とすると全て通るが $S<2A$。
実際には $X$ の台が全体なら $A\le0$ が単一の直積から出る。
この不整合は $L$ を正にしても式だけからは消えない。
上の情報を $n$ 回独立に取り、全部門の入力と記録のそれぞれに同じ公平な一ビットを加える。
$S=33n+3,\ J=24n+1,\ B=24n+3,\ K=3n+3,\ L=2$ となり、
$A=21n$、各次元 $2^{10n}$ なら上の式は全て通り、$S+2L<2A$ のままである。
許可の重複を扱う前に記録と入力の相関を数値だけに置き換える**証明の一手**が失敗した。

[反証済み no-go] **行列のまま一部門ずつ消去する試み。**
他二部門が単点のときから始める。$T$ を跡の配列に $\sqrt\mu$ を掛けたものとし、
一部門対他二部門で並べた行列を $T_{(i)}$ とする。このとき
$$
                 \|T_{(i)}\|_4^2\le\sqrt{M_jM_k}
$$
が得られる。$\|\cdot\|_4$ は特異値の四乗和の四乗根。
実際 $A_i$ の作用を外すと、他二行列の積を一列にしたベクトルの二次モーメントは、
$A_j A_j^*$ と $A_k A_k^*$ の行と列を組み替えた二行列の積をもう一度並べ替えたもの。
その二乗和ノルムは $\sqrt{M_jM_k}$ 以下である。ここでは他二部門の未使用文字を除く。
従って下からも
$$
               \lambda^2\mu(U)\ \le\ \sqrt{M_i}\,\|T_{(i)}\|_4^2                 \tag{12.5}
$$
を示せれば、重複のある一部門を処理できる。
この方針は **実際の跡の配列に対して** 破れる。

[反証済み no-go] §5.2 の五点を二部門で使い、第三は一点とする。
確率の比は $a=(1,16,16,16,16)$ と $b=(2,25,25,25,25)$。
$i=0$、$j=0$ または $i=j$ なら $T'_{ij}=1$、残りで $-1/20$。
$P_{ij}=\sqrt{\mu_1(i)\mu_2(j)}T'_{ij}$ とする。第一の部門は
$\{0,i\}$ の四許可。第二が $j>0$ のときは $i=j$、零のときはどれでも使う。
$W_1(i)=e_i^\mathsf T/\sqrt{\mu_1(i)}$、
$W_2(j)=P_{\cdot j}/(\|P\|_{\rm op}\sqrt{\mu_2(j)})$、第三で 1。
これで $\lambda=1/\|P\|_{\rm op}$、$T_{(1)}=\lambda P$ となる。しかし
$$
       \mu(U)^2-4\|P\|_4^4
         =(61/221)^2-4\cdot23248/1221025=33/1221025>0 .
$$
(12.5) は本命より**真に強い命題**であり、独立反復で比の隔たりは拡大する。
この例で本命そのものは (12.4) により成立する。一方向の特異値で三つの接点を置き換えたことが問題である。

<details>
<summary>一部門での四乗和と、三部門の情報量を別々に測る</summary>

[有限計算で支持された予想] 5 点の全 25 組で有理数の差を計算。24 入力ビットでは二元体の消去により全部門と各二部門のエントロピーを測った。

```python
from fractions import Fraction as F
from math import prod
from itertools import product,combinations
P=range(5)
a=[1]+[16]*4
b=[2]+[25]*4
def raw(i,j):
    return 20 if i*j==0 or i==j else -1
def one(i,j):
    return raw(i,j)==20
# Constant by the weighted matrix product. G=A A*, exact on the diagonal.
R=[[sum(k*raw(i,j)*raw(l,j) for j,k in enumerate(b)) for l in P] for i in P]
N=sum(a)*sum(b)
s=F(sum(a[i]*a[j]*R[i][j]**2 for i,j in product(P,repeat=2)),(N*400)**2)
p=F(sum(a[i]*b[j]*one(i,j) for i,j in product(P,repeat=2)),N)
assert p**2>4*s
print('area, fourth power, squared difference',p,s,p**2-4*s)
for m in range(1,5):
    # After n copies, the loss multiplies.
    print(m,round(float((p**2/(4*s))**m),10))
# Formal entropy data over 24 independent bits. Each block of 8 bits is observed at its own end.
def rank(vec):
    basis={}
    for v in vec:
        while v:
            k=v.bit_length()
            if k not in basis:
                basis[k]=v
                break
            v^=basis[k]
    return len(basis)
X=[[1<<(8*i+j) for j in range(8)] for i in range(3)]
Z=[v+[X[(i+1)%3][j]^X[(i+2)%3][k] for j,k in [(0,0),(1,3),(2,4)]] for i,v in enumerate(X)]
hs=[rank(z) for z in Z]
hij=[rank(x+y) for x,y in combinations(Z,2)]
S=sum(hs);J=rank(sum(Z,[]));D=sum(rank(x) for x in X);K=2*S-sum(hij)
assert (S,J,D,K)==(33,24,24,3)
A=21
assert S-J+D/2==5*D/6+K/3==min(hij)==7*S/11==A
assert A<=(min(hs)+10)
assert S<2*A
print('ranks, pair ranks, S J D K A',hs,hij,S,J,D,K,A)
```

```text
area, fourth power, squared difference 61/221 23248/1221025 33/1221025
1 1.0003548692
2 1.0007098644
3 1.0010649855
4 1.0014202327
ranks, pair ranks, S J D K A [11, 11, 11] [21, 21, 21] 33 24 24 3 21
```

</details>

<a id="x1-odd"></a>
### 12.6　長い閉路と交わる変更に戻す（追加検算前）

[開予想] **三接点で全ての奇数長を扱えるという予測。**
同じ記録の試験を部門の対ごとに行う。自己ループのない任意の有限多重グラフ $G$ に
接点を辺として置き、端点の二部門で同じ添字を使う。各部門は候補に依存する複素テンソルを一つ出す。
脚は接する辺と一対一。二次モーメントは全脚を一列にして測り、単位作用素以下とする。
全ての添字について、各頂点の成分を掛けて足した数を $R$ 上で一定の $\lambda>0$ とする。
ここでの添字は検査に使うもので、実装が共有してよい情報とは別である。

[紙上証明済み・査読通過] 任意の三色で塗り分けられる $G$ について (12.1) が成り立つという命題は
三部門での (12.1) と同値である。三角形を取れば一方向は明らかである。
同色の全ての部門をまとめ、候補は直積、記録は組、テンソルも積にする。
内部に辺がないから、他の二色への全ての脚をそれぞれ一つに束ねるだけで三つの行列になる。
順序をそろえて巡回積の跡を取る。辺のない組には次元 1 を使う。
各行列の二次モーメントは成分の積と添字の並べ替えであり、基準積分布での条件が保たれる。
入力の偏りは不変、記録のエントロピーの和は増えない。
元の部門の実装で生じる許可の直積を使い続ければ足りる。これで逆が従う。

[紙上証明済み・査読通過] **(12.1) から X1 全体への含意。** $k\ge3$、有限非自明群 $G_0$ の非自明既約表現の最小次数を $D$ とする。
一件で $k$ 個の元の積が単位元でないことを要求する。
基準は独立一様。既約表現はユニタリに取り、各部門で
$$
        W_i(g)=\bigoplus_{\rho\ne1}
               (D/d_\rho)^{(k-2)/(2k)}\sqrt{d_\rho}\,\rho(g)
$$
とし、一部門で符号を替える。係数の直交性から二次モーメントは条件を満たし、
積の跡は $-D^{(k-2)/2}\sum_{\rho\ne1}d_\rho\chi_\rho(\prod_i g_i)$。
従って $R$ 上の $\lambda^2=D^{k-2}$。全ての閉路は三色で塗れるので、
$b$ 件の場合も (12.2) が使えれば
$$
              \prod_i M_i\ \ge\
              \bigl[D^{k-2}(1-1/|G_0|)\bigr]^{2b}.                          \tag{12.6}
$$
これが [n1033 §7.1 X1](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md)
で未決の (I-a) を **全ての奇数長** で与える。
同節の他の面と構成を合わせれば共同率領域そのものが決まる。
同一の部門が離れた場所で同じ記録を使う場合は、その部門に同じ色を要求する。
多くの語を同じ実装で扱うときも、各出現での文字を基準分布で独立に取り、
全ての辺を同時に三色で塗れれば、各語の試験の積を使える。辺の多重度を捨てない。
四部門の全ての二者に接点があれば、これだけでは結論は出ない。

[開予想] **係数と条件の判別。** 同じ三部門を何度も使うときは、
各組の掛ける順番と群を替えても同じ下界を足せるはずである。
逆に部門内部で二つの脚を結ぶことを許すと、一頂点でも $\lambda$ をいくらでも大きくできる。
当事者の共有する記録を一人分の費用だけで使ったときも失敗すると予測する。
長さ 3–9 の巡回語、同じ辺を再使用する複数の語、異なる順序、整数の合同と
非線形な複数の条件を混ぜて検査する。

<a id="primary-choice"></a>
### 12.7　どの分担を変えるか（追加検算前）

[開予想] §11.12、§11.15 の運用で上位 13 ビット、下位 19 ビットの一行を取る。
一括 $b=1024$ 件。全ての置換と個別の加算を使える。稼働二版、保管、表の参照、検査回数、
すべての経路で現在案に依存する情報を数える規則は変えない。
最初の提出で全件が半分以上動くときの通常枠を 1,056 バイトとする場合と
2,080 バイトに増やす場合を比べる。うち 32 バイトを付帯情報に使ってよい。
他の提出には常に 4,128 バイトを使える。
承認後に相互の読み直しをせず全件成功できることを要求し、達成できる方式での審査数を比べる。

[開予想] **主判断。** 今後一括分の半数、512 件を一回ずつ振り直すとき、
現在の三部門が $A,B,C$ を互いに独立に発行し続けられるか。
部門内だけの表現変更は自由。さらに振り直し用の設定 $T$ を共有し、
$TA,BT^{-1},C$ とする方法も比較する。$T$ は任意で、これを共用しても
全組について最終変換は常に $CBA$ である。初期は一つの恒等表から始める。
検査時に決めた $T$ の内容を候補選択の手掛かりに使うなら、他の現在案に依存した情報と同じく課金する。

[開予想] **分担を変える対案。** 入口は $U=A$、再配分器は $V=BA$、
出口は $C$ を所有する。実変換は $U,VU^{-1},C$。再配分器は入口の引数を
読み、入口で新しい版が選ばれればその逆変換も新しい版で動く。
再配分器だけが全 1,024 件の新しい表を審査する。
比較に §11.13 の累積三表も残す。
新しい所有表は一件につき一つ審査する。振り直し用の共通の初期恒等表は
一度だけ、後で異なる振り直しを指定するたびその件について一度審査する。
変換を自動生成しても、管理を移す表の初期審査は課す。

[開予想] **判別予測。** 通常の予算で $U,V,C$ を実装する。
動く区画を多数の案件で使い回す方法を考える。
同じ手順を既存の三表にも適用し、三者の役割を入れ換える。
大きい予算なら直結と $T$ の共有にもこの手順で足りると予測する。
小さい予算では一度の配布で全部門を通せるかを比べる。
(12.2) を外しても 1,056 バイトの直結が排除できたら、この例での予想依存は退ける。

[開予想] **さらに強い事前予測。** $q=2^l$ に広げると、半数条件なら三部門合計の
一件当たり最小ビット数は、件数を増やした極限で $2l+O(1)$ か。
上からは、多数の件で同時に動く区画を選んだ後、二つの値の相違を検出する
同一の二元一次形式を共有する。区画番号と形式そのものを毎回送らず、採用した回だけを
単項符号で指定すれば、三者合計 $2l+14$ に件数に対して消える項を足した費用で足りると予測する。
下からは (12.6) の部分被覆版を使う。いずれの側でも、小さい動きの例だけを使っては足りない。

### 12.8　同じ区画と検査の式を複数の変更で用いる

[紙上証明済み・査読通過] **中央での作成法。** $q=2^l$ の区画を $l$ ビットの列とする。
$t$ 件のうち、まだ許可を発行していない件で、次の操作を繰り返す。
以下では加算量を取り除いた区画の写像を小文字で表す。

1. 直結の場合は三部門を順に $a,b',c$ とする。区画 $s$ に対して
   $u=a(s),\ y=b'(u),\ z=c^{-1}(s)$ を取る。共有案 $U,V,C$ の場合は
   $y=v(s),\ z=c^{-1}(s)$ とする。
2. 各件で少なくとも半数の $s$ で $y\ne z$。残る件で $y\ne z$ となる
   件数が最大の $s$ を一つ選ぶ。少なくとも半数の件が該当する。
3. 該当する件で差 $d=y\oplus z$ を取る。$d$ の最上位の 1 がある桁で分け、
   下から順にその桁の $h$ を選ぶ。各組で、内積 $h\cdot d$ を二元体で 1 にできる件を
   多数の側にする。その桁の反転で全員の内積が反転し、より上の桁は関係しない。
   従って残る全件の少なくとも四分の一で $h\cdot y\ne h\cdot z$。
4. この四分の一以上の全てに許可を発行し、残りで繰り返す。
   $s,h$ の列だけを一括して記録する。各件には発行された回を
   第 $a'$ 回なら零 $a'-1$ 個に 1 を続けて書く。総ビット数は
   各回の未発行件数の和だから $4t$ 以下。

[紙上証明済み・査読通過] **変更後の検査。** $s,h$ を得たら、直結では
$u$ と $e=h\cdot y$ を使い、各部門にそれぞれ $u,(u,e),e$ を渡す。
手元の候補を受け取ったら、全単射であることに加え、順に
$$
          a(s)=u,\qquad h\cdot b'(u)=e,\qquad h\cdot c^{-1}(s)\ne e
$$
を検査する。どの組でも $s$ が動く。加算を替えてよく、他の区画の変更も自由である。
元の三部門の循環順序を替えて始めると、積は共役になり動く点の数は保たれる。
案件番号を 3 で割った余りで最初の部門を順に替える。
$U,V,C$ の案では $u$ は不要であり、入口は全単射の検査だけ、
後の二部門は $h\cdot v(s)=e,\ h\cdot c^{-1}(s)\ne e$ を検査する。
全件で $s,h$ の選び方は初めの提出時だけに使う。公開した判定では多数決をやり直さない。

[紙上証明済み・査読通過] **費用の上限。** $1,024(3/4)^{25}<1$、$342(3/4)^{21}<1$ なので次で足りる。
固定個数まで $s,h$ の表を零で埋める。各案件の回数が分かれば後の長さも分かる。
付帯情報を別に 32 バイト確保した上での上限を示す。

| 分担 | 通常の一部門の本体の上限（ビット） | 収まる本体 |
| --- | --- | --- |
| $U,V,C$ | $25\cdot26+4\cdot1024+1024=5770$ | 1 KiB |
| $A,B,C$ または振替表付き | $3\cdot21\cdot26+4\cdot1024+342(13+14+1)=15310$ | 2 KiB |
| $U,V,P$ | 0 | 1 KiB |

[紙上証明済み・査読通過] 予約対象には直結でも §11.13 の一区画を全員に示す方法で足りる。
$U,V,C$ なら $v(s)\ne c^{-1}(s)$ の $(s,v(s))$ を示す。
全て 13 ビット値二つと付帯情報で、予約枠に収まる。
$U,V,P$ は全ての枠で $P$ の検査だけである。

[紙上証明済み・査読通過] **検査と稼働の実装費。** 一表の一括分は 32 MiB で、元表三つ、
$A,B,C,U,V,P,T$ と全ての逆を二版で重複して保持しても $31\cdot32=992$ MiB。
組を全部並べる表は持たない。仮に各区画への計数域を 4 バイト、
各案件の進み具合、差、桁と記録を各々 64 バイトと見積もっても 1 MiB に収まる。
残りの作業域とコード・小表は §11.12 の枠に課す。
検査に要る計算は線形走査で、各回の未発行件数の総和は $4b$ 以下。
例えば直結では、逆表作成の後、全件の三表を 4 回分読む上限に中間の比較・計数を
各行 3 回足しても $24bq$ 回である。計数を零にする操作と最大の選択は
$2\cdot63 q$ 回、差を選ぶ照合は $4b$ 件の各三参照。$h$ は桁別のリストの走査で決まる。
組立て、逆表作成、既存の表の検査と新しい候補の照合に
各 6 回の 10 走査を用意しても、なお $100bq$ 回の表操作以内である。
具体的には直結で三表の検査と逆表作成を一緒にし、必要なら $T$ の検査と逆表作成を加える。
共有案では元の三表、$U$ の逆表、$V$ の合成と検査、$C$ の逆表を使う。
新しい候補の三表も検査と必要な逆表作成をまとめる。
$U,V,P$ には回ごとの走査が不要で §11.13 の上限が使える。
通過時の参照は順に直結 3、振替表付き 5、$U,V,C$ は 4、$U,V,P$ は 5。
切替え時の旧版と新版を分け、途中で異なる版を混在させない。

[紙上証明済み・査読通過] **分担を替えることの意味。** $(A,B,C)\leftrightarrow(U,V,C)$ も公開写像上の同型であり、
任意の可換環の加算に対して有効である。公開に届く一次の要求は増えず $\Delta E=0$。
しかし非恒等な中間の振り直しと公開値の維持に必要な設定表数は
直結部門内のラッパーの 2 に対して 1。$U$ だけを変更して $V,C$ を保てるからである。
$T$ を足す方式も 1。こちらは公開に届かない自由度を加えただけなので、
$\Delta E=0$ と余分な自由度があることだけで修復が安くならないとはいえない。
二つの方式の違いは、全体の整合を各者が別々に再検査できるかに現れる。

### 12.9　予想が決める採否と、予想を使わず決まる範囲

[紙上証明済み・査読通過] **比較は存在する実装の最小費用で行う。**
同じ配布単位のまま最終変換が全ての組で $CBA$ である限り、
新しい表 $T$ や共用の引数があっても、現在案から来る審査情報を全て枠に算入すれば
結論は変わらない。共通の事前状態を固定した上で、各者がどの候補を許すかを
手元の判定器から取り出す。従ってこの分担を保つ全ての実装が (12.2) の検査対象になる。
設定変更に応じた $T$ が自分の振り直しの値そのものであれば、例えば恒等を指定した場合にも
判定は必要である。管理を移し、実際に独立な変更対象を $V$ にする案はこの条件を外れる。

[開予想] $q=8192$。偶置換部分だけを使った §11.13 と同じ次元下界は
ビット幅 13 でも通り、最低次元は $q-1$ である。動いた点の数を $d$ とし、
各件の独立な偶置換入力のうち $d\ge q/2$ の割合を $p$ とする。
$p\ge109/120$ は §11.16 と同じく成立する。
各部門の枠が $B$ ビット、通常枠でのこの入力に対する一括成功率を $\gamma$ とすれば、
(12.2) によって
$$
  (q-1)^b p^b\gamma\ \le\ 2^{3B/2},\qquad
  B=1056\cdot8\quad\Longrightarrow\quad \gamma<2^{-497}.                     \tag{12.7}
$$
$\mu$ は加算が零で区画が偶置換である入力上で取る。そこに許可を制限している。
予想が与える判定は、通常枠で全件の上位 13 ビットの再配置を承認できないことである。
割合の評価を採否の条件には使わない。

[開予想] **予想を外す。** (11.8) は通常の提出を全て扱う場合でも一件当たり高々
$11\log_2(8191)/7$、約 20.43 ビットまでの下界。三者の枠の合計は 24.75。
§11.14 は動く点が少ない提出を予約対象へ入れたため使えない。
§11.16 の二者下界でも一件当たりの二部門の 16.5 ビットに届かない。
全員が同じ記録を読める場合の被覆数も §11.16 の $\log_2 q$ を 13 に減らした値で収まる。
また (12.4) の一か所を切る証明では §11.4 の群の試験の三つの共有次元をそのまま消せない。
(12.8) 以下で別途調べる条件がない実装も比較に含む。
現時点で小さい枠での直結の全件成功には実装も無条件の否定も得ていない。

| 比較する分担 | 設定表の発行・移行審査 | 通常 2,080 バイト | 通常 1,056 バイト |
| --- | --- | --- | --- |
| 直結・部門内のラッパー | 直結で 1,024、部門の独立性を保つと少なくとも同数 | 可能 | 未決、(12.1) なら不可 |
| 共通の振替表を加える | $1+512=513$ | 可能、採用 | 未決、(12.1) なら不可 |
| 再配分器の管理表を替える | $1024+512=1536$ | 可能 | 可能、(12.1) なら採用 |
| 出口まで管理表を替える | $2048+512=2560$ | 可能 | 可能 |

[開予想] **何が決まるか。** 小さい枠でも直結を実装できれば、1,536 表の移行を
1,024 表で避けられる。振替表だけで足りるならさらに安い。どちらの可能性も
(12.1) により消え、独立な発行単位を替えることが必要になり、
しかも一部門の移行で十分と分かる。これは安い実装が未発見であることを
不可能の根拠に使う判断とは異なる。反対に、(12.1) の一般形に別の反例があっても、
ここで小さい枠が足りるとは限らない。
人による審査の順位は表中の分担の間でのもの。
元の案の控えを各者に残せる場合、別の変更の権限、他人の状態を毎回読む運用には適用しない。

[開予想] $q=2^l,\ l\ge3$ とし、一括件数を増やす。各組の $s,h$ の表は $O(l\log(b+1))$ ビット。
件ごとの三者合計は $u$ を二度、$e$ を二度、回の指定を三度で平均 $2l+14$ ビット以下。
従ってこの上限は無条件である。予想は下から $2\log((2^l-1)p)=2l-O(1)$ を与える。
空間と計算の定額はここでは固定せず、調べた通り一件の表ごとに増やす。

<details>
<summary>13 ビットの全区画での実装、審査記録の符号化と局所復号</summary>

[有限計算で支持された予想] 半数または全てが動く 1,024 件を固定乱数で独立に生成。各区画の逆表と合成を 32 ビットの行で計算し、配布用のビット列を組み立てて再び読み取った。候補の再選択に対する全称性は紙上での含意による。この Python は検算用であり、Python オブジェクトの記憶量を上記実装の原価には用いない。

```python
from array import array
from random import Random
from math import log2

l=13
q,b=2**l,1024
w=32-l
mask=(1<<w)-1
assert array('I').itemsize==4
rng=Random(144110)
D=list(range(q))
def tab(p):
    return array('I',((x<<w)|rng.randrange(1<<w) for x in p))
def inverse(t):
    r=array('I',[0])*q
    for i,e in enumerate(t):
        r[e>>w]=(i<<w)|((-e)&mask)
    return r
def comp(y,x):
    r=array('I',[0])*q
    for i,u in enumerate(x):
        v=y[u>>w]
        r[i]=(v&~mask)|((u+v)&mask)
    return r
def generate():
    for j in range(b):
        # Choose a final change moving exactly half, or all, of the upper addresses.
        S=D[:]
        rng.shuffle(S)
        if j%8:S=S[:q//2]
        P=D[:]
        for a,c in zip(S,S[1:]+S[:1]):P[a]=c
        P=tab(P)
        rng.shuffle(S:=D[:])
        A=tab(S)
        rng.shuffle(S)
        B=tab(S)
        V=comp(B,A)
        C=comp(P,inverse(V))
        assert comp(C,V)==P
        assert comp(V,inverse(A))==B
        yield (A,B,C,V)
def bit(x,h):
    return (x&h).bit_count()&1
def binary(x,width):
    return format(x,'0%db'%width)
def encode(rows,pair):
    stages=1 if pair else 3
    length=25 if pair else 21
    seeds=''
    bodies=[['']*b for _ in range(3)]
    depths=[]
    total=0
    for r in range(stages):
        group={}
        for j in range(r,b,stages):
            A,B,C,V=rows[j]
            if pair:
                group[j]=(None,V,inverse(C))
            else:
                a,bb,c=((A,B,C),(B,C,A),(C,A,B))[r]
                group[j]=(a,bb,inverse(c))
        links=[]
        while group:
            counts=[0]*q
            for a,bb,ci in group.values():
                for i in D:
                    k=a[i]>>w if a is not None else i
                    counts[i]+=(bb[k]>>w)!=(ci[i]>>w)
            s=max(D,key=counts.__getitem__)
            assert 2*counts[s]>=len(group)
            vals={}
            bins=[[] for _ in range(l)]
            for j,(a,bb,ci) in group.items():
                k=a[s]>>w if a is not None else s
                v=bb[k]>>w
                d=v^(ci[s]>>w)
                if d:
                    bins[d.bit_length()-1].append(d)
                    vals[j]=k,v,d
            h=0
            for k,ds in enumerate(bins):
                if sum(bit(d,h) for d in ds)*2<len(ds):
                    h|=1<<k
            links.append((s,h))
            total+=len(group)
            size=len(group)
            tag='0'*(len(links)-1)+'1'
            for j,(k,v,d) in vals.items():
                if bit(d,h):
                    e=str(bit(v,h))
                    if pair:
                        bodies[1][j]=bodies[2][j]=tag+e
                    else:
                        u=binary(k,l)
                        bodies[r][j]=tag+u
                        bodies[(r+1)%3][j]=tag+u+e
                        bodies[(r+2)%3][j]=tag+e
                    del group[j]
            assert 4*len(group)<=3*size
        depths.append(len(links))
        assert len(links)<=length
        seeds+=''.join(binary(s,l)+binary(h,l) for s,h in links).ljust(2*l*length,'0')
    assert total<=4*b
    messages=[seeds+''.join(t) for t in bodies]
    cap=8192 if pair else 16384
    for i,msg in enumerate(messages):
        data=int(msg.ljust(cap,'0'),2).to_bytes(cap//8,'big')
        bits=binary(int.from_bytes(data,'big'),cap)
        p=len(seeds)
        # Only this recipient's local tables are read in the verification below.
        for j,row in enumerate(rows):
            if pair and i==0:continue
            r=j%stages
            k=bits.index('1',p)
            u=(r*length+k-p)*2*l
            s,h=int(bits[u:u+l],2),int(bits[u+l:u+2*l],2)
            p=k+1
            role=(i-r)%3
            if role!=2 and not pair:
                y=int(bits[p:p+l],2)
                p+=l
            else:y=s
            t=row[3] if pair and i==1 else row[i]
            if role==0:
                assert (t[s]>>w)==y
            elif role==1:
                assert bit(t[y]>>w,h)==int(bits[p])
                p+=1
            else:
                assert bit(inverse(t)[s]>>w,h)!=int(bits[p])
                p+=1
        assert p==len(msg)
    print('pair' if pair else 'triple',depths,total,[len(s) for s in messages])

assert b*3**25<4**25 and 342*3**21<4**21
assert 25*26+5*b==5770
assert 3*21*26+4*b+342*28==15310
print('large and small lanes, old and predicted bits per item')
for size in (1056,2080,4128):
    print(size,3*size*8/b,round(11*log2(q-1)/7,4),round(2*log2(q-1),4))
# 109/120 lower bound for a single upper address permutation, even at threshold q-2.
assert (2**(3*8*1056+2*497))*120**(2*b)<(109*(q-1))**(2*b)
print('conditional log success at most',round(3*8*1056/2-b*log2((q-1)*109/120),4))
rows=list(generate())
for pair in (True,False):encode(rows,pair)
print('per price for changes up to 512',2*512,1+512,b+512,2*b+512)
```

```text
large and small lanes, old and predicted bits per item
1056 24.75 20.4283 25.9996
2080 48.75 20.4283 25.9996
4128 96.75 20.4283 25.9996
conditional log success at most -497.7844
pair [10] 2978 [650, 4652, 4652]
triple [8, 8, 7] 2498 [13697, 13698, 13685]
per price for changes up to 512 1024 513 1536 2560
```

</details>

### 12.10　階数一での完全な消去と、符号が揃う範囲

[紙上証明済み・査読通過] **一文字の行列が階数一以下なら、任意に重なってよい。**
以下は独立の反証で見つかった部分結果である。$V_i(x)=\sqrt{\mu_i(x)}W_i(x)=u_i(x)v_i(x)^*$
とおく。依存する文字 $x_i$ はしばしば省略する。$a$ は第 $i$ 部門の記録を走る。
確率零の許可を除き
$$
 p_{ia}=\mu_i(B_i(a)),\qquad
 C_{ia}=\frac{\sum_{x\in B_i(a)}\mu_i(x)W_i(x)}{\sqrt{p_{ia}}},
 \qquad c_{ia}(x)=\frac{\mathbf1_{B_i(a)}(x)\mu_i(x)}{p_{ia}} .
$$
このとき、以下は各文字での重なりに依存しない。
$$
        \lambda^2\mu(U)\le
           \prod_i\Big(\sum_a\|C_{ia}\|_2^2\Big)^{1/2}
           \le\sqrt{\prod_i M_i}.                                             \tag{12.8}
$$
ここでは行列の二乗和ノルムを $\|\cdot\|_2$ と書く。
最後の不等号は (11.3) を $C_{ia}$ の定義に使えばよい。

[紙上証明済み・査読通過] **証明。** 添字を巡回させ、次の三つの非負量を使う。
$$
    Q_i=\sum_a c_{ia}(x_i)|v_{i-1}^* C_{ia} u_{i+1}|^2 .
$$
$U$ 内の点が入る許可を一つ選ぶ。$x_i$ だけを許可の中で動かしたとき跡は一定である。
反対側の因子 $v_{i+1}^*u_{i-1}$ は零でないので約分でき、選んだ一項で
$Q_i\ge |v_{i-1}^*u_i|^2 |v_i^*u_{i+1}|^2$。
よって左辺は $\sum_{x_1,x_2,x_3}\sqrt{Q_1 Q_2 Q_3}$ 以下である。
ここからは同じ二つの操作を繰り返す。Cauchy–Schwarz で一因子を分け、残る二因子に
$$
   \sum_{x_i}|a^*u_i|^2|v_i^*b|^2\le \|a\|^2\|b\|^2
$$
を使う。これは (11.3) に $ab^*$ を代入した式である。
$x_1$ の和で第一の因子を分けると上界は
$$
 \sum_{x_2,x_3}\sqrt{
  \Big(\sum_a |v_3^* C_{1a}u_2|^2\Big)
  \Big(\sum_a c_{2a}(x_2)\|C_{2a}u_3\|^2\Big)
  \Big(\sum_a c_{3a}(x_3)\|C_{3a}^*v_2\|^2\Big)} .
$$
次に $x_2$ の和で中央を分け、両脇に成分ごとに使うと
$$
 \sum_{x_3}\sqrt{
  \Big(\sum_a \|C_{1a}^*v_3\|^2\Big)
  \Big(\sum_a \|C_{2a}u_3\|^2\Big)
  \Big(\sum_a c_{3a}(x_3)\|C_{3a}\|_2^2\Big)} .
$$
最後に $x_3$ で末尾を分ければ (12.8) を得る。
独立に反復しても階数一以下なので (12.1) が従う。一般行列の特異値分解では
全体の跡が一定でも各項は変動し、最初の約分が使えない。

[紙上証明済み・査読通過] **位相による別の十分条件。**
$T_x=\operatorname{tr}\prod_i V_i(x_i)$ とする。ここから $V_i$ の階数を制限しない。
各部門ごとに $x_i,y_i$ の両方を受け付ける許可が存在するなら必ず
$\operatorname{Re}(T_x\overline{T_y})\ge0$ とする。三許可の組が $D$ に入らない場合も課す。
任意の実対称行列 $K_i$ に対し
$$
       |\langle T,(\bigotimes_i K_i)T\rangle|\le\prod_i\|K_i\|_2 .             \tag{12.9}
$$
実際、§12.4 の $A_i$ を使い $A_i K_i A_i^*$ の四つの添字を左右の脚ごとに組み替えて
巡回させた跡が左辺の絶対値の中である。組み替えは二乗和を保ち、$A_i$ は縮小写像である。
そこで
$$
  K_i(x,y)=\sqrt{\mu_i(x)\mu_i(y)}
       \max_{a:\, x,y\in B_i(a)} \frac{\sqrt{q_i(a)}}{p_{ia}}
$$
を取る。最大の二乗を二乗和で抑えれば $\|K_i\|_2\le1$。
各 $x\in U$ で (12.3) の最大の組を取る。その直積の中の $y$ だけで、
二次形式の $x$ 行の実部は (12.3) のその項以上。他の実部も非負なので結論を得る。
反復時には複素数の積で符号が変わり得るが、(12.3) から (12.1) へは一回で移れる。

[紙上証明済み・査読通過] **正値作用素による第三の道。**
$v_{ia}'(x)=\sqrt{c_{ia}(x)}$ の張る直線への直交射影を $P_{ia}$ とし、
$K_i=(\sum_a q_i(a)P_{ia})^{1/2}$ を取る。二乗和ノルムは 1。
正の平方根の作用素単調性により
$$
  \bigotimes_i K_i\succeq
     \Big(\sum_{z\in D}\bigotimes_i q_i(z_i)P_{i,z_i}\Big)^{1/2}.
$$
選んだ直積が交わらない場合は右の射影が互いに直交し、平方根が各重みだけにかかる。
$T$ との二次形式を取れば (12.3) の左辺である。§12.4 の別証明が得られた。

[反証済み no-go] **二つの二次形式の使い分け。** 各々で (12.3) の左辺を下から支える
という、より強い主張は下の例で破れる。最初の核を三点と二点の符号付きの配列に使うと、
$3/8<1/2$。二番目の平方根を四点と一点の一定の配列に使うと、
二乗して $125/392<1/3$。一方には必要な符号がなく、他方では同じ点を三度使う。
(12.1) そのものは両例で成立する。

<details>
<summary>階数一で三つの和を消す検算</summary>

[有限計算で支持された予想] 整数成分の長方形を含む 5 例。平方根を消して各消去で使う不等式を有理数で調べる。

```python
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def outer(u,v):
    return tuple(tuple(a*b for b in v) for a in u)


def a_times(A,v):
    return tuple(dot(row,v) for row in A)


def trans(A):
    return tuple(zip(*A))


def norm(v):
    return dot(v,v)


def frob(A):
    return sum(norm(row) for row in A)


def quad(a,A,b):
    return dot(a,a_times(A,b))


def frame(r,c,rng,kind):
    # X = u v* / sqrt(s)。非直積の条件付き直交基底または冗長フレーム。
    rows = []
    for a,b in product(range(r),range(c)):
        u = tuple(int(i==a) for i in range(r))
        t = a if kind else 0
        v = tuple(((-1)**((b&i).bit_count()))*((-1)**((t*i+i//2)%3)) for i in range(c))
        rows.append((u,v,rng.choice((1,1,1,1,2)) if kind == 2 else 1))
    if kind == 2:
        for a,b in product(range(r),range(c)):
            v = tuple(int(i==b) for i in range(c))
            u = tuple((-1)**((a&i).bit_count())*(-1)**((b*i+i%3)%2) for i in range(r))
            rows.append((u,v,rng.choice((1,1,1,2))))
    s = c + (r if kind == 2 else 0)
    # Σ vec(uv*) vec(uv*)* = s I
    cols = tuple(zip(*(sum(outer(u,v),()) for u,v,_ in rows)))
    assert all(dot(a,b) == s*(i==j)
               for i,a in enumerate(cols) for j,b in enumerate(cols))
    return tuple(rows),s


def prepare(V,S):
    # C_j= A_j/sqrt(s p_j), p_j は非正規化重み。
    rows,s = V
    mats = tuple(outer(u,v) for u,v,h in rows)
    cols = []
    c = []
    for B in S:
        p = sum(rows[x][2]**2 for x in B)
        C = tuple(tuple(sum(mats[x][i][j]*rows[x][2] for x in B)
                        for j in range(len(mats[0][0]))) for i in range(len(mats[0])))
        C = tuple(tuple(F(a,1) for a in row) for row in C)
        den = s*p
        assert frob(C) <= den
        cols.append((C,den))
        c.append(tuple(F(h*h*(x in B),p) for x,(_,_,h) in enumerate(rows)))
    return tuple(cols),tuple(zip(*c))


def verify(V,D):
    rows,s = zip(*V)
    R = tuple(tuple(range(len(r))) for r in rows)
    C,c = zip(*(prepare(v,S) for v,S in zip(V,D)))
    cost = tuple(sum(frob(A)/d for A,d in m) for m in C)
    raw = {}
    for X in product(*R):
        uu,vv,h = zip(*(row[x] for row,x in zip(rows,X)))
        raw[X] = F(prod(dot(vv[i-1],uu[i]) for i in range(3)),prod(h))
    U = {}
    for B in product(*D):
        pts = tuple(product(*B))
        key = raw[pts[0]]
        if key and all(raw[p] == key for p in pts):
            U.setdefault(key,set()).update(pts)
    upper = prod(cost)
    best = F()
    for key,pts in U.items():
        L = sum(key**2*prod(rows[i][x][2]**2 for i,x in enumerate(p))/prod(s) for p in pts)
        assert L*L <= upper <= prod(map(len,D))
        best = max(best,L)
    # Q_1,Q_2,Q_3 の平方根を取る直前の項を検査。u_i は無係数、v_i は 1/sqrt(s_i)。
    for y,z in product(R[1],R[2]):
        u2,v2,_ = rows[1][y]
        u3,v3,_ = rows[2][z]
        sum1 = sum23 = F()
        for x in R[0]:
            p = (x,y,z)
            u,v,h = zip(*(rows[i][p[i]] for i in range(3)))
            Q = tuple(sum(t*quad(v[i-1],A,u[(i+1)%3])**2/(s[i-1]*d)
                          for t,(A,d) in zip(c[i][p[i]],C[i])) for i in range(3))
            if raw[p] in U and p in U[raw[p]]:
                assert all(Q[i] >= F((dot(v[i-1],u[i])*dot(v[i],u[(i+1)%3]))**2,
                                         s[i-1]*s[i]) for i in range(3))
                assert prod(Q) >= (raw[p]**2*prod(h)**2/prod(s))**2
            sum1 += Q[0]
            sum23 += Q[1]*Q[2]
        P1 = sum(quad(v3,A,u2)**2/(d*s[2]) for A,d in C[0])
        P2 = sum(t*norm(a_times(A,u3))/d for t,(A,d) in zip(c[1][y],C[1]))
        P3 = sum(t*norm(a_times(trans(A),v2))/(d*s[1]) for t,(A,d) in zip(c[2][z],C[2]))
        assert sum1 == P1 and sum23 <= P2*P3
    final = F()
    total = F()
    for z in R[2]:
        u3,v3,_ = rows[2][z]
        A0 = sum(norm(a_times(trans(A),v3))/(d*s[2]) for A,d in C[0])
        A1 = sum(norm(a_times(A,u3))/d for A,d in C[1])
        A2 = sum(t*frob(A)/d for t,(A,d) in zip(c[2][z],C[2]))
        S0=S1=F()
        for y in R[1]:
            u2,v2,_ = rows[1][y]
            P1 = sum(quad(v3,A,u2)**2/(d*s[2]) for A,d in C[0])
            P2 = sum(t*norm(a_times(A,u3))/d for t,(A,d) in zip(c[1][y],C[1]))
            P3 = sum(t*norm(a_times(trans(A),v2))/(d*s[1]) for t,(A,d) in zip(c[2][z],C[2]))
            S0 += P1*P3
            S1 += P2
        assert S0 <= A0*A2 and S1 == A1
        final += A0*A1
        total += A2
    assert final <= cost[0]*cost[1] and total == cost[2]
    return len(U),sum(map(len,U.values())),best,upper


if __name__=='__main__':
    rng = Random(144010)
    for dims,kind in (((2,2,2),0),((2,2,2),1),((2,2,2),2),((4,2,2),1),((2,2,4),2)):
        V = tuple(frame(dims[i-1],dims[i],rng,kind) for i in range(3))
        D = tuple(tuple({0,x} for x in range(1,len(row)))+({0},{1},{0,1,2}) for row,s in V)
        print(dims,kind,verify(V,D))
```

```text
(2, 2, 2) 0 (1, 27, Fraction(27, 8), Fraction(216, 1))
(2, 2, 2) 1 (1, 27, Fraction(27, 8), Fraction(216, 1))
(2, 2, 2) 2 (2, 17, Fraction(9, 32), Fraction(1656837, 8000))
(4, 2, 2) 1 (1, 60, Fraction(15, 4), Fraction(600, 1))
(2, 2, 4) 2 (2, 63, Fraction(47, 72), Fraction(205084, 375))
```

</details>

<details>
<summary>二種類の二次形式の不足分</summary>

[有限計算で支持された予想] それぞれの二次形式を有理数で検査する。

```python
from fractions import Fraction as Q
from math import sqrt


def cancellation():
    # (1,3,1) の循環で A_1(x)=e_x^T, A_2(y)=T[:,y]/2, A_3=1.
    # μ_1,μ_2 は一様で W_i=A_i/√μ_i. 正の水準は λ=√6/2.
    T=[[1,-1],[1,1],[-1,1]]
    G=[[sum(row[i]*row[j] for row in T) for j in range(2)] for i in range(2)]
    assert G==[[3,-1],[-1,3]]  # 固有値 2,4
    B=[{0,1},{1,2}]
    assert all(T[x][y]==1 for y in range(2) for x in B[y])
    # 二つの記録は同一の y、各確率 1/2。X は正の 4 点に一様。
    # K_1[x,x']=max_{B∋x,x'}1/(√2 |B|), K_2=I/√2.
    # K_1,K_2 から 1/√2 を外しておき、二つの積で 1/2 を掛ける。
    K=[[max([Q(1,len(S)) for S in B if x in S and v in S]+[Q(0)]) for v in range(3)] for x in range(3)]
    contraction=sum(K[x][u]*T[x][y]*T[u][y] for x in range(3) for u in range(3) for y in range(2))/8
    F=Q(6,4)*Q(4,6)*Q(1,2)
    assert contraction==Q(3,8)<F==Q(1,2)<1
    print('sign cancellation: contraction',contraction,'< F',F)


def multiplicity():
    # μ_1=(1,9,9,9)/28, μ_2=μ_3=1. 全て W_i=1、λ=1。
    # B_i={0,i}, i=1,2,3. 他二側は一点。q_1 は一様。
    # X_1∼μ_1、X_1=0 なら記録を一様に選び、それ以外では i=X_1。
    mu=[Q(1,28)]+[Q(9,28)]*3
    B=[{0,i} for i in range(1,4)]
    a=sum(mu[i] for i in B[0])
    assert sum(mu)==1
    assert all(sum(mu[i] for i in S)==a for S in B)
    # v_i=1_{B_i}√μ_1/√a, C=∑|v_i><v_i|/3. グラム行列の行和は 6/5。
    G=[[sum(mu[i] for i in S&T)/a for T in B] for S in B]
    s=sum(G[0])
    assert all(sum(row)==s for row in G)
    assert s==Q(6,5)
    # b=√μ_1 とおくと V* b=√a (1,1,1)^T,
    # <b,√C b>=3a/√(3s) となる。
    square=(3*a)**2/(3*s)
    F2=Q(1,3)
    assert square==Q(125,392)<F2
    print('overlap: <b,sqrt(C)b>^2',square,'< F^2',F2)


if __name__=='__main__':
    cancellation()
    multiplicity()
```

```text
sign cancellation: contraction 3/8 < F 1/2
overlap: <b,sqrt(C)b>^2 125/392 < F^2 1/3
```

</details>

### 12.11　重なりが大きく、かつ等号に近い場合

[紙上証明済み・査読通過] **合併の階数に置き換えられるか。** $1_U$ の各平坦化の階数が $M_i$ 以下なら、
各脚でその像へ射影する §12.4 の方法で十分である。
しかし、許可を固定して $D$ を最大まで広げ、(12.2) の比が 1 にいくら近くても、
三つの階数が同時に各 $M_i$ よりいくらでも大きくなり得る。以下は反証側の極端例である。

[紙上証明済み・査読通過] **構成。** $d\ge3,\ k\ge1,\ h\ge6,\ r=k+h$ とし、$r$ 個の名前を
$K,H$ に $k,h$ 個ずつ分ける。三部門で同じ $d$ 次の行列単位を重み 1 で取る。
ただし左上の二次の部分だけを $I,X,Z,ZX$ に替え、各重みを $1/2$ とする。
$X$ は二座標交換、$Z=\operatorname{diag}(1,-1)$。添字を零始まりとし、
$E_{22}$ を $r$ 個の名前の非空部分集合 $S$ で区別する $N=2^r-1$ 個に分け、
各重みを $1/N$ とする。各部門の許可は分けなかった文字の各単点と、
各名前 $a$ に対する $\{S:a\in S\}$。$M_i=d^2-1+r$ である。

[紙上証明済み・査読通過] 重みの和 $d^2-2$ で割って $\mu_i$ とし、行列には $\sqrt{d^2-2}$ を掛ける。
以下はこの倍率を掛ける前の跡が 1 になる場合を調べる。
分けた文字を三者とも取る部分で $D$ を $K^3$ と $H$ の対角の和にする。
実際、除外する名前の組 $t=(a_1,a_2,a_3)$ ごとに後ろへ対角成分を一つ追加する。
$H$ の中で三つの名前以外から相異なる $a_i'$ を取る。
第 $j$ 番目の成分なら、部門 $i$ で単集合 $\{a_i\},\{a_i'\}$ の文字に
$2^{-j},-2^{-j}$ を割り当て、他は零。$j$ は 1 から数える。
各追加列は平均零で基礎部分と直交する。二次モーメントは基礎部分で恒等、
追加部分では跡が $(2/N)\sum_j4^{-j}<1$。
$\prod_i\{a_i,a_i'\}$ は採る名前の組と交わらない。
除外した組は元の三単集合で跡が変わる。最初の非零項 $\pm8^{-j}$ が残りの絶対値の和を超えるからである。
どれか一人でも分けなかった文字なら、元の跡が 1 になる全ての許可組を選べる。
これで辞書を固定した最大の $D$ が決まった。

[紙上証明済み・査読通過] 分けた部分の三つ組で $U$ に入るのは、全員が $K$ の名前を持つか、
三者共通の $H$ の名前がある場合。個数は $G=8^r-7^h(8^k-(2^k-1)^3)$。
最大重複数は $k^3+h$。一人を $H$ に固定し、他二人を $H$ の非空部分集合に限ると、
交わりが空でないとき 1 を取る正則行列が現れる。
包除により、包含関係のゼータ行列と非空 $T\subseteq H$ での対角
$(-1)^{|T|+1}$ とゼータ行列の転置の積になるからである。各平坦化の階数は $2^h-1$ 以上。

[紙上証明済み・査読通過] 基礎部分の跡の重み付き二乗和は $d^3$。
三人とも左上の四文字なら非零の跡は $\pm 2$ で二乗和 8 を失い、二人だけなら跡は零。
一人だけなら各位置、各外部添字で負号を二つずつ重み $1/2$ で失う。
残りは行列単位であり、分けた部分の寄与 1 を $G/N^3$ に替える。従って
$$
            \lambda^2\mu(U)=d^3-3d-3+G/N^3 .
$$
$d=2^m,\ k=h=3m,\ m\ge3$ なら (12.2) の比は下から 1 に近づく。
等号への接近を担うのは主に分けなかった文字である。この例で排したのは
**全体を低い階数で厳密に表す**方策であり、重なった部分だけで等号に近いことは示さない。

[有限計算で支持された予想] **独立した二方向の試験。**
反証側の一方は (12.2) を整数で、他方は (12.1) の分布を (12.3) を使って探索した。
整数の側では、各軸で使える許可と水準を先に全列挙し、
他二軸の整合性を外して得る上限と (12.4) も用いた。特に一軸で二つの共有次元の積以上の
許可があれば他二軸の第一式を掛けて十分。文字数以上あれば全単点に替えても被覆は減らない。
この枝刈りだけで除けたものと、実際に重なる直積を作って数えたものを分けて示す。
分布の側では一様でない重みと複素行列も使った。局所探索には全域性がない。
整数で水準が一致するものと、近似的に制約を満たすものも分ける。

<details>
<summary>高い階数と等号への接近</summary>

[有限計算で支持された予想] 小さい場合は全ての対角追加と重なりを検算。8, 64, 4096 次は閉じた式への代入で、文字の全列挙はしていない。

```python
from fractions import Fraction as F
from itertools import product
from math import prod


def formula(d,k,h):
    assert d >= 3 and k >= 1 and h >= 6
    r = k+h
    n = 2**r-1
    good = 8**r - 7**h * (8**k-(2**k-1)**3)
    m = d*d-1+r
    L = d**3-3*d-3+F(good,n**3)
    assert 0 < good <= n**3 and 0 < L < d**3 and L*L < m**3
    return m,good,L,L*L/m**3,F((k**3+h)*8**(r-1),good)


def dense_check(d,k,h):
    # 小規模では数式に代入するだけでなく、追加対角成分と全辞書を直接検査。
    m,good,L,_,avg = formula(d,k,h)
    r=k+h
    n=2**r-1
    K=(1<<k)-1
    H=n^K
    D=set(product(range(k),repeat=3)) | {(i,i,i) for i in range(k,r)}
    # 対角成分を分母 8^q にそろえて厳密加算。共分散の交差項も点検。
    q=r**3-len(D)
    gram_trace=0
    diff={}
    j=0
    for t in product(range(r),repeat=3):
        if t in D:
            continue
        j+=1
        w=tuple(i for i in range(k,r) if i not in t)[:3]
        assert len(w)==3
        signs = tuple({1<<a:1,1<<b:-1} for a,b in zip(t,w))
        assert all(sum(s.values())==0 and sum(v*v for v in s.values())==2 for s in signs)
        gram_trace+=2*4**(q-j)
        for X in product(*signs):
            weight=prod(s[x] for s,x in zip(signs,X))
            diff[X]=diff.get(X,0)+weight*8**(q-j)
    assert j==q and gram_trace<n*4**q
    assert all(diff.values())
    # 対角追加は単集合三つ組でのみ非零。各禁止ラベルの直方体を一意に破る。
    missing={tuple(x.bit_length()-1 for x in X) for X in diff}
    assert D==set(product(range(r),repeat=3))-missing

    # 基礎部分の Gram と trace を独立計算。
    basic=[]
    for a,b in product(range(d),repeat=2):
        if max(a,b)<2:
            A=tuple(int(i<2 and j<2 and (i^a)==j)*(-1)**(i*b) for i,j in product(range(d),repeat=2))
            p=F(1,2)
        else:
            A=tuple(int(i==a and j==b) for i,j in product(range(d),repeat=2))
            p=F(1)
        basic.append((A,p,(a,b)==(2,2)))
    assert sum(p for A,p,f in basic)==d*d-2
    assert all(sum(p*A[i]*A[j] for A,p,f in basic)==int(i==j) for i,j in product(range(d*d),repeat=2))
    base=F()
    for (A,x,a),(B,y,b),(C,z,c) in product(basic,repeat=3):
        if a and b and c:
            continue
        t=sum(A[i*d+j]*B[j*d+l]*C[l*d+i] for i,j,l in product(range(d),repeat=3))
        if t==1:
            base+=x*y*z
    accepted=excess=peak=0
    for x,y,z in product(range(1,n+1),repeat=3):
        mult=(x&y&z&H).bit_count()+prod((w&K).bit_count() for w in (x,y,z))
        if mult:
            assert not diff.get((x,y,z),0)
            accepted+=1
            excess+=mult
            peak=max(peak,mult)
    assert peak==len(D) and accepted==good and avg==F(excess,accepted)
    assert L==base+F(accepted,n**3)
    return m,2**h-1,peak,L


if __name__=='__main__':
    print('direct: M,rank bound,peak,L',dense_check(3,2,6))
    for d,k,h in ((8,9,9),(64,18,18),(4096,36,36)):
        m,g,L,b2,average=formula(d,k,h)
        assert 2**h-1>m
        print('formula',d,'M',m,'rank>=',2**h-1,'peak',k**3+h,
              'avg',float(average),'ratio',float(b2)**.5)
```

```text
direct: M,rank bound,peak,L (16, 63, 14, Fraction(29016092, 1842375))
formula 8 M 81 rank>= 511 peak 738 avg 92.41248224055661 ratio 0.6666642705017398
formula 64 M 4131 rank>= 262143 peak 5850 avg 731.2507564686924 ratio 0.9865875037243838
formula 4096 M 16777287 rank>= 68719476735 peak 46692 avg 5836.500000002082 ratio 0.9999934732970082
```

</details>

<details>
<summary>整数での辞書の試験、全数と標本</summary>

[有限計算で支持された予想] 整数行列 $a$ と正の整数 $h$ に対し、重みを $h^2$ に比例させ、二次モーメントの上限 $s$ を使い $W=a\sqrt{\sum h^2/s}/h$ とする。163 例 488 水準 9,359 通りの許可数は上限で判定できた。別に二例で 4 点各 2 許可の全辞書と水準の組を 4,630,500 通り検査。9 例 22,761 組では標本に限る。

```python
from itertools import product, combinations
from fractions import Fraction
from math import prod, isqrt
from random import Random
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache


def transpose(A):
    return tuple(zip(*A))


def mult(A, B):
    cols = transpose(B)
    return tuple(tuple(sum(x*y for x, y in zip(a, b)) for b in cols) for a in A)


def inner(A, B):
    return sum(sum(x*y for x, y in zip(a, b)) for a, b in zip(A, B))


def dot_trace(A, B, C):
    return inner(mult(A, B), transpose(C))


@dataclass(frozen=True)
class Frame:
    a: tuple
    s: int
    h: tuple = ()

    def __post_init__(self):
        if not self.h:
            object.__setattr__(self, 'h', (1,)*len(self.a))
        assert self.s > 0 and len(self.h) == len(self.a) and min(self.h) >= 1
        dim = (len(self.a[0]), len(self.a[0][0]))
        flat = []
        for A in self.a:
            assert len(A) == dim[0] and {len(row) for row in A} == {dim[1]}
            flat.append(sum(A, ()))
        # Gershgorin で sI - Gram >= 0 を検査。転置側も同値。
        if len(flat) > len(flat[0]):
            flat = transpose(flat)
        assert max(sum(abs(sum(x*y for x,y in zip(v,w))) for v in flat)
                   for w in flat) <= self.s

    def twist(self, pi, sign):
        vecs = []
        for A in self.a:
            v = sum(A, ())
            w = tuple(v[i]*t for i,t in zip(pi,sign))
            c = len(A[0])
            vecs.append(tuple(w[i:i+c] for i in range(0,len(v),c)))
        return Frame(tuple(vecs),self.s,self.h)


def basis(r,c,kind='units',h=()):
    def gen(i,j):
        if kind == 'units':
            return (int(i == j))
        if kind == 'had':
            assert c & (c-1) == 0
            return (-1)**((i & j).bit_count())
        if kind == 'reflect':
            return c * int(i == j) - 2
        raise ValueError(kind)
    s = {'units':1, 'had':c, 'reflect':c*c}[kind]
    return Frame(tuple(tuple(tuple(int(i == a)*gen(b,j) for j in range(c))
                            for i in range(r)) for a,b in product(range(r),range(c))),s,h)


def signed(r,c):
    # 直交基底全ての符号ベクトルの片側。非可換な冗長フレーム。
    def mat(signs):
        return tuple(signs[j:j+c] for j in range(0,r*c,c))
    rows = tuple(mat((1,)+s) for s in product((-1,1),repeat=r*c-1))
    return Frame(rows,len(rows))


def pauli(d,h=()):
    assert d & (d-1) == 0
    return Frame(tuple(tuple(tuple(int((i^a) == j)*(-1)**((i&b).bit_count())
                                   for j in range(d)) for i in range(d))
                       for a,b in product(range(d),repeat=2)),d,h)


def hadorth(r,c,h=()):
    m = r*c
    assert m & (m-1) == 0
    return Frame(tuple(tuple(tuple((-1)**((a&(i*c+j)).bit_count())
                                  for j in range(c)) for i in range(r))
                       for a in range(m)),m,h)


def masks(n):
    return range(1,1 << n)


def bits(n):
    while n:
        lb = n & -n
        yield lb.bit_length()-1
        n ^= lb


def unions(S):
    m = 0
    for a in S:
        m |= a
    return m


class Case:
    def __init__(self,V):
        self.n = tuple(len(v.a) for v in V)
        self.ds = tuple(len(v.a[0]) for v in V)
        for i in range(3):
            assert len(V[i].a[0][0]) == self.ds[(i+1)%3]
        self.dsbar = self.ds[2:] + self.ds[:2]
        self.denom = prod(v.s for v in V)
        levels, vals, raw = {}, [], []
        for p,X in enumerate(product(*(range(n) for n in self.n))):
            t = dot_trace(*(v.a[x] for x,v in zip(X,V)))
            key = Fraction(t,prod(v.h[x] for v,x in zip(V,X)))
            if key:
                levels[key] = levels.get(key,0) | (1 << p)
            vals.append(t*t)
            raw.append(t)
        self.levels = levels
        self.vals = vals
        self.default = len(set(vals)-{0}) == 1
        self.equal = max(vals)
        assert sum(vals) <= prod(self.ds)*self.denom
        self.unit = tuple(tuple(sum(1 << t for t,X in enumerate(product(
                    *(range(n) for n in self.n))) if X[i] == x)
                    for x in range(ni)) for i,ni in enumerate(self.n))
        self.mask = lru_cache(maxsize=None)(lambda i,m: unions(self.unit[i][j] for j in bits(m)))
        self.score = lru_cache(maxsize=1 << 16)(lambda U:
                    self.equal*U.bit_count() if self.default else sum(vals[j] for j in bits(U)))

    def evaluate(self,F):
        # 直方体の水準は右上端一点で一意、残り全点は包含検査で確認。
        assert all(0 < mask < 1 << self.n[i] for i,S in enumerate(F) for mask in S)
        bylevel = {}
        multiplicity = Counter()
        counts = Counter()
        for A,B,C in product(*(tuple(self.mask(i,m) for m in S) for i,S in enumerate(F))):
            box = A & B & C
            for key,U in self.levels.items():
                if not box & ~U:
                    bylevel[key] = bylevel.get(key,0) | box
                    multiplicity[key] += box.bit_count()
                    counts[key] += 1
                    break
        M = prod(map(len,F))
        best = (Fraction(0),Fraction(0),0,0,0)
        for key,U in bylevel.items():
            val = Fraction(self.score(U),self.denom)
            cur = (val*val/M,val,counts[key],U.bit_count(),multiplicity[key])
            if cur > best:
                best = cur
            if cur[0] > 1:
                raise AssertionError((self.n,F,key,cur))
        return best

    def fibers(self,i,level):
        # 集合 A の全要素が所定水準にある他二軸の点をすべて採用した上界。
        axis = self.unit[i]
        rem = prod(self.n[i+1:])
        rows = tuple((level & R) >> (j*rem) for j,R in enumerate(axis))
        for m in masks(self.n[i]):
            a = list(bits(m))
            common = rows[a[0]]
            for j in a[1:]:
                common &= rows[j]
            if common:
                yield m,unions(common << (j*rem) for j in a)

    def exact(self,stats):
        # M を固定し、自然数上の厳密な不等式のみを使う。
        # M_i=d_i d_{i+1} は既述の上界。|X_i| ちょうどなら全単集合に固定。
        for key,level in self.levels.items():
            stats['levels'] += 1
            avail = tuple(tuple(self.fibers(i,level)) for i in range(3))
            caps = tuple(min(n,ds*dt-1,len(avail[i]))
                         for i,(n,ds,dt) in enumerate(zip(self.n,self.ds,self.ds[1:]+self.ds[:1])))
            gains = tuple(sorted((self.score(v) for _,v in A), reverse=True) for A in avail)
            for M in product(*(range(1,cap+1) for cap in caps)):
                stats['budgets'] += 1
                bound = isqrt(prod(M)*self.denom*self.denom)
                if self.score(level) <= bound:
                    continue
                if min(min(m*d,prod(M)//m) for m,d in zip(M,self.dsbar))*self.denom <= bound:
                    continue
                if min(sum(g[:m]) for g,m in zip(gains,M)) <= bound:
                    continue
                stats['candidate'] += 1
                options = []
                for i,m in enumerate(M):
                    o = []
                    for S in combinations(avail[i],m):
                        W = unions(v for _,v in S)
                        if self.score(W) > bound:
                            o.append((tuple(b for b,_ in S),W))
                    if not o:
                        break
                    options.append((len(o),i,o))
                if len(options)<3:
                    continue
                stats['meet'] += 1
                (_,i,AA),(_,j,BB),(_,k,CC) = sorted(options)
                for A,av in AA:
                    for B,bv in BB:
                        mask = av & bv
                        if self.score(mask) <= bound:
                            continue
                        for C,cv in CC:
                            if self.score(mask & cv) <= bound:
                                continue
                            F = [None]*3
                            F[i],F[j],F[k] = A,B,C
                            stats['exact'] += 1
                            self.evaluate(F)
        stats['cases'] += 1


def small():
    rng = Random(144010)
    stats = Counter()
    rows = (basis(2,2), basis(2,2,'had'),pauli(2),hadorth(2,2))
    for V in product(rows,repeat=3):
        Case(V).exact(stats)
    for j in range(96):
        V = []
        for i in range(3):
            v = rng.choice(rows)
            v = v.twist(rng.sample(range(4),4),rng.choices((1,-1),k=4))
            if j%3 == 1:
                v = Frame(v.a,v.s,tuple(rng.choices((1,1,1,2),k=4)))
            if j%3 == 2 and i == 0:
                v = Frame(v.a[:3],v.s,(1,2,1))
            V.append(v)
        Case(tuple(V)).exact(stats)
    for i in range(3):
        V = list((basis(2,2,'had'),signed(2,2),pauli(2)))
        Case(tuple(V[i:]+V[:i])).exact(stats)
    return stats


if __name__ == '__main__':
    stats = small()
    assert (stats['cases'],stats['levels'],stats['budgets'],stats['candidate'],stats['meet'],stats['exact']) == (163,488,9359,161,120,0)
    print('exact',stats)
    # 行列単位の全単集合で比 1。三つの異なる次元も含めて対照検査。
    V0 = (basis(2,3),basis(3,4),basis(4,2))
    control = Case(V0).evaluate(tuple(tuple(1<<x for x in range(len(v.a))) for v in V0))
    assert control == (1,24,24,24,24)
    print('equality',control)


def exact_overlap(V):
    # |X_i|=4、M_i=2。空集合・同一ラベルを別とすれば 105^3 個の辞書。
    C = Case(V)
    assert C.n == (4,4,4)
    S = tuple(combinations(masks(4),2))
    n = 0
    s = 0
    double = 0
    best = best_double = 0
    for key,L in C.levels.items():
        boxes = {(a,b,c): C.mask(0,a)&C.mask(1,b)&C.mask(2,c) for a,b,c in product(masks(4),repeat=3)}
        boxes = {k:(W if W & ~L == 0 else 0) for k,W in boxes.items()}
        for p,q in product(S,repeat=2):
            pc = tuple(product(p,q))
            ca = []
            for c in masks(4):
                W = tuple(boxes[a,b,c] for a,b in pc)
                ca.append((unions(W),sum(w.bit_count() for w in W)))
            for (a,i),(b,j) in combinations(ca,2):
                n += 1
                W = a|b
                w = C.score(W)
                if W:
                    s += 1
                    best = max(w,best)
                    if i+j > W.bit_count():
                        double += 1
                        best_double = max(w,best_double)
    assert best*best <= 8*C.denom**2
    return (n,s,double,Fraction(best,C.denom),Fraction(best_double,C.denom))


def overcomplete(base):
    # 中心の点が極端に重複しうるようにする。直交行列基底にもう一組を追加。
    n = len(base.a[0])
    alt = pauli(n)
    return Frame(base.a + alt.a,base.s+alt.s)


def ringframe(d):
    # Z/d での傾きと切片のグラフ行列。d 合成数なら差に零因子。
    A = tuple(tuple(tuple(int((a*i+b)%d == j) for j in range(d)) for i in range(d))
              for a,b in product(range(d),repeat=2))
    # 非負対称 Gram の行和は d²。
    return Frame(A,d*d)


def structured_case(V,seed,rounds):
    rng = Random(seed)
    C = Case(V)
    # 同水準の軸切片から様々な重なり方の辞書を作る。
    if not C.levels:
        return (0,)*7
    per = []
    seen = Counter()
    for i,n in enumerate(C.n):
        singles = tuple(1 << x for x in range(n))
        full = (1 << n) - 1
        dic = [singles,tuple(full^u for u in singles),
               tuple(full^u for u in singles[:max(2,n//2)]),
               tuple(1|u for u in singles[1:]),
               tuple((full >> 1)|u for u in singles[n//2:]),
               tuple((1<<x)|(1<<((x+1)%n)) for x in range(n)),
               tuple(sum(1<<x for x in range(n) if ((x+1)>>b)&1) for b in range(n.bit_length())),
               tuple(sum(1<<x for x in range(n) if x % isqrt(n) == a) for a in range(isqrt(n)))]
        # スライスを一様に列挙。各辞書はラベルの順序・重複を除く。
        H = []
        for L in C.levels.values():
            rem = prod(C.n[i+1:])
            for row in bits(C.unit[i][0]):
                m = sum(1<<x for x in range(n) if L & (1 << (row + x*rem)))
                if m:
                    H.append(m)
        H = tuple(sorted(set(H)))
        dic.append(H[:min(len(H),n)])
        if any(len(S)==0 for S in dic):
            raise AssertionError('empty dictionary')
        per.append((tuple(tuple(sorted(set(S))) for S in dic),singles,H))
    cache = {}
    maxlevel = [0]*prod(C.n)
    for k,L in enumerate(C.levels.values(),1):
        for t in bits(L):
            maxlevel[t] = k
    Lv = (0,)+tuple(C.levels.values())
    def sample(i):
        structs,singles,H = per[i]
        n = len(singles)
        t = rng.randrange(7)
        if t < 2:
            return rng.choice(structs)
        m = rng.randint(2,min(11,n))
        if t == 2:
            S = rng.sample(H,min(len(H),m))
        elif t == 3:
            cap = rng.choice(singles)
            S = [cap|u for u in rng.sample(singles,m)]
        elif t == 4:
            S = rng.sample(singles,m)
        elif t == 5:
            S = [rng.choice(H) & rng.choice(H) for _ in range(m)]
        else:
            S = [rng.choice(H)|rng.choice(singles) for _ in range(m)]
        return tuple(sorted(set(S)-{0})) or rng.choice(structs)

    def run(F):
        area = [0]*len(Lv)
        unions0 = [0]*len(Lv)
        count = [0]*len(Lv)
        for f in product(*F):
            if f not in cache:
                a,b,c = f
                W = C.mask(0,a)&C.mask(1,b)&C.mask(2,c)
                k = maxlevel[(W&-W).bit_length()-1]
                cache[f] = (k,W,W.bit_count()) if W & ~Lv[k] == 0 else (0,0,0)
            k,W,w = cache[f]
            area[k] += w
            unions0[k] |= W
            count[k] += int(k!=0)
        seen['dicts'] += 1
        M = prod(map(len,F))
        s = max_ratio = max_double = 0
        for k,W in enumerate(unions0):
            if W:
                score = C.score(W)
                assert score*score <= M*C.denom*C.denom,(F,k)
                ratio = Fraction(score*score,M*C.denom*C.denom)
                max_ratio = max(max_ratio,ratio)
                if area[k] > W.bit_count():
                    seen['overlaps'] += 1
                    max_double = max(max_double,ratio)
                    if count[k]*count[k] > M:
                        seen['dense_overlaps'] += 1
                        s = max(s,ratio)
                    seen['peak'] = max(seen['peak'], Fraction(area[k], W.bit_count()))
        seen['best'] = max(max_ratio,seen['best'])
        seen['best_double'] = max(max_double,seen['best_double'])
        seen['best_dense'] = max(s,seen['best_dense'])
        return max_double

    for F in product(*(v[0] for v in per)):
        run(F)
    best = 0
    best_F = None
    for j in range(rounds):
        if best_F is not None and j%2:
            F = list(best_F)
            i = rng.randrange(3)
            S = list(F[i])
            S[rng.randrange(len(S))] = rng.choice(sample(i))
            F[i] = tuple(sorted(set(S)))
        else:
            F = tuple(sample(i) for i in range(3))
        v = run(F)
        if v>best:
            best,best_F = v,F
    if best_F:
        assert C.evaluate(best_F)[0] >= best
    return tuple(seen[k] for k in ('dicts','overlaps','dense_overlaps','peak','best','best_double','best_dense'))


if __name__ == '__main__':
    n = basis(2,2,'had')
    twist = pauli(2).twist((2,1,0,3),(1,-1,1,1))
    checks = (exact_overlap((n,n,n)),exact_overlap((twist,n,hadorth(2,2))))
    assert checks == ((2315250,522114,272036,Fraction(15,8),Fraction(15,8)),
                      (2315250,184104,31902,2,2))
    print('complete 4,2: levels x dictionaries, nonempty, overlap, max L, max L with overlap')
    print(*checks,sep='\n')
    examples = {
        'signed': (signed(2,2),)*3,
        'pauli': (pauli(4),)*3,
        'pauli+units': (overcomplete(basis(2,2)),)*3,
        'ring4': (ringframe(4),)*3,
        'field3': (ringframe(3),)*3,
        'anisotropic': (basis(2,3,'reflect',(1,1,1,1,2,2)),basis(3,4,'had'),hadorth(4,2)),
        'noncommuting': (twist,signed(2,2),overcomplete(n)),
        'offdiagonal': (basis(3,3,'reflect'),)*3,
        'F2^2': (basis(4,4,'had'),)*3,
    }
    print('sampled: dictionaries, overlap levels, dense overlap levels, peak average multiplicity, max ratio squared (overall, overlap, dense overlap)')
    result = []
    for j,(key,V) in enumerate(examples.items()):
        out = structured_case(V,144010+j,1800)
        result.append(out)
        print(key,out,flush=True)
    assert sum(r[0] for r in result) == 22761
    assert max(r[3] for r in result) == Fraction(1575,4)
    assert max(r[4] for r in result) == Fraction(262144,531441)
    print('total',tuple(sum(r[i] for r in result) for i in range(3)))
```

```text
exact Counter({'budgets': 9359, 'levels': 488, 'cases': 163, 'candidate': 161, 'meet': 120})
equality (Fraction(1, 1), Fraction(24, 1), 24, 24, 24)
complete 4,2: levels x dictionaries, nonempty, overlap, max L, max L with overlap
(2315250, 522114, 272036, Fraction(15, 8), Fraction(15, 8))
(2315250, 184104, 31902, Fraction(2, 1), Fraction(2, 1))
sampled: dictionaries, overlap levels, dense overlap levels, peak average multiplicity, max ratio squared (overall, overlap, dense overlap)
signed (2529, 1834, 1564, Fraction(5, 1), Fraction(441, 8192), Fraction(841, 21952), Fraction(841, 21952))
pauli (2529, 0, 0, 0, Fraction(289, 1024), 0, 0)
pauli+units (2529, 1751, 857, Fraction(17, 5), Fraction(1681, 54675), Fraction(1849, 72900), Fraction(1849, 72900))
ring4 (2529, 2255, 2119, Fraction(1575, 4), Fraction(1, 4), Fraction(1, 8), Fraction(1, 8))
field3 (2529, 1815, 1482, Fraction(320, 3), Fraction(49, 729), Fraction(49, 729), Fraction(98, 2187))
anisotropic (2529, 1096, 792, Fraction(31, 9), Fraction(289, 792), Fraction(289, 792), Fraction(289, 792))
noncommuting (2529, 1065, 400, Fraction(25, 7), Fraction(49, 256), Fraction(49, 256), Fraction(49, 256))
offdiagonal (2529, 2978, 2474, Fraction(11, 4), Fraction(262144, 531441), Fraction(1183744, 3720087), Fraction(1183744, 3720087))
F2^2 (2529, 1656, 1139, Fraction(20, 1), Fraction(4225, 16384), Fraction(529, 2880), Fraction(529, 2880))
total (22761, 14450, 10827)
```

</details>

<details>
<summary>許可を選ぶ確率に沿った探索</summary>

[有限計算で支持された予想] 整数またはガウス整数で跡と重みを指定。1,224 例 13,474 水準のうち 9,820 は上限の数値で飛ばし、残る 3,654 水準で 77,971 直積を作り、各 32 初期値からの交互更新で探索。出力の差は自然対数。最小は約 $-2.84\times10^{-14}$ で、判別の閾値は $-10^{-7}$。重なりの計数は各部門の確率が $10^{-8}$ を超える許可で調べた。

```python
from collections import defaultdict, Counter
from fractions import Fraction
from itertools import product, permutations, combinations
from math import sqrt, log, fsum, prod, gcd, isqrt
from random import Random


def nonempty_parts(bits):
    k = bits
    while k:
        yield k
        k = (k-1) & bits


def bits_of(x):
    while x:
        i = x & -x
        yield i.bit_length()-1
        x -= i


def basis(m,n):
    return [tuple(int(i==j) for j in range(m*n)) for i in range(m*n)]


def transform(A,H):
    return [tuple(sum(a*b for a,b in zip(row,col)) for col in zip(*A)) for row in H]


def tr(A,B,C,dims):
    m,n,l=dims
    return sum(A[i*n+j]*B[j*l+k]*C[k*m+i]
               for i,j,k in product(range(m),range(n),range(l)))


def upper_bound(A):
    # 次数が小さい整数（またはガウス整数）のグラム行列を使う。
    def as_pair(x):
        assert int(x.real)==x.real and int(x.imag)==x.imag
        return int(x.real),int(x.imag)
    G0=[[as_pair(sum(x*y.conjugate() for x,y in zip(a,b))) for b in zip(*A)] for a in zip(*A)]
    # 実対称化した行列の冪の最大絶対行和からの上界
    G=[[x for x,y in row]+[-y for x,y in row] for row in G0]
    G+=[[y for x,y in row]+[x for x,y in row] for row in G0]
    n=len(G)
    exponent=1
    if any(G[i][j] for i in range(n) for j in range(n) if i!=j):
        for _ in range(10):
            G=[[sum(a*b for a,b in zip(row,col)) for col in G] for row in G]
            exponent*=2
            # 正の行列冪の単調な根を用いる。大きな整数を過度に作らない。
            if max(v.bit_length() for row in G for v in row)>2048:
                break
    v=max(sum(abs(x) for x in row) for row in G)
    if exponent==1:
        return v
    # 2^-32 刻みの有理上界
    v <<= (32*exponent)
    for _ in range(exponent.bit_length()-1):
        k=isqrt(v)
        v=k+int(k*k!=v)
    return Fraction(v,2**32)


def levels(As,rs,dims):
    out=defaultdict(dict)
    for x in product(*(range(len(A)) for A in As)):
        v=tr(*(As[i][t] for i,t in enumerate(x)),dims)
        if not v:
            continue
        r=prod(rs[i][t] for i,t in enumerate(x))
        key=Fraction(int(v.real),r),Fraction(int(v.imag),r)
        out[key][x]=r*r
    return out


def enumerate_boxes(level,shape,cap=100000):
    # 1,2 側の部分集合を選び、その後で共通する 3 側の部分集合を走査。
    n,m,k=shape
    pairs=[[0]*m for _ in range(n)]
    for x,y,z in level:
        pairs[x][y]|=1<<z
    coord=[set() for _ in shape]
    table={x:[] for x in level}
    count=0
    for A in nonempty_parts(sum(1<<i for i in range(n) if any(pairs[i]))):
        K=[(1<<k)-1]*m
        for a in bits_of(A):
            for j in range(m):
                K[j]&=pairs[a][j]
        for B in nonempty_parts(sum(1<<j for j in range(m) if K[j])):
            C0=(1<<k)-1
            for b in bits_of(B):
                C0&=K[b]
            for C in nonempty_parts(C0):
                count+=1
                if count>cap:
                    return None
                R=A,B,C
                for i,M in enumerate(R):
                    coord[i].add(M)
                for x in product(*(bits_of(M) for M in R)):
                    table[x].append(R)
    keys=[sorted(c) for c in coord]
    ix=[{M:j for j,M in enumerate(c)} for c in keys]
    rows=[(x,w,[(ix[0][a],ix[1][b],ix[2][c]) for a,b,c in table[x]]) for x,w in level.items()]
    return rows,keys,count


def normalized(v):
    t=sqrt(fsum(a*a for a in v))
    return [a/t for a in v]


def choose(rows,q):
    a,b,c=q
    val=0
    out=[]
    for x,w,options in rows:
        gain=-1
        best=None
        for p in options:
            z=a[p[0]]*b[p[1]]*c[p[2]]
            if z>gain:
                gain=z
                best=p
        val+=w*gain
        if gain:
            out.append((x,best,w,gain))
    return val,out


def optimize(rows,keys,rng,starts):
    bound=0
    ret=None
    for trial in range(starts):
        if trial==0:
            q=[normalized([float(M.bit_count()==1) for M in key]) for key in keys]
        elif trial==1:
            q=[normalized([M.bit_count()**1.5 for M in key]) for key in keys]
        elif trial==2:
            q=[normalized([1.0]*len(key)) for key in keys]
        elif trial==3:
            x,w,options=max(rows,key=lambda row: row[1])
            y=rng.choice(options)
            q=[[float(i==y[j]) for i in range(len(key))] for j,key in enumerate(keys)]
        else:
            scale=2*rng.random()-0.5
            q=[normalized([(rng.random()+.01)**2*M.bit_count()**scale for M in key]) for key in keys]
        last=-1
        for _ in range(70):
            value,sel=choose(rows,q)
            if value>bound:
                bound=value
                ret=sel
            if value<=last*(1+1e-12):
                break
            last=value
            for i in (0,1,2):
                j=(i+1)%3
                k=(i+2)%3
                v=[0.0]*len(q[i])
                for x,z,w,g in sel:
                    v[z[i]]+=w*q[j][z[j]]*q[k][z[k]]
                q[i]=normalized(v)
    return bound,ret


def entropy(p):
    return fsum(-v*log(v) for v in p if v>0)


def report(sel,bound,keys,rs,level,lam2):
    R=prod(sum(r*r for r in ri) for ri in rs)
    marginal=[defaultdict(float) for _ in range(3)]
    D=0.0
    for x,z,w,g in sel:
        p=w*g/bound
        D+=p*log(g*R/bound)
        for i,M in enumerate(z):
            marginal[i][keys[i][M]]+=p
    for B in {tuple(keys[i][j] for i,j in enumerate(z)) for x,z,w,g in sel}:
        assert all(x in level for x in product(*(bits_of(M) for M in B)))
    H=[entropy(m.values()) for m in marginal]
    ratio=lam2*bound/R
    slack=sum(H)+2*D-2*log(lam2)
    # KL の非負性の向きを直接検算
    assert slack<=-2*log(ratio)+2e-8,(slack,ratio,lam2)
    overlap=any(any(a&b for a,b in combinations([u for u in m if m[u]>1e-8],2)) for m in marginal)
    return slack,overlap,H,D


H4=[(1,1,1,1),(1,-1,1,-1),(1,1,-1,-1),(1,-1,-1,1)]
H2=[(1,1),(1,-1)]
I4=basis(2,2)
BELL=[(1,0,0,1),(1,0,0,-1),(0,1,1,0),(0,1,-1,0)]
ROT=[(3,4,0,0),(-4,3,0,0),(0,0,5,0),(0,0,0,5)]
DFT4=[tuple(1j**(i*j) for j in range(4)) for i in range(4)]
C4=[(0,1,1,1),(-1,0,1,-1),(-1,-1,0,1),(-1,1,-1,0)]


def worlds(rng,deep):
    U=lambda a:tuple([1]*len(v) for v in a)
    # 任意の列長、非一様 μ、長方行列で等号例
    for d in [(1,1,1),(1,2,3),(2,2,2),(2,3,3),(3,4,3)]:
        A=[basis(m,n) for m,n in zip(d,d[1:]+d[:1])]
        s=[[1]+[10**(2*(1+j)) for j in range(m-1)] for m in d]
        rs=[tuple(a*prod(t)//b for a in s[i] for b in t) for i,t in enumerate(s[1:]+s[:1])]
        yield 'unit',A,U(A),d
        yield 'skew',A,rs,d
    # 重なる矩形と符号打ち消し、ガウス整数、量子ビットの直交基底
    T=[I4,H4,BELL,C4,ROT,DFT4]
    for triple in product(range(len(T)),repeat=3):
        if not deep and triple[0]!=min(triple):
            continue
        A=[T[i] for i in triple]
        yield 'orthogonal',A,U(A),(2,2,2)
    for _ in range(80 if not deep else 600):
        A=[]
        for i in range(3):
            H=rng.choice(T)
            s=[rng.choice([-1,1]) for j in range(4)]
            p=rng.choice(list(permutations(range(4))))
            A.append([tuple(a[j]*s[j] for j in p) for a in H])
        rs=U(A) if rng.random()<0.6 else [[rng.choice((1,1,2,3,5)) for t in V] for V in A]
        yield 'signed',A,rs,(2,2,2)
    # 矩形の辺長、1 つの行列の列数、許可集合数が左右で異なる場合
    for _ in range(24 if not deep else 150):
        d=rng.choice([(1,2,3),(1,2,2),(2,2,3)])
        A=[]
        for m,n in zip(d,d[1:]+d[:1]):
            J=basis(m,n)
            rng.shuffle(J)
            if m*n>=4:
                J=transform(J[:4],rng.choice(T))+J[4:]
            elif m*n==2 and rng.random()<0.5:
                J=transform(J,H2)
            A.append(J)
        yield 'rectangular',A,U(A),d
    # 非直交、過完備、整数の任意な辞書
    for _ in range(36 if not deep else 200):
        d=(2,2,2)
        A=[[tuple(rng.choice((-1,0,0,1)) for j in range(4)) for t in range(rng.randrange(3,7))] for i in range(3)]
        if all(any(any(a) for a in V) for V in A):
            yield 'nonorthogonal',A,U(A),d
    for _ in range(8 if not deep else 48):
        A=[I4+rng.choice(T) if i==0 else rng.choice(T) for i in range(3)]
        yield 'redundant',A,U(A), (2,2,2)


def run(deep):
    rng=Random(14410)
    summary=defaultdict(Counter)
    low=defaultdict(lambda:float('inf'))
    low_overlap=defaultdict(lambda:float('inf'))
    cache={}
    for world,A,rs,d in worlds(rng,deep):
        s=summary[world]
        s['world']+=1
        L=1
        for V in A:
            key=tuple(V)
            if key not in cache:
                cache[key]=upper_bound(V)
            L*=cache[key]
        R=prod(sum(r*r for r in ri) for ri in rs)
        for k,level in levels(A,rs,d).items():
            s['level']+=1
            lam2=float((k[0]**2+k[1]**2)*R/L)
            # F≤λ² μ(level) なので、この上界で一部を直接排除
            if lam2*sum(level.values())/R<0.95 and world!='nonorthogonal':
                s['direct']+=1
                continue
            box=enumerate_boxes(level,[len(V) for V in A])
            if box is None:
                s['cap']+=1
                continue
            rows,keys,nbox=box
            s['box']+=nbox
            s['searched']+=1
            s['nonsingleton']+=int(nbox>len(level))
            val,sel=optimize(rows,keys,rng,32 if deep else 10)
            slack,overlap,H,D=report(sel,val,keys,rs,level,lam2)
            low[world]=min(low[world],slack)
            if overlap:
                s['overlap']+=1
                low_overlap[world]=min(low_overlap[world],slack)
            if slack < -1e-7:
                print('candidate',world,d,k,A,rs,L,lam2,H,D,slack,sel,keys)
                raise AssertionError('反例候補')
    for world,c in summary.items():
        print(world,dict(c),'min_gap',f'{low[world]:.10g}' if low[world]!=float('inf') else 'n/a','overlap_gap',f'{low_overlap[world]:.10g}' if low_overlap[world]!=float('inf') else 'n/a')


if __name__=='__main__':
    run(True)
```

```text
unit {'world': 5, 'level': 5, 'box': 69, 'searched': 5, 'nonsingleton': 0} min_gap -3.552713679e-15 overlap_gap n/a
skew {'world': 5, 'level': 5, 'box': 69, 'searched': 5, 'nonsingleton': 0} min_gap -2.842170943e-14 overlap_gap n/a
orthogonal {'world': 216, 'level': 1696, 'box': 15468, 'searched': 744, 'nonsingleton': 566, 'overlap': 56, 'direct': 952} min_gap -1.776356839e-15 overlap_gap 0.8109302162
signed {'world': 600, 'level': 9502, 'box': 23978, 'searched': 1455, 'nonsingleton': 1001, 'direct': 8047, 'overlap': 77} min_gap -1.776356839e-15 overlap_gap 0.8109302162
rectangular {'world': 150, 'level': 850, 'box': 6680, 'searched': 328, 'nonsingleton': 223, 'overlap': 26, 'direct': 522} min_gap -3.552713679e-15 overlap_gap 0.8109302162
nonorthogonal {'world': 200, 'level': 958, 'box': 23256, 'searched': 958, 'nonsingleton': 703, 'overlap': 39} min_gap 1.694846597 overlap_gap 4.303946898
redundant {'world': 48, 'level': 458, 'box': 8451, 'searched': 159, 'nonsingleton': 119, 'direct': 299, 'overlap': 26} min_gap -8.881784197e-16 overlap_gap 0.5753641449
```

</details>

<details>
<summary>等号例から動かした場合の制約付き数値探索</summary>

[有限計算で支持された予想] 二次の行列単位と二つの許可に属する文字を使い、二次モーメントが恒等、跡が一定となるように動かす。242 試行中、正の重みで残差が $10^{-9}$ 未満の 200 試行だけを比較。うち重なる 58 試行で (12.3) の左辺の最大は約 0.851。近似値を厳密な例には数えない。

```python
from itertools import product, combinations
from math import prod, fsum, sqrt
from random import Random


def matmul(a,b):
    x,y,z,w=a
    u,v,p,q=b
    return [x*u+y*p,x*v+y*q,z*u+w*p,z*v+w*q]


def diff(a,b):
    p,q,r,s=matmul(a,b)
    return p,r,q,s


def linear_solve(A,b):
    n=len(b)
    # LDL 分解は正則化込みで行う
    T=[list(r)+[v] for r,v in zip(A,b)]
    for i in range(n):
        r=T[i]
        if abs(r[i])<1e-22:
            raise ArithmeticError()
        for k in range(i+1,n):
            s=T[k]
            if s[i]:
                c=s[i]/r[i]
                for j in range(i+1,n+1):
                    s[j]-=c*r[j]
    x=[0]*n
    for i in range(n-1,-1,-1):
        x[i]=(T[i][-1]-sum(T[i][j]*x[j] for j in range(i+1,n)))/T[i][i]
    return x


def equations(labels,U,X):
    n=len(X)
    errors=[]
    J=[]
    for indices in labels:
        for p in range(4):
            for q in range(p,4):
                loss=-float(p==q)
                row={}
                for x in indices:
                    w=X[x+4]
                    loss+=w*X[x+p]*X[x+q]
                    row[x+p]=w*X[x+q]
                    row[x+q]=row.get(x+q,0.0)+w*X[x+p]
                    row[x+4]=X[x+p]*X[x+q]
                errors.append(loss)
                J.append(row)
    f=0
    g=[0.0]*n
    for z in U:
        x,y,t=z
        a,b,c=[X[i:i+4] for i in z]
        DA,DB,DC=diff(b,c),diff(c,a),diff(a,b)
        loss=sum(da*aa for da,aa in zip(DA,a))-1
        row={i+j:v for i,d in zip(z,(DA,DB,DC)) for j,v in enumerate(d)}
        errors.append(loss)
        J.append(row)
        f+=X[x+4]*X[y+4]*X[t+4]/8
        for i in range(3):
            g[z[i]+4]+=X[z[(i+1)%3]+4]*X[z[(i+2)%3]+4]/8
    return f,g,errors,J


def project(J,err,g,tau,reg):
    n=len(g)
    m=len(err)
    cols=[[] for _ in range(n)]
    for i,row in enumerate(J):
        for x,v in row.items():
            if v:
                cols[x].append((i,v))
    A=[[0.0]*m for _ in range(m)]
    for col in cols:
        for i,s in col:
            r=A[i]
            for j,t in col:
                r[j]+=s*t
    for i in range(m):
        A[i][i]+=reg
    b=[v+tau*sum(g[j]*c for j,c in row.items()) for v,row in zip(err,J)]
    alpha=linear_solve(A,b)
    return [tau*v-sum(alpha[i]*c for i,c in col) for v,col in zip(g,cols)]


def make(pairs):
    X=[]
    labels=[]
    B=[]
    for pair in pairs:
        subset=[{0},{1},{2},{3}]+[set(p) for p in pair]
        indices=[]
        for s in subset:
            indices.append(len(X))
            X.extend(float(i in s) for i in range(4))
            X.append(float(len(s)==1))
        B.append([[i for i,s in zip(indices,subset) if e in s] for e in range(4)])
        labels.append(indices)
    U=[]
    for i,j,k in product(range(2),repeat=3):
        U.extend(product(B[0][2*i+j],B[1][2*j+k],B[2][2*k+i]))
    return X,labels,sorted(set(U)),len(U)!=len(set(U))


def test(pairs,epsilon,steps,seed=None):
    X,L,U,collision=make(pairs)
    rng=Random(seed)
    noisy=seed is not None
    for row in L:
        for x in row[4:]:
            X[x+4]=epsilon*(rng.uniform(.5,1.5) if noisy else 1.0)
        if noisy:
            for x in row:
                for i in range(4):
                    X[x+i]+=epsilon*rng.uniform(-.2,.2)
    free={x+4 for row in L for x in row[4:]}
    # 共有ラベルの正の測度を固定する
    for t in range(steps):
        f,g,E,J=equations(L,U,X)
        for row in J:
            for x in free:
                row.pop(x,None)
        for x in free:
            g[x]=0.
        tau=0 if t<5 or t>=steps-5 else .25
        dx=project(J,E,g,tau,1e-12 if tau==0 else 1e-9)
        scale=min(1.0,.12/max(1e-16,max(abs(d) for d in dx)))
        X=[v+scale*d for v,d in zip(X,dx)]
    f,g,E,J=equations(L,U,X)
    return f,max(abs(e) for e in E),min(X[4::5]),X


def canonical(pairs):
    def move(p,k,s):
        i,j=divmod(p,2)
        return 2*(i^s[k])+(j^s[(k+1)%3])
    orbit=[]
    for s in product(range(2),repeat=3):
        t=tuple(tuple(sorted(tuple(sorted(move(x,i,s) for x in p)) for p in a)) for i,a in enumerate(pairs))
        for i in range(3):
            orbit.append(t[i:]+t[:i])
    return min(orbit)


def cases(heavy=False):
    pair=list(combinations(range(4),2))
    options=[()]+[(p,) for p in pair]
    if heavy:
        options+=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
    marked=set()
    for cases in product(options,repeat=3):
        if sum(bool(c) for c in cases)<2:
            continue
        case=canonical(cases)
        if case in marked:
            continue
        marked.add(case)
        yield case


if __name__=='__main__':
    deep=True
    results=[]
    overlap_results=[]
    for case in cases(deep):
        for epsilon in ([.015,.15] if deep else [.05]):
            result=test(case,epsilon,38 if deep else 22,144 if deep else None)
            f,e,m,x=result
            (overlap_results if make(case)[3] else results).append((f,e,m,case,epsilon))
            if f>1+1e-7 and e<1e-9 and m>0:
                print('candidate',f,e,m,case,x,flush=True)
    for what,data in [('disjoint',results),('overlap',overlap_results)]:
        ok=[r for r in data if r[1]<1e-9 and r[2]>0]
        print(what,'tested',len(data),'numerically feasible',len(ok))
        if ok:
            print('best F',max(ok))
        if len(data)>len(ok):
            print('max residual',max(r[1] for r in data))
```

```text
disjoint tested 152 numerically feasible 142
best F (0.9999695297077059, 4.440892098500626e-16, 0.010666590540879622, ((), ((0, 2),), ((2, 3),)), 0.015)
max residual 0.11482253740147996
overlap tested 90 numerically feasible 58
best F (0.8505460519783544, 4.440892098500626e-16, 0.010463315890454098, (((0, 3),), ((0, 3),), ((0, 3),)), 0.015)
max residual 1.1515921546692827
```

</details>

### 12.12　一つの区画が必ず動くことを使う証明の到達点

[紙上証明済み・査読通過] **第三の独立した反証の試み。** §12.9 の直結の採否だけなら、群の全ての表現を
使わずに決着するか。$n=q$ とし、全対称群の一様測度を使う。加算を零に制限する。
一つの受理された直積の、ある案件への各部門の射影を $X,Y,Z\subseteq S_n$ と書く。
案件ごとの射影に広げても $1\notin ZYX$ は失われない。中間の部門は固定する。
全ての受理直積の各案件で
$$
    \exists i\ \ \forall y\in Y,\qquad y(X(i))\cap Z^{-1}(i)=\varnothing          \tag{12.10}
$$
とする。点 $i$ は直積と案件ごとに変わってよい。
このとき、許可の重なりも案件間の相関も許して、$b$ 件の被覆確率は
$\sqrt{M_A M_B M_C}/(n-1)^b$ 以下である。
この範囲では (12.2) を仮定せずに直結での小さい通常枠を排除できる。

[紙上証明済み・査読通過] **一つの部門での総和。** $\alpha,\beta,\gamma$ を三射影の密度とし、
$k_i=|X(i)|,\ a_i=\alpha(n-k_i)/k_i$ とおくと $\sum_i a_i\le1$。
全ての $k_i\ge2$ のとき、$X$ の各置換の第 $i$ 行と、像が $X(i)$ の外の行を交換して、
その操作に $1/k_i$ の重みを付ける。交換先は $X$ の外にある。
取り得ない像の行が一つだけなら戻し方は高々 $k_i$ 通り。
二行ならその二行の交換だけで、どちらの行を先に選んだ場合も合わせて重みは 1 以下。
従って和は $1-\alpha$ 以下である。像が一点の行が二つ以上なら
$\alpha\le1/(n(n-1))$ でよい。一つだけならその行と列を消し、
残る置換の密度 $\alpha'=n\alpha$ で先の結果を使う。
$(n-k_i)/k_i\le n(n-1-k_i)/((n-1)k_i)+1/(n-1)$ から
和は $\alpha'+(1-\alpha')/(n-1)$ 以下になる。
$Z$ の逆置換でも同様に $c_i$ を得る。

[紙上証明済み・査読通過] **両端と中央で別々に数える。** 点 $i$ と両端の許可を固定し中間部門を自由にする。
$k=k_i,\ l=|Z^{-1}(i)|$ とすると、該当し得る組の測度は
$$
 \alpha\gamma\frac{\binom{n-k}l}{\binom n l}\ \le\ \frac{a_i c_i}{n-1}.
$$
$k+l\le n$ なら上の分数に $kl/(n-k-l+1)$ を掛けると、交わりが一点の確率になる。
$(n-k)(n-l)-(n-1)(n-k-l+1)=(k-1)(l-1)$ より従う。ほかは確率零。
逆に中間部門の許可だけ固定し、どの $y\in Y$ でも $y(s)\ne t$ となる対を $r$ 個とする。
両端で取る二つの像はこの対に限られるから測度は $\beta r/n^2$ 以下である。
一様な置換の通るこの種の対の個数 $H$ は平均 $r/n$、分散は $r/(n-1)$ 以下。
実際、行と列がともに異なる順序対の個数は行次数と列次数の二乗和を $r^2+r$ から引いた数であり、
$r^2+r-2r^2/n$ 以下。これを $n(n-1)$ で割ると $\mathbb E[H(H-1)]$ を得る。
$\beta(r/n)^2\le\operatorname{Var}(H)$ より、中央だけのときの上界も $1/(n-1)$ になる。

[紙上証明済み・査読通過] **一括での計数。** 点の列を固定して、両端の許可対についての和と中央の許可についての和の
幾何平均を取る。案件ごとの上限は積になる。従って全体の上界は
$$
 \frac{\sqrt{M_B}}{(n-1)^b}\sum_{\mathbf i}
  \sqrt{\Big(\sum_x\prod_{j=1}^b a_{i_j}^{x,j}\Big)
        \Big(\sum_z\prod_{j=1}^b c_{i_j}^{z,j}\Big)} .
$$
$x,z$ は両端の記録を別々に走り、上付き $j$ は第 $j$ 案件への射影を表す。
点の列について Cauchy–Schwarz を使えば所望の結論を得る。

[紙上証明済み・査読通過] **二つの緩和。** まず、どれかの射影の密度が $\delta=9/(4n^2)$ 以下なら
(12.10) を要求しない。各記録を、案件ごとに小密度かどうかの列で分類する。
小密度の関わる案件で両端を固定すると、禁止される中央の密度は少なくとも
$\max(\alpha,\gamma)$。従って上限は $\alpha\gamma(1-\max(\alpha,\gamma))$ であり、
小密度の端が 0, 1, 2 個の順に $4/27,\delta/4,\delta^2$ で抑えられる。
中央だけ固定した場合は、小なら $\delta$、ほかは 1 でよい。
三つの分類を固定し、全員が通常の案件だけ点の列で和を取ると、
上記の幾何平均の係数は案件ごとに次の二行列の成分となる。
行と列は両端、行列の番号は中央、それぞれ通常、小の順である。
$$
 M_0=\begin{pmatrix}1/(n-1)&\sqrt\delta/2\\\sqrt\delta/2&\delta\end{pmatrix},
 \quad
 M_1=\begin{pmatrix}\sqrt{4\delta/27}&\delta/2\\\delta/2&\delta^{3/2}\end{pmatrix}.
$$
中央の分類を固定し、両端の各分類に入る記録の個数の平方根を並べた二ベクトルの間に
このテンソル積を置く。作用素ノルムで抑え、中央の列について Cauchy–Schwarz を用いると
$\sqrt{M_A M_B M_C}(\|M_0\|_{\rm op}^2+\|M_1\|_{\rm op}^2)^{b/2}$ 以下。
$n=8192,\ b=1024$、各 8,448 ビットなら $2^{-24.86}$ 未満である。
固定点数の平均は 1 なので、半数以上動く全件の測度は $(1-2/n)^b$ 以上で、$0.778$ を超える。

[紙上証明済み・査読通過] 別に、各許可の各射影で密度 $\epsilon=1/(9n^2)$ 以下の部分を切り分け、
全員の残部だけで (12.10) を要求してもよい。
各分類の記録数に元の個数そのものを使い、$\delta$ を $\epsilon$ に替えた二行列の
全成分和の $b$ 乗を $\sqrt{M_A M_B M_C}$ に掛ける。上限は $2^{-79}$ 未満。
こちらでは残部に変えた分類と切り分けた分類が同じ記録から生じ得るので、前の直交性は用いない。

[反証済み no-go] **この緩和でも一般性を失う。** $n\ge6$ は偶数、$J$ を半数の点の集合とし、
偶置換の中で $X$ は 0 か 1 の少なくとも一方を固定、$Y$ は両点を $J$ の外に送り、
$Z$ は両点の逆像を $J$ の中に持つとする。実際に固定した方の点が合成で動く。
しかし、どの巡回順でも、どの点も組を選べば戻る。$D'$ を 0, 1 以外とする。
$X$ の辺 $r\to s$ は $r,s$ のいずれかが $D'$ に入れば、他の一点を固定して実現できる。
$Y$ の辺 $s\to t$ は $s\in D'$ または $t\notin J$ なら実現でき、
$Z$ の辺 $t\to r$ は $r\in D'$ または $t\in J$ なら実現できる。
$r$ を与えれば $s\in D',t\in J$、$s$ を与えれば $r\in D',t\notin J$、
$t$ を与えれば $r,s\in D'$ でよい。各辺を実現する集合の全対称群に対する密度は、
未指定の二行で偶奇を揃えられることから、$j=n/2$ として
$$
 \min\left\{\frac1{2n(n-1)},\frac{(j-1)(j-2)}{2n(n-1)(n-2)},\frac{j-1}{2n(n-1)}\right\}
       >\epsilon
$$
以上である。従って微小部分を切り分けても点は戻る。$n=8192$ では各射影も $\delta$ より大きい。
これは **一つの許可組** から点を取り出す方法の反例である。
全ての入力を低費用で覆う方法も、(12.1) の反例も与えない。

<details>
<summary>射影の重み、超幾何分布と二つの緩和</summary>

[有限計算で支持された予想] 2, 3 点で全非空集合、4 点で恒等を含む辺の組を全探索。2–100 点で像の大きさを全検査。二つの緩和での上限は有理数で比較する。

```python
from fractions import Fraction as Q
from itertools import permutations
from math import comb, log2


def check_bounds(n=8192,b=1024,bits=8448):
    # n M0,n M1 について有理数で上から評価し 2x2 の正定値条件を使う。
    delta = Q(9,4*n*n)
    L0, L1 = Q(1402,1000), Q(578,1000)
    assert L0 > Q(n,n-1)
    assert (L0-Q(n,n-1))*(L0-n*delta) > Q(9,16)
    root_upper = Q(57736,100000)
    assert root_upper**2 > Q(1,3)
    assert L1 > root_upper
    assert (L1-root_upper)*(L1-delta*Q(3,2)) > (delta*n/2)**2
    squared = 2**(3*bits) * ((L0**2+L1**2)/n**2)**b
    far_lower = (1-Q(2,n))**b  # 固定点数の平均は 1
    assert squared < far_lower**2
    print("anchor or small density: log2 upper", (3*bits+b*log2((L0**2+L1**2)/n**2))/2,
          "far lower", float(far_lower))
    print("anchor only: log2 upper", 1.5*bits-b*log2(n-1))
    root = Q(1,3*n)
    coeff = Q(1,n-1)+root + 2*root**2 + root**3 + root*Q(385,1000)
    assert Q(385,1000)**2>Q(4,27)
    assert 2**(3*bits)*coeff**(2*b) < far_lower**2
    print("anchor after removing small subsets: log2 upper",1.5*bits+b*log2(coeff))


def check_images(n):
    g = tuple(permutations(range(n)))
    m = len(g)
    largest = Q(0)
    for mask in range(1,1 << m):
        chosen = [p for r,p in enumerate(g) if mask >> r & 1]
        alpha = Q(len(chosen),m)
        degrees = [len({p[i] for p in chosen}) for i in range(n)]
        weight = alpha*sum(Q(n-k,k) for k in degrees)
        largest = max(largest,weight)
        assert weight <= 1 and (min(degrees) == 1 or weight <= 1-alpha)
        missing = n*n-sum(degrees)
        assert alpha*missing/(n*n) <= Q(1,n-1)
    print("S",n,"nonempty subsets checked",2**m-1,"largest weight",largest)


def check_masks(n):
    # 恒等置換のある許容辺集合全て。残る許容辺集合は一つの置換で列を付け替える。
    g = tuple(permutations(range(n)))
    edge_bits = {(i,j):1<<k for k,(i,j) in enumerate(
        ( (i,j) for i in range(n) for j in range(n) if i != j ))}
    pm = [sum(edge_bits.get((i,j),0) for i,j in enumerate(p)) for p in g]
    seen = set()
    for r in range(1 << (n*(n-1))):
        valid = [m for m in pm if not (m & ~r)]
        actual = 0
        for m in valid:
            actual |= m
        if actual in seen:
            continue
        seen.add(actual)
        alpha = Q(len(valid),len(g))
        deg = [1+sum(bool(actual & edge_bits.get((i,j),0)) for j in range(n)) for i in range(n)]
        assert alpha * sum(Q(n-d,d) for d in deg) <= 1
        assert alpha * (n*n-sum(deg)) <= Q(n*n,n-1)
    print("S",n,"support graphs with identity",len(seen))


def check_hypergeom():
    cases = 0
    for n in range(2,101):
        for k in range(1,n):
            for l in range(1,n-k+1):
                assert (comb(n-k,l)*k*l*(n-1)
                        <= comb(n,l)*(n-k)*(n-l))
                cases += 1
    print("hypergeometric integer inequalities",cases)


def check_limit():
    n = 6
    g = tuple(permutations(range(n)))
    def even(p):
        return sum(x > y for i,x in enumerate(p) for y in p[i+1:]) % 2 == 0
    alt = [p for p in g if even(p)]
    odd = [p for p in g if not even(p)]
    block = [p for p in alt if set(p[:2]) == {0,1}]
    outside = [p for p in alt if set(p[:2]) != {0,1}]
    def verify(x,y,z):
        missing = [(i,j) for i in range(n) for j in range(n) if all(b[i]!=j for b in y)]
        assert not missing  # 中央に禁止組がないので (a) は不可能
        zx = {tuple(a[c[i]] for i in range(n)) for a in x for c in z}
        assert all(tuple(b.index(i) for i in range(n)) not in zx for b in y)
        print("no anchor; safe sizes",tuple(map(len,(x,y,z))))
    verify(alt,odd,alt)
    verify(block,outside,block)


if __name__ == "__main__":
    check_bounds()
    check_images(2)
    check_images(3)
    check_masks(4)
    check_hypergeom()
    check_limit()
```

```text
anchor or small density: log2 upper -24.86367069390144 far lower 0.7787770124513816
anchor only: log2 upper -639.8196521121026
anchor after removing small subsets: log2 upper -79.09211111449076
S 2 nonempty subsets checked 3 largest weight 1
S 3 nonempty subsets checked 63 largest weight 1
S 4 support graphs with identity 1688
hypergeometric integer inequalities 166650
no anchor; safe sizes (360, 360, 360)
no anchor; safe sizes (24, 336, 24)
```

</details>

<details>
<summary>小さい部分を捨てても各点が戻る例</summary>

[有限計算で支持された予想] 6 点の全偶置換と、8,192 点での三密度と各辺が残るための下限。

```python
from fractions import Fraction as Q
from itertools import permutations
from math import log2


def check(n):
    j = n//2
    alt = [p for p in permutations(range(n)) if not
           sum(x>y for i,x in enumerate(p) for y in p[i+1:]) % 2]
    X = [p for p in alt if p[0]==0 or p[1]==1]
    Y = [p for p in alt if min(p[:2])>=j]
    Z = [p for p in alt if max(p.index(0),p.index(1))<j]
    forbidden = {tuple(y.index(i) for i in range(n)) for y in Y}
    assert all(tuple(x[z[i]] for i in range(n)) not in forbidden for x in X for z in Z)
    def remains(U,i,k):
        return Q(sum(p[i]==k for p in U),2*len(alt)) > Q(1,9*n*n)
    edges = [{(i,k) for i in range(n) for k in range(n) if remains(U,i,k)}
             for U in (X,Y,Z)]
    cycles = [(r,s,t) for r,s in edges[0] for t in range(n)
              if (s,t) in edges[1] and (t,r) in edges[2]]
    for i in range(3):
        assert len({c[i] for c in cycles})==n
    assert tuple(Q(len(a),len(alt)) for a in (X,Y,Z))==densities(n)
    print("A",n,"sizes",tuple(map(len,(X,Y,Z))),"cycles of possible edges",len(cycles))


def densities(n):
    a = Q(2,n)-Q(1,n*(n-1))
    b = Q(n//2*(n//2-1),n*(n-1))
    return a,b,b


if __name__=="__main__":
    check(6)
    n = 8192
    j = n//2
    weights = [Q(1,2*n*(n-1)),Q((j-1)*(j-2),2*n*(n-1)*(n-2)),Q(j-1,2*n*(n-1))]
    assert min(weights)>Q(1,9*n*n)
    a,b,c = densities(n)
    assert min(a,b,c)/2 > Q(9,4*n*n)
    print("density A_n",tuple(map(float,(a,b,c))))
    print("log2 volume A_n",log2(a*b*c),"S_n",log2(a*b*c/8))
```

```text
A 6 sizes (108, 72, 72) cycles of possible edges 144
density A_n (0.00024412572201959468, 0.2499694786961299, 0.2499694786961299)
log2 volume A_n -16.000440353530173 S_n -19.000440353530173
```

</details>

<details>
<summary>一つの候補で点の証明が変わる別例</summary>

[有限計算で支持された予想] 6, 7 点は全偶置換、8,192 点は組合せ数。0 の像を集合 $I$ に限る許可に恒等を追加する。中央は $I$ を $J$ の外に送り、最後は $J$ の像に 0 と $I$ の点を含める。最初に恒等を選んでも、最後は中央の逆にはなれない。大きい例での密度は恒等追加分を除いた下限。

```python
from fractions import Fraction as Q
from itertools import permutations
from math import comb, log2


def even(p):
    return sum(x > y for i,x in enumerate(p) for y in p[i+1:]) % 2 == 0


def check(n,k,l):
    I,J = set(range(1,k+1)),set(range(1,l+1))
    group = [p for p in permutations(range(n)) if even(p)]
    X = [p for p in group if p[0] in I or p == group[0]]
    Y = [p for p in group if not any(p[i] in J for i in I)]
    Z = [p for p in group if p.index(0) in J and any(p[j] in I for j in J)]
    blocked = {tuple(p.index(i) for i in range(n)) for p in Y}
    assert all(tuple(x[z[i]] for i in range(n)) not in blocked for x in X for z in Z)
    for U,V,W in [(X,Y,Z), (Y,Z,X), (Z,X,Y)]:
        u_img = [{u[i] for u in U} for i in range(n)]
        v_img = [{v[i] for v in V} for i in range(n)]
        w_pre = [{w.index(i) for w in W} for i in range(n)]
        assert all(any(v_img[s] & w_pre[i] for s in u_img[i]) for i in range(n))
    a,b,c = lower_bounds(n,k,l)
    assert len(X)==a*len(group)+1 and len(Y)==b*len(group) and len(Z)==c*len(group)
    print("A", n, "safe unanchored sizes", tuple(map(len,(X,Y,Z))), "of", len(group))


def lower_bounds(n,k,l):
    return (Q(k,n), Q(comb(n-k,l),comb(n,l)),
            Q(l,n)*(1-Q(comb(n-1-k,l-1),comb(n-1,l-1))))


if __name__ == "__main__":
    check(6,2,2)
    check(7,2,3)
    n = 8192
    k,l = 90,90
    a,b,c = lower_bounds(n,k,l)
    assert min(a,b,c)/2 > Q(9,4*n*n)
    assert a*b*c > Q(1,5*n)
    print("A_n density bounds",tuple(map(float,(a,b,c))))
    print("log2 volume lower bound, A_n",log2(a*b*c),"S_n",log2(a*b*c/8))
    print("without extra identity, ordinary star log2 volume",log2(a*b*Q(l,n)))
```

```text
A 6 safe unanchored sizes (121, 144, 48) of 360
A 7 safe unanchored sizes (721, 720, 648) of 2520
A_n density bounds (0.010986328125, 0.3679854019949045, 0.006898610749100049)
log2 volume lower bound, A_n -15.129904888208673 S_n -18.12990488820867
without extra identity, ordinary star log2 volume -14.458573366617703
```

</details>

<details>
<summary>一つの許可を直積に広げることと、許可の族の再結合</summary>

[有限計算で支持された予想] 3 点の偶置換 2 件。511 通りの非空集合の三つ組を、第 3 集合で可能な部分集合数の和で全数計算。三つの記録を案件ごとに組み直すと九つになり得る。

```python
from itertools import product

G = tuple(tuple((x+k)%3 for x in range(3)) for k in range(3))
mul = [[G.index(tuple(a[i] for i in b)) for b in G] for a in G]
seq = tuple(product(range(3),repeat=2))
all_sets = range(1,1<<len(seq))
points = [tuple(i for i in range(len(seq)) if s>>i&1) for s in range(1<<len(seq))]
box = [sum(1<<k for k,c in enumerate(seq)
           if all(any(seq[i][j]==c[j] for i in points[s]) for j in range(2)))
       for s in range(1<<len(seq))]
fixed = [s for s in all_sets if box[s]==s]
full = max(all_sets)
allow = [[sum(1<<k for k,c in enumerate(seq)
              if all(mul[c[j]][mul[b[j]][a[j]]]!=0 for j in range(2)))
          for b in seq] for a in seq]


def allowed(x,y):
    z = full
    for i in points[x]:
        for j in points[y]:
            z &= allow[i][j]
            if not z:
                return 0
    return z


def check():
    hull = {(x,y):allowed(x,y) for x in fixed for y in fixed}
    count = product_count = 0
    for x in all_sets:
        for y in all_sets:
            z = allowed(x,y)
            assert z == hull[box[x],box[y]] == box[z]
            count += (1<<z.bit_count())-1
            if x==box[x] and y==box[y]:
                product_count += sum((s & z)==s for s in fixed)
    print("A_3^2 labels",len(all_sets),"product labels",len(fixed))
    print("triples",len(all_sets)**3,"safe",count,"safe with correlation",count-product_count)
    assert product_count > 0 and count > product_count
    # 全体ラベル族を座標ごとの独立な選択に置き換えると数は保たれない。
    family = [(1<<seq.index((i,i))) for i in range(3)]
    recombined = {tuple((seq[points[s][0]][0],seq[points[t][0]][1]))
                  for s,t in product(family,repeat=2)}
    assert len(recombined) == 9 > len(family)
    print("diagonal codebook size",len(family),"after independent recombination",len(recombined))


if __name__=="__main__":
    check()
```

```text
A_3^2 labels 511 product labels 49
triples 133432831 safe 3483 safe with correlation 1458
diagonal codebook size 3 after independent recombination 9
```

</details>

<details>
<summary>3 点の全置換での必要数</summary>

[有限計算で支持された予想] 全非恒等積 180 組を対象に、各部門の許可数の最大の最小値を調べる。ある文字を許す記録が他の文字を許す記録に含まれると、後者の文字でだけ積を恒等にする残り二文字を取って矛盾。従って記録集合の反鎖が要る。記録の並べ替えと群の左右移動を除いて全探索した。

```python
from itertools import combinations, permutations, product

G = tuple(permutations(range(3)))
N = len(G)
POINTS = range(N)
FULL = (1 << N) - 1
MUL = [[G.index(tuple(a[i] for i in b)) for b in G] for a in G]
INV = [a.index(0) for a in MUL]
SUBS = range(FULL+1)
MEM = [tuple(i for i in POINTS if s >> i & 1) for s in SUBS]
VALID = [[FULL ^ sum(1 << z for z in {INV[MUL[y][x]] for x in MEM[a] for y in MEM[b]})
          for b in SUBS] for a in SUBS]
GOAL = sum(VALID[1 << x][1 << y] << (N * (N*x+y)) for x,y in product(POINTS, repeat=2))
BOX = [[sum(1 << (N * (N*x+y)) for x in MEM[a] for y in MEM[b])
        for b in SUBS] for a in SUBS]


def assignments(k):
    """対ごとの包含関係のないラベル集合を各入力へ割当。ラベル順を除く。"""
    def anti(prefix, choices):
        if len(prefix) == N:
            yield prefix
        elif len(choices)+len(prefix) >= N:
            for j,a in enumerate(choices):
                yield from anti(prefix+(a,), [b for b in choices[j+1:] if a&b != a])
    ans = set()
    for rows in anti((), list(range(1, (1 << k)-1))):
        cols = tuple(sorted(sum(1 << i for i, r in enumerate(rows) if (r >> j) & 1)
                            for j in range(k)))
        if cols not in ans:
            for perm in permutations(POINTS):
                ans.add(tuple(sorted(sum(1 << perm[i] for i in MEM[t]) for t in cols)))
    return sorted(ans)


def reps(families):
    # Aを L A R に変え、各 B と C も B L^{-1}、 R^{-1} C に変える。
    seen = set()
    maps = [[sum(1 << MUL[l][MUL[x][r]] for x in MEM[t]) for t in SUBS]
            for l,r in product(POINTS, repeat=2)]
    for a in families:
        if a not in seen:
            yield a
            seen.update(tuple(sorted(p[x] for x in a)) for p in maps)


def compatible(a, families):
    masks = []
    for b in SUBS:
        mask = 0
        for x in a:
            mask |= BOX[x][b] * VALID[x][b]
        masks.append(mask)
    for f in families:
        acc = 0
        for j in f:
            acc |= masks[j]
        if acc == GOAL:
            yield f


def triplecover(a,b,c):
    acc = 0
    for u, v, w in product(a,b,c):
        if not (w & ~VALID[u][v]):
            acc |= BOX[u][v] * w
    return acc == GOAL


def solve(k):
    families = assignments(k)
    representatives = list(reps(families))
    print("labels", k, "families", len(families), "A representatives", len(representatives))
    pairs = tested = 0
    for a in representatives:
        candidates = list(compatible(a,families))
        if not candidates:
            continue
        pairs += len(candidates)
        for b in candidates:
            for c in families:
                tested += 1
                if triplecover(a,b,c):
                    print("found", a,b,c)
                    return True
    print("first two families passing pair condition", pairs, "triples tested",tested)
    return False


if __name__ == "__main__":
    assert all(2 * sum(i != j for i,j in enumerate(p)) >= 3 for p in G[1:])
    print("group", G, "goal count", GOAL.bit_count())
    print("labels 3 or fewer impossible by antichain condition")
    assert not solve(4)
    if not solve(5):
        singletons = tuple(1 << i for i in POINTS)
        assert triplecover(singletons, singletons, singletons)
        print("minimum labels per party", N)
```

```text
group ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)) goal count 180
labels 3 or fewer impossible by antichain condition
labels 4 families 30 A representatives 3
first two families passing pair condition 0 triples tested 0
labels 5 families 8340 A representatives 306
first two families passing pair condition 7 triples tested 58380
minimum labels per party 6
```

</details>

<a id="integer-trace"></a>
### 12.13　整数の跡と可換環の多項式で値が増え続けるか

[紙上証明済み・査読通過] **一つの三次式を直接試す。** §11.17 の等号は開いた積で処理できた。
ここでは各部門の候補が $d\times d$ 個のスイッチの配置で、各更新後の配置を別の名前で扱う。
三部門の配置を符号行列 $A,B,C$ とする。三つの表を通って元の位置に戻る
$d^3$ 個の経路のうち、奇数回反転する経路がちょうど $k$ 個という Law を取る。
これは整数では
$$
     \sum_{i,j,l} A_{ij}B_{jl}C_{li}=d^3-2k=t
$$
である。各部門が受け取る値は $2^{d^2}$ 通り。三つの候補の全てが関わる一つの条件である。
任意の単位元を持つ非零可換環でも、各経路の 0, 1 値 $a,b,c$ から
$u=a+b+c-2(ab+bc+ca)+4abc$ を作り、形式変数 $z$ について
$\prod(1+uz)=(1+z)^k$ の全係数を照合すれば同じ条件を指定できる。
最高次係数が 1 なので、正標数や零因子でも次数が消えない。
有限の指定として各スイッチの候補を 0, 1 とした。非自明な冪等元全てをこの二つと同定しない。

[紙上証明済み・査読通過] 各文字を一様に取り、行列はそのまま用いる。二次モーメントは恒等である。
$T=\operatorname{tr}(ABC)$ とすれば、正の $t$ を選んで
$$
             t^2\Pr[T=t]\ \ge\ \frac{d^{3/2}}{4\sqrt{54}}                      \tag{12.11}
$$
にできる。実際、異なる経路は直交し $\mathbb E T^2=d^3$。
独立な公平符号の線形結合の四乗平均は係数の二乗和の二乗の 3 倍以下。
一部門ずつ条件付け、係数 $c_i$ に
$\mathbb E(\sum c_i^2)^2\le(\sum\sqrt{\mathbb E c_i^4})^2$ を使って
$\mathbb E T^4\le9d^6$ を得る。実際、$C$ の各係数は $d$ 個の独立な公平符号の和で、
四乗平均は $3d^2$ 以下である。以下では緩い $27d^6$ でも足りる。絶対値が $\sqrt{54}d^{3/2}$ を超える部分の
二乗平均への寄与は半分以下。符号の対称性から残る正の整数のいずれかで (12.11) を得る。
必要なら $k$ を $d^3/2$ の近くに取れる。

[開予想] よってこの系列に (12.1) をそのまま使えば、全案を通すのに
合計 $3\log d-O(1)$ ビット以上を得る。単一の接点の値に対する等号条件も、
非可換群への写像も用いていない。多くの行列は階数一でなく、許可集合を指定しておらず、
符号の揃いも前提にできない。三次式での最適値は主張しない。
同じ行列試験で (11.11) が返すのは $\tfrac{11}{7}\log(t^2\Pr[T=t])$、
本命なら $2\log(t^2\Pr[T=t])$ になる。
$d=2,t=4$ で対数の中は $7/2$。二つの役割を区別しない集計でこれを判定することはできない。
例えば $A=B=C=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$ のとき跡は零である。
$C$ だけで負の一か所を右上へ移せば跡は $4$ になる。

[紙上証明済み・査読通過] **この実験の限界。** この三次式では、別の簡単な試験が (12.11) からの下界よりも強くなる。
$C$ と、$A$ の第一行、$B$ の第一列以外を固定する。残る二列の符号を $a,b$ とすれば、
跡は $C_{11} a\cdot b$ と $a,b$ のアフィン式との和になる。
二人の記録を固定し、今の $C$ と組める場合にはその直積で跡が一定である。
四隅の差を取ると $a$ の差と $b$ の差の張る二空間が直交する。
$r$ 次元のアフィン空間は、独立な $r$ 座標への射影が単射だから、符号列を高々 $2^r$ 本しか含まない。
従って一つの記録対では高々 $2^d$ 組。
固定した成分について平均すると $M_A M_B\ge 2^d\Pr[T=t]$ となる。
(12.11) の目的は主項が消えないことの検査である。この族で既知の全下界を超えたとはいえない。

<details>
<summary>三次式の全配置と、異なる標数での経路数</summary>

[有限計算で支持された予想] 二表の積の成分の絶対値をまとめ、最後の表の全符号を使う。$d=1,2,3$ の全配置の度数と四乗平均を計数し、各法で反転の総数を係数から区別できるかも検査した。

```python
from itertools import product
from collections import Counter
from fractions import Fraction as F
from math import prod
def hist(d):
    D=range(d)
    matrices=list(product((-1,1),repeat=d*d))
    n=len(matrices)
    assert all(sum(z[i]*z[j] for z in matrices)==n*(i==j)
               for i,j in product(range(d*d),repeat=2))
    rows=Counter()
    for a,b in product(matrices,repeat=2):
        s=[abs(sum(a[i*d+j]*b[j*d+k] for j in D)) for i,k in product(D,repeat=2)]
        rows[tuple(sorted(s))]+=1
    vals=Counter()
    for shape,count in rows.items():
        for c in matrices:
            vals[sum(x*y for x,y in zip(shape,c))]+=count
    assert sum(vals.values())==n**3
    assert sum(t*t*v for t,v in vals.items())==n**3*d**3
    assert sum(t**4*v for t,v in vals.items())<=27*n**3*d**6
    v,t=max((F(t*t*k,n**3),t) for t,k in vals.items() if t>0)
    print('d, level, good, total, score',d,t,vals[t],n**3,v)
    return t
for d in (1,2,3):
    t=hist(d)
    k=(d**3-t)//2
    assert all((a+b+c-2*(a*b+a*c+b*c)+4*a*b*c)==((a+b+c)%2)
               for a,b,c in product(range(2),repeat=3))
    for m in (2,3,4,6,9):
        p=[1]
        ok=[]
        for i in range(d**3+1):
            if i==k:q=p
            ok.append(tuple(p))
            p=[(x+y)%m for x,y in zip(p+[0],[0]+p)]
        assert len(set(ok))==d**3+1 and ok[k]==tuple(q)
    print('count passes modulo 2,3,4,6,9',k)
A=B=C=(1,1,1,-1)
def trace(c):
    return sum(A[i*2+j]*B[j*2+k]*c[k*2+i] for i,j,k in product(range(2),repeat=3))
assert (trace(C),trace((1,-1,1,1)))==(0,4)
```

```text
d, level, good, total, score 1 1 4 8 1/2
count passes modulo 2,3,4,6,9 0
d, level, good, total, score 2 4 896 4096 7/2
count passes modulo 2,3,4,6,9 2
d, level, good, total, score 3 7 8322048 134217728 398223/131072
count passes modulo 2,3,4,6,9 10
```

</details>

### 12.14　何を一つ取り去ると破れるか

[紙上証明済み・査読通過] **一つの部門に複数の変更が届く場合。** §12.6 の検査では、
文字の出現ごとの基準分布を積に取れば、群も巡回順も異なる複数の語の下界を足せる。
入力の実際の分布は独立でなくてよく、同じ部門が一つの記録でまとめて処理してよい。
全ての変更が独立に来るときは、入力の偏りも各々の和になる。
複数箇所に同じ文字が入るときは **まとめたテンソルそのものの二次モーメント** を使う。
前の検査が要求していたのは、任意の許可を選んだときの整合性と、試験するときの二次モーメントであり、
以下の取り違えは小さい例で既に破れる。

[反証済み no-go] 次の各行で他の条件は保つ。記録と入力に二値が要る箇所は
一値だけなら選択の相違が生じない。定数の倍率は一文字で既に識別できる。

| 外す条件 | 実装または試験 | 誤った結論 |
| --- | --- | --- |
| 部門ごとの二次モーメント | 文字一つで最初のスカラーを 2、他は 1 | 記録不要なのに $\lambda^2=4$ |
| 自分自身に脚を戻さない | 一頂点で $I_2/\sqrt2$ の二脚を接続 | 二乗和 1 で $\lambda^2=2$ |
| 積の基準分布 | 二値の等号で二人の基準を等しい公平ビットにし、各行列は §11.17 のまま | $L_*=0,\ S=2$ で右辺は 4 |
| 実際に許す直積の全点で一定 | 二つの候補の等号を試し、実際はどの組も可、入力だけを公平で等しく取る | 記録を空にでき $2L_*=2<4$ |
| 同時に選び直してもよい | 二元体の和が零。各二人のどの値も延長できるので、二人ずつしか確認しない場合に全員を常時許可 | $\operatorname{diag}(1,(-1)^x)$ で $\lambda=2$。$S=0,\ L_*=1$ |
| 受け取る人ごとの課金 | 二値の等号で同じ一ビットを二人に配って一度だけ数える | $1+2<4$ |
| 同じ文字を二度使うときの再検査 | 二値の等号の行列を同じ入力で二度使う | 各側の二次モーメントの最大固有値は 1 から 2 に増え、結論は同じ入力で二倍になる |

[紙上証明済み・査読通過] **係数の鋭さ。** 三角形の各辺を独立な $m$ 値とする §12.3 では
$S=6\log m,\ L_*=3\log m,\ \log Q=6\log m$ で等号になる。
従って (12.1) の右の 2 を増せず、$S$ の係数を下げられない。
$R$ を第一候補が二つのうち一つに決まる条件とし、基準で公平、入力はこの条件を付けたものにする。
第一の行列はその一文字で $\sqrt2$、残りで零、他部門で 1。
$S=0,\ L_*=\log Q=1$ より $L_*$ の係数も小さくできない。
また実三重積へ替える失敗は §12.3 にある。
三色に塗れないグラフでの成否は判定しておらず、彩色を必要条件とは主張しない。

<details>
<summary>長さ 3–9、異なる巡回順、交代群と可換な和</summary>

[有限計算で支持された予想] 有限の法での行列積と三色にまとめた縮約を照合する。5 点の交代群の全積の個数は畳み込みで厳密に数え、既知の指標表を入力に、次数 3 の二成分を合わせた中心射影と残る射影の直交性を確認。最後に語の重なり、同じ文字の複製と二者検査の費用を比較する。

```python
from itertools import product,permutations
from collections import Counter
from math import prod
from random import Random

# 合同式での計算による巡回縮約の照合。キーは接点の出現番号。
def grouped(words,d,mod,rng):
    table=[]
    for w in words:
        assert all(a!=b for a,b in zip(w,w[1:]+w[:1]))
        start=len(table)
        for j,c in enumerate(w):
            table.append((c,start+(j-1)%len(w),[rng.randrange(-3,4) for _ in range(d*d)]))
    seams=[[] for _ in range(3)]
    for i,(c,prev,_) in enumerate(table):
        a=table[prev][0]
        seams[c if a==(c-1)%3 else a].append(prev)
    assert sorted(sum(seams,[]))==list(range(len(table)))
    D=range(d)
    blocks=[]
    for c in range(3):
        left,right=seams[c],seams[(c+1)%3]
        W={}
        for v in product(D,repeat=len(left+right)):
            u=dict(zip(left+right,v))
            p=prod(B[d*u[j]+u[i]] for i,(a,j,B) in enumerate(table) if a==c)
            W[v[:len(left)],v[len(left):]]=p%mod
        blocks.append(W)
    total=0
    for a,b,c in product(*(product(D,repeat=len(s)) for s in seams)):
        total+=blocks[0][a,b]*blocks[1][b,c]*blocks[2][c,a]
    # 各語で左端から行列積、最後に跡を掛ける。
    ind=0
    direct=1
    for w in words:
        M=[int(i==j) for i,j in product(D,repeat=2)]
        for _ in w:
            B=table[ind][-1]
            M=[sum(M[d*i+j]*B[d*j+k] for j in D)%mod for i,k in product(D,repeat=2)]
            ind+=1
        direct*=sum(M[i*d+i] for i in D)
    assert total%mod==direct%mod
    return direct%mod

rng=Random(144103)
for k in range(3,10):
    w=tuple([i%2 for i in range(k-1)]+[2])
    print('cycle',k,[grouped([w],2,m,rng) for m in [4,7,9,10**10]])
for v in [[(0,1,2),(0,2,1)],[(1,0,2),(2,1,0,1,0),(0,2,1)]]:
    print('shared',v,[grouped(v,2,m,rng) for m in [4,7,9,10**10]])

def alt(p):
    return not sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2
G=list(filter(alt,permutations(range(5))))
n=len(G)
mul=[[G.index(tuple(x[i] for i in y)) for y in G] for x in G]
inv=[r.index(0) for r in mul]
assert n==60 and any(mul[x][y]!=mul[y][x] for x,y in product(range(n),repeat=2))
# A_5 の指標表から次数 3 の二表現を合わせる。次数 1,3,4,5 の順。
chars={5:(1,6,4,5),1:(1,-2,0,1),2:(1,0,1,-1),0:(1,1,-1,0)}
chi=[chars[sum(i==v for i,v in enumerate(x))] for x in G]
degrees=[1,3,4,5]
E=[[d*r[i] for r in chi] for i,d in enumerate(degrees)]
def conv(a,b):
    return [sum(a[x]*b[mul[inv[x]][z]] for x in range(n)) for z in range(n)]
for i,a in enumerate(E):
    assert a==[a[inv[x]] for x in range(n)]
    for j,b in enumerate(E):
        assert conv(a,b)==[v*n*(i==j) for v in a]
assert list(map(sum,zip(*E)))==[n]+[0]*(n-1)
print('regular projection ranks',[a[0] for a in E])
hist=[int(i==0) for i in range(n)]
for k in range(1,10):
    hist=conv(hist,[1]*n)
    if k<3:continue
    assert hist==[n**(k-1)]*n
    # 係数の k 乗を共通因子 D^((k-2)/2) で割った値は d。
    a=[-sum(u) for u in zip(*E[1:])]
    assert a==[1-n]+[1]*(n-1)
    assert all((3**(k-2)<=d**(k-2)) for d in degrees[1:])
    print('A5',k,'positive',sum(hist[1:]),'lambda squared',3**(k-2))

for d in (2,3):
    # 各辺の二端が一つずつ値を返す。長さの異なる語の同じ辺にも別の添字。
    words=[(0,1,2),(0,2,1)]
    deg=Counter(c for w in words for c in w)
    cost=prod(d**(2*x) for x in deg.values())
    assert cost==(d**sum(deg.values()))**2
    ids=range(d)
    eqs={(a,b) for a,b in product(ids,repeat=2) if a==b}
    assert all((x,y) not in eqs for x,y in product(ids,repeat=2) if x!=y)
    # R=等号、λ²=d², μ(R)=1/d。共有費一回なら不足。
    assert (d*d//d)**2>d
    print('d, multiple words expense, shared expense, required',d,cost,d,d*d)
for d in (2,3,4):
    triples=[u for u in product(range(d),repeat=3) if sum(u)%d==0]
    assert len(triples)==d*d
    assert all(len({(u[i],u[(i+1)%3]) for u in triples})==d*d for i in range(3))
    # 加法群の全指標の和。指数を整数のまま照合。
    assert all(len({(h*sum(x))%d for h in range(d)})==1 for x in triples)
    assert (d*d*len(triples))**2>d**6
    # 二件に同じ二端の文字を複製。二次モーメントの最大固有値は d。
    assert max(d**2*sum(x==i for x in range(d))//d for i in range(d))==d>1
    print('all pairs extend; one permit fails',d,len(triples))
```

```text
cycle 3 [0, 5, 6, 9999999962]
cycle 4 [1, 4, 6, 9999999754]
cycle 5 [1, 2, 6, 64]
cycle 6 [0, 0, 3, 88]
cycle 7 [0, 6, 3, 9999999676]
cycle 8 [0, 2, 6, 720]
cycle 9 [2, 2, 0, 9999995419]
shared [(0, 1, 2), (0, 2, 1)] [2, 3, 0, 50]
shared [(1, 0, 2), (2, 1, 0, 1, 0), (0, 2, 1)] [0, 0, 0, 9999999532]
regular projection ranks [1, 18, 16, 25]
A5 3 positive 212400 lambda squared 3
A5 4 positive 12744000 lambda squared 9
A5 5 positive 764640000 lambda squared 27
A5 6 positive 45878400000 lambda squared 81
A5 7 positive 2752704000000 lambda squared 243
A5 8 positive 165162240000000 lambda squared 729
A5 9 positive 9909734400000000 lambda squared 2187
d, multiple words expense, shared expense, required 2 4096 2 4
d, multiple words expense, shared expense, required 3 531441 3 9
all pairs extend; one permit fails 2 4
all pairs extend; one permit fails 3 9
all pairs extend; one permit fails 4 16
```

</details>

### 12.15　設計の適用範囲と理論の比較

[開予想] **配布枠の幅。** §12.9 の結論は一点の予算には依存しない。
偶置換でも固定点の平均は 1 なので $p\ge1-2/q$。この値を使って (12.7) を比べると
次の範囲が得られる。いずれも一部門当たり、付帯情報を含む一括分である。

| 条件 | 無条件 | (12.1) を加える |
| --- | --- | --- |
| 1,024–1,109 バイト | $U,V,C$ に移れば可能。直結と振替表は未決 | 今の発行単位のままでは保証不能。一部門分の移行で十分 |
| 1,946 バイト以上 | 今の発行単位で可能。振替表で修復は一件一審査 | 同じ |
| その間 | $U,V,C$ が可能 | この評価だけでは直結と振替表を排除できない |

[開予想] 移行審査数の比較も今後 $t=2,\ldots,1023$ 件で $1+t<2t<1024+t$ である。
ここでの振り直しは、入口の直後の番地を指定し直し、最終結果を保つ §11.13 の要求を指す。
一件で必ずどこか一単位の設定値は変わる。同時に取り替える $T$ に応じて二段目の実変換も変わる。
これには両側が同じ版を見る仕組みと追加参照二回が要る。
管理表の独立な発行単位が $A,B,C$ のまま、動く表を固定のプログラムの引数に移した場合にも、
引数として確定する同じ設定は審査の対象となる。
各方式の自動処理、補助索引や一時表の格納、版の保持には §12.8 の枠を使い、
判定器の計算能力を上から押さえない場合にも通る下界と比較している。
この設定での損益分岐であって、別の料金体系での導入判断や実績を示すものではない。

[開予想] **何が決まって何が残るか。**

- **A。** (11.1) で非可換な固定系の記録率を得た。各窓で (12.1) を使えば、
  配れる記録の必要量を測れる。しかしそれだけで時間依存の波及半径や A13 を得る手順はまだない。
  (11.1) の証明に (12.1) の成立は不要である。
- **B。** [n1033 X1, X2, X7, X10](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md)
  の一承認の大きさ、重複の二次モーメントを用いる下界、交互の二分割の試験と異なり、
  何度も使える許可集合の族を三者で同時に一度ずつ課金する。
  (12.6) では三角形を含む全ての奇数長で (I-a) が出る。
  位置と候補を保つ極小矛盾表からは、禁止された組を除くことで $R$ を得る。
  その後でのみ試験を作る。単なる個数が等しくても n1033 X6 の例で承認率は分かれる。
  この方法は干渉する変更で各部門に渡す有限の記録全体の下界であり、
  追加情報を無制限に読める方式や個別の証明形式についての下界ではない。
- **C。** $U,V,C$ への変更で $\Delta E=0$ のまま一つの中間の振り直しの
  $\tau$ を 2 から 1 に下げ、共有する $T$ とも比べられる。
  しかし公開写像上の同型の検証は (12.1) を使わずに終わる。
  混在世代の解消、最小費用の変更列による Fitting イデアルの変化、
  非等長な中心を含む最良の選択を動かしたとは数えない。

[開予想] **既知理論との距離。** 行列積のテンソル、行列係数の直交関係、
二次モーメントによる内積の評価、確率の変分表示はそれぞれ既知の道具である。
例えば Finner の積分不等式では、独立な変数を読んで作る関数ごとに指数を割り振る。
ここでどの許可を選ぶかは三つの入力全体に依存してよい。
積分の前に取る (12.3) の最大は、許可の番号で積分した積にも、
一つの関数をあらかじめ各入力のみに固定した場合にもならない。
分数被覆で各直積に別々に重みを付けると、§11.16 の同報と各者の受信の差が残る。
作用素のノルムだけで一部門を処理する候補は (12.5) で失敗した。
(7.1) では群の表現の次数に費用を結び付けたが、(12.3) では許可が同時に通る
**文字の組の上だけ**で同じ値を返す行列を探す。行列に積の保存を要求しない。
§12.3 と §12.13 により、同じ群の議論の係数を変えるだけでは得られない試験もある。
三重線形形式の因数分解、量子相関の不等式、非決定性通信量と群の積集合の
文献を網羅した優先性は確認していない。

<details>
<summary>予算と振り直し回数の区間</summary>

[有限計算で支持された予想] 整数で指数を比較。通常枠の大小の間と、振り直し回数 2–1,023 を検査する。

```python
from fractions import Fraction as F
q,b=8192,1024
alpha=(q-1)*F(q-2,q)
lo=32+(5770+7)//8
hi=32+(15310+7)//8
suppress=[m for m in range(1024,2049) if 2**(12*m)<alpha**b]
assert suppress==list(range(1024,1110))
assert (q-1)**(11*b)<2**(7*24*1024)
assert lo<=1024<hi<=2080
assert all(1+t < 2*t < 1024+t for t in range(2,1024))
print('U V C, direct sufficient',lo,hi)
print('conditional exclusion from 1024',min(suppress),max(suppress))
print('reassignments',2,1023)
```

```text
U V C, direct sufficient 754 1946
conditional exclusion from 1024 1024 1109
reassignments 2 1023
```

</details>

<a id="mix-10"></a>
### 12.16　案件ごとに分担を替える場合（査読での追加比較）

[開予想] **元の比較を広げる。** §12.9 の四方式では全案件に同一の分担を採用した。
工学査読で、振替表と $U,V,C$ を案件ごとに使い分ける案が出た。
提出前に移行案件を固定し、残りを直結とし、必要ならその振替表も使うとする。
どの分担でも一括の成功が必要で、現在の提出を知る審査側は全件を使ってよい。

[開予想] **(12.1) による下限。** 移行を $m$ 件で済ませられたとする。
それらの入力を通常枠の一組に固定し、残る $1024-m$ 件のみ変える。
各部門の許可をこの固定値と組めるものに限り、そこから直結分を取り出せる。
直結の入力の独立性と許可が保たれ、三つの記録の枠は一括分を丸ごと使ってよい。
よって
$$
     \left((8192-1)(1-2/8192)\right)^{1024-m} \le 2^{12672}.
$$
指数 975 でこの式は破れる。したがって **少なくとも 50 件** は移行する必要がある。
全件を同じ管理方式にする制限はこの結論に使わなかった。
現在の入力によって無償で移行案件を選び直せるとはしていない。

[開予想] **移行分も確認する費用。** 工学査読の指摘に従い、固定した移行分も動かす。
加算は零。直結分と移行分を別々に、各案件で独立な一様な偶置換に半数以上動く条件を付ける。
移行分は独立な三表 $U,V,C$ で同じ条件を課し、この入力を $Y$ とする。
$Y$ を固定して残る案件に (12.1) を使い、平均を取ると
$$
        \sum_i H(Z_i\mid Y)\ge 2(1024-m)\log\alpha,\qquad
        \alpha=8191(1-2/8192) .
$$
$V$ と $C^{-1}$ はそれぞれ一様で、同時に配れた二つの記録が許す各案件への射影は互いに素である。
実際、共通する置換を独立に選べれば、その案件で最終変換が全区画を戻せる。
一つの記録で許す $m$ 案件の各射影の偶置換内での密度の積をそれぞれ $a(Z_B),c(Z_C)$ とする。
$V$ の $m$ 件の列の条件付き台の大きさは全体の $a(Z_B)$ 倍以下。
従って $I(Y;Z_B)\ge I(V;Z_B)\ge\mathbb E[-\log a(Z_B)]$ であり、
$C^{-1}$ 側も同様。各案件で二つの密度の和は高々 1 なので
$a(Z_B)c(Z_C)\le4^{-m}$。二つの情報量の和は $2m$ 以上になる。
条件付きの下限に足して
$$
                    (1024-m)\log\alpha+m\le12672.
$$
$m=53$ では左辺が大きすぎるから **少なくとも 54 件** が必要である。

[紙上証明済み・査読通過] **無条件の実装。** 563 件を $U,V,C$ に移し、残る 461 件では振替表を用いる。
直結の開始部門を $A,C,B$ の順に $x=196,y=207,z=58$ 件とする。
§12.8 で、異なる開始部門のものも移行したものもまとめ、一つの $s,h$ を選ぶ。
各案件で二つの像が異なる点が半数以上という条件は同じであり、四分の一以上の進捗が保たれる。
必要な回数の上限は、整数で $n_0=1024,\ n_{j+1}=\lfloor3n_j/4\rfloor$ とすると 22。
全員に $22\cdot26=572$ ビットで表を渡す。

[紙上証明済み・査読通過] 第 $a+1$ 回を零 $\lfloor a/2\rfloor$ 個、1 一個、$a$ の偶奇一ビットで表す。
$u$ 件について、回の指定は各件二ビットに加えて、第 $2j+1$ 回以降に残るたびに一ビット増える。
従って必要な長さは $E(u)=2u+\sum_{j\ge1}\min(n_{2j},u)$ 以下。
部門 $A$ は移行案件の回を読む必要がない。従って各部門の本体は
$$
\begin{aligned}
 572+E(461)+13x+14y+z&=8187,\\
 572+E(1024)+1024+13x+12z&=8192,\\
 572+E(1024)+1024+12y+13z&=8186
\end{aligned}
$$
ビット以内で、32 バイトを足しても 1,056 バイトに収まる。
件ごとの局所検査は §12.8 と同じ。表の数は同節の上限の範囲であり、
計数表の初期化と最大の選択は 22 回分で済む。予約対象では各案件を元と同じく 13 ビット二欄で処理する。
新しい審査は $1+563+512=1076$ 件となる。
従って §12.9 の 1,536 件を全方式にわたる最小値と解してはならない。
この拡張でも、限られた容量で分担変更が必須かという主判断に (12.1) が使える。
最小移行件数を決めるには、上限 563 と予想による下限 54 の間が残る。

<details>
<summary>混在案の局所復号</summary>

[有限計算で支持された予想] 半数または全ての区画が移る 1,024 件で記録を組み立てる。設定表の移行件数の最適化はしていない。末尾は実際に使った回数、回数指定の元の長さの総和、各本体の長さ。

```python
from array import array
from random import Random
from math import log2

l=13
q,b=2**l,1024
w=32-l
mask=(1<<w)-1
assert array('I').itemsize==4
rng=Random(144210)
D=list(range(q))
def tab(p):
    return array('I',((x<<w)|rng.randrange(1<<w) for x in p))
def inverse(t):
    r=array('I',[0])*q
    for i,e in enumerate(t):
        r[e>>w]=(i<<w)|((-e)&mask)
    return r
def comp(y,x):
    r=array('I',[0])*q
    for i,u in enumerate(x):
        v=y[u>>w]
        r[i]=(v&~mask)|((u+v)&mask)
    return r
def generate():
    for j in range(b):
        # Choose a final change moving exactly half, or all, of the upper addresses.
        S=D[:]
        rng.shuffle(S)
        if j%8:S=S[:q//2]
        P=D[:]
        for a,c in zip(S,S[1:]+S[:1]):P[a]=c
        P=tab(P)
        rng.shuffle(S:=D[:])
        A=tab(S)
        rng.shuffle(S)
        B=tab(S)
        V=comp(B,A)
        C=comp(P,inverse(V))
        assert comp(C,V)==P
        assert comp(V,inverse(A))==B
        yield (A,B,C,V)
def bit(x,h):
    return (x&h).bit_count()&1
def binary(x,width):
    return format(x,'0%db'%width)
from fractions import Fraction as F
b,q=1024,8192
alpha=(q-1)*F(q-2,q)
assert alpha**975>2**12672>=alpha**974
assert alpha**971*2**53>2**12672>=alpha**970*2**54
left=[b]
while left[-1]:
    left.append(3*left[-1]//4)
print('population envelope',left)
head=26*(len(left)-1)
def ledger(x,y,z):
    r=x+y+z
    f,h=[2*u+sum(min(t,u) for t in left[2::2]) for u in [b,r]]
    return [head+h+13*x+14*y+z,head+f+b+13*x+12*z,head+f+b+12*y+13*z]
best=(0,0,0,0)
for z in range(257):
    for x in range(257):
        y=(8192-ledger(x,0,z)[2])//12
        if y<0 or ledger(x,y,z)[1]>8192:continue
        while y>=0 and max(ledger(x,y,z))>8192:y-=1
        if y>=0:best=max(best,(x+y+z,x,y,z))
r,x,y,z=best
print('one construction',best,ledger(x,y,z),'migrated',b-r,'reviews',1+b-r+512)

for i in range(1,len(left)):
    code='0'*((i-1)//2)+'1'+str((i-1)%2)
    assert 2*code.index('1')+int(code[-1])+1==i
# A,C,B first, then U,V,C.
rows=list(generate())
order=[0]*x+[2]*y+[1]*z+[3]*(b-r)
group={}
for j,(A,B,C,V) in enumerate(rows):
    a,bb,c=((A,B,C),(B,C,A),(C,A,B),(None,V,C))[order[j]]
    group[j]=(a,bb,inverse(c))
bodies=[['']*b for _ in range(3)]
total=0
links=[]
while group:
    counts=[0]*q
    for a,bb,ci in group.values():
        for i in D:
            k=a[i]>>w if a is not None else i
            counts[i]+=(bb[k]>>w)!=(ci[i]>>w)
    s=max(D,key=counts.__getitem__)
    assert 2*counts[s]>=len(group)
    vals={}
    bins=[[] for _ in range(l)]
    for j,(a,bb,ci) in group.items():
        k=a[s]>>w if a is not None else s
        v=bb[k]>>w
        d=v^(ci[s]>>w)
        if d:
            bins[d.bit_length()-1].append(d)
            vals[j]=k,v,d
    h=0
    for k,ds in enumerate(bins):
        if sum(bit(d,h) for d in ds)*2<len(ds):
            h|=1<<k
    links.append((s,h))
    total+=len(group)
    size=len(group)
    t=len(links)-1
    tag='0'*(t//2)+'1'+str(t%2)
    for j,(k,v,d) in vals.items():
        if bit(d,h):
            e=str(bit(v,h))
            r=order[j]
            if r==3:
                bodies[1][j]=bodies[2][j]=tag+e
            else:
                u=binary(k,l)
                bodies[r][j]=tag+u
                bodies[(r+1)%3][j]=tag+u+e
                bodies[(r+2)%3][j]=tag+e
            del group[j]
    assert 4*len(group)<=3*size

assert 2*l*len(links)<=head
seeds=''.join(binary(s,l)+binary(h,l) for s,h in links).ljust(head,'0')
messages=[seeds+''.join(t) for t in bodies]
for i,msg in enumerate(messages):
    assert len(msg)<=ledger(x,y,z)[i]<=8192
    bits=binary(int.from_bytes(int(msg.ljust(8192,'0'),2).to_bytes(1024,'big'),'big'),8192)
    p=head
    for j,row in enumerate(rows):
        r=order[j]
        if r==3 and i==0:continue
        k=bits.index('1',p)
        idx=2*(k-p)+int(bits[k+1])
        p=k+2
        u=2*l*idx
        s,h=int(bits[u:u+l],2),int(bits[u+l:u+2*l],2)
        role=(i-r)%3
        if role!=2 and r!=3:
            y0=int(bits[p:p+l],2)
            p+=l
        else:y0=s
        t=row[3] if r==3 and i==1 else row[i]
        if role==0:
            assert (t[s]>>w)==y0
        elif role==1:
            assert bit(t[y0]>>w,h)==int(bits[p])
            p+=1
        else:
            assert bit(inverse(t)[s]>>w,h)!=int(bits[p])
            p+=1
    assert p==len(msg)
print('mixed',len(links),total,[len(s) for s in messages])
```

```text
population envelope [1024, 768, 576, 432, 324, 243, 182, 136, 102, 76, 57, 42, 31, 23, 17, 12, 9, 6, 4, 3, 2, 1, 0]
one construction (461, 196, 207, 58) [8187, 8192, 8186] migrated 563 reviews 1076
mixed 10 2923 [7333, 7630, 7624]
```

</details>

<details>
<summary>査読での別計算</summary>

[有限計算で支持された予想] 符号行列の全 4,096 組、四乗和を閉じた歩道で取る計算、6 点の合成、7 個の名前の全ての部分集合の組。ほかに符号付きの辞書 48,000 標本、複素階数一の 1,440 標本を検査。

```python
from fractions import Fraction as F
from itertools import product, combinations, permutations
from math import prod, log2
from collections import Counter

# Signs. Direct sum over all 4,096 triples with no multiplication tables.
X=list(product([-1,1],repeat=4))
def score(x,y,z):
    return sum(x[2*i+j]*y[2*j+k]*z[2*k+i] for i,j,k in product(range(2),repeat=3))
hist=Counter(score(*w) for w in product(X,repeat=3))
assert hist[4]==896 and sum(k*k*v for k,v in hist.items())==8*4096
print("sign",sorted(hist.items()))
# Real trace on eight letters including signs. Sample two distinct permissions per axis.
# Check the uniform budget and several biased weights.
from random import Random
r=Random(4)
A=[(1,1,0,0),(1,-1,0,0),(0,0,1,1),(0,0,1,-1),(1,0,0,-1),(0,1,1,0)]
# Tighten to sum of two bases by adjoining missing two rows
A+=[(1,0,0,1),(0,1,-1,0)]
assert all(sum(a[i]*a[j] for a in A)==4*(i==j) for i,j in product(range(4),repeat=2))
# V=A/2. mu_i depends on x via h^2. q_i proportional to (1,2)^2.
def core(A,h):
    labels=list(product(range(2),repeat=3))
    allx=list(product(range(8),repeat=3))
    score_sq={w:score(*(A[x] for x in w))**2 for w in allx}
    T={w:F(score(*(A[x] for x in w)),prod(h[x] for x in w)) for w in allx}
    # Construct all axis-shared boxes via fibers for each level, then sample.
    rs=0; n=0; overlap=0; m=0; raw=0
    for t in sorted(set(T.values())-{F(0)}):
        S={w for w,v in T.items() if v==t}
        axes=[]
        for i in range(3):
            f={}
            for w in S:f.setdefault(w[:i]+w[i+1:],set()).add(w[i])
            axes.append(sorted(set(q for g in f.values() for k in range(1,len(g)+1) for q in combinations(sorted(g),k))))
        if not all(len(ax)>1 for ax in axes):continue
        for _ in range(4000):
            B=[r.sample(ax,2) for ax in axes]
            val={}
            raw+=1
            for z in labels:
                box=list(product(*(B[i][z[i]] for i in range(3))))
                if all(w in S for w in box):
                    for w in box:val.setdefault(w,[]).append(z)
            if not val: continue
            n+=1
            bu=sum(score_sq[w] for w in val)
            assert bu**2<=8*64**2
            if any(len(z)>1 for z in val.values()):
                overlap+=1; m=max(m,bu)
            if not all(len(set(z[i] for zz in val.values() for z in zz))>1 for i in range(3)):continue
            for ex in product([(1,2),(2,1),(1,1)],repeat=3):
                a=sum(score_sq[w]*max(prod(ex[i][z[i]] for i in range(3)) for z in zz) for w,zz in val.items())
                den=prod(x*x+y*y for x,y in ex)*64**2
                rs=max(rs,F(a*a,den))
                assert a*a<=den
    print("signed overlap",h,raw,n,overlap,F(m,64),rs)
for h in ((1,)*8,(1,2,1,2,2,1,2,1)):core(A,h)
# Compute the fourth moment from closed walks.
a=[F(x,65) for x in [1]+[16]*4];b=[F(x,102) for x in [2]+[25]*4]
def phase(i,j):return F(1) if 0 in [i,j] or i==j else F(-1,20)
mass=sum(a[i]*b[j] for i,j in product(range(5),repeat=2) if phase(i,j)==1)
t4=sum(a[i]*b[j]*a[k]*b[l]*phase(i,j)*phase(k,j)*phase(k,l)*phase(i,l) for i,j,k,l in product(range(5),repeat=4))
assert mass**2-4*t4==F(33,1221025)
print("12.5",mass,t4,mass**2-4*t4)
# Compare the denominator to the 1056 B budget without using logarithms or the paper's Bonferroni bound.
n=8192
def exclude(size):
    return 2**(12*size)*n**1024 < ((n-1)*(n-2))**1024
assert exclude(1109) and not exclude(1110)
print("conditional log success 1056",12*1056-1024*log2((n-1)*(1-2/n)))
# Robust no-anchor. Search every choice of a rotation and of a point for a positive return, by actual composition.
n=6;J={0,1,2}
g=[p for p in permutations(range(n)) if sum(p[i]>p[j] for i,j in combinations(range(n),2))%2==0]
sets=([p for p in g if p[0]==0 or p[1]==1],[p for p in g if not {p[0],p[1]}&J],[p for p in g if {p.index(0),p.index(1)}<=J])
assert all(any(z[y[x[i]]]!=i for i in [0,1]) for x,y,z in product(*sets))
for rot in range(3):
    s=sets[rot:]+sets[:rot]
    assert all(any(z[y[x[i]]]==i for x,y,z in product(*s)) for i in range(n))
    count=Counter((i,v) for p in s[0] for i,v in enumerate(p))
    assert min(count.values())/720>1/(9*n*n)
print("safe without anchor",list(map(len,sets)))
# Count common intersections by fusing two endpoint overlaps as a set mask; check every case of disjointness.
k=1;h=6;r=k+h;N=2**r-1
agree=0;peak=0
for x,y,z in product(range(1,N+1),repeat=3):
    multi=(x&y&z).bit_count()
    peak=max(peak,multi)
    agree+=bool(multi)
assert agree==8**r-7**h*(8**k-(2**k-1)**3)
print("split level",peak,agree,15+F(agree,N**3))
# Verify (12.8) with a redundant complex frame of low-rank matrices.
from math import prod
r=Random(6)
v=[(1,0),(0,1),(1,1j),(1,-1j)]
W=[tuple(a*b.conjugate() for a in u for b in w) for u in v for w in v]
assert all(sum(x[i]*x[j].conjugate() for x in W)==9*(i==j) for i,j in product(range(4),repeat=2))
lookup={w:score(*(W[i] for i in w)) for w in product(range(16),repeat=3)}
def enlarge(w):
    val=lookup[w];a=[[i] for i in w]
    for i in r.sample(range(3),3):
        for j in r.sample(range(16),16):
            if j not in a[i]:
                a[i].append(j)
                if any(lookup[z]!=val for z in product(*a)):a[i].pop()
    return tuple(tuple(sorted(x)) for x in a)
def c_sq(b):
    return F(sum(round(abs(sum(W[x][j] for x in b))**2) for j in range(4)),9*len(b))
cases=intersect=0;mx=F(0)
for level in set(lookup.values())-{0}:
    allowed=[w for w,v in lookup.items() if v==level]
    boxes=sorted({enlarge(r.choice(allowed)) for _ in range(300)})
    for _ in range(120):
        B=r.sample(boxes,min(len(boxes),r.randint(2,8)))
        X=[set(product(*box)) for box in B]
        U=set.union(*X)
        cases+=1
        intersect+=len(U)<sum(map(len,X))
        cost=prod(sum(c_sq(a) for a in set(ax)) for ax in zip(*B))
        ratio=F(len(U)*round(abs(level)**2),9**3)**2/cost
        assert ratio<=1
        mx=max(mx,ratio)
print("rank one, complex",cases,intersect,mx)
```

```text
sign [(-8, 32), (-4, 896), (0, 2240), (4, 896), (8, 32)]
signed overlap (1, 1, 1, 1, 1, 1, 1, 1) 16000 5914 49 3/8 1/128
signed overlap (1, 2, 1, 2, 2, 1, 2, 1) 32000 5346 1696 3/8 45/1024
12.5 61/221 23248/1221025 33/1221025
conditional log success 1056 -639.4589343171556
safe without anchor [108, 72, 72]
split level 7 1273609 31999354/2048383
rank one, complex 1440 316 64/729
```

</details>

<a id="round-ten"></a>
### 12.17　第 10 回の判定と引継ぎ

[開予想] **判定。** 併せて使う許可が一つの組で指定され、その中で選び直す。
三箇所の添字を同時にそろえるには、入力を全部見て記録を配っても、
(12.1) の係数 2 だけの費用が要るというのが本命である。
一般の直積の重なりと符号の打消しが同時にあるケースは未解決である。

[開予想] **独立査読。** 構築履歴を渡さず、固定した版で §12.15 までを査読した。
判定の対象を三つに分けた。設定 B 単独では条件 1–4・6 を確認した。
いずれも本命の一般形の証明を認めたという意味ではない。

| 拒否権を持つ査読 | G-144 全体の中心 | B の中心 | 部分結果 |
| --- | --- | --- | --- |
| 厳密性・反証 | Major findings。A の波及と C の一般の抽象選択には届かない | No major findings。三つの表示の同値と二種類の証明の失敗を確認 | No major findings。階数一、位相、高い重複、点の検査を確認。ユニタリ性と測度の向きを明記 |
| 新規性・波及 | Major findings。第二の既存未解決課題を動かす成分がない | No major findings。入力全体で選ぶ最大と三接点の組合せが X1 の全奇数長を動かす | No major findings。整数の三次式で別の下界が強い範囲を追記 |
| 工学 | Major findings。公開写像と振り直し費用は無条件で第二設定にならない | No major findings。直結を保てるかの必要条件。手元に旧案を残す場合には使わない | No major findings。一律四方式での審査数に限る。混在について §12.16 を追加 |

[開予想] 軽微修正の再査読は二巡。第一巡で §12.16 の混在案を確認し、
第二巡で同じ符号と同じ費用での再計数を確認した。
3 レーンとも判定は変わらず、563 件の実装と 54 件の条件付き下限を認めた。

[開予想] **水位を上げた箇所。** 一つの直積の大きさ → 単独の三重積 → 許可の重なりを保つ三接点。
最初は五値の加法、次は二値の複素数の基底で破れた。
最後のものは群の表現を持たない整数の三次式でも測定できる。
未証明部が判断を動かす範囲を 65,536 区画の無条件の例から分離した。

| 7 条件 | 第 10 回の判定 |
| --- | --- |
| 1　多世界 | B で充足。有限体・整数・複素・重複・非一様・非可換 |
| 2　一般性・鋭さ | B で充足。§§12.13–14 の非退化と条件別の反例 |
| 3　実在根拠・壁 | B で充足。§§12.4–5, 12.10。片側の評価の拡大は実際の行列でも失敗 |
| 4　新規性・統一性 | B で充足。各部門で使い回せる許可と三つの接点。優先性の未調査範囲は §12.15 |
| 5　波及 | **未達**。B の X1 に直接届く。A と C の今回までの到達点には本命が要らない |
| 6　工学 | B で充足。今の発行単位で続行できるかを 1,024–1,109 バイトの幅で決める |
| 7　査読 | 全体は未通過。B 単独と部分結果は 3 レーン通過 |

| GOAL §5 | 第 10 回の照合 |
| --- | --- |
| 1　一般性 | 文字は名前付きの候補。三値以上、閉路、非線形な整数式と一般環の係数、非単調な許可 |
| 2　既存未解決課題 | B のみ。A の記録率と C の設定表の同型を数に加えない |
| 3①　交換と並列統合 | 他部門の表を読み直さずに局所検査し、任意の組に対して最終条件を守る。未知接続先への打切りは未決 |
| 3②　中間抽象 | 同じ公開要求の一次の像と修復件数の違い、一件に減らせる二案での採否。混在時の最小移行件数は未決 |
| 横断 | 第 5 問の費用は一件の振り直し、第 6 問は合成の持ち上げ、第 8 問は二版と退路。G-143 §29.2 の全列延長・§35.7 の桁損失は記録量だけで決まらない |

[開予想] **残す結果**は B の予想 (12.1)、補題 (12.4), (12.8) と三色への集約、混在可能な移行。
**退ける説明**は、公開同型で修復費用が下がった事実だけで異質な二領域へ波及したとする説明。
**次の一問**は、同時に選び直せる変更が分かっても、その後の未知の分岐で過去の補正を
取り消せないときに、どこまで変更が広がるかを有限の試験で判定できるかである。

</details>

<details>
<summary>第 11 回　先の読取りが分からない場合の有界性と、最初の引渡しの設計</summary>

<a id="causal"></a>
## 13　次の読取りが決まる前に、今の補正を確定できる範囲

### 13.1　第 11 回の出発点（計算前）

[開予想] **A と B に同じ配布規則を使えるか。** 第 10 回で得た (12.1) は、
審査側が今の全部門の値を既に見ている場合の必要量を測る。
ところが、整合した一組を出荷した後で、次期に何がどこから読まれるかは見えない。
一度出荷した全ての経路の値を取り消せないとすれば、記録が十分でも補正が毎期遠くなり得る。

| 舞台 | 一致する観測 | 失われた区別、選び直す人と時点 |
| --- | --- | --- |
| A | [n1029 (101)](../../docs/note/n1029_locality_of_irreversible_change.md) の時刻零では二つの次期要求の区別がない | それぞれに対する補正はある。今回選ぶ担当者は両方に同じ補正を発行する |
| B | 各区画で一人ずつなら変更を元へ戻せる | 残る全員が同時に元へ戻るかは異なる。審査後に手元で別々に選び直す |
| C | 中間を振り直す設定は振替表でも累積表でも一つ | 何を新しく承認するかが違う。移行前に所有を決め、各版の中で相殺する |

[開予想] (101) の $g_0$ は一つである。第 1 期の二つの結果を $y_0,y_1$ とすれば
$y_1-y_0=1$ であり、その後は選ばれた方を $z$ 倍し続ける。
一般には **同じ今の変更から、将来読み得る複数の結果を同時に作る**。
影響が返ってくる位置をまだ知らずに行う変更について、
過去の承認の可否と、後から来る全ての読取りに対して使える有限の変更範囲を分けて測る。

<a id="local-response"></a>
### 13.2　履歴と位置を同時に動かす（計算前）

[開予想] **対象。** $k$ は可換 Noether 環、$S$ は単位的な有限生成可換 $k$ 代数。
有限個の生成元の積で長さ $n$ 以下のものの $k$ 線形包を $S_n$ とする。
格子位置なら各方向への移動とその逆を生成元にする。片方向の処理なら逆は不要。
異なる経路の合流、係数の零化、複数の表示が同じ読みになる場合は $S$ の関係で表す。
有限の型 $i$ は、それまでの履歴から区別できる発行段階を表す。
型ごとに現在の未処理の差 $x\in S^{m_i}$ を持つ。

1. 切替え先、要求の種類などのうち、今見える条件 $e$ が型 $i$ で有限個のうちから外部により指定される。
2. 担当者は、今後に備えて名前付きの候補 $y_j\in S^{m_{i(e,j)}}$ を**全て同時に**決めて発行する。
   現在の読取りが一致するための条件は
   $$
                         A_e x=\sum_{j=1}^{h_e} B_{ej} y_j .                     \tag{13.1}
   $$
   行数、各列数は自由で、係数は $S$ の元。一期の局所可解性
   $\operatorname{im}A_e\subseteq\sum_j\operatorname{im}B_{ej}$ を課す。
3. 後でどれを読むか $j$ が外部で決まり、次は型 $i(e,j)$ と差 $y_j$ になる。
   確定した他の結果も今期分の費用に含める。選ばれなかった結果を後で書き替える権限は不要。
   いずれの型でも止めてよい。同じ観測までの選択は履歴全体に依存してよい。

[開予想] **性質。** 全ての型の各座標の単位変更から始め、先の全ての分岐で、
今の補正も後続の補正も成分が $S_c$ に留まる一様な有限 $c$ があるか。
初めに置ける単位変更の種類を制限しない。移動の生成元を替えても有界性は不変。
等式が全入力に求められる実装で、一個の入力だけに制限して必要条件を出すこともできる。
関数の一つの基底での表示を読むとは限らない。

[開予想] **非線形な選択と関係。** 実装が前もって一定の係数の変換を発行するとは置かない。
多値・非単調な条件や多項式で決まる読取り先の選択は、今区別できる $e$ と
まだ区別できない $j$ に分ける。例えば二つの候補の差が $x$ の場合、
$y_j=g+b_j x$ という一つの $g$ の選択は、$y_2-y_1=(b_2-b_1)x$ にそのまま入る。
固定した $e$ で残る関係が部分加群になることを使う。
二つの独立な未知の補正を掛ける一般の条件がこの形だとはいわない。

### 13.3　同じ入力に対する三つの予測（計算前）

[開予想] **測り方。** $S$ から体 $F$ への単位的環準同型と、$k$ の像を含む
$F$ の付値環 $V$ を取る。全ての型について標準の各単位ベクトルを含む有限生成
$V$ 部分加群 $L_i\subset F^{m_i}$ を探す。試験はただ一つ、
$$
              A_e L_i\ \subseteq\ \sum_j B_{ej} L_{i(e,j)}
                      \qquad(\text{全ての }i,e).                             \tag{13.2}
$$
係数を同じ体に送ってから検査する。$L_i$ は付値の試験ごとに変えてよく、
一つの試験内では全ての読取りで同じものを使う。
$V$ は例えば有理関数で無限遠に極を持たないものの環である。
$x$ の各座標を別々の値で評価するだけでなく、座標間の相殺も格子の選び方に含める。
体への写像で消える係数もあるので、試験は必要条件を与えても十分性が自明ではない。

[開予想] **対立説。** 有界であることの必要十分条件として、次の三つを競わせる。

1. **一つの履歴を先に選ぶ。** 任意の将来列を最初から知ってよければ有界。先に選ぶ列に依存しない上限を要求する。
2. **方向の同時試験。** 格子への移動のとき、各係数の体への特殊化と全ての整数方向で
   (13.2) が成立する。移動を独立変数とし、多項式の各項の位置と指定方向の内積の最大を
   極の次数とする。有理関数には分母の次数を引き、極の次数が 0 以下のものを $V$ に取る。
   一般の表示ではこれを、各生成元の像が零、または同じ一変数の整数冪に定数を掛けたものになる
   体への写像での試験と比較する。この二種類を区別しておく。
3. **全ての付値での同時試験。** 全ての $S\to F,V$ で (13.2) が成立する。
   これが本命である。各分岐で選び直せる範囲、複数の分岐に同じ決定を使う責任、
   複数の方向に同時に起きる相殺を一つの式で扱う。

[開予想] **判別入力。** 一つの型とし、$y_1,y_2$ は次の二つの読取り先。
各説が予測する有界性を並べる。
$k$ が体のとき、下表の $z,w$ は独立な一方向の移動を表す。
方向欄は変数同士の関係を課さない最初の意味である。

| 現在の等式 | 先に列を知る | 方向 | 全付値 |
| --- | --- | --- | --- |
| $zx=y_1+y_2$ | 有界 | 不可 | 不可 |
| $zx=y_1+z(1+w)y_2$ | 有界 | 有界 | 不可。$w=-1$ で残る一方向 |
| $zx=y_1+z^2 y_2$ | 有界 | 有界 | 有界。二期に分ける |
| $zx=y_1+z(1+w+z)y_2$ | 有界 | 有界 | 不可。$w=-1-z$ で判別 |

[開予想] 第一行は次に使わない方へ全て渡せるか、第二行は位置をまたぐ合流で
全ての項が消えるか、第三行は複数の解の選び直し、第四行は新たに作られる関係の検査である。
第四行は $w,z$ を定数倍した単項式や零へ送る試験でも調べる。
二つの変数が同じ進み方をして最高次が消える場合にも、残る定数 1 に着目する。
反証したら、どの観測で見逃したかを記録し、その修正に使わなかった関係で再検査する。

[開予想] **さらに試すもの。** 等式の行数を増やし、各補正先で異なる行列が作用するようにする。
一変数の分数体で分母を使う処理、零因子や冪零元での持ち上げ、
多変数の真部分集合の上でだけ生じる発散を比較する。
本命が正しければ、次数に依存した無限の全履歴の問題が、各付値での有限個の格子の問題に移る。
有効な打切りはこの述語の同値とは別に調べる。B の (12.1) の有無を変えたときに、
同じ分担でこの検査の結果まで変わるかも確認する。

### 13.4　消える成分を先に読んでしまう

[紙上証明済み・査読通過] **手元で使える正確な判定。** (13.1) が有界であることは、
各型で標準基底を含む有限生成 $k$ 部分加群 $W_i\subseteq S^{m_i}$ が存在して
$$
                        A_e W_i\subseteq\sum_j B_{ej} W_{i(e,j)}                  \tag{13.3}
$$
が全て成立することと同値である。
実際、全ての単位変更の有界な戦略で現れる状態の $k$ 線形包を取る。
これは有限生成加群 $S_c^{m_i}$ の部分加群であり、$k$ の Noether 性により有限生成となる。
一つの状態が複数の履歴で現れるならいずれかを取ればよい。
各履歴で外部が今選ぶ $e$ は全て許されるから、和に対しても (13.3) が成り立つ。
逆に各生成元への分解を随時一つ選び、生成元ごとに選んだ解の同じ結合を返せばよい。
分解の一意性も、$k$ 線形な選択が存在することも仮定しない。
この判定は将来の分岐数を外したが、探す $W_i$ の大きさは未定である。

[反証済み no-go] **分岐と方向。** 第一行で先に一つの列を知れば、次に読まない方に移せばよい。
他の行でも分岐を先に知ることの効果と、見えている方向の効果は異なる。
第二・第四行では、最初の候補を選ばれるときに $zx$ を全て第二候補に渡すことは一般にできない。
実際に第二行で $w=-1$、第四行で $w=-1-z$ を代入すれば、
どのように選んでも第一候補の像は $zx$ である。
毎期一番目が読まれる列を初めに知っても発散する。従って表の第二・第四行の
**先に列を知る場合の予測も誤り**である。
第一行はどちらの候補に対しても働く一つの補正がなく、次数が毎期 1 ずつ増える。
最高項を含む方を必ず選べるからである。
第三行は $1,z$ を用い、$1$ なら第一に $z$、$z$ なら第二に 1 を返す。
従って一度で閉じる必要はない。

[反証済み no-go] 第二・第四行の一般の方向試験では $1+w$ または $1+w+z$ の極の次数は
定数項があるので非負である。従って (13.2) は標準格子で通る。
第四行で一変数の単項式または零へ送る場合、$z$ に極がなければ第一候補でよい。
極があれば、$1+w+z$ から定数項と $z$ の項を同時に消すことはできず、
残りの最大次数は非負。これでも通る。全付値の試験は先の関係に沿った代入で失敗を検出する。

[反証済み no-go] **全付値でも失敗する第一の理由。**
独立した二つの反証で、局所的にどの右辺にも応じられることと、
体への変更で応答が増えないことに差が出た。

- 最小の型数、行数、列数、分岐数で $k=\mathbb Z,\ S=(\mathbb Z/4)[t]$、
  $2t x=2 y$。体では両辺零だが、元で選べる $y$ は 2 を法として $tx$ に等しい。
  $1$ から何期でも $t^n$ が強制される。同じことが体 $k$ 上の
  $S=k[a,t]/(a^2)$ で $atx=ay$ にも起きる。
- 整域 $S=\mathbb Z[t]$、二成分で $2t x_1=2y_1+4y_2$。
  2 が零に写れば制限がなく、体で非零なら $e_1,e_2,(t/2)e_2$ の $V$ 線形包が使える。
  元では 2 で割ってから 2 を法として $y_1=t x_1$ が残る。
  体上の $S=k[a,t]$ でも $at x_1=a y_1+a^2 y_2$ が同様である。
  $a$ を消してから $a=0$ としなければこの条件を失う。
- 列一つの整域でも、$S=k[u,v,t]$、$A=uvt,\ B=(uv,u^2t,v^2t)$ なら
  $A^2=B_2B_3$。全ての体への特殊化で $A$ が零か、一方の係数に対する比が $V$ に入る。
  よって標準格子で通る。しかし $uv$ の係数を比較すると $u=v=0$ での第一候補は $t$ 倍。
  他候補が見えなくなるときに、成立し続けるはずの移動まで消していた。

[反証済み no-go] どれも (13.3) があれば、$1$ を含む有限次元の多項式の空間が
$t$ 倍で閉じることになり、$1,t,t^2,\ldots$ の独立性に反する。
一方、同じ $\mathbb Z/4$ の例で $2tx=2y$ を $0=0$ に替えると、
全ての体上で同じ試験結果のまま $y=0$ で成功する。
区別に要るのは元の係数で既に両立した補正の組である。

<details>
<summary>方向と関係に沿う代入の試験</summary>

[有限計算で支持された予想] 整数と法 2, 3, 4, 5, 9、総次数 20 までの各単項式への代入。辞書式順序の係数を 1–3 段で検査し、単項式の特殊化と $z^m$ による周期も別に調べる。

```python
from itertools import product
from math import comb
from collections import Counter
def add(P,Q,p):
    R=P.copy()
    for k,v in Q.items():
        R[k]=(v+R.get(k,0))%p if p else v+R.get(k,0)
        if not R[k]:del R[k]
    return R
def shift(P,i):
    return {k+i:v for k,v in P.items()}
def reduce_to_line(w,p,d):
    # z^a w^b -> z^a (-1)^b or z^a(-1-z)^b
    Z={0:1}
    L={0:-1,1:-1} if w else {0:-1}
    powers=[Z]
    for b in range(d+1):
        a={}
        for k,v in L.items():
            a=add(a,{i+k:c*v for i,c in powers[-1].items()},p)
        powers.append(a)
    for i in range(d+1):
        for b in range(d+1-i):
            R=add(shift(powers[b],i),shift(powers[b+1],i),p)
            if w:R=add(R,shift(powers[b],i+1),p)
            assert not R
            assert max(shift(powers[b],i))<=i+b
for p in (0,2,3,4,5,9):
    for w in (0,1):
        reduce_to_line(w,p,20)
    print('coefficient ring, specializations checked',p,2*comb(22,2))
for d in (1,2,3):
    vals=list(product(range(-2,3),repeat=d))
    zero=(0,)*d
    counts=[0]*4
    for a,b in product(vals,repeat=2):
        addv=lambda x,y:tuple(u+v for u,v in zip(x,y))
        upper=[zero,max(zero,addv(a,max(zero,b))),
               max(zero,addv(a,a)),max(zero,addv(a,max(zero,a,b)))]
        for i,u in enumerate(upper):
            counts[i]+=int(a<=u)
    assert counts[0]<len(vals)**2 and counts[1:]==[len(vals)**2]*3
    print('generic directions',d,counts)
# monomial specializations in the fourth example
for p in [2,3,5]:
    count=0
    for a in range(1,9):
        for b,c,e in product(range(-8,9),range(1,p),range(p)):
            P=add(add({0:1},{a:c},p),{b:e},p)
            assert P and a+max(P)>=a
            count+=1
    print('finite monomial tests',p,count)
for m in range(2,8):
    # All column choices at z^i, i=0,...,m-1, each usable as early output
    # in z x=y_1+z^m y_2. Only one output contains a nonzero column.
    for i in range(m):
        j=(i+1)%m
        assert j+m*(i==m-1)==i+1
    print('invariant span',m,list(range(m)))
```

```text
coefficient ring, specializations checked 0 462
coefficient ring, specializations checked 2 462
coefficient ring, specializations checked 3 462
coefficient ring, specializations checked 4 462
coefficient ring, specializations checked 5 462
coefficient ring, specializations checked 9 462
generic directions 1 [15, 25, 25, 25]
generic directions 2 [325, 625, 625, 625]
generic directions 3 [7875, 15625, 15625, 15625]
finite monomial tests 2 272
finite monomial tests 3 816
finite monomial tests 5 2720
invariant span 2 [0, 1]
invariant span 3 [0, 1, 2]
invariant span 4 [0, 1, 2, 3]
invariant span 5 [0, 1, 2, 3, 4]
invariant span 6 [0, 1, 2, 3, 4, 5]
invariant span 7 [0, 1, 2, 3, 4, 5, 6]
```

</details>

<details>
<summary>体の例と二成分の例</summary>

[有限計算で支持された予想] 有限体への 208 例、辞書式順序での 28,561 例、係数による照合 262,208 例。次数 8 以下の空間内での部分空間も全列挙。

```python
from itertools import product


def field_tests():
    cases = 0
    for p in (2, 3, 5, 7, 11):
        for x, t in product(range(p), repeat=2):
            def a(u, v):
                return (t * x * u) % p

            def b(u, v):
                return (t * u + t**2 * v) % p

            for u, v in ((1, 0), (0, 1)):
                assert a(u, v) == b(x * u, 0)
            if t:
                w = (0, x * pow(t, -1, p) % p)
                assert a(1, 0) == b(*w)
                assert a(0, 1) == a(*w) == 0
            else:
                assert a(1, 0) == b(1, 0) == b(0, 1) == 0
            cases += 1
    return cases


def valuation_tests():
    # x,t が非零。Z^2 の辞書式順序を使い v(A L) >= v(B L) を比較。
    cases = 0
    for a, b, c, d in product(range(-6, 7), repeat=4):
        second = min((0, 0), (a - c, b - d))
        rhs = min((c, d), (2 * c + second[0], 2 * d + second[1]))
        assert (a + c, b + d) >= rhs
        cases += 1
    return cases


def coefficient_tests():
    # x 多項式をビット列、t 多項式を係数タプルで表現。
    # n=2 は I の等式、n=4 は II を (t^4) で還元した必要条件。
    cases = 0
    for n in (2, 4):
        for tail in product(range(4), repeat=3 * (n - 1)):
            u, v, w = tail[0::3], tail[1::3], tail[2::3]
            lhs = (0,) + tuple(s << 1 for s in u)
            rhs = (0,) + tuple(v[i] ^ (w[i - 1] if i else 0)
                               for i in range(n - 1))
            if lhs == rhs:
                assert u[0] << 1 == v[0]
            cases += 1
    return cases


def subspaces(degree):
    # 最高次をピボットとする一意な簡約基底。定数 1 は必ずピボット。
    if degree == 0:
        yield (1,), 0
        return
    bit = 1 << degree
    for basis, free in subspaces(degree - 1):
        yield basis, free | bit
        lower = free
        while True:
            yield basis + (bit | lower,), free
            if lower == 0:
                break
            lower = (lower - 1) & free


def obstruction_tests():
    total = survivors = 0
    for basis, free in subspaces(8):
        total += 1
        # x 倍後に次数を切り捨てず、全基底の最高次数を越えることを照合。
        candidate = basis[-1] << 1
        for row in reversed(basis):
            candidate = min(candidate, candidate ^ row)
        if candidate == 0:
            survivors += 1
    assert (total, survivors) == (417199, 0)
    return total, survivors


if __name__ == "__main__":
    print("field assignments:", field_tests())
    print("lexicographic value assignments:", valuation_tests())
    print("coefficient assignments:", coefficient_tests())
    print("projected subspaces, survivors:", obstruction_tests())
```

```text
field assignments: 208
lexicographic value assignments: 28561
coefficient assignments: 262208
projected subspaces, survivors: (417199, 0)
```

</details>

<details>
<summary>整数と零因子、整域の例の係数</summary>

[有限計算で支持された予想] 順に法 4 の一変数、整数二成分、$A=2ut,B=(2u,u^2t,4t)$、$a^2=\pm4$ で $A=at,B=(a,2t)$、上の $uvt$ の例。有限商へ先に移すのは係数抽出の検算だけである。$t^n=0$ を置くと無限の発散も消えるので、最後は得られる空間が切断全体になることを検査した。

```python
from itertools import combinations, product


def quotient(n, modulus, variables, coefficients):
    """(Z/modulus)[t,x_1,...,x_d]/(t^n, x_i^2) の元を全列挙。

    x_i の積をビット集合で、各項を (係数, t の指数, ビット集合) で表す。
    例 4 の a は mod 2 で a^2=0 になる。
    """
    width = 1 << variables
    size = n * width
    top = width - 1

    def times(term, w):
        scalar, shift, mask = term
        out = [0] * size
        for source in range(size - shift * width):
            if not source & mask:
                out[source + shift * width + mask] = (scalar * w[source]) % modulus
        return tuple(out)

    def embed(u):
        values = [0] * size
        for i, c in enumerate(u):
            values[i * width + top] = c * (modulus // 2)
        return tuple(values)

    a, b, *rest = coefficients
    zero = (0,) * size
    assert len({embed(u) for u in product(range(2), repeat=n)}) == 2**n
    for w in product(range(modulus), repeat=size):
        u = tuple(c % 2 for c in w[::width])
        assert times(b, w) == embed(u)
        assert times(a, w) == embed((0,) + u[:-1])
        assert all(times(c, w) == zero for c in rest)
    return modulus**size


def projected_subspaces(n):
    """1 を含む F_2[t]/(t^n) の全線形部分空間を行簡約形で一度ずつ列挙。"""
    for rank in range(1, n + 1):
        for tail in combinations(range(1, n), rank - 1):
            pivots = (0,) + tail
            free = [(i, j) for i in tail for j in range(i + 1, n) if j not in pivots]
            for entries in product(range(2), repeat=len(free)):
                rows = {i: 1 << i for i in pivots}
                for (i, j), bit in zip(free, entries):
                    rows[i] |= bit << j
                yield rows


def stable(rows, n):
    for row in rows.values():
        v = (row << 1) & ((1 << n) - 1)
        for pivot, basis in rows.items():
            if v & (1 << pivot):
                v ^= basis
        if v:
            return False
    return True


def main():
    # x_i^2 に対応する項は既に 0。例 2 は A の第 2 成分が 0。
    cases = [
        ("1,2", 4, 0, [(2, 1, 0), (2, 0, 0), (4, 0, 0)]),
        ("3", 4, 1, [(2, 1, 1), (2, 0, 1), (4, 1, 0)]),
        ("4±", 2, 1, [(1, 1, 1), (1, 0, 1), (2, 1, 0)]),
        ("5", 2, 2, [(1, 1, 3), (1, 0, 3)]),
    ]
    for label, modulus, variables, coefficients in cases:
        count = sum(quotient(n, modulus, variables, coefficients) for n in range(1, 5))
        print(f"例 {label}、n=1..4 の有限商で係数抽出 {count} 元を検算")
    totals = [1, 2, 5, 16, 67, 374, 2825, 29212]
    for n, expected in enumerate(totals, 1):
        total = 0
        ranks = []
        for rows in projected_subspaces(n):
            total += 1
            if stable(rows, n):
                ranks.append(len(rows))
        assert total == expected and ranks == [n]
        print(f"n={n}、1 を含む部分空間 {total} 個、t で安定なものの次元一覧 {ranks}")


if __name__ == "__main__":
    main()
```

```text
例 1,2、n=1..4 の有限商で係数抽出 340 元を検算
例 3、n=1..4 の有限商で係数抽出 69904 元を検算
例 4±、n=1..4 の有限商で係数抽出 340 元を検算
例 5、n=1..4 の有限商で係数抽出 69904 元を検算
n=1、1 を含む部分空間 1 個、t で安定なものの次元一覧 [1]
n=2、1 を含む部分空間 2 個、t で安定なものの次元一覧 [2]
n=3、1 を含む部分空間 5 個、t で安定なものの次元一覧 [3]
n=4、1 を含む部分空間 16 個、t で安定なものの次元一覧 [4]
n=5、1 を含む部分空間 67 個、t で安定なものの次元一覧 [5]
n=6、1 を含む部分空間 374 個、t で安定なものの次元一覧 [6]
n=7、1 を含む部分空間 2825 個、t で安定なものの次元一覧 [7]
n=8、1 を含む部分空間 29212 個、t で安定なものの次元一覧 [8]
```

</details>

[反証済み no-go] **現在見える分岐と未確定の分岐がともに要る例。**
第三の反証側も $uvt$ に至り、二型二成分に広げた。最初の型では相手が
$P=E_{21},E_{12}$ を指定し、先ほどの等式を成分ごとに $uvt\,P x$ の左辺で用いる。
どの行先も第二の型。そこでは $y_1=E_{22}x,\ y_2=E_{11}x$ を同時に要求し、
どちらを読むかは発行後に決まり、第一の型に戻る。
最初の第一成分から $P$ を交互にし、第一の型の読取りで常に第一候補、
第二の型では残った座標を選べば、二期に一度 $t$ 倍が残る。
一方 $P$ を固定すれば二回目には消え、第二の型で読む側だけを固定しても
同じ側を二度続けて読めば切れる。いずれも第一の型では第一候補に $tPx$ を置けばよい。

<details>
<summary>履歴を通じた補正の最大不動点と全状態の比較</summary>

[有限計算で支持された予想] 二元体上、半径 0–8 を中心に 8 種類の係数系で 331 通りのゲームを計算し、24 例は全状態でも照合。出力の数値は初めて応じられない手数。基底変換と切断を区別した。

```python
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from math import comb

# 多項式を非零単項式の集合で持つ。基礎体は F_2。
ZERO = frozenset()


@dataclass(frozen=True)
class Ring:
    name: str
    nvar: int
    power: int = 0

    def mon(self, *exps):
        return self.reduce(exps + (0,) * (self.nvar - len(exps)))

    @lru_cache(None)
    def reduce(self, mon):
        assert len(mon) == self.nvar
        # t,a,b あるいは t,a,d。base3 では k=F_2[d]/d^3。
        if self.name in ("poly", "cut", "base3", "dual", "laurent"):
            if self.name == "cut" and mon[0] >= self.power:
                return ZERO
            if self.name == "dual" and mon[1] >= 2:
                return ZERO
            if self.name == "base3" and mon[2] >= 3:
                return ZERO
        elif self.name in ("domain", "split"):
            # t,u,v,s。tu=s, v^2=s^2+su (+vu)。先頭単項式 tu と v^2 は互いに素。
            t, u, v, s = mon
            h = min(t, u)
            if h:
                return self.reduce((t-h, u-h, v, s+h))
            if v >= 2:
                ans = self.reduce((t, u, v-2, s+2)) ^ self.reduce((t, u+1, v-2, s+1))
                if self.name == "split":
                    ans ^= self.reduce((t, u+1, v-1, s))
                return ans
        elif self.name == "norm":
            # t,u,z。z^2=t^2+t。
            t, u, z = mon
            if z >= 2:
                return self.reduce((t+2, u, z-2)) ^ self.reduce((t+1, u, z-2))
        else:
            raise ValueError(self.name)
        return frozenset((mon,))

    @lru_cache(None)
    def mul(self, x, y):
        out = ZERO
        for a in x:
            for b in y:
                out ^= self.reduce(tuple(i+j for i, j in zip(a, b)))
        return out

    @lru_cache(None)
    def basis(self, c):
        # 正規化で長さは増えない。Laurent の生成元は t,t^-1,a,b。
        vals = [range(c+1)] * self.nvar
        if self.name == "base3":
            vals[-1] = range(3)
        if self.name == "laurent":
            vals[0] = range(-c, c+1)
        return tuple(sorted(m for m in product(*vals)
                            if sum(map(abs, m[:2] if self.name == "base3" else m)) <= c
                            and self.reduce(m) == {m}))


@dataclass(frozen=True)
class Move:
    lhs: tuple
    # 各項は行先の型、右辺行列、以後も選択対象か。
    rhs: tuple


def matmul(r, a, b):
    def dot(xs, ys):
        total = ZERO
        for x, y in zip(xs, ys, strict=True):
            total ^= r.mul(x, y)
        return total
    return tuple(tuple(dot(row, col) for col in zip(*b, strict=True)) for row in a)


def data(r, repair=False):
    t, u = r.mon(1), r.mon(0, 1)
    if r.name in ("poly", "laurent", "cut", "base3"):
        a, b = u, r.mon(0, 0, 1)
        u = r.mul(a, b)
        extra = (r.mul(t, r.mul(a, a)), r.mul(t, r.mul(b, b)))
    elif r.name == "dual":
        extra = ()
    elif r.name in ("domain", "split"):
        extra = (r.mon(0, 0, 1),)
    elif r.name == "norm":
        extra = (r.mon(0, 1, 1),)
    else:
        raise ValueError(r.name)
    w = r.mul(t, u)
    if len(extra) == 2:
        assert r.mul(w, w) == r.mul(*extra)
    elif len(extra) == 1:
        v, = extra
        assert r.mul(v, v) == (r.mul(w, w) ^ r.mul(w, u)
                               ^ (r.mul(v, u) if r.name == "split" else ZERO))
    else:
        assert not r.mul(w, w)
    return w, (u,) + extra + ((r.mul(t, w),) if repair else ())


def make_game(r, scalar=False, first=None, second=None, repair=False, shear=0):
    w, bs = data(r, repair)
    if scalar:
        return (1,), ((Move(((w,),), tuple((0, ((b,),), True) for b in bs)),),)
    z, one = ZERO, r.mon()
    h = r.mon(shear) if shear else z
    # 型別の可逆な基底変換。非定数のとき次数上限を保たない。
    us = (((one, h), (z, one)), ((one, z), (h, one)))
    def transform(m, i):
        return matmul(r, m, us[i])
    # 型 0 では e が E21 と E12 を切り替える。
    a = (((z, z), (w, z)), ((z, w), (z, z)))
    rhs = tuple((1, transform(((b, z), (z, b)), 1), True) for b in bs)
    moves0 = tuple(Move(transform(m, 0), rhs) for e, m in enumerate(a)
                   if first in (None, e))
    # 型 1 では二つを同時に提出し、相手が提出後に行先を決定。
    # j を固定する負荷試験でも、未選択の補正は S_c に制限する。
    b = ((z, z), (z, one), (one, z), (z, z))
    inj = (((one, z), (z, one), (z, z), (z, z)),
           ((z, z), (z, z), (one, z), (z, one)))
    moves1 = (Move(transform(b, 1), tuple(
        (0, transform(m, 0), second in (None, j)) for j, m in enumerate(inj))),)
    return (2, 2), (moves0, moves1)


def linear(cols, x):
    out = 0
    while x:
        bit = x & -x
        out ^= cols[bit.bit_length()-1]
        x ^= bit
    return out


def prepare(r, c, dims, game):
    basis = r.basis(c)
    ix = basis.index((0,) * r.nvar)
    full = tuple(tuple(1 << i for i in range(len(basis)*d)) for d in dims)
    starts = tuple(tuple(1 << (len(basis)*j+ix) for j in range(d)) for d in dims)
    def one_move(move):
        # 出力多項式の次数は切り捨てない。左右同じ行・同じ単項式を同じビットに割り当てる。
        out = {}
        def cols(m):
            assert len(m) == len(move.lhs)
            def column(j, b):
                image = 0
                for k, row in enumerate(m):
                    for a in r.mul(row[j], frozenset((b,))):
                        image ^= 1 << out.setdefault((k, a), len(out))
                return image
            return tuple(column(j, m0) for j in range(len(m[0])) for m0 in basis)
        return cols(move.lhs), tuple((s, cols(b), active) for s, b, active in move.rhs)
    return full, starts, tuple(tuple(map(one_move, moves)) for moves in game)


def insert(table, x, label=0):
    while x:
        p = x.bit_length() - 1
        if p not in table:
            table[p] = x, label
            return None
        col, track = table[p]
        x ^= col
        label ^= track
    return label


def contains(vectors, starts):
    table = {}
    for x in vectors:
        insert(table, x)
    return all(insert(table, x) is not None for x in starts)


def predecessor(space, lhs, rhs, old, full):
    table, kept = {}, []
    for j, cols, active in rhs:
        for x in (old if active else full)[j]:
            insert(table, linear(cols, x))
    # A x が右辺像の和に入るような x を、消去の際に同時に復元。
    for x in space:
        dep = insert(table, linear(lhs, x), x)
        if dep is not None:
            kept.append(dep)
    return tuple(kept)


def expand(space):
    xs = [0]
    for v in space:
        xs += [x ^ v for x in xs]
    return set(xs)


def exhaustive_step(oldsets, game, fullsets):
    # 小例用。直積の全補正を列挙し、同時選択・全 e・全 j の順で調べる。
    nextsets = []
    for i, moves in enumerate(game):
        kept = set(oldsets[i])
        for lhs, rhs in moves:
            sums = {0}
            for j, cols, active in rhs:
                images = {linear(cols, x) for x in (oldsets if active else fullsets)[j]}
                sums = {a ^ b for a in sums for b in images}
            kept = {x for x in kept if linear(lhs, x) in sums}
        nextsets.append(kept)
    return nextsets


def solve(r, c, brute=False, **options):
    full, starts, game = prepare(r, c, *make_game(r, **options))
    old, lost = full, None
    if brute:
        fullsets = sets = list(map(expand, full))
    for depth in range(1, 2 + sum(map(len, full))):
        nxt = []
        for i, moves in enumerate(game):
            space = old[i]
            for lhs, rhs in moves:
                space = predecessor(space, lhs, rhs, old, full)
            nxt.append(space)
        if brute:
            sets = exhaustive_step(sets, game, fullsets)
            assert sets == list(map(expand, nxt))
        if lost is None and any(not contains(vs, units)
                                for vs, units in zip(nxt, starts)):
            lost = depth
        if tuple(map(len, old)) == tuple(map(len, nxt)):
            return lost, depth, tuple(map(len, nxt))
        old = nxt
    raise AssertionError("下降列が次元の上限内で停止しなかった")


def weight_sample(rank):
    # 値群は辞書式 Z^rank、None は元が 0。多項式の主例、全て単項式。
    vals = [None] + list(product(range(-2, 3), repeat=rank))
    def val(*factors):
        if None in factors:
            return None
        return tuple(map(sum, zip(*factors)))
    checked = fail_control = 0
    for t, a, b in product(vals, repeat=3):
        x = val(t, a, b)
        ys = (val(a, b), val(t, a, a), val(t, b, b))
        assert x is None or any(y is not None and y <= x for y in ys)
        if x is not None and all(y is None or y > x for y in ys[:-1]):
            fail_control += 1
        checked += 1
    assert fail_control
    print("weights", rank, "pass", checked, "drop-last rejects", fail_control)


def main():
    for rank in (1, 2):
        weight_sample(rank)
    rings = (Ring("poly", 3), Ring("laurent", 3), Ring("dual", 2),
             Ring("domain", 4), Ring("split", 4), Ring("base3", 3),
             Ring("norm", 3), Ring("cut", 3, 5))
    checks = brute_checks = 0
    print("c=0..8, '-' は最大不動点が全標準基底を含む。数字は最初の敗北手数。")
    def check(r, c, expected, brute=False, **options):
        nonlocal checks, brute_checks
        got, depth, dims = solve(r, c, brute=brute, **options)
        assert expected == got, (r, c, options, got, expected, depth, dims)
        checks += 1
        brute_checks += int(brute)
        return "-" if got is None else str(got)
    for r in rings:
        bound = {"norm": 1, "cut": r.power-1}.get(r.name, 100)
        for scalar in (True, False):
            line = []
            for c in range(9):
                exp = None if c >= bound else (c+1 if scalar else 2*c+1)
                brute = (c == 0 or (scalar and c == 1 and r.name != "base3")
                         or (r.name == "dual" and c == 1))
                line.append(check(r, c, exp, brute, scalar=scalar))
            print(r.name, "scalar" if scalar else "two-type", *line)
        for c in (0, 1, 2, 5):
            check(r, c, 1 if c == 0 else None, repair=True)
            for j in (0, 1):
                check(r, c, 1 if c == 0 else None, first=j)
                check(r, c, 1 if c == 0 else (3 if c == 1 and bound > 1 else None), second=j)
    for d in (1, 2, 3):
        # 変換ありでは、型 1 から e1 で始めるだけでも最初の手で次数 2d に達する。
        r = rings[0]
        row = []
        for c in range(9):
            lost, depth, dims = solve(r, c, shear=d)
            n = c - 2*d
            assert lost == (1 if n < 0 else 2*n + 2 - (n % 2))
            # (a,b) に入る単項式は a と b を交換する補正で生き残る。
            # 変換前の両座標に対する次数は c-d 以下。
            dim = 2*(comb(c-d+3, 3) - (c-d+1)) if c >= d else 0
            assert dims == (dim, dim)
            row.append(lost)
            checks += 1
        print("poly shears", d, *row)
    print("fixed-point games", checks, "exhaustive cross-checks", brute_checks)


if __name__ == "__main__":
    main()
```

```text
weights 1 pass 216 drop-last rejects 20
weights 2 pass 17576 drop-last rejects 3600
c=0..8, '-' は最大不動点が全標準基底を含む。数字は最初の敗北手数。
poly scalar 1 2 3 4 5 6 7 8 9
poly two-type 1 3 5 7 9 11 13 15 17
laurent scalar 1 2 3 4 5 6 7 8 9
laurent two-type 1 3 5 7 9 11 13 15 17
dual scalar 1 2 3 4 5 6 7 8 9
dual two-type 1 3 5 7 9 11 13 15 17
domain scalar 1 2 3 4 5 6 7 8 9
domain two-type 1 3 5 7 9 11 13 15 17
split scalar 1 2 3 4 5 6 7 8 9
split two-type 1 3 5 7 9 11 13 15 17
base3 scalar 1 2 3 4 5 6 7 8 9
base3 two-type 1 3 5 7 9 11 13 15 17
norm scalar 1 - - - - - - - -
norm two-type 1 - - - - - - - -
cut scalar 1 2 3 4 - - - - -
cut two-type 1 3 5 7 - - - - -
poly shears 1 1 1 2 3 6 7 10 11 14
poly shears 2 1 1 1 1 2 3 6 7 10
poly shears 3 1 1 1 1 1 1 2 3 6
fixed-point games 331 exhaustive cross-checks 24
```

</details>

### 13.5　体に移す前に解を求めても、付値ごとに別の備えを選ぶと失敗する

[反証済み no-go] **型一つ、読取り二つ、出力二つ。**
任意の体 $k$ 上で $S=k[z^{\pm1},w^{\pm1}]$ とする。一つの式
$$
 \begin{pmatrix}z&0\\0&z^{-1}\end{pmatrix}x
      =y_1+\begin{pmatrix}0&w\\1&0\end{pmatrix}y_2                            \tag{13.4}
$$
を繰り返す。どの $y_2$ でも第一候補が定まり、任意の特殊化の後もこの形を保つ。
(13.2) はどの付値でも通る。実際、$z^{-1}\in V$ なら
$L=V e_1+(V+(z/w)V)e_2$ でよい。第一成分を第二候補の第二成分に、
第二成分を第一候補のまま送れる。$z\in V$ なら
$L=(V+z^{-1}V)e_1+V e_2$ を使い、第一成分を第一候補のまま、
第二成分を第二候補の第一成分に送ればよい。

[反証済み no-go] ところが (13.3) なら、$W$ の二成分への射影を $P,Q$ として
$$
                    zP\subseteq P+wQ,\qquad z^{-1}Q\subseteq Q+P.              \tag{13.5}
$$
それぞれに現れる $w$ の最小指数を $a,b$ とする。$a\le b$ なら第一式の $w^a$ の係数を取ると、
$P$ のその係数の有限次元の非零空間が $z$ 倍で閉じる。
$a>b$ なら第二式の $w^b$ により $Q$ のその係数の空間が $z^{-1}$ 倍で閉じる。
いずれも不能である。右上の $w$ を 1 に替えれば、
$P=\operatorname{span}_k(1,z^{-1}),\ Q=\operatorname{span}_k(1,z)$ で
置き換えた後の (13.5) が通り、二成分の直和で全条件を満たす。
各付値で個別に可否を答えるだけではこの二例が区別できない。

[紙上証明済み・査読通過] **正確な発散の速さ。**
一度の (13.4) の発行を一期とする。半径は $z^a w^b$ について $|a|+|b|$、
最初の単位変更はどちらの成分の原点でもよい。
半径 $c=0$ では一期にも届かない。整数 $c\ge1$ で保証できる期間はちょうど
$$
                                2c^2-2c+1 .                                    \tag{13.6}
$$
従って必要な半径は期間 $N$ に対し $\sqrt{N/2}+O(1)$。
[n1029 §9.2](../../docs/note/n1029_locality_of_irreversible_change.md) の中心元の圧縮や
同 §9.1 の非周期な時刻指定を使わず、同じ可換な移動を毎期使ってもこの速さになる。

[紙上証明済み・査読通過] 第一成分で一つの非零項を追うと、$a$ が 1 増えた後で、
第一候補なら同じ成分、第二候補なら $b$ が 1 減って第二成分へ移る。
第二成分なら $a$ が 1 減り、第二候補を読まれる場合に限って第一成分へ移る。
左辺の一項が非零なので、右辺でそれを供給する二項の少なくとも一方が非零である。
担当者が任意の多項式を発行しても、外部はその一方を選んで追い続けられる。
逆に担当者が一項だけを残し、他方を零にすれば、外部が零を選んだ場合はその後も零でよい。
よってこの二方向の道の最大長がちょうど保証期間になる。

[紙上証明済み・査読通過] 第一成分から始め、第一から第二へ移る回数を $d$ とする。
$j$ 回目に移った直後の横位置は $c-j$ 以下、
次に第一へ戻る横位置は $-(c-j)$ 以上である。
最後の位置で第一に戻っていなければ最後の部分の長さはさらに短いか同じである。
最大長は横位置の増減を足して
$$
      2\sum_{j=1}^d 2(c-j)+(c-d)
          = c+4cd-2d^2-3d
$$
以下である。整数 $0\le d\le c$ での最大は $d=c-1$。
その都度上の両端で切替え、最後まで進めば等号になる。
第一から始めるものに比べ、第二から始めるものは最初に左端 $-c$ まで動いて第一へ移り、
先ほどの最初の進行を $c$ 延ばせる。上限も同じく $2c$ 増すだけである。
従って保証すべき二者の小さい方は (13.6) となる。

<details>
<summary>二つの成分と全ての移動の列の検算</summary>

[有限計算で支持された予想] 半径 0–12 の原点から次の全ての端点を計算。最初の二数は和の距離、後の二数は最大値の距離。後者は比較用。

```python
from itertools import product

def successors(x):
    i,a,b=x
    step=1-2*i
    return [(i,a+step,b),(1-i,a+step,b-1+i)]
def survival(c,diamond):
    def good(x):
        _,a,b=x
        return (abs(a)+abs(b) if diamond else max(abs(a),abs(b)))<=c
    best=[]
    for s in [0,1]:
        paths={(s,0,0)}
        n=-1
        while paths:
            n+=1
            paths={y for x in paths for y in successors(x) if good(y)}
            assert n<=8*(c+1)**2
        best.append(n)
    return best
for c in range(13):
    l=survival(c,True)
    s=survival(c,False)
    print(c,l,s)
    assert l==([2*c*c-2*c+1,2*c*c+1] if c else [0,0])
    assert s==[4*c*c+c,4*c*c+3*c]
```

```text
0 [0, 0] [0, 0]
1 [1, 3] [5, 7]
2 [5, 9] [18, 22]
3 [13, 19] [39, 45]
4 [25, 33] [68, 76]
5 [41, 51] [105, 115]
6 [61, 73] [150, 162]
7 [85, 99] [203, 217]
8 [113, 129] [264, 280]
9 [145, 163] [333, 351]
10 [181, 201] [410, 430]
11 [221, 243] [495, 517]
12 [265, 289] [588, 612]
```

</details>

### 13.6　二つの失敗を同じ試験に入れる（新しい検算の前）

[開予想] **提案。** 第一の例では、式から本当に選べた応答を特殊化する必要がある。
第二の例では、$w$ の最小指数まで同じ二つの観測に対し、$z$ だけで違う判断をしたことが問題だった。
そこで、有限個の測定に対し、位置や成分の組を一度だけ決めることにする。
§12.1 で同じ記録の後の応答を一つに固定したのに対して、
今回は同じ係数の世界を見ている複数の測定の間で備えを共有する。

[開予想] (13.1) の右辺の全列を一つに並べた行列を $B_e$ とする。
$A_e=B_e P_e$ と書き、$B_e$ の核の生成列を $G_e$ とする。
像の仮定と Noether 性からいずれも元の環で選べる。
発行可能な組は、成分を全て一列にしたとき
$$
                          (y_j)_j=P_e x+G_e u .                                \tag{13.7}
$$
同じ解集合を生成する限り、$P_e$ の差は $G_e$ の像にあり、$G_e$ の列は相互に
$S$ 係数の結合になる。従って (13.7) を体に送って使う方法はこれらの選択に依存しない。
(13.4) では右の第一行列が単位行列なので、この手続きだけでは失敗例が残る。

[開予想] **複数の付値での条件。** 任意の素イデアル $\mathfrak p\subset S$ ごとに
$F=\operatorname{Frac}(S/\mathfrak p)$ とする。$k$ の像を含む $F$ の付値環を
$V_1,\ldots,V_s$ と有限個同時に取る。
各型で標準基底を含む**一つの有限集合** $T_i\subset F^{m_i}$ があり、
各 $\ell$ で $L_{i\ell}=V_\ell T_i$ として
$$
             P_e L_{i\ell}\subseteq
             \Big(\bigoplus_j L_{i(e,j),\ell}\Big)+G_e F^{h'_e}                \tag{13.8}
$$
を満たすことを要求する。$h'_e$ は $G_e$ の列数である。
$P_e,G_e$ はここだけ $F$ に送ったものを使う。
発行に用いる係数や $u$ は $\ell$ に依存してよい。
必要性は (13.3) の生成元をそのまま送ればよい。問題はその逆である。
特に、$V_\ell$ が同じ付値環に含まれるとき、
そこまで係数を広げるとどの $L_{i\ell}$ も同じになる。

[開予想] **格上げした本命。** 全ての有限族に対する (13.8) と有界性は同値か。
一つの族で失敗が分かるという予想である。$s$ や各 $T_i$ の大きさの一様上限はまだ置かない。
競合させるのは、二つずつで十分という説と、付値以前に元の全係数の有限集合が要り、
どんな有限の付値族も区別に失敗し得るという説である。

[開予想] **この提案に使わなかった入力での判別。** $r$ 種類の区画を巡回し、
$k$ を少なくとも $r$ 個の元のある体、$S=k[t,x,w,w^{-1}]$ とする。
$\alpha_i$ は相異なる定数。各型は一成分で、次の第一、第二候補はこの型、
第三は次の型の読取りである。
$$
                 t p_i=y_1+t(x-\alpha_i)y_2+w y_3 .                           \tag{13.9}
$$
最後の係数を 1 に替えた場合も試す。
二つずつで十分なら、$r=3$ で三つの区画を同時に使う障害はないはずである。
これに対し (13.8) では、どの測定でも $x-\alpha_i$ が小さくなる場所は高々一つ。
同じ $w$ の指数を見る $r$ 個の測定が初めて一周し、一個ずつ最小指数が下がって破れると予測する。
最後の係数が 1 なら、その議論は通らなくなるので、成否を改めて調べる。
一方、(13.4) の $w=1$ のような明示的な成功例まで落とせば、提案を退ける。
第三説には、一般の行列と、この式の係数を位置の移動以外の観測で縛った場合も使う。
一つの有限族でも失敗するのか、全有限族でも不足するのかを検査する。

### 13.7　どの二つにも対応できるのに、全体では対応できない

[紙上証明済み・査読通過] **旧例を見分けられるか。** §13.4 の法 4 の例は、先に $y=tx+2u$ と書いてから
2 を零にする。$\mathbb Z[t]$ の例は $y_1=t x_1-2 y_2$ と書いて同じことをする。
どちらも残る $t$ の無限遠で一つの付値から失敗する。
$a$ でも同様で、$uvt$ の例でも核の第一成分は $(u,v)$ に入るので $u=v=0$ の後に
第一成分に $t$ 倍が残る。いずれも非零な有限生成格子の第一成分の最小付値が下がってしまう。
交互に動く二型の例では四期ごとに同じ成分へ $t^2$ 倍が戻る。

[紙上証明済み・査読通過] (13.4) は $\mathfrak p=0$ で、先に $w$ の位数を測り、
次に先頭係数の $z$ の無限遠と零の位数をそれぞれ測る二つの辞書式付値を使う。
共通の生成集合の第一、第二成分の $w$ の最小指数を $a,b$ とする。
無限遠では第一成分の最小付値を $z$ 倍が下げる。これを $w$ 倍した第二成分から供給するには
$a\ge b+1$ が必要。零で同じことを逆にすれば $b\ge a$ が必要で矛盾する。
一つずつでは常に成功した。$w=1$ の変更では §13.5 の四つの生成元が全付値を同時に通る。

[反証済み no-go] **判別入力の答え。** (13.9) の第三係数を $d$ と記す。
相異なる $\alpha_i$ を持つ任意の $r\ge2$ で、$d=w,1,tw$ のどれでも、
$r-1$ 個までは全ての試験に成功し、ちょうど $r$ 個で失敗が見える。
$d=t$ では $y_3=p_i$ だけで有界。従って測定の個数を二つに固定する説は破れる。
また $w$ を消せば成功に変わるという §13.5 の挙動はここでは再現しない。

[紙上証明済み・査読通過] 実際、各付値で $t\in V$ なら第一候補に $tp_i$、
$x-\alpha_i$ が非零で逆数が $V$ に入るなら第二候補に $p_i/(x-\alpha_i)$ を発行する。
両方とも使えないときだけ、$i$ から次の型に $(t/d)p_i$ を渡す。
この場合は $t\ne0$。一つの付値でこの最後の処理に頼る型は高々一つである。
二つの $x-\alpha_i$ の差は必ず単元だからである。
全測定で使う最後の移動を合わせても、$r-1$ 個以下なら閉路ができない。
各型に、そこに至るこの移動の道の長さ $b$ ごとに $(t/d)^b$ を用意すればよい。
長さ 0 も含め、移動がなければ 1 だけとする。この構成は全ての $\mathfrak p$ で通用する。

[紙上証明済み・査読通過] 逆は $\mathfrak p=0$ で示す。$d=w,tw$ なら
$w$ の零での位数、$t$ の無限遠での位数、$x=\alpha_i$ での位数をこの順で合成した
$r$ 個の付値を使う。$d=1$ なら最初の測定を省く。各型の共通の生成集合について
最初の段の最小値を $a_i$ とする。型 $i$ 用の付値での全段を通じた最小値を $b_i$ とする。
左辺の最小値 $v_i(t)+b_i$ は第一、第二のいずれが供給できる値よりも真に小さい。
第三が供給するには最初の段で少なくとも
$$
                                 a_i\ \ge\ 1+a_{i+1}                            \tag{13.10}
$$
が必要である。$d=1$ の場合には $t$ が最初の段で下がる分がこの 1 に当たる。
一周して矛盾する。右辺の第一係数が 1 なので、全ての試験で (13.7) は元の等式そのものでよい。

### 13.8　測定の個数をいくら増やしても、初めに失敗する時期は変わらない

[紙上証明済み・査読通過] **独立な計測。** 許す半径を $c$ とし、保証できる最大の期数を $H_c$ とする。
$t^a w^b x^j$ の半径を $a+|b|+j$ とする。
$d=1,tw$ の場合と $d=w$ の場合で、それぞれ
$$
 \begin{aligned}
           H_c &= c(c+1)/2                                      &&(d=1,tw),\\
 H_0&=0,\quad H_1=1,\quad
 H_c=\max(H_{c-2}+c-1,H_{c-1}+1)\quad(c\ge2)                     &&(d=w).
 \end{aligned}                                                    \tag{13.11}
$$
いずれも必要な半径は期間の平方根の定数倍である。$r$ はどちらの式にも入らない。
$d=1$ では $w$ 自体をなくした二変数多項式環でも同じ結果になる。

[紙上証明済み・査読通過] 半径内で $n$ 期生き残る入力の空間を型ごとに求める。
最初は半径内の全空間であり、次は現在の等式を満たし、かつどの後続も
$n$ 期生き残るものに限ればよい。各行先の選択は別々に続けられるのでこれで正確である。
三係数はどれも $t,w$ について一つの次数を持つ。
従って $t,w$ の各次数で条件は独立であり、帰納的に空間もその直和である。
入力 $t^a w^{-b}f(x)$、$a,b\ge0$ について $h=c-a-b$ と置き、
生き残る $f$ の空間を $U_{i,h}(n)$ とする。
第一候補へは $a$ が 1 増え、第二へはそのまま、第三へは
$d=1,tw,w$ でそれぞれ $a$ が 1、$b$ が 1、両方が 1 増える。
いずれもこの範囲に留まるので $h$ だけで決まる。
$D_h=k[x]_{\le h}$、$\ell_i=x-\alpha_i$、$d=w$ なら $\delta=2$、他は $\delta=1$ とし、
負の添字の空間は零とすると
$$
 \begin{split}
     U_{i,h}(0)&=D_h,\\
 U_{i,h}(n+1)&=D_h\cap
       \big(\ell_i U_{i,h}(n)+U_{i,h-1}(n)+U_{i+1,h-\delta}(n)\big).
 \end{split}
$$

[紙上証明済み・査読通過] 正確には $s=\max(0,n-H_h)$ として $U_{i,h}(n)=\ell_i^s D_{h-s}$。
$h=0$ では一度で零になる。以下 $h$ で帰納する。
$U_{i,h-1}$ に定数が残る最後の期は $H_{h-1}$、
$U_{i+1,h-\delta}$ が非零な最後の期は、$h\ge\delta$ なら $H_{h-\delta}+h-\delta$。
後者は非零な間は常に $\alpha_i$ で消えない多項式を含む。
このどちらかが使える間は、$\ell_i D_{h-1}$ と合わせて次の期も $D_h$ を保てる。
この最後の期に 1 を足したものがちょうど (13.11) の $H_h$ である。
$n\ge H_h$ では第三項は零、第二項は $H_h\ge H_{h-1}+1$ により
$\ell_i^{s+1}$ で割り切れる。第一項だけで必要な全ての倍数を得るので主張が従う。
単位変更 $1$ の成否は $s=0$ と一致する。
最後の漸化式でも二つずつ下がる項を繰り返せば二次の下界、両項を比較すれば三角数の上界を得る。

<details>
<summary>型の個数と期間を別々に変えた計算</summary>

[有限計算で支持された予想] 二、三、四型で素数 2, 3, 5 の体をそれぞれ使い、半径 0–8 の全単項式を変数として消去した。$d$ の順序は $w,1,tw,t$。最後に 2–11 型で採用する移動の全組合せを照合。

```python
from itertools import product

# Sparse row reduction. Forms are dict[(t power,x power,w power), coefficient]
def axpy(A,a,B,p):
    for j,y in B.items():
        q=(A.get(j,0)+a*y)%p
        if q:A[j]=q
        else:A.pop(j,None)
def shift(f,exp):
    return {(u+exp[0],v+exp[1],w+exp[2]):a for (u,v,w),a in f.items()}
def add(M,f,g,p):
    while f:
        j=max(f)
        if j in M:
            f0,g0=M[j]
            a=-f[j]
            axpy(f,a,f0,p)
            axpy(g,a,g0,p)
        else:
            a=pow(f[j],-1,p)
            M[j]=({k:v*a%p for k,v in f.items()},{k:v*a%p for k,v in g.items()})
            return
    return g or None
def space(radius):
    return [{(u,v,w):1} for u in range(radius+1) for v in range(radius-u+1)
            for w in range(u+v-radius,radius-u-v+1)]
def prev(U,V,alpha,p,d):
    M={}
    t=(1,0,0)
    out=[]
    for u in U:
        add(M,u.copy(),{},p)
        b=shift(u,(1,1,0))
        axpy(b,-alpha,shift(u,t),p)
        add(M,b,{},p)
    for v in V:
        add(M,shift(v,d),{},p)
    for u in U:
        z=add(M,shift(u,t),u.copy(),p)
        if z:out.append(z)
    return out
def horizon(r,p,c,d):
    W=[space(c) for _ in range(r)]
    one={(0,0,0):1}
    for j in range(1,1+sum(map(len,W))):
        U=[prev(W[i],W[(i+1)%r],i,p,d) for i in range(r)]
        for A in U:
            M={}
            for u in A:add(M,u.copy(),{},p)
            if not add(M,one.copy(),one.copy(),p):return j-1
        if list(map(len,U))==list(map(len,W)):return -1
        W=U
    raise AssertionError
# d = exponent vector of the third coefficient
for r,p in [(2,2),(3,3),(4,5)]:
    for d in [(0,0,1),(0,0,0),(1,0,1),(1,0,0)]:
        H=[horizon(r,p,c,d) for c in range(9)]
        D=[0,1]
        for c in range(2,len(H)):D.append(max(D[-2]+c-1,D[-1]+1))
        if d==(0,0,1):assert H==D
        elif d==(1,0,0):assert H==[-1]*len(H)
        else:assert H==[c*(c+1)//2 for c in range(len(H))]
        print('types, p, exponent, horizons (-1: all)',r,p,d,H)

# Each valuation can force at most one transfer. For each set of
# transfers check a simultaneous finite list by adding powers of t/w.
for r in range(2,12):
    N=0
    for I in product((False,True),repeat=r):
        ages=[{0} for _ in range(r)]
        for _ in range(r-1):
            ages=[a|({v+1 for v in ages[i-1]} if I[i-1] else set())
                  for i,a in enumerate(ages)]
        stable=all(not b or {v+1 for v in ages[i]}<=ages[(i+1)%r]
                   for i,b in enumerate(I))
        assert stable==(not all(I))
        N+=stable
    print('simultaneous support, proper subsets',r,N)
```

```text
types, p, exponent, horizons (-1: all) 2 2 (0, 0, 1) [0, 1, 2, 3, 5, 7, 10, 13, 17]
types, p, exponent, horizons (-1: all) 2 2 (0, 0, 0) [0, 1, 3, 6, 10, 15, 21, 28, 36]
types, p, exponent, horizons (-1: all) 2 2 (1, 0, 1) [0, 1, 3, 6, 10, 15, 21, 28, 36]
types, p, exponent, horizons (-1: all) 2 2 (1, 0, 0) [-1, -1, -1, -1, -1, -1, -1, -1, -1]
types, p, exponent, horizons (-1: all) 3 3 (0, 0, 1) [0, 1, 2, 3, 5, 7, 10, 13, 17]
types, p, exponent, horizons (-1: all) 3 3 (0, 0, 0) [0, 1, 3, 6, 10, 15, 21, 28, 36]
types, p, exponent, horizons (-1: all) 3 3 (1, 0, 1) [0, 1, 3, 6, 10, 15, 21, 28, 36]
types, p, exponent, horizons (-1: all) 3 3 (1, 0, 0) [-1, -1, -1, -1, -1, -1, -1, -1, -1]
types, p, exponent, horizons (-1: all) 4 5 (0, 0, 1) [0, 1, 2, 3, 5, 7, 10, 13, 17]
types, p, exponent, horizons (-1: all) 4 5 (0, 0, 0) [0, 1, 3, 6, 10, 15, 21, 28, 36]
types, p, exponent, horizons (-1: all) 4 5 (1, 0, 1) [0, 1, 3, 6, 10, 15, 21, 28, 36]
types, p, exponent, horizons (-1: all) 4 5 (1, 0, 0) [-1, -1, -1, -1, -1, -1, -1, -1, -1]
simultaneous support, proper subsets 2 3
simultaneous support, proper subsets 3 7
simultaneous support, proper subsets 4 15
simultaneous support, proper subsets 5 31
simultaneous support, proper subsets 6 63
simultaneous support, proper subsets 7 127
simultaneous support, proper subsets 8 255
simultaneous support, proper subsets 9 511
simultaneous support, proper subsets 10 1023
simultaneous support, proper subsets 11 2047
```

</details>

<a id="joint-valuations"></a>
### 13.9　総次元個で足りる

[紙上証明済み・査読通過] **有限同時試験の定理。** $D=\sum_i m_i$ を正とする（全て零なら自明）。
$k$ は任意の可換 Noether 環、$S$ はその有限生成可換代数である。
(13.7) の規則では次の四条件は同値である。(13.1) には元の環で (13.7) を求めて適用する。

1. 全ての型の標準基底から、どの読取りの列にも一様に有界な半径で対応できる。
2. 任意の $D$ 個以下の現在の要求 $(i,e)$ に限れば 1 が成り立つ。次の型、発行する候補、
   標準基底は変えない。外部が現在選べる要求だけを減らし、要求がなければそこでは止まる。
3. 各 $\mathfrak p$ ごとに、**付値環と現在の要求との組** $(V,i,e)$ を任意に $D$ 個以下選ぶ。
   その組で指定された包含だけを同時に満たす一組の $T$ が (13.8) に存在する。
4. 各 $\mathfrak p$ ごとに一組の $T$ が存在し、全付値環・全要求で (13.8) が成り立つ。

[紙上証明済み・査読通過] 各 $T_i$ は有限で標準基底を含む。条件 3 では $D$ 個の付値で全要求を調べることも、
組の数を任意の有限個とすることも同じ結論を与える。
条件 1 から 2、2 から 3 へは、要求を制限し、§13.4 の応答で閉じる有限生成加群の
生成元を特殊化する。§13.4 は (13.7) の表示から始めても同じである。
3 から 4 と 4 から 1 が本題である。

[紙上証明済み・査読通過] (13.9) の $d=1$ では $w$ を除いて $k[t,x]$ 上で既に $D=r$ 個必要である。
要求も各型に一つであり、どれか一つを外せば閉路を切って、残る長さだけ $t$ 倍して渡せばよい。
従って 2, 3 の両方で個数は最良である。
$D=1$ で何も調べない場合は $tx=y$ と $x=y$ が区別できない。
これらは何個**同時に**調べるかの上限であり、全ての素イデアルや付値を有限個に列挙できるとは述べていない。

### 13.10　どの一組を外しても同じ補正の範囲が残る

[紙上証明済み・査読通過] **混合行列式。** 任意の可換環 $R$ 上の $R^D$ で各型の座標を直和し、
型ごとの列はその座標にだけ値を持つ列として入れる。
$D+1$ 組の有限集合 $T^0,\ldots,T^D$ がどれも全ての標準基底を含むとする。
一組から一列ずつ $t_a\in T^a$ を取る。$a$ 番を除いた $D$ 本の行列式を
$\Delta_a$ とすると
$$
            \sum_{a=0}^D(-1)^a\Delta_a t_a=0 .                              \tag{13.12}
$$
各成分でその成分の行をもう一つ加えて展開すればよい。
全ての選択、全ての $a$ から得られる $\Delta_a t_a$ を集めて新しい集合 $T$ とする。
これは各型に分かれ、標準基底を含む。実際、$t_0$ に任意の標準基底を、
残りの列に順に全ての標準基底を選べる。

[紙上証明済み・査読通過] **二つの効き方。** まず、どの一つの番号を除いても、残る番号の項だけで
$T$ と同じ加群が張れる。(13.12) の係数は符号だけなので、
$R$ のどの単位的部分環を係数にしても通用する。次に、一つの番号 $a$ と他の列を固定すれば、
$\Delta_a$ は $t_a$ によらない。従って $a$ 番の生成集合全体の同じスカラー倍が新しい集合に入る。
この二点が同時に要る。出力を選ぶときにも同じ $\Delta_a$ 倍が使えるからである。

[紙上証明済み・査読通過] 例えば $R=F$ とし、ある指定 $(V,i,e)$ に対して一組を除く全ての $T^a$ が成功していれば、
その指定に $T$ も成功する。失敗する番号があればそれを除いて生成し、
各項に対して元の成功する応答を同じ $\Delta_a$ 倍して返せばよい。
同じ論法は $R=S$、係数が $k$ の像のときの (13.3) や (13.7) にも使える。
**どの番号を除くかは試験によって違ってよいが、新しい集合を作る式は一度も変えない。**

### 13.11　全ての付値へ同時に広げる

[紙上証明済み・査読通過] **3 から 4 へ。** $F$ とその部分環 $k'$（$k$ の像）を固定し、
$k'$ を含む $F$ の付値環全体に、有限個の元の所属・非所属を指定する位相を入れる。
これは $\{0,1\}^F$ の中で、部分環、$k'$ を含むこと、
各非零元かその逆元が入ることという閉条件で定まるのでコンパクトである。
有限な要求の集合との直積を $X$ とする。空のときは標準基底だけでよい。

[紙上証明済み・査読通過] 固定した $T$ が成功する点の集合 $O(T)\subseteq X$ は開である。
ある点で $T_i$ の各列に応じたとき、右辺の生成列の結合に使う有限個の係数が全て
付値環に入るという条件を保てば、同じ応答がそのまま使える。
$G_e$ の像の係数は $F$ でよい。
仮定により $O(T)^D$ が $X^D$ を覆う。有限部分被覆を選び、
選んだ各 $O(T)$ に入るかどうかで $X$ を有限個の空でない部分に分ける。
どの $D$ 部分以下の合併でも一つの $T$ が成功する。
各部分から一点を取って対応する被覆の元を選べばよい。足りない点は重複させられる。

[紙上証明済み・査読通過] より多くの部分でも個数の帰納法でよい。
$D+1$ 個の異なる部分を指定し、それぞれ一つずつ除いて、残り全体で成功する $D+1$ 組を取る。
どの点でも高々一組しか失敗しない。よって §13.10 の集合が全体で成功する。
こうして 4 を得る。個々の付値環の階数にも、その間の粗化の段数にも上限を必要としない。

### 13.12　同じ式で有限期間の半径を比べる

[紙上証明済み・査読通過] 全ての要求の有限集合を $E$ とする。許す要求を $I\subseteq E$ とし、
全ての単位変更から $N$ 期を保証するのに必要な最小半径を $R_I(N)$ とする。
$E$ が $D+1$ 個以上のとき、$E$ を $D+1$ 個の非空な部分 $J_a$ に分ければ
$$
               \max_{a}R_{E\setminus J_a}(N)
                        \ \le\ R_E(N)\
                        \le\ \sum_a R_{E\setminus J_a}(N).                    \tag{13.13a}
$$
$N=\infty$ も許し、上限は全項が有限のときを示せばよい。

[紙上証明済み・査読通過] 実際、$a$ ごとに、対応する半径内にいて残り $n\le N$ 期をその範囲内で
過ごせる状態を全て取る。これは $k$ 部分加群である。和と係数倍では同じ列について
それぞれの戦略を並べて実行し、応答を足すか係数倍すればよい。
各加群は $S_{R_{E\setminus J_a}(N)}^{m_i}$ の中にあり有限生成で、標準基底を含む。
全ての $n$ について、これらの生成元（標準基底を含める）に §13.10 を適用する。
$n$ が一つ減ると元の加群は大きくなる。多重線形性から、新しい加群でも
元のどの生成元の代わりにその $k$ 線形結合を使ってもよい。
従って今の要求の属する部分の番号を除いて生成し、各項の $t_a$ に対して
残り $n-1$ 期の加群へ応答できる。行列式に使った残りの列もそのまま
$n-1$ 期の各加群に入るので、$\Delta_a$ 倍した応答が新しい加群に入る。
半径は積に対して劣加法的なので上式の和以下である。
無限期間なら同じ加群を使い続ける。左側は要求の制限である。

[紙上証明済み・査読通過] これを繰り返せば、例えば $|E|\ge D$ について
$$
            R_E(N)\ \le\ (D+1)^{|E|-D}
                   \max_{I\subseteq E,\ |I|=D}R_I(N) .                       \tag{13.13b}
$$
一つずつ外した場合を使う粗い上限で、均等に分ければ改善する。
特に **要求の数を固定したとき、発散の速さは $D$ 要求以下の最大と定数倍の範囲で一致する。**
この定数を実際の設計に使える大きさにまで決められるかは残る。

[紙上証明済み・査読通過] **半径を別に求める。** 次は二変数 Laurent 多項式で、同じ型に二成分を置く。
各要求ごとに二行あり、各行 $i$ に専用の二つの後続を割り当てる。
後続ごとに行先の成分 $j$ と移動 $(a,b)$ を選び、
$x_i=\sum z^{-a}w^{-b}y_{(i,\mathrm{候補}),j}$ とする。
同じ座標でも別の候補なら別の変数である。
§13.5 の非零項の追跡により、一つの項の現在位置から、相手が要求を選び、
こちらがその行で次の一歩を選ぶ再帰で正確である。
三要求の最悪値は二つずつの最大値に一致しない場合もある。

<details>
<summary>列の関係式と有限期の上限を別々に検査</summary>

[有限計算で支持された予想] 三次の冪零元を持つ整数および法 2, 4, 5, 9 の係数で各 330 組の (13.12)。さらに二方向の移動と停止を許した 500 組について 1–6 期の (13.13a)。

```python
from itertools import combinations, permutations, product
from random import Random
R=Random(8177)

# k[t]/(t^3), char p or char 0. Compare actual columns before taking values.
def vec(*a):return tuple(a)+(0,)*(3-len(a))
def plus(a,b,p):
    return tuple((x+y)%p if p else x+y for x,y in zip(a,b))
def times(a,b,p):
    c=[sum(a[j]*b[i-j] for j in range(i+1)) for i in range(3)]
    return tuple(x%p if p else x for x in c)
def det(B,p):
    z=vec()
    for a in permutations(range(len(B))):
        x=vec((-1)**sum(i>j for h,i in enumerate(a) for j in a[h+1:]))
        for col,i in zip(B,a):x=times(x,col[i],p)
        z=plus(z,x,p)
    return z

for p in (0,2,4,5,9):
    total=0
    for d,count in [(1,100),(2,100),(3,100),(4,30)]:
        for _ in range(count):
            columns=[[tuple(R.randint(-2,2) for _ in range(3)) for i in range(d)]
                     for j in range(d+1)]
            sums=[vec()]*d
            for j,b in enumerate(columns):
                a=times(vec((-1)**j),det(columns[:j]+columns[j+1:],p),p)
                sums=[plus(x,times(a,y,p),p) for x,y in zip(sums,b)]
            assert not any(any(x) for x in sums)
            total+=1
    print('modulus, column tests',p,total)

# Three observed requests, two coordinates. In each row the controller may
# send the monomial to one of two distinct, named output columns.
# The opponent can follow any supplied term. Every row can be realized
# with a separate pair of two-coordinate outputs.
def radii(rows,N):
    v={(i,x,y):abs(x)+abs(y) for i in range(2) for x in range(-N,N+1)
       for y in range(-N,N+1) if abs(x)+abs(y)<=N}
    L=[]
    for n in range(1,N+1):
        v={(i,x,y):max(abs(x)+abs(y),max(min(v[j,x+a,y+b]
                                   for j,a,b in e[i]) for e in rows))
           for i,x,y in v if abs(x)+abs(y)<=N-n}
        L.append(max(v[i,0,0] for i in range(2)))
    return L

X=list(product(range(2),((0,0),(1,0),(-1,0),(0,1),(0,-1))))
gap=[0]*6
for _ in range(500):
    E=[[[(j,a,b) for j,(a,b) in R.sample(X,2)] for i in range(2)] for _ in range(3)]
    for i,(r,*bounds) in enumerate(zip(radii(E,6),*(radii(J,6) for J in combinations(E,2)))):
        assert max(bounds)<=r<=sum(bounds)
        gap[i]+=r>max(bounds)
print('strictly above pair maximum, N=1..6',gap)
```

```text
modulus, column tests 0 330
modulus, column tests 2 330
modulus, column tests 4 330
modulus, column tests 5 330
modulus, column tests 9 330
strictly above pair maximum, N=1..6 [0, 4, 2, 8, 1, 8]
```

</details>

### 13.13　分母ごとに違う応答から有限個の補正を作る

[紙上証明済み・査読通過] **4 から 1 へ。同じ $T$ が全付値で成功する場合。** $F$ 上の関係 (13.7) を保ったまま、
各型で $F$ 上全体を張る有限生成 $k'$ 部分加群 $W_i^0\subset F^{m_i}$ を作り、
$$
               P_e W_i^0\subseteq\Big(\bigoplus_j W_{i(e,j)}^0\Big)
                                         +\operatorname{im}_F G_e              \tag{13.13}
$$
とする。$k'$ は $k$ の像であり Noether 環である。

[紙上証明済み・査読通過] 一つの付値環で、各型の全生成列に全ての $e$ で応答する係数を固定する。
$G_e$ の像では係数が $F$ にあればよい。他の列の結合に使う係数は全てその付値環に入る。
この同じ応答が通る点を集めると開集合である。コンパクト性で有限個の応答を選ぶ。
その有限個の係数（$G_e$ 側は不要）と $k'$ 上の体生成元を、
それぞれ $\mathbb P^1_{k'}$ の座標として与えた $\operatorname{Spec}F$ の像の閉包を取り、
被約構造を入れる。これは関数体 $F$ の整な射影的 $k'$ スキーム $Y$ である。

[紙上証明済み・査読通過] 各点の局所環を支配する $F$ の付値環を一つ取る。
それが選ぶ応答の係数の各座標はその点で有限であり、付近で正則である。
実際、無限遠が中心なら逆数が付値環の極大イデアルに入ってしまう。
$T_i$ の生成する $\mathcal O_Y$ 加群を $\mathcal M_i$ とする。
これは有理関数のベクトルの中の連接加群である。各 $e$ で有理関数のベクトル空間を
$\operatorname{im}_F G_e$ で割り、$\bigoplus_j\mathcal M_{i(e,j)}$ の像を $\mathcal Q_e$ とする。
局所での応答により $P_e\mathcal M_i\subseteq\mathcal Q_e$。
この像と、像への全射の核も連接である。

[紙上証明済み・査読通過] 全てを同じ非常に豊富な可逆層の十分大きな冪で捩る。
Serre の消滅定理を有限個の核に使うと、像への全射が大域切断でも全射になる。
同時に各 $\mathcal M_i$ の捩りは大域切断で生成される。
これらの切断は射影性により $k'$ 上有限生成、整性と捩れのなさから一般点での値により決まる。
一般点で捩りを全て同じ基底で読み、各型で得た切断の加群を $W_i^0$ とすれば (13.13) を得る。
必要なのはこの三つの標準事実（付値環による支配、射影的スキームの連接層の有限性、
Serre の定理）であり、正規化の有限性や特異点解消を仮定しない。

[紙上証明済み・査読通過] **元の環に戻す。** 任意のイデアル $I$ について、$S/I$ で
(13.7) の**元の** $P_e,G_e$ を使った (13.13) を考える。
係数側も $F$ に代えて $S/I$ を使い、有限生成 $k$ 部分加群が標準基底を含むことを求める。
これが失敗する $I$ があれば包含について極大のものを取る。単位イデアルは成功する。

[紙上証明済み・査読通過] 二つの成功する商 $S/J,S/L$ が $I\subseteq J\cap L,\ JL\subseteq I$ を満たすとする。
一番目の有限生成元（標準基底も含む）と各 $e$ の応答を $S/I$ に持ち上げる。
(13.7) で生じる差の各成分は $J/I$ に入る。
その有限個の成分 $b$ ごとに、二番目の生成元を持ち上げて $b$ 倍したものを全型に足す。
これで差を埋められ、足したものの応答も $bL=0$ により正確である。
従って $I$ は素でなければならない。素でなければ $a,b\notin I,\ ab\in I$ から
$J=I+(a), L=I+(b)$ を取れるからである。

[紙上証明済み・査読通過] $I$ が素なら $F=\operatorname{Frac}(S/I)$ 上で既に得た (13.13) を使う。
生成元とその全応答の自由係数の分母を一度に払うと、$S/I$ 内で応答について閉じた
有限生成 $k$ 部分加群が得られる。$F$ 上全体を張るので、その $S/I$ 線形包には
全ての標準基底の共通の非零元 $d$ 倍が入る。これを表すのに要る有限個のスカラーを
全型に掛けたものも合わせ、$d$ 倍が $k$ 線形包に含まれるようにする。
$S/I$ でさらに $d$ を零にした商の成功を持ち上げれば、今度の差は各成分が $d b$ と書ける。
今作った加群の $b$ 倍をそれぞれ加えれば差が埋まる。これは極大性に反する。
以上により $I=0$ でも成功し、(13.3) を得る。途中で商の上で核を取り直してはいない。

<a id="ordered"></a>
### 13.14　非線形な変更への拡張

[紙上証明済み・査読通過] **段階を追って引き渡す規則。** 同じ読取りの候補に複数の段 $b=1,\ldots,l$ を持たせる。
先に基礎項目を確定し、次に派生項目を受け取って確定する。
各段の最初の変更は独立に零または単位変更を取れる。
低い段を発行する担当者は、高い段の初期変更・状態・選択を観測できない。
外部が選ぶ $e$ と $j$ は全段で共通で、どの初期変更にも同じ全ての列が許される。
このとき、$S$ 上の任意の多項式ベクトル $Q_e^b$ を用いた
$$
      (y_j^b)_j=P_e^b x^b+G_e^b u^b+Q_e^b(x^{<b},u^{<b})                       \tag{13.14}
$$
について、**全体の有界性は各段の $Q$ を外した関係の有界性と同値**である。
$P_e^b,G_e^b$ は任意の行列で、解の関係が最初から与えられているときは
(13.7) からの議論がそのまま使える。内部で選ぶ $u^b$ をも有界にする上界が得られる。
定数項、二つの異なる補正の積、整数上の高次の混合項を許す。

[紙上証明済み・査読通過] 必要性は、初めの第 $b$ 段だけが零と単位変更で違う二つの実行を、同じ外部選択で追う。
低い段の発行と内部の選択は同じなので差で多項式項は消える。
高い段には零を選んでおけばよい。各時点で差を返す手続きは将来を使わない。
逆に、第 $b$ 段で押さえるべき低い段の全ての値がある $S_c$ に留まれば、
多項式項の全成分はある固定の $S_d$ に入る。
第 $b$ 段単独の (13.3) に相当する有限生成加群に $S_d$ を掛けて使う。
標準基底を含むので外から来るこの項を加えても加群に留まる。
自由係数も単独の各生成元への応答で使った有限個の値に $S_d$ を掛ければよい。
これは何期でも同じであり、低い段から順に構成すれば主張が従う。

[反証済み no-go] 観測の順を外すと、$S=k[t]$、最初の段は二つの値 $u,v$ を任意に発行し、
第二段は $y=tx-uv$ を発行する一経路で失敗する。第二段単独なら $t$ 倍を繰り返す。
しかし第一段で第二段を読めれば $(u,v)=(t,x)$ で $y=0$ を保てる。
逆に積の有無が費用に影響しないという意味でもない。第一段の一つの単位変更を
二座標 $t^a,t^b$ に同時に一回だけ送り、次に第二段でその積だけを読めば、$a,b>0$ のとき
必要半径は $\max(a,b)$ から $a+b$ になる。

<details>
<summary>非線形項を通したときの観測と候補の選択</summary>

[有限計算で支持された予想] 法 2, 3, 4, 5, 9。$tx-uv$ を二入力の全履歴で調べる（同じ状態は合併、探索半径の上限は順に 4, 2, 2, 1, 1）。後半は各段で $z^e x=y_1+z^{2e}y_2$ に応じ、第一段の出力 $a_j$ を使って第二段の出力に $a_j(x_{\rm low}+a_j)$ を加える。$e=\pm1$ とその後の二分岐の全列を 6 期まで調べた。

```python
from itertools import product

# One path. For each public lower output u,v the upper values
# for 0 and 1 must share the same lower history.
def mul(f,g,p):
    c={}
    for i,a in f.items():
        for j,b in g.items():c[i+j]=(c.get(i+j,0)+a*b)%p
    return {i:a for i,a in c.items() if a}
def add(f,g,p):
    return {i:(f.get(i,0)+g.get(i,0))%p for i in f.keys()|g.keys()
            if (f.get(i,0)+g.get(i,0))%p}
def hit(x,u,v,p):
    return add(mul(x,{1:1},p),mul(mul(u,v,p),{0:p-1},p),p)
def key(x):
    return tuple(sorted(x.items()))
def trial(c,p):
    f=[{i:v for i,v in enumerate(t) if v} for t in product(range(p),repeat=c+1)]
    h={key(mul(u,v,p)):mul(u,v,p) for u,v in product(f,f)}
    states={((),((0,1),))}
    for n in range(c+1):
        new=set()
        for x,y in states:
            for z in h.values():
                a,b=[hit(dict(w),z,{0:1},p) for w in (x,y)]
                if all(max(u,default=0)<=c for u in (a,b)):
                    new.add((key(a),key(b)))
        assert bool(new)==(n<c)
        states=new
    return len(h)

for p,max_c in [(2,4),(3,2),(4,2),(5,1),(9,1)]:
    print('base, distinct products in each search',p,[trial(c,p) for c in range(max_c+1)])
    for i,j in product(range(1,12),repeat=2):
        assert max(mul({i:1},{j:1},p))==i+j
    for a in product(range(p),repeat=3):
        x={i:v for i,v in enumerate(a) if v}
        assert not hit(x,{1:1},x,p)

# Nonconstant e selected before simultaneous outputs.
# Linear parts have a fixed W in the Laurent algebra with z,z^-1.
# The second stage also includes a polynomial of the first stage.
def split(x,e,p):
    h=({}, {})
    for i,v in x.items():
        j=int(i>0) if e==1 else int(i<0)
        h[j][i+e*(1-2*j)]=v
    assert add(h[0],mul({2*e:1},h[1],p),p)==mul({e:1},x,p)
    return h

for p in (2,3,4,5,9):
    states={(key(x),key(y)) for x,y in product(({}, {0:1}), repeat=2)}
    seen=states.copy()
    for n in range(6):
        new=set()
        for x,y in states:
            for e in (-1,1):
                a=split(dict(x),e,p)
                b=split(dict(y),e,p)
                for j in (0,1):
                    q=mul(a[j],add(dict(x),a[j],p),p)
                    z=add(b[j],q,p)
                    assert all(abs(i)<=1 for i in a[j])
                    assert all(abs(i)<=2 for i in z)
                    new.add((key(a[j]),key(z)))
        states=new
        seen.update(new)
    print('base, states through six rounds',p,len(seen))
```

```text
base, distinct products in each search 2 [2, 7, 23, 79, 272]
base, distinct products in each search 3 [3, 21, 143]
base, distinct products in each search 4 [4, 43, 535]
base, distinct products in each search 5 [5, 85]
base, distinct products in each search 9 [9, 417]
base, states through six rounds 2 10
base, states through six rounds 3 30
base, states through six rounds 4 37
base, states through six rounds 5 41
base, states through six rounds 9 45
```

</details>

### 13.15　整閉包と付値の検査を別々に確かめる

[紙上証明済み・査読通過] **切断を使わない別法。** §13.13 の (13.13) までには、
整閉包の付値判定だけを使う方法もある。
$Y_e=(\bigoplus_j F^{m_{i(e,j)}})/\operatorname{im}_F G_e$ とし、
$a_e,b_{ej}$ をそれぞれ $P_e$ と各直和成分の入射をこの商へ送った写像とする。
$e$ ごとに $Y_e$ の基底を固定し、
右辺の列 $b_{ej}(T_{i(e,j)})$ の最大次数の小行列式の $k'$ 線形包を $D_e$、
一列を $a_e(T_i)$ の列に替えたものも加えた包を $E_e$ とする。
ここで最大次数とは $\dim Y_e$。零次元は無視する。
全付値で $v(E_e)=v(D_e)$（非零元の最小値）なので、変数 $u$ を加えて
$k'[E_e u]$ は $k'[D_e u]$ 上整である。実際、後者を含む $F(u)$ の全付値環で
$F$ への制限を取るとこの等式から前者も入る。
有限生成性と次数分解により、ある $n$ で $E_e^{n+1}=D_e E_e^n$。
Cramer 則で $D_e a_e(T_i)$ は右辺の列の $E_e$ 係数の包に入るから、
両辺の列に共通して $E_e^{n+1}$ を掛ければ $k'$ 係数の包含が得られる。
全ての $e$ でこの乗数を掛け合わせれば (13.13) となる。

[紙上証明済み・査読通過] **行列を混ぜる。** 一型 $2r$ 成分、二成分ずつの $r$ 区画を考える。
区画への射影を $\pi_i$、$h_i=y-\alpha_i$ とし、
$S=k[x,x^{-1},y,1/\prod_i h_i]$、定数は §13.6 と同じく相異なるものとする。
現在選べる $r$ 要求を
$$
        h_i^{-1}A_i\pi_i p=\pi_i u+x B_i\pi_{i+1} v,
                         \qquad A_i,B_i\in\mathrm{GL}_2(k)
$$
とする。$r-1$ 個の付値なら、全てで $h_j^{-1}$ の入る $j$ がある。
$j$ では第一候補に渡し、残りは第二候補の次の区画に渡す。
各区画で標準基底のスカラー倍を準備し、$j$ で切った鎖に沿って
$(xh_i)^{-1}$ 倍を次の区画に加えていけばよい。
$x=0$ での位数に $y=\alpha_i$ での位数をそれぞれ続けた $r$ 個では、
区画の座標の最小付値は可逆定数行列で保存される。従って (13.10) が再び必要になって失敗する。
独立試験ではさらに、混合行列式、商での包含、共通の粗化で使う重みの一致を別々に調べた。
この試験から得た混合行列式を、値の比較に移る前の列の関係として使ったのが (13.12) である。

<details>
<summary>制御を持つ行列、非対角の格子、共通の粗化での比較</summary>

[有限計算で支持された予想] 二変数で 2–12 区画、二元体上の次元 2–4 の格子、最大行列式と一列置換での検査、三段の辞書式順序で二択を三箇所に置いた四つの測定。最後は正の閉路が現れるかを葉の選択全列挙と重みの構成で突き合わせる。

```python
from functools import lru_cache, reduce
from itertools import combinations, product
from operator import xor
from random import Random


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y))


def check_guards():
    """辞書式付値の全ての真部分族を実際に同時検査する。"""
    total = 0
    for n in range(2, 13):
        for mask in range((1 << n)-1):
            cut = next(i for i in range(n) if not (mask >> i) & 1)
            for v in range(n):
                if not (mask >> v) & 1:
                    continue
                # 各 T ブロックの生成元スカラーの最小付値を順に計算する。
                d = [(0, 0)] * n
                for a in range(1, n):
                    i = (cut+a) % n
                    d[(i+1) % n] = min((0, 0), minus(d[i], (1, int(v == i))))
                for i in range(n):
                    lhs = minus(d[i], (0, int(v == i)))
                    rhs = min(d[i], plus((1, 0), d[(i+1) % n]))
                    assert lhs >= rhs
                assert d[v][0] >= 1+d[(v+1) % n][0]
            total += 1
        # 全族では x に射影して得る強制有向閉路の重みが正。
        assert sum(1 for _ in range(n)) > 0
    print("巡回制御例 n=2..12、検査した真部分族", total, "全族の矛盾 11")


def f2_rank(columns):
    pivots = {}
    for a in columns:
        while a:
            bit = a.bit_length()
            if bit in pivots:
                a ^= pivots[bit]
            else:
                pivots[bit] = a
                break
    return len(pivots)


def random_basis(rng, m):
    while True:
        columns = tuple(rng.randrange(1, 1 << m) for _ in range(m))
        if f2_rank(columns) == m:
            return columns


def check_cramer(rng):
    """F_2(x,y) で異なる方向の順位 2 付値と非対角格子を用いる。"""
    checks = 0
    for m in (2, 3, 4):
        for _ in range(60):
            bases = [random_basis(rng, m) for _ in range(m+1)]
            points = [[(rng.randrange(-4, 5), rng.randrange(-4, 5))
                       for j in range(m)] for i in range(m+1)]
            mixed = []
            for omit in range(m+1):
                rows = [r for r in range(m+1) if r != omit]
                candidates = []
                for choices in product(range(m), repeat=m):
                    if f2_rank(bases[r][j] for r, j in zip(rows, choices)) == m:
                        candidates.append(reduce(plus, (points[r][j]
                                                     for r, j in zip(rows, choices))))
                assert candidates
                mixed.append(candidates)
            for a, b, c, d in [(1, 0, 0, 1), (1, 0, 0, -1), (1, 1, -1, 0)]:
                def val(t):
                    x, y = t
                    return a*x+b*y, c*x+d*y

                ds = [min(map(val, group)) for group in mixed]
                for u in range(1, 1 << m):
                    images = [
                        plus(ds[i], min(val(points[i][j]) for j in range(m)
                                        if (u & bases[i][j]).bit_count() % 2))
                        for i in range(m+1)]
                    assert images.count(min(images)) >= 2
                    checks += 1
    print("混合行列式の冗長性、次元 2..4 の線形形式検査", checks)


# F_2[x^{±1},y^{±1}] を指数対の有限集合で表す。
ZERO = frozenset()
ONE = frozenset([(0, 0)])


def mul(f, g):
    result = set()
    for x, y in f:
        for a, b in g:
            t = x+a, y+b
            if t in result:
                result.remove(t)
            else:
                result.add(t)
    return frozenset(result)


def det(columns):
    if len(columns) == 1:
        return columns[0][0]
    result = ZERO
    for i, column in enumerate(columns):
        if column[0]:
            rest = tuple(c[1:] for j, c in enumerate(columns) if j != i)
            result ^= mul(column[0], det(rest))
    return result


def mv(rows, x):
    return tuple(reduce(xor, (mul(c, t) for c, t in zip(row, x)), ZERO)
                 for row in rows)


def check_hyperplanes(rng):
    """2 コピーへの P と非自明な G。H の次元は 2 または 3。"""
    yes = no = 0
    for dim in (2, 3):
        for case in range(14):
            def random_entry():
                return frozenset((rng.randrange(-2, 3), rng.randrange(-2, 3))
                                 for _ in range(rng.randrange(3)))

            # β=[I,D], G=[-D;I] なので H は β により F^dim と同一視できる。
            beta = [tuple(ONE if i == j else ZERO for j in range(dim)) +
                    tuple(random_entry() for j in range(4-dim)) for i in range(dim)]
            p = [[random_entry() for j in range(2)] for i in range(4)]
            if case % 4 == 0:
                # 制御で消える項と 1 コピー目への恒等射を足した P。
                tail = p[dim:]
                for i in range(dim):
                    p[i] = [reduce(xor, (mul(beta[i][j+dim], row[k])
                                          for j, row in enumerate(tail)),
                                   ONE if i == k else ZERO) for k in range(2)]
            labels = [[(ONE, ZERO), (ZERO, ONE),
                       (random_entry(), random_entry())] for _ in range(2)]
            left = [(r, mv(beta, mv(p, t))) for r in range(2) for t in labels[r]]
            right = [(r, mv(beta, z)) for r in range(2) for t in labels[r]
                     for z in (t+(ZERO, ZERO), (ZERO, ZERO)+t)]
            rows = []
            for basis in combinations(right, dim-1):
                lamb = tuple(v for _, v in basis)
                rb = [(r, x) for r, b in right if (x := det(lamb+(b,)))]
                if not rb:
                    continue
                la = [(r, x) for r, a in left if (x := det(lamb+(a,)))]
                rows.append((tuple(r for r, _ in basis), rb, la))
            for a, b in [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (2, -3)]:
                def val(f):
                    return min(a*x+b*y for x, y in f)

                data = [(r, [(k, val(f)) for k, f in rb], [(k, val(f)) for k, f in la])
                        for r, rb, la in rows]
                for u in range(-3, 4):
                    w = [0, u]
                    # 任意の一列を差し替えても最小行列式の付値は下がらないか。
                    old, new = [], []
                    inequality = True
                    for r, rb, la in data:
                        offset = sum(w[i] for i in r)
                        low = min(w[i]+v for i, v in rb)
                        old.append(offset+low)
                        for i, v in la:
                            new.append(offset+w[i]+v)
                            inequality &= w[i]+v >= low
                    direct = not new or min(new) >= min(old)
                    assert direct == inequality
                    yes += direct
                    no += not direct
    assert yes and no
    print("多項式行列・制御の超平面判定と行列式判定、一致", yes+no,
          "成立", yes, "不成立", no)


def check_tree(rng):
    """四葉の辞書式付値木で、全選択列挙と正閉路による帰納を比較する。"""
    leaves = ((0, 1, 3), (0, 1, 4), (0, 2, 5), (0, 2, 6))
    nodes = sorted({w[:i] for w in leaves for i in (1, 2, 3)})
    # 各 h で自分自身か巡回の次点から一つを選ぶ。矢印は計 6 本。
    choices = tuple(sum(1 << (2*i+x) for i, x in enumerate(xs))
                    for xs in product(range(2), repeat=3))
    actions = tuple((i, (i+x) % 3) for i in range(3) for x in range(2))
    scopes = tuple(tuple(i for i, w in enumerate(leaves) if w[:len(t)] == t)
                   for t in nodes)
    stats = [0, 0, 0]
    zero = (0, 0, 0)
    for case in range(160):
        costs = [[rng.choice((-1, 0, 0, 0, 1)) for _ in actions] for _ in range(7)]
        if case % 4 == 0:
            costs[0] = [0, 1, 0, 1, 0, 1]
        if case % 4 == 1:
            costs[0] = [0]*6
        weights = [[tuple(costs[x][j] for x in w) for j in range(6)] for w in leaves]

        def positive(mask, node):
            for j in (0, 2, 4):
                if mask & (1 << j) and tuple(costs[x][j] for x in node) > (0,)*len(node):
                    return True
            return ((mask & 42) == 42 and
                    tuple(sum(costs[x][j] for j in (1, 3, 5)) for x in node) >
                    (0,)*len(node))

        bad = {t: [positive(m, t) for m in range(64)] for t in nodes}
        local = [[m for m in choices if not bad[w][m]] for w in leaves]
        brute = False
        for assignment in product(*local):
            if all(not bad[t][reduce(int.__or__, (assignment[i] for i in ids))]
                   for t, ids in zip(nodes, scopes) if len(ids) > 1):
                brute = True
                break

        def closure(mask, z):
            out = []
            for i in range(4):
                y = z[i]
                for _ in range(2):
                    new = list(y)
                    for j, (dst, src) in enumerate(actions):
                        if mask & (1 << j):
                            new[dst] = max(new[dst], plus(y[src], weights[i][j]))
                    y = new
                out.append(y)
            return out

        def verify(mask, domain, z):
            for i in domain:
                for h in range(3):
                    assert any(mask & (1 << j) and
                               z[i][h] >= plus(z[i][actions[j][1]], weights[i][j])
                               for j in (2*h, 2*h+1))
            for i, j in combinations(range(4), 2):
                depth = 2 if i//2 == j//2 else 1
                assert all(a[:depth] == b[:depth] for a, b in zip(z[i], z[j]))

        @lru_cache(None)
        def classes(mask):
            return tuple(next((w[:s] for s in (1, 2, 3) if bad[w[:s]][mask]), None)
                         for w in leaves)

        def solve(mask, domain, z):
            if any(not (mask & (3 << (2*i))) for i in range(3)):
                return None
            p = closure(mask, z)
            groups = classes(mask)
            active = set(groups[i] for i in domain) - {None}
            if not active:
                verify(mask, domain, p)
                return p
            parts = []
            for cluster in sorted(active):
                sub = tuple(i for i in domain if groups[i] == cluster)
                for j in range(6):
                    if mask & (1 << j):
                        part = solve(mask ^ (1 << j), sub, p)
                        if part is not None:
                            parts.append((cluster, part))
                            break
                else:
                    return None
            result = []
            for i in range(4):
                delta = max(minus(x[i][h], y[i][h])
                            for _, x in parts for _, y in parts for h in range(3))
                result.append([min(plus(y[i][h], zero if groups[i] == cluster else delta)
                                    for cluster, y in parts) for h in range(3)])
            verify(mask, domain, result)
            return result

        answer = solve(63, (0, 1, 2, 3), [[zero]*3 for _ in range(4)])
        assert (answer is not None) == brute
        stats[0 if brute else 1 if all(local) else 2] += 1
    assert all(stats)
    print("四葉・三段・六矢印の同時判定、全列挙と帰納が一致", sum(stats),
          "同時成立", stats[0], "単独のみ成立", stats[1], "単独でも不能", stats[2])


if __name__ == "__main__":
    random_source = Random(144011)
    check_guards()
    check_cramer(random_source)
    check_hyperplanes(random_source)
    check_tree(random_source)
```

```text
巡回制御例 n=2..12、検査した真部分族 8177 全族の矛盾 11
混合行列式の冗長性、次元 2..4 の線形形式検査 4500
多項式行列・制御の超平面判定と行列式判定、一致 1176 成立 386 不成立 790
四葉・三段・六矢印の同時判定、全列挙と帰納が一致 160 同時成立 140 単独のみ成立 7 単独でも不能 13
```

</details>

### 13.16　別方向からの反証試験

[紙上証明済み・査読通過] Laurent 多項式の移動だけの式でも、全方向の個別の検査と、同じ粗化を持つ
二付値の検査の間に差が出る。各型に一つの式
$p_i=\sum_j z^{-\delta_j} y_j$ を用意する。
一つの非零項を追うと、どれかの行先で位置は $\delta_j$ だけ移る。
有限な支持の中に留まれれば、実際に一項だけをそこへ移すことができ、
逆も §13.5 と同じ追跡で分かる。
各型で自己に戻る変位を $a,b$、相手に移る変位を $c,d$ とすれば、
両型の原点から有限な範囲に留まれる条件は、自己変位のどちらかが零か、
ある整数 $n>0,\ p,q\ge0$ で $n(c+d)+pa+qb=0$ となることである。
必要性は無限に歩いたときに同じ状態に戻る部分を取ればよい。
十分性はこの回数だけ往復し途中で自己へ戻ることを繰り返すか、零移動の型に移ればよい。

[紙上証明済み・査読通過] 一つの付値では、自己変位が両方とも負のときに $c+d$ が負なら失敗する。
それ以外では自己へ戻れる型まで送るか、往復で最小値が下がらないように二つの格子を選べる。
零素点で整数方向の単項式付値を粗い段に選んだとする。両方の自己変位がその段で非正、
いずれも零ベクトルでないとき、二つの辞書式の単項式細分でそれぞれを負にできる。
値が零のベクトルにはそのベクトルの負を次の方向に取ればよい。任意の固定した粗付値にはこの性質を仮定しない。ここで $c+d$ が粗い段で負なら二つを合わせると失敗する。
次はこの二つの負条件を整数方向の探索で比較した。記載の小さい変位では、
厳密な三つの負条件の同時成立は整数方向で検出できる。実際、矛盾する非負有理結合があれば
全順序群でも同時成立しない。なければ有理係数の分離により整数方向がある。
二つの細分での失敗については検出できたものだけで既に全ての失敗例を説明できた。

<details>
<summary>6,561 通りの移動と、三変数の例、有限商の必要次元</summary>

[有限計算で支持された予想] 二変数の各変位は二座標とも $-1,0,1$。方向の成分の絶対値は 3 以下。半径は座標の絶対値の最大。三変数の例は二元体上、2–10 型の真部分集合を列挙。最後は (13.7) から始めるとき、二つの $P$ が $x,y$、$G=(x^n,y^n)$ の例。どの特殊化でも $T=\{1\}$ で足りるのに、元の環で閉じる加群には $(x^n,y^n)$ で割った全ての $n^2$ 個の標準単項式が必要となる。

```python
from collections import Counter, deque
from itertools import combinations, product
from math import gcd


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def viable(actions, bound):
    """箱内の全状態から行き先のない点を消して最大の閉集合を計算する。"""
    d = len(actions[0][0][1])
    points = list(product(range(-bound, bound + 1), repeat=d))
    degree = {(i, u): 0 for i in range(len(actions)) for u in points}
    incoming = {node: [] for node in degree}
    for node in degree:
        i, u = node
        for j, delta in actions[i]:
            dst = j, add(u, delta)
            if dst in degree:
                degree[node] += 1
                incoming[dst].append(node)
    todo = deque(node for node in degree if degree[node] == 0)
    while todo:
        for src in incoming[todo.popleft()]:
            degree[src] -= 1
            if degree[src] == 0:
                todo.append(src)
    return all(degree[i, (0,) * d] > 0 for i in range(len(actions)))


def relation(a, b, cross):
    """2 型の支持の有向閉路。自ループだけの閉路または n 往復する閉路。"""
    if (0, 0) in (a, b):
        return True
    # -cross ∈ cone(a,b)。独立なら Cramer 則で分母は 2 以下、
    # 分子は 4 以下。従属なら片方に沿って整数倍で書ける。
    return any(all(n * w + p * u + q * v == 0
                   for w, u, v in zip(cross, a, b, strict=True))
               for n, p, q in product((1, 2), range(5), range(5)))


def two_states():
    """各型で自己と他型の二分岐。自ループ変位 a,b、型間変位 c,d。"""
    steps = list(product(range(-1, 2), repeat=2))
    # 三つの厳密な負条件に解があるとき、その開扇形の端の原始ベクトルは
    # a,b に垂直なら各成分が 1 以下、c+d に垂直なら 2 以下（絶対値）。
    # 二端の和、または半平面なら内向き法線がこの探索範囲で負条件を満たす。
    rays = [w for w in product(range(-3, 4), repeat=2) if gcd(*w) == 1]
    neg = {s: {w for w in rays if dot(s, w) < 0} for s in steps}
    possible_neg = {s: {w for w in rays if dot(s, w) <= 0 and any(s)}
                    for s in steps}
    counts, radii = Counter(), Counter()
    for a, b, c, d in product(steps, repeat=4):
        cross = add(c, d)
        # 個別検査では両方の自ループが同時に負でなければよい。
        singles = all(dot(w, cross) >= 0 for w in neg[a] & neg[b])
        # 同じ粗付値 w の二つの辞書式細分で、それぞれ片方を負にできる場合も
        # 共通生成集合の w での最小値が型間の両不等式を満たさなければならない。
        pair = all(dot(w, cross) >= 0 for w in possible_neg[a] & possible_neg[b])
        cycle = relation(a, b, cross)
        assert pair == cycle, (a, b, c, d)
        actions = [[(0, a), (1, c)], [(1, b), (0, d)]]
        if cycle:
            radius = next(r for r in range(13) if viable(actions, r))
            radii[radius] += 1
            counts['global'] += 1
        else:
            assert not viable(actions, 3)
            counts['singles_only' if singles else 'single_rejected'] += 1
    print("2 types, Laurent rank 2", dict(counts), "minimum radii", dict(radii))
    assert sum(counts.values()) == 9 ** 4


def obstruction(n):
    """a<n は全素点で必ず通るが、零素点の a=n で落ちる例。

    S=F_2[x^±,y^±,z^±]。型 i の自ループは x^{-i} y と x^{i+1}/y。
    別のどの型にも z で移る。両自ループがともに負になる条件は
    (i+1)v(x)<v(y)<i v(x) で、全順序群でも異なる i について排反。
    したがって a<n の族に対し、どの付値でも自ループの一方を使える i がある。
    T_i={1,z}、他は {1} でよい。全て単元なので非零素点でも成り立つ。

    零素点で v_i は v_i(z)=(-1,0), v_i(x)=(0,-2), v_i(y)=(0,-2i-1)
    の単項式付値（辞書式順序）。第一成分が全型で最小となる型 i を取る。
    v_i では自ループを両方使えず、他型への z 遷移は第一成分を 1 下げる
    必要がある。ゆえに n 個では共通 T がない。
    """
    choices = [[(i, (-i, 1, 0)), (i, (i + 1, -1, 0))]
               + [(j, (0, 0, 1)) for j in range(n) if j != i] for i in range(n)]
    valuations = [((0, 0, -1), (-2, -2 * i - 1, 0)) for i in range(n)]
    for i, val in enumerate(valuations):
        losing = [j for j in range(n) if all(
            tuple(dot(p, s) for p in val) < (0, 0) for _, s in choices[j][:2])]
        assert losing == [i]
    zero, z = (0, 0, 0), (0, 0, 1)
    checked = 0
    for size in range(n):
        for family in combinations(range(n), size):
            good = min(set(range(n)) - set(family))
            gens = [[zero, z] if i == good else [zero] for i in range(n)]
            for ix in family:
                val = valuations[ix]
                def value(s):
                    return tuple(dot(p, s) for p in val)
                minima = [min(map(value, gen)) for gen in gens]
                for i in range(n):
                    assert any(add(minima[i], value(step)) >= minima[j]
                               for j, step in choices[i])
            checked += 1
    assert checked == 2 ** n - 1
    if n <= 6:
        assert not any(viable(choices, r) for r in range(4))
    return checked


def torsion(n):
    """S=F_2[x,y]、1 型、2 辺、P=x,y、G=(x^n,y^n) 共通。

    全素点の全付値族で T={1}。一方 W の像は S/(x^n,y^n) で
    1 を含む x,y 安定部分空間なので次元 n^2。標準単項式の張る空間で達成。
    """
    basis = {(0, 0)}
    for _ in range(2 * n):
        basis |= {(a + i, b + j) for a, b in basis for i, j in ((0, 1), (1, 0))
                  if a + i < n and b + j < n}
    assert basis == set(product(range(n), repeat=2))
    return len(basis)


if __name__ == "__main__":
    two_states()
    print("n-way obstruction, proper subsets", {n: obstruction(n) for n in range(2, 11)})
    print("torsion, minimum dimensions", {n: torsion(n) for n in (2, 3, 5, 8, 16, 32)})
```

```text
2 types, Laurent rank 2 {'single_rejected': 2776, 'global': 3321, 'singles_only': 464} minimum radii {1: 2920, 0: 289, 2: 112}
n-way obstruction, proper subsets {2: 3, 3: 7, 4: 15, 5: 31, 6: 63, 7: 127, 8: 255, 9: 511, 10: 1023}
torsion, minimum dimensions {2: 4, 3: 9, 5: 25, 8: 64, 16: 256, 32: 1024}
```

</details>

<a id="handover"></a>
### 13.17　同じ配送変更に対する交換と承認（比較前）

[紙上証明済み・査読通過] **いつ誰が選ぶか。** [n1029 §11.1](../../docs/note/n1029_locality_of_irreversible_change.md)
の差分での変換の考え方を、§12.7 の三段の配送先の切替えに用いる。
一つの案件ごとに同じ一組の表 $A,B,C$ が区画の振替 $P=CBA$ を決める。
審査で候補を選び直した後、その組で移行を始める。
一つの案件の一つの単位変更から、旧版を読み直す経路と移管した区画から読む経路の
全ての将来の列で集計を保つ。各期、今の結果は照合のために両経路とも記録し、
次にどの経路の確定値を引き継ぐかは後で決まる。
過去に確定したものは再計算の入力にもなるため差し替えない。
経路表自体は一つの移行中は同じ版である。

[紙上証明済み・査読通過] **差分の読取り。** 差分は符号付きであり、同じ集計先では足す。
移管された区画の旧・新の両者から引ける受渡し記録を区画ごとに持ち、
移管されなかった区画の寄与は、同じ配布先での増減が相殺するため零である。
移管を記録する欄は実際の二つの区画番号を伴い、異なるときだけ行がある。
この例では、区画内の全てのスロットからの受渡しを同一の監査項目で合計する。
出力形式の世代と集計期間の相対位置を二つの整数で表し、一つずらす作用を $z,w$ とする。
二方向（旧から新、新から旧）の変換を一対で記録する。
互換性の照合では、前の世代からの差を各方向に一世代進めたものに対し、
同じ経路での応答 $y$ と、方向が入れ替わる受渡し $u_s$ を足したものを読む。
二方向の一方にだけ集計期間を一つ繰り越す運用と、同じ期間に突き合わせる運用を比べる。

$$
        \begin{pmatrix}z&0\\0&z^{-1}\end{pmatrix}x
         = y + \sum_{s:P(s)\ne s}
            \begin{pmatrix}0&d\\1&0\end{pmatrix}u_s,\qquad d=w\ \text{または}\ 1 .
                                                                    \tag{13.15}
$$

[紙上証明済み・査読通過] これを各入力差分に対する出力の等式として課す。任意の条件分岐・引数渡しを許す。
入力 1 のみでも必要な式となり、係数の解は入力差分を掛けて全ての整数入力へ拡張できる。
外部が次に選べるのは $y$ またはいずれか一つの $u_s$。選ばれなかったものも
今期の公表で変更した範囲に数える。区画間の総和で照合できない場合、
区画別に残高を保存する場合、今後の読取りを制限した場合は別の Law になる。
これは既存のライブラリの挙動を推定したものではなく、採用時に固定する版間の規則である。

[紙上証明済み・査読通過] **比較。** 移管なし、少なくとも一つ、全ての三区分で、各発行後に
どの接続先を選んでも応じられる最小半径を調べる。移管数だけで改善し続けるなら、
区画を一つ動かす許可の証明を使っても十分な性能を保証できない。
一つでも動くときに (13.4) と同じなら、承認すべき対象は **全ての独立な選び直しの後も
移管の経路が残る** ことである。これなら §12.7 で検査した条件がそのまま現れる。
逆に移管がなくても他の実装で同じ期間を保証できれば、この関係を退ける。
また同じ三表を別の単位で発行したときと、発行単位を変えずに集計期間を変えたときも比較する。

### 13.18　二つの判断が分離する点

[紙上証明済み・査読通過] **交換の最小半径。** 受渡しがないときはどちらの成分も毎期一世代ずつ遠くなり、
$N$ 期で半径 $N$ が必要十分である。一つでも使えるなら、どれか一つを選んで
(13.4) の解を使える。逆に、任意の実装に対して §13.5 の非零項の追跡を行えば、
$y$ またはどれかの $u_s$ にその項の寄与が残る。
外部がその行先を選べば同じ上限がかかる。移管の個数を増やしても改善はない。
$d=1$ なら二方向を交互に使い半径 1 で永久に足り、$d=w$ なら (13.6) が正確である。

[紙上証明済み・査読通過] **同じ設定のまま行う二つの比較。** 例えば毎週の発行を 104 期続け、
各案件で原点から半径 8（145 箇所）の中だけで互換性を担当できるようにする。
$d=w$ の場合、移管がなければ 8 期まで、あれば 113 期まで続く。半径 7 では 85 期までである。
$d=1$ と $d=w$ で **104 期の承認対象と独立な選び直しの範囲は全く同じ** である。
一方は同じ半径でどこまでも続き、もう一方は続かない。統合容量の全情報を知っても、
次の版から担当範囲を延ばす必要があるかどうかは決まらない。

[紙上証明済み・査読通過] 逆向きには $d=w$ を固定して、直結と $U,V,P$ の間で
**各実変換の組と各期の必要半径を全て一致させる**。後者では $P$ を所有する部門が
自力で検査できるので、判定のための承認記録は 0 ビットである。
前者で全案件・全提出を同じ長さの枠で扱う場合、一案件だけでも各部門に複数の記録が要る。
実際、加算を零にし、各部門の置換ごとに、それを許す部門内記録の集合を取る。
二つの異なる置換で一方が他方に含まれるなら、後者の置換で全てを相殺する残りの二表を選ぶ。
前者の置換での組は許されているので、その記録のまま後者に置き換えられて矛盾する。
従ってこれらは反鎖であり、記録種類数 $M$ は
$\binom{M}{\lfloor M/2\rfloor}\ge q!$ を満たす。
これだけでは §12.7 の一括の通常枠を排除できない。そちらには半数条件への (12.1) が効く。

[紙上証明済み・査読通過] **費用の追加と適用限界。** §12.7 の表、読み直し、検査、保管の料金に、
実際に次に選ばれた履歴の各期の互換性の管理を足す。
上界の手順では一つの単位変更に対し非零な変換は各期一箇所、
係数は 1 または全て零。方向・移動量二つ・版番号・案件番号・選んだ区画または通常経路・
引き継いだ読取り・零かどうかを各 4 バイトとしても 64 バイト以内である。
他の行を零とするコード、書込み用の索引も課金し、全件 104 期で
記録は $6{,}815{,}744$ バイト、同じ大きさの索引を別途許しても 13 MiB。
この例での互換性の追加枠をコード 1 MiB、索引込み 16 MiB とする。
出荷後の経路表で移管された一区画を探す走査を別途見込み、
一度決まれば版と一緒に保存できる。直結の三表を走査する場合は $3bq$ 回、共有で実変換を経るとしても $5bq$ 回以内である。
これは §12.8 の判定を経た後の実行であり、
走査結果を承認の手掛かりとして事前配布する場合には承認記録に算入する。
各期はその一件の記録を読んで次を一件発行するだけであり、全履歴の表を格納しない。
再計算する個々の差分のデータ量とデータ処理時間は管理用の記録とは別で、
全案に同じ差分を一回通す。互換性が要る複数キーで異なる配置を採るならその数に応じて課金が必要である。

[紙上証明済み・査読通過] この二つの比較は、実際に出荷する同じ表から一方だけを知っても他方が復元できないことを示す。
(13.15) の成否の計算は (12.1) を用いずに終わる。従って、**この式だけでは未証明の
第二の大予想に依存する採否を得ていない。** 一般の版間の規則から同じ運用に受け入れられる
範囲を出すには、有限個の付値で失敗する事実から、何期後に半径がいくつ必要になるかへの橋が残る。

<details>
<summary>選び直しと将来の読取りの二つの比較</summary>

[有限計算で支持された予想] 2–4 区画の全ての三表（加算省略）と、受渡しが 0–4 本の両運用で半径 0–8、128 期まで。受渡し 1 本は式の対照用であり、置換でちょうど一区画が動くことはない。

```python
from itertools import permutations, product
from collections import Counter
from math import comb

def advance(layer,d,m):
    z=set()
    for i,a,b in layer:
        c=a+1-2*i
        z.add((i,c,b))
        for _ in range(m):z.add((1-i,c,b-d*(1-i)))
    return z

def horizon(d,m,r,N):
    H=[]
    for i in [0,1]:
        q={(i,0,0)}
        for n in range(1,N+1):
            q={v for v in advance(q,d,m) if abs(v[1])+abs(v[2])<=r}
            if not q:break
        H.append(N if q else n-1)
    return min(H)

for d in (0,1):
    for m in (0,1,2,3,4):
        H=[horizon(d,m,r,128) for r in range(9)]
        for r,value in enumerate(H):
            assert value==(r if not m or r==0 else 2*r*r-2*r+1 if d else 128)
        print('lag, moved, horizons capped at 128',d,m,H)

def mul(X,Y):return tuple(X[i] for i in Y)
def inv(A):return tuple(A.index(i) for i in range(len(A)))

for q in (2,3,4):
    E=tuple(range(q))
    G=list(permutations(E))
    moved=Counter()
    sections=[{} for _ in range(3)]
    for A,B,C in product(G,repeat=3):
        V=mul(B,A)
        P=mul(C,V)
        assert mul(V,inv(A))==B and mul(P,inv(V))==C
        m=sum(s!=P[s] for s in E)
        moved[m]+=1
        assert (P!=E)==(m>0)
        if m:
            for t,(a,b,c) in enumerate(((A,B,C),(B,C,A),(C,A,B))):
                sections[t].setdefault(a,set()).add((b,c))
    for data in sections:
        assert len(data)==len(G)
        assert all(not data[x]<=data[y] for x in G for y in G if x!=y)
    bound=next(i for i in range(16) if comb(i,i//2)>=len(G))
    print('q, distribution, messages at least per side',q,sorted(moved.items()),bound)
print('extra bytes, steps per table, positions',64*104*1024,104,1+2*8*9)
```

```text
lag, moved, horizons capped at 128 0 0 [0, 1, 2, 3, 4, 5, 6, 7, 8]
lag, moved, horizons capped at 128 0 1 [0, 128, 128, 128, 128, 128, 128, 128, 128]
lag, moved, horizons capped at 128 0 2 [0, 128, 128, 128, 128, 128, 128, 128, 128]
lag, moved, horizons capped at 128 0 3 [0, 128, 128, 128, 128, 128, 128, 128, 128]
lag, moved, horizons capped at 128 0 4 [0, 128, 128, 128, 128, 128, 128, 128, 128]
lag, moved, horizons capped at 128 1 0 [0, 1, 2, 3, 4, 5, 6, 7, 8]
lag, moved, horizons capped at 128 1 1 [0, 1, 5, 13, 25, 41, 61, 85, 113]
lag, moved, horizons capped at 128 1 2 [0, 1, 5, 13, 25, 41, 61, 85, 113]
lag, moved, horizons capped at 128 1 3 [0, 1, 5, 13, 25, 41, 61, 85, 113]
lag, moved, horizons capped at 128 1 4 [0, 1, 5, 13, 25, 41, 61, 85, 113]
q, distribution, messages at least per side 2 [(0, 4), (2, 4)] 2
q, distribution, messages at least per side 3 [(0, 36), (2, 108), (3, 72)] 4
q, distribution, messages at least per side 4 [(0, 576), (2, 3456), (3, 4608), (4, 5184)] 7
extra bytes, steps per table, positions 6815744 104 145
```

</details>

### 13.19　既存の問題に戻したときの範囲

[紙上証明済み・査読通過] **n1029 (101)。** 第 0 期に $a_0=1$ で自由に決められる $g_0$ に対し、
許された二つの $b_1$ による第 1 期の値の差が 1 となる。
この最初の選択は (13.1) の $x=y_2-y_1$、以後は一つの型での $y=zx$ で表される。
$x=1$ で始めてどちらの読取りに移っても応じることと元の問題は同値である。
特に、二つの応答の差を取れば $z$ 倍を繰り返す型の単位入力への応答が必要だから、
この例では型ごとに単位入力を課しても差はない。
一段目の応答を確定する時点、積 $a_ng_n$ により後から補正を足せなくなることは残る。
毎期の許可が見えてから発行する順序を任意の有限段階に広げ、
さらに §13.14 では補正どうしの積を持つ規則まで有界性の判定を与えた。
型の選択で外部の無限列に一つの非周期な時刻表を強制することや、
未観測の値で将来の観測可能性自体が変わる場合にはこの判定を主張しない。

[紙上証明済み・査読通過] **何が新しいか。** 付値による整閉包の判定、部分加群での不変性、
図の商と拡大、付値体上の格子の凸性、一つの到達集合で閉じる制御はそれぞれ先例のある道具である。
[n1029 §§4–6](../../docs/note/n1029_locality_of_irreversible_change.md)
での消去後の一つの類に対する全方向の判定も出発点である。
ここでは元の係数で許された選択を失わないようにしてから、
**相異なる評価の上で同一の応答候補を生成させる**。
(13.4) では全ての一付値の検査が通り、(13.9) で有限個ずつの差が任意に開く。
別々の応答を許して検査した結果だけを集める方法では (13.10) が出ない。
この問題と、付値の空間での加群の有限生成性、
Bruhat–Tits 建物の Helly 型定理、線形制御・多次元システムやベクトル加法系のゲームの
各文献との全面的な比較は未了である。一般の優先性は主張しない。

[紙上証明済み・査読通過] **上限の意味。** ある数の測定を同時に必要とするのは、
未知接続先が何案を持って来るかとは異なる。各付値で候補の大きさを抑えるのは容易で、
その付値の格子の基底を共通集合の中から選べる。有限族ならそれらを合わせ標準基底を加えればよい。
しかしどの素イデアル・付値を見るか、持ち上げの分母や (13.13) の生成数、
半径と待てる期数の関係は個数の制限からは出ない。
[n1032 A13](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md)
の全案数の有限打切りや、G-143 の任意の変更列の延長問題をこれで解決したとはしない。

[紙上証明済み・査読通過] **二つの証明の行き止まり。** 単独の付値から格子をつなぐ方針は
(13.4)、二つずつでそろえる方針は (13.9) で反証された。
いずれも本命より強い十分条件の反証である。
有限族の大きさを条件に織り込み、混合行列式で同じ列を作り直すと両方を越えられた。
従ってこの二つを未証明の大予想に対する現存の壁には数えない。

<details>
<summary>厳密性査読からの独立計算</summary>

[有限計算で支持された予想] 可能な状態に消える線形形式を二元体で逆に求め、(13.4), (13.15) を半径 0–8、(13.9) を 0–7 で別計算した。共通粗化は 2–7 型の最小値候補を列挙。法 4 で三次の冪零元があるときは、三組のうち二組で成功する場合を含めて、混合行列式の生成加群自体を照合した。

```python
from itertools import product,combinations
from functools import reduce
from operator import xor
from random import Random
from collections import Counter

def image_kernel(block):
    # all second components y of combinations with first component zero
    piv={}
    for u,v in block:
        while u:
            i=u.bit_length()
            if i in piv:
                a,b=piv[i]
                u ^= a
                v ^= b
            else:
                piv[i]=u,v
                break
        else:
            if v: yield v

def span(L):
    basis={}
    for w in L:
        while w:
            p=w.bit_length()
            if p in basis:
                w ^= basis[p]
            else:
                basis[p]=w
                break
    return list(basis.values())

def dual(N, dims, data, units):
    # annihilator recurrence: C'_i=sum_e A_e^t {f: (B_ej^t f)_j is in sum C_j}
    C=[[] for _ in dims]
    for step in range(1,N+1):
        D=[[] for _ in dims]
        for i,targets,dualcolumns in data:
            block=list(dualcolumns)
            shift=0
            for j in targets:
                block.extend((w<<shift,0) for w in C[j])
                shift+=dims[j]
            D[i].extend(image_kernel(block))
        D=list(map(span,D))
        if any(w & units[i] for i in range(len(units)) for w in D[i]):
            return step-1
        if all(len(c)==len(d) for c,d in zip(C,D)): return -1
        C=D
    return N

def lag(c,delta,copies):
    # every physical input and every candidate vector can be dense with both coordinates
    cells=[(a,b,i) for a,b in product(range(-c,c+1),repeat=2) if abs(a)+abs(b)<=c for i in (0,1)]
    col={x:1<<u for u,x in enumerate(cells)}
    n=len(cells)
    dualcols=[]
    for a,b,i in product(range(-c-1,c+2),range(-c-1,c+2),(0,1)):
        y=col.get((a,b,i),0)
        for j in range(copies):
            y |= col.get((a,b-(1-i)*delta,1-i),0)<<((j+1)*n)
        x=col.get((a-1+2*i,b,i),0)
        if x or y: dualcols.append((y,x))
    return dual(150,[n],[(0,[0]*(1+copies),dualcols)],[col[0,0,0]|col[0,0,1]])
for delta,copies in product((0,1),(0,1,3)):
    values=[lag(c,delta,copies) for c in range(9)]
    print('dual (13.4) and (13.15)',delta,copies,values)
    assert values==[0]+[c if copies==0 else 2*c*c-2*c+1 if delta else -1 for c in range(1,9)]
def horizon(c,dt,dw):
    terms=[(a,b,h) for a,b,h in product(range(c+1),range(-c,c+1),range(c+1)) if a+abs(b)+h<=c]
    col={p:1<<j for j,p in enumerate(terms)}
    n=len(terms)
    data=[]
    for i in (0,1):
        cols=[]
        for a,b,h in product(range(c+2),range(-c,c+2),range(c+2)):
            x=col.get((a-1,b,h),0)
            y=col.get((a,b,h),0)
            u=col.get((a-1,b,h-1),0) ^ (i*x)
            v=col.get((a-dt,b-dw,h),0)
            if x or y or u or v: cols.append((y|(u<<n)|(v<<(n+n)),x))
        data.append((i,[i,i,1-i],cols))
    return dual(100,[n,n],data,[col[0,0,0]]*2)
for dt,dw in product((0,1),repeat=2):
    values=[horizon(c,dt,dw) for c in range(8)]
    print('dual (13.9)',dt,dw,values)
    assert values==([0,1,2,3,5,7,10,13] if (dt,dw)==(0,1) else [-1]*8 if (dt,dw)==(1,0) else [c*(c+1)//2 for c in range(8)])
def test_dim(r):
    # count proper sets by brute force of minima (a_i=-h_i), modulo common translation.
    # needed by (13.9) at the common coarse place; no finite heights can solve the full cycle.
    feasible={sum((1<<j) for j in range(r) if H[j]<H[(j+1)%r]) for H in product(range(r),repeat=r)}
    assert all(any(A & X == A for X in feasible) for A in range((1<<r)-1))
    assert (1<<r)-1 not in feasible
    return 2**r-1
print('coarse minima feasible proper families', [test_dim(r) for r in range(2,8)])
# Test mixed-column closure over k=Z/4, S=k[t]/t^3, with actual submodules rather than a determinant-only identity.
def add(a,b):return tuple((x+y)%4 for x,y in zip(a,b))
def neg(a):return tuple((-x)%4 for x in a)
def mul(a,b):
    x,y,z=a
    u,v,w=b
    return (x*u%4,(x*v+y*u)%4,(x*w+y*v+z*u)%4)
def act(a,x):return mul(a,x[:3])+mul(a,x[3:])
def det(x,y):return add(mul(x[:3],y[3:]),neg(mul(x[3:],y[:3])))
def residues(T):
    # remove arbitrary constants since both standard basis vectors are always present
    H={(0,0,0,0)}
    for x in T:
        y=x[1:3]+x[4:]
        if y not in H:
            H={add(h,tuple(t*v for v in y)) for h in H for t in range(4)}
    return H
rng=Random(8177011)
def vec():return tuple(rng.randrange(4) for j in range(6))
def apply(P,x):return add(act(x[:3],P[0]),act(x[3:],P[1]))
def ok(T,P,G):
    B=residues(T+[act(g,G) for g in [(1,0,0),(0,1,0),(0,0,1)]])
    return all((y[1:3]+y[4:]) in B for y in map(lambda x:apply(P,x),T))
def thinvec():
    a,b,c,u,v,w=vec()
    return a,2*b%4,c,u,2*v%4,w
def test_mixed():
    I=[(1,0,0,0,0,0),(0,0,0,1,0,0)]
    counts=Counter()
    for k in range(120):
        generate=vec if k<20 else thinvec
        T=[I+[generate() for _ in range(rng.randrange(1,3))] for i in range(3)]
        H=[set() for _ in T]
        for triple in product(*T):
            for i in range(3):
                H[i].add(act(det(triple[(i+1)%3],triple[(i+2)%3]),triple[i]))
        M=sorted(set.union(*H))
        R=residues(M)
        assert all(residues(H[i]|H[i-1])==R for i in range(3))
        for trial in range(24):
            P=generate(),generate()
            G=vec()
            num=sum(ok(U,P,G) for U in T)
            if num>=2:
                assert ok(M,P,G)
                counts[num,len(R)<256]+=1
    print('mixed modules (number satisfying, result proper)',dict(sorted(counts.items())))
test_mixed()
```

```text
dual (13.4) and (13.15) 0 0 [0, 1, 2, 3, 4, 5, 6, 7, 8]
dual (13.4) and (13.15) 0 1 [0, -1, -1, -1, -1, -1, -1, -1, -1]
dual (13.4) and (13.15) 0 3 [0, -1, -1, -1, -1, -1, -1, -1, -1]
dual (13.4) and (13.15) 1 0 [0, 1, 2, 3, 4, 5, 6, 7, 8]
dual (13.4) and (13.15) 1 1 [0, 1, 5, 13, 25, 41, 61, 85, 113]
dual (13.4) and (13.15) 1 3 [0, 1, 5, 13, 25, 41, 61, 85, 113]
dual (13.9) 0 0 [0, 1, 3, 6, 10, 15, 21, 28]
dual (13.9) 0 1 [0, 1, 2, 3, 5, 7, 10, 13]
dual (13.9) 1 0 [-1, -1, -1, -1, -1, -1, -1, -1]
dual (13.9) 1 1 [0, 1, 3, 6, 10, 15, 21, 28]
coarse minima feasible proper families [3, 7, 15, 31, 63, 127]
mixed modules (number satisfying, result proper) {(2, False): 156, (2, True): 784, (3, False): 95, (3, True): 582}
```

</details>

<a id="round-eleven"></a>
### 13.20　第 11 回の判定と引継ぎ

[紙上証明済み・査読通過] **判別の結果。** 将来列の先読み、方向だけの試験、
全ての付値での個別の試験の順に反例が出た。
体に移してから核を取り直すと元の制限が消え、元の核を残しても粗い測定で選択が衝突する。
二つずつで十分という説も (13.9) で破れた。
全ての有限族でも不足するという説に対しては、混合行列式を取ることで
**付値と要求を合わせて総次元 $D$ 個**という最良の判定が得られた。
同じ式から有限期間における要求の分割 (13.13a) も得た。

[開予想] 独立査読は §13.19 までで固定し、軽微な修正を一巡確認した。
三者とも認定と部分結果を分けており、修正後も判定に変更はない。

| 拒否権を持つ査読 | 全体の中心と A の大予想認定 | 今回の部分結果 |
| --- | --- | --- |
| 厳密性・反証 | Major findings。有限同時試験は証明に達し、未解決の二つの壁は残っていない | No major findings。四条件・鋭さ・期間式を確認。商への写像と単項式付値の範囲を明記 |
| 新規性・波及 | Major findings。比較の独立性だけでは直交対の認定に届かない。任意の非線形な相互依存は未決 | No major findings。元の核と共通の列を保つ一つの式が三つの判定に効く。初期入力の指定を修正 |
| 工学 | Major findings。104 期の採否は個別の道の計算で決まる。一般の保証に有効な半径の上限は別問題 | No major findings。7 で 85 期、8 で 113 期。表の走査が不要なのは切替え後の運用全体ではなく各者の再判定 |

| 7 条件 | 第 11 回終了時 |
| --- | --- |
| 1　多世界 | B で充足。A の定理には零因子・整数・多項式・分岐・可逆な移動で独立試験 |
| 2　一般性・鋭さ | B で充足。A は $D$ が鋭い。非線形規則では観測順と (13.14) の形が要る |
| 3　実在根拠・壁 | B で充足。A は二つの失敗を克服、強める余地がある |
| 4　新規性・統一性 | B で充足。A は §13.19 の比較範囲で同一列の役割が明確 |
| 5　波及 | **未達**。A の有界性は前進したが (12.1) によるものではなく、第二の未証明の主張は未確定 |
| 6　工学 | B で充足。A は個別方式の採否を一般の規則に押し広げる必要がある |
| 7　査読 | 全体は Major findings。今回の A の部分結果は 3 本通過 |

| GOAL §5 | 第 11 回の照合 |
| --- | --- |
| 1　一般性 | 三値以上、候補別、閉路、整数、非単調な選択、段階別の多項式に適用。任意の未知量間の積への適用は主張しない |
| 2　既存未解決課題 | B の X1 に加え A の (101) を含む波及判定を得た。未証明の対の両方を必要とする前進には至らない |
| 3①　交換と並列統合 | 同じ表で選び直しと将来の補正を交互に外した比較。全候補に通る費用保証は残る |
| 3②　中間抽象 | §12.7 の管理変更の比較を継承。今回の期間だけで新しい抽象選択が決まるとはしない |
| 横断 | 第 5 問の審査件数、第 6 問の持ち上げ、第 8 問の旧版への退路と記録の費用を分離。G-143 §29.2 の延長可能性と §35.7 の桁損失に対し、ここで測るのは全分岐で同時に要る空間の広がりである |

[開予想] **残す結果**は (12.1) と、(13.12) を共通に使う有限同時試験・期間ごとの比較。
**退ける説明**は、二つの費用の分離や個別の道の計算だけで直交する二つの大予想を得たとする説明。
**次の一問**は、各チームが読める要求の組ごとに半径を保証したとき、
全てを選び直せる版を支えるために何倍の範囲を予約すれば十分かである。

</details>

<a id="amplification"></a>
## 14　各部門の保証を合わせると、どこまで広がるか

### 14.1　第 12 回。先を見ない変更の費用（検算前）

[開予想] **同じ許可の別の使い方。** §13.9 は有界かどうかを $D$ 個ずつの試験に戻した。
しかし部門が一度に確認できた範囲で、複数部門を同時に受け入れるにはどれだけの予備が要るか。
(13.13a) はある組の保証を複数回使うたびにその分の広がりを加算する。
§12.1 では許可の重なりを利用して、同じ部門の記録を複数の組合せで使い回せた。
今回は、重なる要求に応じるときに同じ補正を何度まで使い回せるかを調べる。

| 設定 | 観測は一致 | 残っている違い |
| --- | --- | --- |
| A | どの二要求にも半径 1 で対応できる | §13.12 の有限期の検算では、後で要求が自由に変わると全体の半径が 1 のままかどうかは別である |
| B | 同じ $P$ と同じ移管先を実現する | §13.18 で、どの表を審査後に独立に選び直せるかにより、接点に渡す量が変わる |
| C | 振替表でも累積表でも入口の後を一件で振り直せる | 先にどの担当を増やしたかにより、同じ通常枠に一括で入るかが違う |

[開予想] **測る量。** $k$ は零環でない可換 Noether 環とし、$D\ge1$。
有限な非空の要求名の集合 $E$、部門が試験できる非空部分集合の族 $\mathcal I$、
各 $I\in\mathcal I$ の正整数の上限 $c_I$ を固定する。
§13.2 の総次元 $D$ で、$S$ は有限生成可換 $k$ 代数全体を動く。
各要求名には一つの型と (13.7) の応答規則がある。有限個の候補にそれぞれ名前があり、
全候補の値を発行した後、どれか一つが次期に選ばれる。
$P,G$ は初めからこの形で与えても、(13.1) から求めてもよい。
$R_I$ は $R_I(\infty)$ と書くべきものを略したものである。

$$
       H_k(D,\mathcal I,c)=
       \sup\{ R_E : R_I\le c_I\ \text{for every } I\in\mathcal I\}.             \tag{14.1}
$$

[開予想] 初めの各単位変更もその後の選択も任意である。
試験ごとに使う戦略を変えてよい。全部門を受け入れるときは全ての要求に一つの戦略が要る。
$H_k$ は上限の報告だけで必ず保証できる最小の半径であり、ある特定の現場の推定値とは異なる。
接続表の他の部分を開示する必要がない。$D$ 個以下の各要求集合がどれかの $I$ に入ることを
まず仮定し、これを外したときも調べる。

### 14.2　結合する木、担当の移動、多重線形写像（検算前）

[開予想] **木で組み立てる説。** 葉に $I$ を置き、その費用を $c_I$ とする。
内部では $D+1$ 個の子のうち $D$ 個以上に現れた要求を全て残す。費用は子の合計とする。
根で $E$ 全体が得られる最小費用を $T$ とする。存在しなければ無限大とする。
§13.10 の行列式は要求ごとに一つの子だけを外して応答できるので $H_k\le T$。
一度に一組ずつしか外せないことが本質であれば、この上界は正確なはずである。

[開予想] **担当を移す説。** 費用 $c_I$ で $I$ を一つの欄として何個でも購入できる。
各欄の担当を $1,\ldots,D$ の一つとし、別に今の担当を一人指定する。
相手が要求 $e$ を指定したら、こちらは $e$ を含み今の担当のものである欄を一つ選ぶ。
相手がその欄と今の担当を同じ任意の番号に替える。ほかの欄はそのままである。
一つの初期状態からこのやり取りをどこまでも続けられる最小の購入額を $G$ とする。
任意の状態で支払う移動の費用ではない。最初に必要な欄の総費用である。
今読んだ一個の位置と、次の担当が違うことだけで費用が決まるなら $H_k=G$ と予測する。

[開予想] **多重線形で重なりを保つ説。** 同じ欄の列 $I_1,\ldots,I_s$ を購入する。
$V=k^D$ とし、$V^s\to V$ の多重線形写像の加群の中で、
$$
           C_j=\{(v_1,\ldots,v_s)\mapsto
             v_j f(v_1,\ldots,\widehat v_j,\ldots,v_s): f\text{ は }k
                                \text{ 値多重線形}\}
$$
とする。帽子はその入力だけを使わないことを意味する。
部分加群 $U$ が次を満たすことを要求する。
$$
                  U=\sum_{j:e\in I_j}(U\cap C_j)
                            \qquad(\text{全ての } e\in E).                     \tag{14.2}
$$
$U$ の写像を標準基底で評価した全ての出力座標が単位イデアルを生成することも課す。
これが可能な最小費用を $L_k$ とする。体なら後の条件は $U\ne0$ だけでよい。
入力の一つが実際の応答に使われ、残りはその係数を与える。
どの要求が来た後でも、一つの同じ空間をその要求に応じる欄から作り直せることが要点である。

[開予想] **本命。** $H_k=L_k$ か。さらに $L_k=T$ まで常に成立するか。
木による説明を本命の強化として試す。同じ欄を複数の親の下で使い回したり、
標数によって新しい線形関係が生じたりすれば、木だけの規則は失敗し得る。
その反対に、個々の座標での成功が常に (14.2) へ持ち上がるなら、担当の移動だけで十分になる。

### 14.3　判別入力を先に決める

[開予想] $D=2$、要求は四つ、部門は六つの異なる二要求の組、費用は一律 1 とする。
三つの要求なら三枚必要で、四つの要求には木では七枚、担当の移動では六枚で済むと予測する。

| 比較 | 同じ二要求ずつの報告からの予測 | 何を見れば退けられるか |
| --- | --- | --- |
| 木 | 全体で半径 7 を要する例がある | 六欄で (14.2) を満たし半径 6 を保証できる |
| 担当の移動 | 六枚のほかに新たな費用は要らない | 六欄で (14.2) が失敗し、実際の系も半径 6 では不足する |
| 多重線形 | 係数どうしを合わせる制限で 7 に戻る。これを本命とする | (14.2) の可否と全ての実装に対する必要量との間に差が出る |

[開予想] 木では、四つ全てを子のどれにも任せず得るには、
三つの子で合計八回以上の要求への対応が要り、二つが三要求以上を担う。
担当の移動では、赤の欄に四つの要求を覆う三辺を置き、残りを青、現在は赤とする。
赤から青へ渡すと二本の赤は四点全てを覆うか、一点だけを落とす。
落としたときにはその点につながる青の辺で次の任意の要求に応じられると予測する。
六つのうち一つでも欄が足りないときには、二つの要求を交互に出す。

[開予想] **独立の測定。** 必要量を測るため、固定した $D$ 成分の状態で、
各部門に標準基底と独立変数の列を複数本ずつ許す。
現在の状態を、今回受け付ける部門の列の結合として表す。
後で各係数を引き継いで同じ部門の**別の列にも交換できる**とき、
何個の部門の位置を同時に使うかを測る。
(14.2) がこの独立の測定と一致するか、二元体・奇標数・整数・冪零係数で試す。
さらに五要求、重みが異なる場合、同じ二つを覆わない部門を含む場合、
途中までしか見えない非線形な変更でも比較する。
木が破れた場合、三部門から一部門が抜けたときに補正が再利用されるための条件を取り出し、
最初の入力以外に当てる。

### 14.4　二つの単純な説明は逆の側から外れる

[紙上証明済み・査読通過] **先に通る順序。** 零環でない可換 Noether 環について
$$
                            G\ \le\ L_k\ \le\ T,\qquad H_k\ \le\ L_k .          \tag{14.3}
$$
$G$ への向きでは、$U$ の写像のある基底入力で、出力のある座標が非零となる所を一つ取る。
入力の基底番号を各欄の担当とし、非零な出力の番号を現在の担当とする。
要求の後に (14.2) の分解を取る。その座標を零以外にする項が必ずある。
その項の $j$ は現在の担当と同じ番号を持ち、そこをどう替えても $f$ の値は同じである。
従ってその項自体を次に使えば、相手が選んだ新しい番号で非零を保てる。

[紙上証明済み・査読通過] $T$ からは、葉では恒等写像を使い、各頂点で子の写像の値を
(13.12) の列として全ての $\Delta_a t_a$ の包を取る。
要求を持たない子が一つあればその番号の項を除いて生成できる。
$t_a$ が応答するならその分解を使え、掛けた行列式は他の子の欄だけを使う。
各子での全評価の $k$ 線形包が $V$ なら、多重線形性と標準基底での (13.12) により
親でもそうなる。従って (14.2) が成り立つ。

[紙上証明済み・査読通過] $H_k$ への上界は次の通りである。各 $I_j$ の保証から (13.7) で閉じる
$k$ 部分加群 $W_j$ を取る。型を直和し、各生成元は一つの型だけに属するように取る。
$U$ の写像に各 $W_j$ の列を代入した値全体の $k$ 線形包を $W$ とする。
代入は $S$ 係数へ延長して行う。$W$ は各型の直和である。
一つの要求で (14.2) の分解を取れば、一つの型だけに属する列のスカラー倍から生成できるからである。
またこの分解に出る $v_j f$ について、$f$ の基底入力での値に任意の標準基底を掛けたものが $W$ に入る。
これらの係数は全て合わせて単位イデアルを生成するから、標準基底は全て $W$ に入る。
任意の現在の要求で分解し直したとき、$v_j$ の応答に $f$ の値を掛ければ、
現れる全ての発行先も同じ $W$ に入る。$v_j$ を取り替えても他の入力を使う $f$ は変化しない。
自由係数には同じスカラー倍を使う。半径は購入額の和以下である。

[紙上証明済み・査読通過] **必要な被覆。** $D$ 個以下の要求の集合がどの $I$ にも入らなければ、
相異なる担当をその要求それぞれに割り当てる。最初の担当がこれらの一人でなければ、
最初の応答の後でその一人に替える。毎回今の担当の要求を出し、選んだ欄にない要求の担当へ移す。
その欄は二度と応じられなくなるので $G=\infty$。逆は §13.12 の木による。
この場合 $H_k$ も無限大であることは次節で確認する。

<a id="universal-radius"></a>
### 14.5　任意の応答戦略を多重線形空間へ戻す

[紙上証明済み・査読通過] **体上の正確な答え。** $k$ が体なら、任意の $D$、任意の購入表、任意の正整数費用について
$$
                               \boxed{ H_k=L_k }.                              \tag{14.4}
$$
下限には、初めから一つの型だけを使う。出力を取る選択肢は多く、
一つの要求の全ての読取りが後続になり得る。上の節の上界の構成から出発せず、
§14.3 の交換を繰り返す系からこの空間自体を取り出す。

[紙上証明済み・査読通過] 半径 $r\ge0$ での保証を仮定する。各部門 $I$ について、
$D$ 本の標準基底と、相異なる $r+1$ 本の新しい列を用意する。これらを $v_{Ia}$ と呼ぶ。
新しい列の各座標はそれぞれ専用の変数 $x_{Ia,l}$ の $c_I$ 乗である。
$S$ はこれらの全ての変数の多項式環とする。
現在の要求 $e$ で状態 $p$ を次のように表し、右の全ての値を発行する。
$$
          p=\sum_{I\ni e,a} v_{Ia} u_{Ia},\qquad
             y_{Iab}=v_{Ib}u_{Ia}
                 \quad(I\ni e,\ a,b\text{ はその部門の全列番号}).            \tag{14.5}
$$
どの要求も少なくとも一部門に入る場合を先に扱う。
標準基底で解けるので (13.7) である。各 $u_{Ia}$ は $b$ に第一標準基底を選んだ出力から読める。
その成分を代入した式を全て並べれば (13.1) でもある。
一つの部門の要求だけなら、その列の $k$ 線形包の中でいつでも応答できる。
従って全ての上限 $c_I$ を同時に満たす。

[紙上証明済み・査読通過] **次数の分離。** $X_{Ia,l}=x_{Ia,l}^{c_I}$ とし、
全ての指数が対応する $c_I$ の倍数である項だけを取る射影を施す。
これは $k[X]$ 線形であり、単位変更を保ち、半径を増やさない。
よって戦略があるなら $k[X]$ の中で足りる。
新しい列ごとにその $D$ 座標の総次数を一つ数え、多重次数 $\alpha$ とする。
新しい列には対応する単位次数 $d_{Ia}$、標準基底には次数 0 を付ける。
状態の多重次数を $\alpha$ に限ると、$u_{Ia}$ は次数 $\alpha-d_{Ia}$ の部分だけでよく、
各 $y_{Iab}$ は次数 $\alpha-d_{Ia}+d_{Ib}$ の部分に限れる。負の次数の空間は零とする。
実際、(14.5) の各読取りは一つの積だけなので、元の応答からこの部分を取り、
選ばれた次の出力に対応する次数で次の応答を同様に射影すればよい。
元の実行を並行して追えば未来を知らずに済む。
従って半径 $r$ 内で無限に応答できる全状態の $k$ 部分加群 $W$ はこれらの次数に分かれる。

[紙上証明済み・査読通過] **これ以上列を増やせない所を取る。**
各新しい列を高々一回だけ用いる次数のうち、$W_\alpha\ne0$ で重み
$\sum_{Ia}c_I\alpha_{Ia}$ 最大のものを一つ選ぶ。
最初は標準基底がある。この重みは $r$ 以下なので各部門には未使用の新しい列が残る。
$W_\alpha$ の元に各要求で応答し、先のように次数を選ぶ。
$a$ が標準基底であれば、$b$ に未使用の新しい列を選んだとき、
$u_{Ia}\ne0$ なら今より重い、かつ各列を高々一回使う非零状態ができる。
変数の冪を掛けることは単射なので、これは不可能である。
従って表現に使う $a$ は今ある新しい列のいずれかだけである。

[紙上証明済み・査読通過] $W_\alpha$ を、使った列を変数とする多重線形写像の空間と読む。
$p$ の分解に現れる各 $v_{Ia}u_{Ia}$ は $b=a$ という実際の候補であり、
同じ $W_\alpha$ に属する。しかも $u_{Ia}$ はその列の変数を一つも含まない。
従って $U=W_\alpha$ として (14.2) を得る。非零空間なので体ではこれで十分である。
購入費は $r$ 以下であり、上界と合わせて (14.4) となる。
無限大の場合も各 $r$ に対して同じ論証ができる。

[紙上証明済み・査読通過] **係数環を替えるとき。** (14.5) の構成も次数の分離も体を必要としない。
任意の極大イデアルを法として応答があればその像が使えるので、
$H_k\ge\sup_{\mathfrak m} L_{k/\mathfrak m}$ である。
実際、各 $r$ の (14.5) を $k$ 上に書き、半径 $r$ での成功を剰余体へ送ればよい。
どの部門にも入らない要求があれば、一変数の多項式環でその要求だけ $p\mapsto xp$、
残りは恒等とできる。従って被覆が不十分なら一般の $k$ でも $H_k=\infty$。
一方、非零な $W_\alpha$ の全ての係数が一つの真イデアルに入ることはあり、
非零という理由だけで (14.2) の後の条件が得られるとはいえない。

### 14.6　四要求の失敗と五要求の成功

[反証済み no-go] **四要求。** 二成分、全ての二要求の組を費用 1 で購入できるとき、
二元体で $G=6<L_k=H_k=T=7$ となる。
任意の二要求を一緒に含む欄が必要であり、ちょうど六欄なら全ての辺を一度ずつ買うしかない。
§14.3 の赤の三辺から始める方法は常に動く。
残る赤二辺が全点を覆えば青にはどの点にも少なくとも一辺ある。
覆わなければ落とした点からの全ての辺は青である。
同じ担当を続けて指定されたら同じ状態に留まるのでいずれでもよい。
木は §14.3 の下界を、三要求ずつ二つと残り二要求の一つで達成できる。

[紙上証明済み・査読通過] **線形空間の検査。** 体上の固定欄で $W=\sum C_j$ から始め、
$$
            W\longleftarrow
              \bigcap_{e\in E}\sum_{j:e\in I_j}(C_j\cap W)                     \tag{14.6}
$$
を繰り返す。減少列であり、どの解も残り、停止時には (14.2) を満たすので正確である。
各基底入力の担当の個数から出力の担当を一つ引いた度数ごとに分けられる。
実際、$C_j$ の基底は、$j$ 以外の入力を一つ指定し、
その入力でだけ $j$ の値を返す写像で取れる。この各々が一つの度数に入る。
全ての和と交わりでこの直和が保たれる。度数の成分が負の所は初めから零である。
二元体では以下の列消去で六欄は全て零、七欄の一例では非零である。

[反証済み no-go] **五要求。** 五点の全ての二点集合を一つずつ買うと、
二元体で度数 $(6,3)$ は零に落ちるが $(5,4)$ は 102 次元が残る。
従って $H_k=L_k=10$。一方、どの子にも五要求を任せない最小の木では
子の要求数の和が 10 以上で、一番小さい費用での配分は $3,3,4$ となる。
費用は $3+3+7=13$。この配分は外す集合を $2,2,1$ と分けて実現できる。
重みのない場合でも木で最も安く組み立てる説は破れる。
四要求と五要求は、二つの失敗の向きが逆になる。

<details>
<summary>対称な成分を分けた二元体の消去</summary>

[有限計算で支持された予想] 二成分、三・四・五要求。左の数が少ない方の度数。四要求で一欄を重複させた対照も含める。各リストは (14.6) での次元の推移。最後の四行は §14.7 以降に別途検算した三成分の四・五要求、二成分の六要求、二つの要求を同じ欄で受け付ける場合。

```python
from itertools import product, combinations
from collections import Counter

def pivot(H,x):
    while x:
        k=x.bit_length()
        if k not in H:
            H[k]=x
            return
        x ^= H[k]

def intersect(U,V):
    P={}
    for v in U.values():
        x=v
        while x:
            k=x.bit_length()
            if k not in P:
                P[k]=(x,v)
                break
            a,b=P[k]
            x,v=x^a,v^b
    W={}
    for x in V.values():
        v=0
        while x:
            k=x.bit_length()
            if k not in P:
                P[k]=(x,v)
                break
            a,b=P[k]
            x,v=x^a,v^b
        if not x and v:pivot(W,v)
    return W

def add_all(xs):
    W={}
    for X in xs:
        for v in X.values():pivot(W,v)
    return W

def tensor(D,s,counts):
    numbers={}
    cells=[]
    for j in range(s):
        C={}
        for t in product(range(D),repeat=s-1):
            if tuple(t.count(i) for i in range(D))!=counts:continue
            v=0
            for a in range(D):
                row=t[:j]+(a,)+t[j:]+(a,)
                v|=1<<numbers.setdefault(row,len(numbers))
            pivot(C,v)
        cells.append(C)
    return cells

def stable(cells,groups):
    W=add_all(cells)
    hist=[len(W)]
    while W:
        U=[intersect(W,C) for C in cells]
        X=W
        for J in groups:X=intersect(X,add_all(U[j] for j in J))
        hist.append(len(X))
        if len(X)==len(W):break
        W=X
    return hist

def check(n,edges):
    Cs=[tuple(j for j,L in enumerate(edges) if e in L) for e in range(n)]
    s=len(edges)
    print(n,edges)
    for a in range((s-1)//2,-1,-1):
        print(a,stable(tensor(2,s,(s-1-a,a)),Cs))

if __name__=='__main__':
    for n in (3,4,5):
        edges=list(combinations(range(n),2))
        check(n,edges)
        if n==4:check(n,edges+[(0,1)])
    for n,d in ((4,3),(5,3),(6,2)):
        edges=list(combinations(range(n),d))
        groups=[tuple(j for j,L in enumerate(edges) if e in L) for e in range(n)]
        s=len(edges)
        print('n,D,balanced component',n,d,stable(tensor(d,s,((s-1)//d,)*d),groups))
    cols=[(0,1),(1,2),(0,2)]+[(i,3,4) for i in range(3)]
    groups=[tuple(j for j,L in enumerate(cols) if e in L) for e in range(5)]
    print('merged tests',[stable(tensor(2,6,(5-i,i)),groups) for i in range(3)])
```

```text
3 [(0, 1), (0, 2), (1, 2)]
1 [5, 2, 2]
0 [3, 0]
4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
2 [34, 12, 6, 0]
1 [20, 2, 0]
0 [6, 0]
4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 1)]
3 [69, 33, 25, 15, 12, 12]
2 [55, 21, 13, 3, 0]
1 [27, 3, 0]
0 [7, 0]
5 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
4 [461, 212, 122, 102, 102]
3 [329, 110, 20, 0]
2 [164, 20, 0]
1 [54, 0]
0 [10, 0]
n,D,balanced component 4 3 [23, 3, 3]
n,D,balanced component 5 3 [11744, 2854, 524, 29, 0]
n,D,balanced component 6 2 [12869, 7689, 6353, 6228, 6228]
merged tests [[6, 0], [20, 2, 0], [34, 12, 6, 0]]
```

</details>

[反証済み no-go] **もっと短い木の反例。** 欄を五つ用意し、要求は五つから三つを選んだ十通り、
各欄はそれを含む要求に対応するものとする。費用は一律 1。
二つの要求がただ一つの指定欄でだけ交わるようにできるので、五欄全てが必要である。
ベクトル二本の行列式を $[a b]=\det(v_a,v_b)$ とし、五つの番号を重複なく使う
$v_j[a b][c d]$ 全ての包を取る。要求の三つの番号に $j$ が無ければ、
どちらかの組がその三つに入る。例えば $a,b$ なら
$$
                  v_j[a b]=v_a[j b]+v_b[a j]
$$
で再分解できる。標準基底への代入で係数 1 もあるので、全ての $k$ で $L_k=H_k=5$。
木で葉が五つ以下なら根だけが葉の場合を除き根の直下に少なくとも二つの葉がある。
その二つの欄を避ける要求を一つ選べてしまう。
この例の大小関係は二元体での消去にも標数にも依存しない。

<a id="complete-reserve"></a>
### 14.7　何回使えば十分かを広い範囲で問う（次の検算前）

[開予想] **最小限の欄で足りる条件。** 必要な二要求の全ての組を用意したとき、
四要求では同じ欄をもう一度買い、五要求ではどの欄も一度だけ買えば済んだ。
単に欄の数を増やしても、同じものを再利用できるとは限らない。
(14.2) は、その区別に必要な入力位置と係数を両方残す。
この差を、もとの $D$ 個の同時試験が与える**全ての $D$ 要求**で測る。
$n=|E|\ge D$、$\mathcal I=\binom{E}{D}$ とし、費用は個別に変えてよい。
(14.3) と剰余体への制限から全ての欄を一度ずつ買う費用が必ず下限となる。

[開予想] **格上げした本命。** 任意の $D\ge1$ と $n\ge2D+1$ で、任意の $k$ について
$$
                  H_k=L_k=\sum_{I\in\binom{E}{D}} c_I .                       \tag{14.7}
$$
一般の購入表では引き続き (14.1) と (14.2) の等価性を調べる。
$2D+1$ は、$D$ 個の子に限らず残る一組があっても同じ型の二組の相殺を作れる
最初の大きさとして試す値である。$D$ ごとに最初の全ての成功例がここから始まるとはいわない。
この具体的な数値が破れたら、成功を決める組の形まで戻って調べる。

[開予想] **別の入力を三つ先に決める。**

| 入力 | 一度ずつで足りるという説 | 競合する説明と判別 |
| --- | --- | --- |
| 五要求、二成分、整数係数と奇標数 | 十欄。費用の最大のものが一つだけでも、全てを一回ずつでよい | 標数 2 特有の相殺なら奇標数で (14.6) が零になる。整数の成功には除算なしの選び直しが要る |
| 六要求、二成分、初めての 15 欄 | 全て一度ずつ、二元体でも 15 で成功 | 奇数個の点を持つ場合だけが成功する説では偶数のここで 15 が不足する。木では 21 の上界。最大不動点と構成費を比べる |
| 二成分、五要求のうち二点を一つの要件にまとめたとき | 二点をまとめる前の全ての個別試験を残せば十欄で足りる | 一部の重なる試験を統合しても、二つずつを網羅するだけで常に一度ずつで足りるか。下記で四点の場合への変化を測る |

[開予想] 最後は五要求 $1,2,3,4,5$ のうち、$4,5$ を対称に扱って、
$\{1,2\},\{2,3\},\{3,1\}$ と $\{i,4,5\}$（$1\le i\le3$）の六つを購入表にする。
$4,5$ を同じ欄で受け付けられても、要求自体を同じ式にする制限はない。
全ての二要求をなお網羅し、以前より少ない六欄で足りると予測する説と、
四要求の差が戻り七欄を要すると予測する (14.2) を比較する。

### 14.8　整数での組み替えと、三成分以上への制限

[紙上証明済み・査読通過] **係数を変える。** (14.4) は体を部分環に持つ任意の $k$ で成り立つ。
多重線形写像の係数を準同型で送れば (14.2) の分解も係数の単位イデアルも保たれる。
像の係数で生成して使えばよい。体の拡大での可否は両方向で一致する。
(14.6) が有限回の和と交わりで停止し、体の拡大はこれらを保つからである。
部分体に上界、剰余体に下界を適用して挟めばよい。
この範囲には非被約環や、素標数または有理数上で定義された非線形な関係を持つ環も入る。
整数や一般の混標数については、この論法だけでは足りない。

[紙上証明済み・査読通過] **四要求の費用の決定。** 二成分で全ての対を一度ずつ、計六欄使う場合、
任意の非零可換環で (14.2) を満たす部分加群は零だけである（係数の条件を課す前）。
一つの計算方法は、各欄で $W_j=C_j$ から始め、要求 $e$ ごとに
$$
        W_j\longleftarrow W_j\cap\sum_{i:e\in I_i} W_i
                                       \qquad(e\notin I_j)
$$
とすることである。解の各 $U\cap C_j$ は最後まで残る。
基底入力と出力の番号の組を行に取る。$C_j$ は、入力 $j$ と出力だけを同時に反転して得る
二つの行に 1 を持つ列を基底とする。
欄の順を $12,13,14,23,24,34$ とし、要求 $1,2,3,4$ の順で、
第一巡後の階数は $4,4,6,4,6,6$、第二巡後は全て零になる。
下の独立検算では消去の軸が全て $\pm1$ であることを検査した。
従って一次関係の生成と交わりの計算がそのまま全ての環で通る。
特に全ての体で失敗するから、§14.5 によって任意の $k$ でも六欄分の半径では足りない。
重みがある場合も、全辺が必要である。

[紙上証明済み・査読通過] 例えば $12$ を二度買うと、$123$ と $124$ をそれぞれ三辺で保証し、
$34$ と合わせて三つのうち二つに現れる要求を取ればよい。
従って **$D=2$、四要求なら**
$$
                 H_k=L_k=T=\sum_I c_I+\min_I c_I .                           \tag{14.8}
$$
§14.7 の $4,5$ をまとめた六部門の場合、(14.2) での二条件は同じである。
下界には二つの要求を同じ式としてよく、上界の木では両方に同時に応じられる。
従ってそれぞれ費用 1 ならやはり 7 である。

[紙上証明済み・査読通過] **要求を一つ、成分を一つ減らす。** $D\ge2$ とする。
体上で (14.2) の解があるなら、要求 $e_*$ を含む欄だけを残し、その各欄から $e_*$ を削り、
残りの要求に対して $D-1$ 成分で解がある（使えない欄は除く）。
実際、$e_*$ に対応できない欄を外側と呼ぶ。
$U$ の非零な基底係数のうち、外側で入力が第 $D$ 基底**以外**の個数が最小のものを選ぶ。
出力が第 $D$ 成分なら $e_*$ によって分解し、§14.4 のように
今使える一欄と出力をともに第 1 成分へ移す。外側の個数は変わらない。

[紙上証明済み・査読通過] 外側の入力をその基底のまま全て固定し、内側のうち第 $D$ 基底だった欄も固定する。
残る入力と出力を最初の $D-1$ 成分に制限・射影した空間は非零である。
各要求での分解のうち、固定した第 $D$ 基底の項は射影で零になる。
外側で他の番号に固定した欄の項が残るなら、その項のその入力と出力だけを第 $D$ 成分へ替えられ、
先の最小性に反する。従って内側の可変な欄からの分解だけが残る。
割り当てのない欄は固定した非零係数での入力を代入すればよい。
余った使用可能な欄を戻すには、その各欄に一つの座標関数を掛ける。
こうして主張を得る。

[紙上証明済み・査読通過] **全ての $D\ge2$ での差。** $n=D+2$、全ての $D$ 元部分集合の表では、
どの $D-2$ 要求を先に固定しても、残る四要求の六辺のうち少なくとも一つは
重複購入を必要とする。さもなければ上の操作を $D-2$ 回行うと先の六欄の失敗に至るからである。
従って元の全部門を一回ずつ買う費用に加えて、
**全ての $D-2$ 要求を覆う $D$ 元部分集合の最小被覆費**が $H_k$ の下界に要る。
これも剰余体で示してから戻せる。
二成分で見えた追加費用は、成分数が増えると複数の位置の同時被覆に変わる。

<details>
<summary>全ての係数環での六欄の下限と、重みを変えた例</summary>

[有限計算で支持された予想] 四要求では単元での消去のみで零に到達。五要求と、各行の許す欄を二進数で指定した五つの表では、木の費用と §14.9 の組み替えを照合。K5, E5, E6, M5 は二行の共通部分が一欄だけになる組で全ての欄が強制される。E4 は最初の六欄が強制され、追加なしでは K4 の計算に戻る。

```python
from heapq import heappop, heappush
from itertools import combinations


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def tree(rows, costs):
    # 費用の昇順に確定。同一の子状態が2回あればその子だけで済む。
    todo = [(c, sum(1 << i for i, r in enumerate(rows) if r >> j & 1))
            for j, c in enumerate(costs)]
    todo.sort()
    done = {}
    while todo:
        price, a = heappop(todo)
        if a in done:
            continue
        if a == (1 << len(rows)) - 1:
            return price
        for b, c in combinations(done, 2):
            z = a & b | a & c | b & c
            if z not in done and z != a:
                heappush(todo, (price + done[b] + done[c], z))
        done[a] = price


def pairings(x):
    if not x:
        yield frozenset()
        return
    i = x & -x
    for j in bits(x ^ i):
        for rest in pairings(x ^ i ^ j):
            yield rest | {i | j}


def matching(rows, n):
    # 出力0とjの対を v_j、残りの対を行列式とする。偶数欄では末尾に固定ベクトルを足す。
    rs = [1 | r << 1 for r in rows]
    family = {m for m in pairings((1 << (n + 1 + (n % 2 == 0))) - 1)
              if all(any(p & r == p for p in m) for r in rs)}
    assert family
    # Plücker 関係。4位置上の3通りのうち2つが生成されれば残る1つも生成される。
    triples = {frozenset((m - {p, q}) | t for t in pairings(p | q))
               for m in family for p, q in combinations(m, 2)}
    triples = [t for t in triples if t <= family]
    for r in rs:
        good = {m for m in family if any(p & 1 and p & r == p for p in m)}
        while good != family:
            more = set().union(*(t for t in triples if len(t & good) >= 2))
            assert more - good
            good |= more
    return len(family)


def add(x, a, y):
    z = x.copy()
    for i, b in y.items():
        z[i] = z.get(i, 0) + a * b
        if not z[i]:
            del z[i]
    return z


def eliminate(cols, split=None):
    # split 指定時は前後の列空間の交わり。全ピボットが ±1 なので任意の可換環で有効。
    bases, common = {}, []
    for j, x in enumerate(cols):
        v = x if split is not None and j < split else {}
        for i, (y, w) in bases.items():
            if i in x:
                a = -x[i] * y[i]
                x, v = add(x, a, y), add(v, a, w)
        if x:
            i = next(i for i in x if abs(x[i]) == 1)
            bases[i] = x, v
        elif v:
            common.append(v)
    return eliminate(common) if split is not None else [x for x, _ in bases.values()]


def bound(rows, n):
    # W_j は常に U∩C_j を含む。最下位ビットが出力。C_j の基底は2成分が共に1。
    w = [[{v: 1, v | j | 1: 1} for v in range(1 << (n + 1)) if not v & (1 | j)]
         for j in bits((1 << (n + 1)) - 2)]
    history = []
    while True:
        size = tuple(map(len, w))
        if history and size == history[-1]:
            return history
        history.append(size)
        for r in rows:
            q = [x for i, c in enumerate(w) if r >> i & 1 for x in c]
            for i, c in enumerate(w):
                if not r >> i & 1 and c:
                    w[i] = eliminate(c + q, len(c))


if __name__ == '__main__':
    # 順序は ab, ac, ad, bc, bd, cd, h。
    abc = (7, 25, 42)
    k4 = abc + (52,)
    history = bound(k4, 6)
    assert not any(history[-1]) and tree(k4, [1]*6) == 7
    print('K4', history, 'L=T=7')
    k5 = tuple(sum(1 << i for i, e in enumerate(combinations(range(5), 2)) if a in e)
               for a in range(5))
    cases = [
        ("K5", k5, [1]*10, 13),
        ('E4', abc + (116,), [2]*6+[1], 14),
        ('E5', abc + (116, 75), [1]*7, 9),
        ('E6', abc + (60, 54, 53), [1]*6, 7),
        ('M5', tuple(r for r in range(32) if r.bit_count() == 3), [1]*5, 9),
    ]
    for name, rows, costs, target in cases:
        overlap = {r & s for r, s in combinations(rows, 2)}
        mandatory = 6 if name == "E4" else len(costs)  # E4 で h なしの場合は上の K4 検算
        assert 0 not in overlap and set(1 << j for j in range(mandatory)) <= overlap
        assert tree(rows, costs) == target > sum(costs)
        print(name, 'L', sum(costs), 'T', target, '生成元数', matching(rows, len(costs)))
```

```text
K4 [(32, 32, 32, 32, 32, 32), (4, 4, 6, 4, 6, 6), (0, 0, 0, 0, 0, 0)] L=T=7
K5 L 10 T 13 生成元数 1974
E4 L 13 T 14 生成元数 44
E5 L 7 T 9 生成元数 44
E6 L 6 T 7 生成元数 44
M5 L 5 T 9 生成元数 15
```

</details>

<details>
<summary>各係数を独立に動かした結果との突き合わせ</summary>

[有限計算で支持された予想] 二元体で入力と出力の担当の組を頂点として、各要求の後で応答を続けられる頂点数と写像の空間の次元を比較。後者の判定では欄ごとの寄与を元の空間と交差させる。

```python
from itertools import combinations, product
from functools import lru_cache


def basis(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return tuple(pivots.values())


def meet(a, b):
    pivots = {v.bit_length(): (v, 0) for v in b}
    out = []
    for v in a:
        w = v
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v, w
                break
            x, y = pivots[i]
            v ^= x
            w ^= y
        else:
            out.append(w)
    return basis(out)


@lru_cache(None)
def edges(counts):
    n, d = sum(counts)+1, len(counts)
    states = {}
    cols = [[] for j in range(n)]
    for word in product(range(d), repeat=n-1):
        if tuple(word.count(c) for c in range(d)) != counts:
            continue
        for j in range(n):
            cols[j].append(sum(1 << states.setdefault((word[:j]+(c,)+word[j:], c), len(states))
                               for c in range(d)))
    return cols, len(states)


def compare(h, counts):
    cols, n = edges(counts)
    s = (1 << n)-1
    while s:
        old = s
        for group in h:
            cover = 0
            for j in group:
                for v in cols[j]:
                    if v & s == v:
                        cover |= v
            s &= cover
        if s == old:
            break
    u = basis(1 << i for i in range(n))
    while u:
        old = len(u)
        for group in h:
            u = basis(x for j in group for x in meet(cols[j], u))
        if len(u) == old:
            break
    return (s.bit_count(), len(u))


def profile(h, n):
    return [compare(h, (k,n-1-k)) for k in range((n+1)//2)]


def transpose(e, cols):
    return tuple(tuple(i for i, block in enumerate(cols) if a in block) for a in range(e))


if __name__ == "__main__":
    for e in range(3, 6):
        cols = list(combinations(range(e), 2))
        print(cols, profile(transpose(e, cols),len(cols)))
```

```text
[(0, 1), (0, 2), (1, 2)] [(0, 0), (6, 2)]
[(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] [(0, 0), (0, 0), (31, 0)]
[(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] [(0, 0), (0, 0), (0, 0), (235, 0), (427, 102)]
```

</details>

<details>
<summary>六欄以下における異なる購入表の検査</summary>

[有限計算で支持された予想] 二成分の六欄に空の欄を含め、小さい列数も扱う。要求ごとに応答できる欄の集合をビットで表し、包含関係、置換、固定した生成例を使って 2,330 配置を試す。固定点計算に進んだ場合に単元で消去できるかを調べる。

```python
from collections import Counter
from itertools import permutations


def eliminate(rows):
    """非負の列を ±1 のみで掃き出す。負の列には行操作を記録する。"""
    basis = {}
    while rows:
        i = next((i for x in rows for i, a in x.items() if i >= 0 and abs(a) == 1), None)
        if i is None:
            if any(i >= 0 for x in rows for i in x):
                raise ArithmeticError("単元による消去が未完了")
            break
        y = rows.pop(next(j for j, x in enumerate(rows) if abs(x.get(i, 0)) == 1))
        y = {h: a * y[i] for h, a in y.items()}
        for x in rows + list(basis.values()):
            subtract(x, y, x.get(i, 0))
        basis[i] = y
    return basis, rows


def subtract(x, y, a):
    if a:
        for j, b in y.items():
            x[j] = x.get(j, 0) - a * b
            if not x[j]:
                del x[j]


def meet(cols, basis):
    """cols の生成空間から basis の生成空間による商への写像の核。"""
    rows = []
    for j, x in enumerate(cols):
        y = x.copy()
        y[-1-j] = 1
        for i, z in basis.items():
            subtract(y, z, y.get(i, 0))
        rows.append(y)
    out = []
    for rel in eliminate(rows)[1]:
        x = {}
        for h, a in rel.items():
            subtract(x, cols[-1-h], -a)
        out.append(x)
    return out


def rank(events, t):
    colors = {i: [{x: 1, x | 1 << i: -1} for x in range(64)
                  if x.bit_count() == t and not x >> i & 1] for i in range(6)}
    while True:
        size = sum(map(len, colors.values()))
        for a in events:
            basis = eliminate([x.copy() for i in colors if a >> i & 1 for x in colors[i]])[0]
            if not basis:
                return 0
            for i in colors:
                if not a >> i & 1:
                    colors[i] = meet(colors[i], basis)
        if size == sum(map(len, colors.values())):
            return len(basis)


def canonical(events):
    return min(tuple(sorted(p[x] for x in events)) for p in relabel)


def visit(events):
    """成立が既知の十分条件があれば、それを壊す条件を一つ加える。"""
    events = canonical(events)
    if events in seen:
        return
    seen.add(events)
    candidates = [x for x in range(1, 64) if all(x & a not in (x, a) for a in events)]
    choices = [[x for x in candidates if x not in w] for w in sufficient if all(a in w for a in events)]
    if choices:
        candidates = min(choices, key=lambda choice: (len(choice), choice))
    else:
        ranks = tuple(rank(events, t) for t in range(3))
        counts[ranks] += 1
        if not any(ranks):
            return
    for x in candidates:
        visit(events + (x,))


if __name__ == "__main__":
    relabel = [tuple(sum(1 << p[i] for i in range(6) if x >> i & 1) for x in range(64))
               for p in permutations(range(6))]
    # 計算短縮用。各配置で固定点を計算し、変数の並べ替えと条件の弱化を許す。
    sufficient = set()
    for pattern in [(1,), (3, 5, 6), (3, 13, 14, 21, 22, 25, 26),
                    (7, 11, 13, 14, 19, 21, 22, 25, 26, 28)]:
        if not rank(pattern, 2):
            raise ArithmeticError("十分条件の確認が未完了")
        for p in relabel:
            sufficient.add(frozenset(x for x in range(64) if any(x & p[a] == p[a] for a in pattern)))
    seen, counts = set(), Counter()
    visit(())
    print("配置数", len(seen), "十分条件の個数", len(sufficient), "固定点の階数別件数", counts)
```

```text
配置数 2330 十分条件の個数 92 固定点の階数別件数 Counter({(0, 0, 0): 1857, (0, 0, 11): 4, (0, 0, 7): 1, (0, 0, 9): 1})
```

</details>

<details>
<summary>三成分で欄を増やしても残る差</summary>

[有限計算で支持された予想] 四点の六辺にそれぞれ要求 5 を加えた欄と $B=\{1,2,3,4\}$ を用意。どの欄も三つの要求を同時に受けるために必須である。さらに二欄まで増やす選択を点の置換で分ける。九欄で担当の移動だけは $B$ を合計三つにすれば成功する。要求 5 による §14.8 の制限では元の六辺が残るので、この列で (14.2) は失敗する。

```python
from itertools import combinations, product
from functools import lru_cache


def basis(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return tuple(pivots.values())


def meet(a, b):
    pivots = {v.bit_length(): (v, 0) for v in b}
    out = []
    for v in a:
        w = v
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v, w
                break
            x, y = pivots[i]
            v ^= x
            w ^= y
        else:
            out.append(w)
    return basis(out)


@lru_cache(None)
def edges(counts):
    n, d = sum(counts)+1, len(counts)
    states = {}
    cols = [[] for j in range(n)]
    for word in product(range(d), repeat=n-1):
        if tuple(word.count(c) for c in range(d)) != counts:
            continue
        for j in range(n):
            cols[j].append(sum(1 << states.setdefault((word[:j]+(c,)+word[j:], c), len(states))
                               for c in range(d)))
    return cols, len(states)


def compare(h, counts):
    cols, n = edges(counts)
    s = (1 << n)-1
    while s:
        old = s
        for group in h:
            cover = 0
            for j in group:
                for v in cols[j]:
                    if v & s == v:
                        cover |= v
            s &= cover
        if s == old:
            break
    u = basis(1 << i for i in range(n))
    while u:
        old = len(u)
        for group in h:
            u = basis(x for j in group for x in meet(cols[j], u))
        if len(u) == old:
            break
    return (s.bit_count(), len(u))


def profile(h, n):
    return [compare(h, (k,n-1-k)) for k in range((n+1)//2)]


def transpose(e, cols):
    return tuple(tuple(i for i, block in enumerate(cols) if a in block) for a in range(e))





def game(h, counts):
    cols, n = edges(counts)
    s = (1 << n)-1
    while True:
        old = s
        for group in h:
            cover = 0
            for j in group:
                for v in cols[j]:
                    if v & s == v:
                        cover |= v
            s &= cover
        if s == old:
            return s.bit_count()


table = [a+(4,) for a in combinations(range(4), 2)] + [(0,1,2,3)]
for pair in ((0,0), (0,1), (0,5), (0,6), (6,6)):
    h = transpose(5, table+[table[j] for j in pair])
    wins = {c: game(h, c) for c in product(range(9), repeat=3)
            if sum(c) == 8 and c[0] >= c[1] >= c[2]}
    wins = {c: s for c, s in wins.items() if s}
    print(pair, wins)
    assert wins == ({(3,3,2): 3836} if pair == (6,6) else {})
```

```text
(0, 0) {}
(0, 1) {}
(0, 5) {}
(0, 6) {}
(6, 6) {(3, 3, 2): 3836}
```

</details>

### 14.9　点の数を変えたときの二つの検査

[有限計算で支持された予想] **係数を分けて測る。** 五要求を今度は列の空間から交わり、
二元体とは独立に、整数・有理数・奇標数でも検査した。整数では行の最高の位置をそろえ、
係数が割り切れない間だけ互除法を続ける。後に加えた側の成分を同時に記録しておくと、
消えた列から両側の交わりが求まる。最後の判定では単に階数を比較せず、
更新前の列が全て更新後の整数の包に戻ることも確かめる。
二つの担当を入れ替えたものを同一視して重み $(5,4)$ の階数 102 だけが残り、出力係数の最大公約数は 1 となった。
重み $(6,3)$ では担当の移動で残る 235 通りからどの非零の写像も得られない。
従って (14.7) の適用範囲の中でさえ、成功する担当の配置を選んでから
その位置の係数を非零として持ち上げる方法は常には通らない。

[有限計算で支持された予想] **行列式で直接測る。** 全ての辺を一つずつと出力記号 $o$ を並べ、
奇数個の場合はもう一つ補助の記号を加え、二つずつ組に分ける。
$o$ の相手の列を返し、その他の各組の行列式を掛ける。
補助の記号には二つの標準基底のいずれかを代入して写像にする。
各点 $i$ について、$o$ と $i$ に接する辺の集合の中に少なくとも一組を持つ分け方を全て取る。
その写像の包を $U_0$ とする。点 $i$ を一つ固定し、出力が $i$ に接する辺のものを印す。
二組の組み替え三通りのうち、二つが印されていれば残る一つを印す。
$o$ を動かすときは §14.6 のベクトルの恒等式、動かさないときは
$$
              [a b][c d]=[a c][b d]-[a d][b c]
$$
を使うため、印されたものは全て $i$ に応じられる生成元の線形結合である。
全部に印が付けば $U_0$ は (14.2) を満たす。点の置換で $i$ は一つ試せばよく、
一つでも分け方があれば、各組への基底の代入で係数 1 も得られる。

[有限計算で支持された予想] 五要求では 1,974 通り、六要求では 356,805 通り全てが印された。
任意の重みに対する同じ上界となる。四要求は 30 通りのうち 6 通りに印が付かない。
この停止だけからは不可能性は出ず、§14.8 の消去が必要である。
五要求・六要求での (14.7) は次節では計算なしで得る。

[反証済み no-go] **七要求からの破綻。** $n\ge7$ ではこの $U_0$ 自体が (14.2) を満たさない。
体上で、点 $i$ に接する全ての入力を同じ直線に制限すると、$U_0$ の値はその直線に入る。
従って $i$ に接しない辺 $j$ では、$U_0\cap C_j$ の項はその制限の下で零である。
実際、係数を変えずに $v_j$ を直線の外へ動かせる。
二点 $a,b$ のどちらかに接する全ての入力を第一標準基底とする。
第三の点で分解すれば、応じられる各辺は $a,b$ の少なくとも一つに接しないから全項が零になる。

[反証済み no-go] しかし $o$ と $ab$ を組にし、残りの $n-2$ 点を巡回順に置き、
各 $i$ について辺 $ai$ と $i(i+1)$、辺 $bi$ と $i(i+2)$ を組にできる。
$n-2\ge5$ なので重複はない。余りは補助の記号も含め任意に組にする。
これは全ての点の条件を満たす。巡回順の中で使った辺を第二標準基底にし、
残る各組に異なる標準基底を与えると非零となる。
七点はこの矛盾の出る最初の大きさである。実際、この作り方には
$2(n-2)$ 個の相手が要り、六点以下では補助を含めても足りない。
破れたのは (14.7) より強い、各点を個別に一度覆った分け方を全て使えるという説である。

<details>
<summary>整数格子の交わりと相互包含の検算</summary>

[有限計算で支持された予想] 三〜五要求。二つ目の担当の個数からその出力の有無を引いた重みを表示する。最後の二列は全体の階数と係数の最大公約数。

```python
from itertools import combinations
from math import gcd
from functools import reduce

# Each vector is represented by its integer values on pairs of input/output.
# In two dimensions change the sign on the side with output 1.
def axpy(x,y,a):
    if a:
        for k,v in y.items():
            w=x.get(k,0)+a*v
            if w:x[k]=w
            elif k in x:del x[k]

def insert(P,x,f):
    while x:
        j=max(x)
        if x[j]<0:
            x={k:-a for k,a in x.items()}
            f={k:-a for k,a in f.items()}
        if j not in P:
            P[j]=(x,f)
            return {}
        y,g=P[j]
        if x[j]<y[j]:
            P[j]=(x,f)
            x,f,y,g=y.copy(),g.copy(),x,f
        d=-(x[j]//y[j])
        axpy(x,y,d)
        axpy(f,g,d)
    return f

def sum_basis(X):
    P={}
    for v in X:insert(P,v.copy(),{})
    return [x for x,_ in P.values()]

def inter(A,B):
    P={}
    for v in B:insert(P,v.copy(),{})
    return sum_basis(insert(P,v.copy(),v.copy()) for v in A)

def contained(A,B):
    P={max(v):(v,{}) for v in B}
    assert len(P)==len(B)
    for v in A:
        v=v.copy()
        while v:
            j=max(v)
            if j not in P:return False
            u=P[j][0]
            q,r=divmod(v[j],u[j])
            if r:return False
            axpy(v,u,-q)
    return True

def test(n,t):
    edges=list(combinations(range(n),2))
    s=len(edges)
    W=[[{x:1,x+(1<<i):-1} for x in range(1<<s)
        if x.bit_count()==t and not (x>>i)&1] for i in range(s)]
    for step in range(8):
        before=W[:]
        for e in range(n):
            Q=sum_basis(v for i,L in enumerate(edges) if e in L for v in W[i])
            for j,L in enumerate(edges):
                if e not in L:W[j]=inter(W[j],Q)
        U=sum_basis(v for C in W for v in C)
        print('n, weight, pass, ranks, content',n,t,step+1,list(map(len,W)),len(U),
              reduce(gcd,(a for v in U for a in v.values()),0),flush=True)
        if all(contained(A,B) for A,B in zip(before,W)):
            for e in range(n):
                Q=sum_basis(v for i,L in enumerate(edges) if e in L for v in W[i])
                assert contained(U,Q)
            assert all(contained(B,A) for A,B in zip(before,W))
            return len(U)
    raise AssertionError

for n in (3,4,5):
    for t in range(n*(n-1)//4+1):
        if 2*t>n*(n-1)//2-1:continue
        d=test(n,t)
        assert d=={(3,1):2,(5,4):102}.get((n,t),0)
```

```text
n, weight, pass, ranks, content 3 0 1 [0, 0, 0] 0 0
n, weight, pass, ranks, content 3 0 2 [0, 0, 0] 0 0
n, weight, pass, ranks, content 3 1 1 [1, 1, 1] 2 1
n, weight, pass, ranks, content 3 1 2 [1, 1, 1] 2 1
n, weight, pass, ranks, content 4 0 1 [0, 0, 0, 0, 0, 0] 0 0
n, weight, pass, ranks, content 4 0 2 [0, 0, 0, 0, 0, 0] 0 0
n, weight, pass, ranks, content 4 1 1 [0, 0, 0, 0, 0, 0] 0 0
n, weight, pass, ranks, content 4 1 2 [0, 0, 0, 0, 0, 0] 0 0
n, weight, pass, ranks, content 4 2 1 [2, 2, 3, 2, 3, 3] 9 1
n, weight, pass, ranks, content 4 2 2 [0, 0, 0, 0, 0, 0] 0 0
n, weight, pass, ranks, content 4 2 3 [0, 0, 0, 0, 0, 0] 0 0
n, weight, pass, ranks, content 5 0 1 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 0 0
n, weight, pass, ranks, content 5 0 2 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 0 0
n, weight, pass, ranks, content 5 1 1 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 0 0
n, weight, pass, ranks, content 5 1 2 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 0 0
n, weight, pass, ranks, content 5 2 1 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 0 0
n, weight, pass, ranks, content 5 2 2 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 0 0
n, weight, pass, ranks, content 5 3 1 [8, 8, 8, 18, 8, 8, 18, 8, 18, 18] 72 1
n, weight, pass, ranks, content 5 3 2 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 0 0
n, weight, pass, ranks, content 5 3 3 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 0 0
n, weight, pass, ranks, content 5 4 1 [35, 35, 35, 45, 35, 35, 45, 35, 45, 45] 174 1
n, weight, pass, ranks, content 5 4 2 [27, 27, 27, 27, 27, 27, 27, 27, 27, 27] 102 1
n, weight, pass, ranks, content 5 4 3 [27, 27, 27, 27, 27, 27, 27, 27, 27, 27] 102 1
```

</details>

<details>
<summary>有理数と五種類の標数での消去</summary>

[有限計算で支持された予想] 五要求の重み $(5,4)$。整数格子での結果と比較する。

```python
from itertools import combinations, product
from fractions import Fraction

def axpy(x,y,a,p):
    for i,b in y.items():
        v=x.get(i,0)+a*b
        if p: v%=p
        if v: x[i]=v
        elif i in x: del x[i]

def insert(basis,x,p):
    while x:
        i=max(x)
        if i not in basis:
            d=pow(x[i],-1,p) if p else Fraction(1,x[i])
            basis[i]={j:(a*d%p if p else a*d) for j,a in x.items()}
            return
        axpy(x,basis[i],-x[i],p)

def meet(xs,basis,p):
    z=basis.copy()
    result=[]
    for j,x in enumerate(xs):
        y=x.copy()
        y[-j-1]=1
        insert(z,y,p)
    for k,r in z.items():
        if k>=0: continue
        x={}
        for j,a in r.items(): axpy(x,xs[-j-1],a,p)
        result.append(x)
    return result

def dim(n,events,t,p):
    colors={i:[{x:1,x+(1<<i):-1} for x in range(1<<n)
               if x.bit_count()==t and not x>>i&1] for i in range(n)}
    while True:
        size=sum(map(len,colors.values()))
        for A in events:
            basis={}
            for i in A:
                for row in colors[i]: insert(basis,row.copy(),p)
            if not basis: return 0
            for j in set(colors)-set(A):
                colors[j]=meet(colors[j],basis,p)
        if sum(map(len,colors.values()))==size: return len(basis)


E=list(combinations(range(5),2))
events=[{j for j,L in enumerate(E) if e in L} for e in range(5)]
for p in (2,3,5,7,101,0):
    print('K5, characteristic, balanced dimension',p,dim(10,events,4,p),flush=True)
```

```text
K5, characteristic, balanced dimension 2 102
K5, characteristic, balanced dimension 3 102
K5, characteristic, balanced dimension 5 102
K5, characteristic, balanced dimension 7 102
K5, characteristic, balanced dimension 101 102
K5, characteristic, balanced dimension 0 102
```

</details>

<details>
<summary>独立に重みを一つずらす検査</summary>

[有限計算で支持された予想] 五要求。各欄の次元の推移と全体の次元を比べる。

```python
from itertools import combinations
import sys


def subtract(x, y, ratio, p):
    for j, b in y.items():
        a = (x.get(j, 0) - ratio * b) % p
        if a:
            x[j] = a
        else:
            x.pop(j, None)


def reduce_column(x, pivots, p):
    while x:
        i = max(x)
        if i not in pivots:
            break
        subtract(x, pivots[i], x[i], p)
    return x


def normalize(x, p):
    ratio = pow(x[max(x)], -1, p)
    return {a: v * ratio % p for a, v in x.items()}


def span(columns, p):
    pivots = {}
    for c in columns:
        x = reduce_column(c.copy(), pivots, p)
        if x:
            pivots[max(x)] = normalize(x, p)
    return list(pivots.values())


def intersect(first, second, p):
    pivots = {max(y): y for y in second}
    result = []
    for c in first:
        x = reduce_column({**c, **{-a - 1: b for a, b in c.items()}}, pivots, p)
        if max(x) >= 0:
            pivots[max(x)] = normalize(x, p)
        else:
            result.append({-a - 1: b for a, b in x.items()})
    return span(result, p)


def compute(n, weight, p):
    labels = list(combinations(range(n), 2))
    m = len(labels)
    row = {sum(1 << i for i in c): r for r, c in enumerate(
        c for k in (weight, weight + 1) for c in combinations(range(m), k))}
    spaces = [[{row[x]: 1, row[x | (1 << i)]: 1}
               for x in row if x.bit_count() == weight and x & (1 << i) == 0]
              for i in range(m)]
    path = []
    while True:
        assert len(set(map(len, spaces))) == 1
        path.append(len(spaces[0]))
        stars = [span((c for j, J in enumerate(labels) if e in J for c in spaces[j]), p)
                 for e in range(n)]
        for j, J in enumerate(labels):
            for e in range(n):
                if e not in J:
                    spaces[j] = intersect(spaces[j], stars[e], p)
        if path[-1] == len(spaces[0]):
            assert len(span((c for s in spaces for c in s), p)) == len(stars[0])
            return path, len(stars[0])


if __name__ == '__main__':
    for p in map(int, sys.argv[1:] or (2, 3, 5, 7, 1009)):
        for r in (3, 4):
            print(p, r, *compute(5, r, p), flush=True)
```

```text
2 3 [84, 18, 1, 0] 0
2 4 [126, 45, 28, 27] 102
3 3 [84, 18, 1, 0] 0
3 4 [126, 45, 28, 27] 102
5 3 [84, 18, 1, 0] 0
5 4 [126, 45, 28, 27] 102
7 3 [84, 18, 1, 0] 0
7 4 [126, 45, 28, 27] 102
1009 3 [84, 18, 1, 0] 0
1009 4 [126, 45, 28, 27] 102
```

</details>

<details>
<summary>四〜六要求で組を全列挙する検査</summary>

[有限計算で支持された予想] 各組に対する二つの組み替え先を先に用意し、印の付かない分け方の数を記録する。

```python
from itertools import combinations
def pairs(mask, chosen):
    if not mask:
        yield chosen
        return
    a=mask&-mask
    b=mask^a
    while b:
        c=b&-b
        yield from pairs(mask^a^c,chosen+(a|c,))
        b^=c

def energy(n):
    cols=[sum(1<<i for i in e) for e in combinations(range(n),2)]
    cols=[(1<<n)-1]+cols+[0]*((1+len(cols))%2)
    N=len(cols)
    coverage={(1<<i)|(1<<j):cols[i]&cols[j]
              for i in range(N) for j in range(i)}
    # Each perfect matching is encoded by a bitset of its pairs.
    code={p:1<<j for j,p in enumerate(coverage)}
    exchanges={}
    for p,q in combinations(coverage,2):
        if p&q:continue
        exchanges[p,q]=exchanges[q,p]=[code[x]|code[y]
                    for x,y in pairs(p|q,()) if x not in (p,q)]
        assert len(exchanges[p,q])==2
    family={}
    for M in pairs((1<<N)-1,()):
        s=0
        for p in M:s|=coverage[p]
        if s==(1<<n)-1:
            family[sum(code[p] for p in M)]=M
    # Symmetry permits fixing vertex 0.
    bad={x for x,M in family.items() if not coverage[M[0]]&1}
    loss=[len(bad)]
    while bad:
        still=set()
        for x in bad:
            for p,q in combinations(family[x],2):
                u=x^code[p]^code[q]
                a,b=exchanges[p,q]
                if ((u|a) in family and (u|a) not in bad and
                    (u|b) in family and (u|b) not in bad):
                    break
            else:still.add(x)
        loss.append(len(still))
        if still==bad:break
        bad=still
    print('n, candidates, remaining',n,len(family),loss,flush=True)
for n in (4,5,6):energy(n)
```

```text
n, candidates, remaining 4 30 [15, 6, 6]
n, candidates, remaining 5 1974 [1194, 576, 336, 108, 0]
n, candidates, remaining 6 356805 [237870, 111390, 38400, 3060, 0]
```

</details>

<details>
<summary>二点の入力を同じ直線上に取る例</summary>

[有限計算で支持された予想] 四〜二十要求で相手の数の不足と、七要求以降の明示的な組を照合。

```python
from itertools import combinations
def witness(n):
    E=list(combinations(range(n),2))
    if len(E)%2==0:E.append(())
    active=[u for u in E if u!=(0,1) and set(u)&{0,1}]
    other=[u for u in E if u!=(0,1) and not set(u)&{0,1}]
    if len(other)<len(active):return False
    pairs=[]
    for i in range(2,n):
        for a in (0,1):
            # On n-2 vertices use the directed edges of lengths 1, 2.
            b=i
            c=2+(i-2+a+1)%(n-2)
            f=tuple(sorted((b,c)))
            other.remove(f)
            pairs.append(((a,i),f))
    pairs+=list(zip(other[::2],other[1::2]))
    assert len(pairs)*2+1==len(E)
    assert {(0,1)}|{u for v in pairs for u in v}==set(E)
    assert all(any(i in p and i in q for p,q in pairs) for i in range(2,n))
    assert all(not(set(p)&{0,1}) or not(set(q)&{0,1}) for p,q in pairs)
    if n==7:print('pairs outside the output',pairs)
    return True
print('sizes where the obstruction occurs',
      [n for n in range(4,21) if witness(n)])
```

```text
pairs outside the output [((0, 2), (2, 3)), ((1, 2), (2, 4)), ((0, 3), (3, 4)), ((1, 3), (3, 5)), ((0, 4), (4, 5)), ((1, 4), (4, 6)), ((0, 5), (5, 6)), ((1, 5), (2, 5)), ((0, 6), (2, 6)), ((1, 6), (3, 6))]
sizes where the obstruction occurs [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
```

</details>

<a id="two-components"></a>
### 14.10　二成分の全ての要求数を解く

[紙上証明済み・査読通過] **一つの点だけ残す。** (14.7) は $D=1,2$ で成り立つ。
一成分では全ての入力の積を使えばよい。二成分で $n\ge5$ とする。
点 $i$ を一つ、そこに接する辺 $r$ を一つ選び、残る各点 $x$ に、
$x$ に接する相異なる二辺 $a_x,b_x$ を割り当てる。
$r$ と割り当てた全ての辺は互いに異なるようにする。
余った辺 $j$ には任意の一次形式 $\lambda_j$ を置く。
全てのこのような選び方について
$$
             v_r\prod_{x\ne i}[a_x b_x]\prod_{j\ \mathrm{unused}}\lambda_j(v_j)
                                                                            \tag{14.9}
$$
の包を $U$ とする。各点に対する組を個別に割り当て、その間で辺が重ならないようにした。
余った辺に任意の一次形式を許すので、$U_0$ との包含自体は必要ない。
巡回順で各点に直前二点への二辺を割り当て、$i$ の分だけは一辺を $r$ とし他方を空ける。
$n\ge5$ により重複しない。各行列式と各一次形式が 1 になる入力と形式を選べる。

[紙上証明済み・査読通過] **どの要求にも分解できる。** $x\notin r$ のときだけ調べればよい。
$w=ix$ は $x$ の組に入るか、余っている。別の点には割り当てられないからである。
余っていれば
$$
                \lambda(v_w)[a b]=\lambda(v_a)[w b]+\lambda(v_b)[a w]
$$
によって、$x$ の組を $w,t$ としたものの和にできる。
全ての項で他の因子を省いて
$$
                   v_r[w t]= v_w[r t]+v_t[w r]                              \tag{14.10}
$$
とする。右の第二項は今度は $x$ を残し、$i$ に二辺 $w,r$ を割り当てた (14.9) である。
従って第一項も引き算により $U$ に入る。二項はどちらも $x$ に接する辺からの応答である。
出力を替えるたびに最初の分け方の形が残ることを、両項それぞれに要求する必要はない。
これで (14.2) を得る。整数係数の恒等式しか使わないので、
正整数の費用と任意の $k$ で (14.7) が従う。

[紙上証明済み・査読通過] **完全な費用表。** $D=2$ の全ての二要求を試験する場合、二要求では一部門、
三要求では三つの辺で (13.12) を一度使う。四要求では (14.8)。
五要求以上は (14.9) である。従ってどの重みでも、四要求のときにだけ
最も安い部門一つ分を加算すればよい。六要求での木の費用は、単位費用で 21。
三つの子の要求数の和が 12 以上で、各々が五つ以下なら
最小は四つずつのときであり、二つずつ順に外せば達成できる。
個々の係数の消去によらず 15 との違いが出た。

<details>
<summary>辺の割当変更を式とは別に検査</summary>

[有限計算で支持された予想] 最初の点と出力の辺を置換で固定。三〜六要求で全ての割当てを調べ、割当数と余った辺を二通りに入れ替えた回数を表示する。五〜五十要求で巡回順による構成を 50 回ずつ置換し、各要求で (14.10) の第二項を検査する。整数で二成分が $-1,0,1$ の全ベクトルについて恒等式も照合。

```python
from itertools import combinations, product
from random import Random

edge=lambda i,j: tuple(sorted((i,j)))
def generators(n,i,R):
    m={e for e in combinations(range(n),2)}-{R}
    def walk(S,free,blocks):
        if not S:
            yield blocks
            return
        x=min(S)
        for a,b in combinations(sorted(j for j in free if x in j),2):
            yield from walk(S-{x},free-{a,b},{**blocks,x:(a,b)})
    yield from walk(set(range(n))-{i},m,{})

def expand(i,R,blocks,x):
    if x in R:return 0
    w=edge(i,x)
    assert w not in [y for j in blocks if j!=x for y in blocks[j]]
    a,b=blocks[x]
    options=[b if w==a else a] if w in (a,b) else [a,b]
    for t in options:
        new={**blocks,i:(w,R)}
        del new[x]
        used=[t]+[r for B in new.values() for r in B]
        assert len(set(used))==len(used)
        assert x in t and all(j in c and j in d for j,(c,d) in new.items())
    return len(options)

def det(a,b):return a[0]*b[1]-a[1]*b[0]
def mul(s,x):return (s*x[0],s*x[1])
def plus(x,y):return (x[0]+y[0],x[1]+y[1])
values=list(product((-1,0,1),repeat=2))
for x,y,z in product(values,repeat=3):
    assert mul(det(y,z),x)==plus(mul(det(x,z),y),mul(det(y,x),z))
for n in range(3,7):
    count=two=0
    # Fix the exceptional vertex and the output edge by symmetry.
    for B in generators(n,0,(0,1)):
        count+=1
        for x in range(n):two+=expand(0,(0,1),B,x)==2
    print(n,count,two)
rng=Random(144)
for n in range(5,51):
    B={i:(edge(i,(i-1)%n),edge(i,(i-2)%n)) for i in range(1,n)}
    R=edge(0,n-1)
    for _ in range(50):
        p=list(range(n))
        rng.shuffle(p)
        f=lambda e:edge(p[e[0]],p[e[1]])
        C={p[i]:(f(a),f(b)) for i,(a,b) in B.items()}
        for j in p:expand(p[0],f(R),C,j)
print("cyclic construction verified through",n)
```

```text
3 0 0
4 0 0
5 27 12
6 3846 5796
cyclic construction verified through 50
```

</details>

<a id="one-column"></a>
### 14.11　一部門につき変数の列を一本にする

[紙上証明済み・査読通過] **全ての $D$ 元部分集合を試す場合の、独立の下界と逆向き。**
この表では、係数環を問わず、重みの選び方にもよらず、(14.7) の $H_k=C$ と $L_k=C$ は同値である。
さらに (14.5) で各部門に新しい列をただ一本だけ置いた**一つの系**で、
半径が合計以内であるかだけを問えばよい。この系の半径を $R^*$ と置き、$C=\sum_J c_J$ と書くと
$$
 C\le R^*\le H_k\le L_k,\qquad
 R^*=C\quad\Longleftrightarrow\quad H_k=C\quad\Longleftrightarrow\quad L_k=C .
                                                                            \tag{14.11}
$$
この主張には $n\ge D$ だけでよい。任意の重み一組での成立から全ての重みでの成立が従う。

[紙上証明済み・査読通過] **直接の証明。** 各部門 $J$ の変数列を $v_J$、標準基底と合わせた $k$ 線形包を
$B_J$ とする。(14.5) の全ての出力を引き受ける部分加群 $W$ の条件は
$$
       W=\sum_{J\ni e} B_J(W:B_J),\qquad
       (W:B_J)=\{a\in S:aB_J\subseteq W\} \quad(e\in E)
                                                                            \tag{14.12}
$$
である。実際、係数一個ごとにその全ての積が $W$ に入り、
それらを組み合わせて現在の状態を全て表す必要がある。積は有限和まで取る。
$W$ は全ての標準基底を含む。半径に上限があれば、その上限で応答を続けられる全ての状態を取り、
§14.5 により $X_{J,l}=x_{J,l}^{c_J}$ だけの環に移して、部門ごとの次数の直和にできる。

[紙上証明済み・査読通過] 重み付き次数が最高の非零成分 $W_\alpha$ を一つ取る。
(14.12) で標準基底に掛けられた係数がその次数に寄与すれば、
同じ係数を変数列に掛けてさらに高い次数の非零の元ができる。
従って $W_\alpha$ は、各 $e$ で $J\ni e,\ \alpha_J\ge1$ の項 $v_J a$ に分解でき、
これらの項も $W_\alpha$ に入る。ここでは一つの列を二回以上使っていてもよい。

[紙上証明済み・査読通過] 任意の $A=\{e_1,\ldots,e_D\}$ に対し $\alpha_A=0$ と仮定する。
$e_l\in J$ である変数 $X_{J,l}$ だけの総次数を数え、
$W_\alpha$ の非零係数を持つ単項式でのその最小値を $d$ とする。
各項 $v_Ja$ について、$J\ne A$ だからある $l$ で $e_l\notin J$ となる。
その第 $l$ 成分を見ると、$a$ の全ての単項式のこの次数は $d$ 以上である。
しかし各 $l$ で要求 $e_l$ を選んで分解し、第 $l$ 成分を見ると必ず数える変数が一つ掛かる。
全ての成分の最小値が $d+1$ 以上となり矛盾する。従って全部門で $\alpha_J\ge1$。
同じ議論は要求を制限したとき、その中の全ての $D$ 元部分集合について通る。
特にこの系は各部門について $R_J=c_J$ を実現する。

[紙上証明済み・査読通過] 半径 $C$ で足りれば、最高の多重次数は全部門ちょうど 1 に限られる。
その成分は (14.2) を満たす。しかもその全係数が真のイデアルに入るなら、
それを含む極大イデアルで割って $W$ の像を取ると、標準基底を含み (14.12) を満たすのに
最高次数が $C$ より低くなる。これは今の下界に反する。
従って係数は単位イデアルを生成する。これで (14.11) が従う。
このとき得た (14.2) には費用が現れない。
全ての係数環を一度に扱うには、整数上で重み 1 の場合を解けば十分である。
一本の列というのは全部門を一度ずつ使う下限との一致を調べるためであり、
これを超える費用を測るときに何本あっても同じとはいっていない。

[紙上証明済み・査読通過] **有限の検査の意味。** 有限個の変数と有限個の欄で、どんな接続規則にも十分かを調べられる。
体上では (14.6) が有限時間の判定法になる。一般の Noether 環の有限生成加群では
降鎖停止まで保証していない。整数上での存在の証明書は、有限個の生成元、各要求での分解、
係数 1 の作り方であり、全て整数の等式で検査できる。

[有限計算で支持された予想] **特殊化が失う情報。** 独立の検査では変数を一つにして (14.12) から
半径そのものを測った。五要求で費用の最大値 53、合計 72 に対し実際の半径が 54 となる。
三成分七要求で最大値 19、合計 92 に対して 19 の場合もある。
このような小さい半径の観測から合計より小さい一律の保証を推定することはできない。
(14.11) は、局所保証の外の事情が分からないときに必要な最大値に関する判定である。

<details>
<summary>変数を一つにした各系の最小半径</summary>

[有限計算で支持された予想] 独立検査。二元体で各変数列を一つの不定元の冪と非零の定数列の積にし、(14.12) の右辺で各要求に共通して残る部分を核計算から求める。固定された五つの入力ではそれぞれ合計以内で成功することを先に検査し、二分探索を行う。

```python
from itertools import combinations
from random import Random


def reduce_mod(basis, x):
    for i, b in basis.items():
        if x >> i & 1:
            x ^= b
    return x


def linear_map_kernel(images):
    pivots = {}
    ans = []
    for j, row in enumerate(images):
        tag = 1 << j
        while row:
            i = row.bit_length()-1
            if i not in pivots:
                pivots[i] = (row, tag)
                break
            u,v = pivots[i]
            row ^= u
            tag ^= v
        else:
            ans.append(tag)
    return ans


def row_span(seq):
    out = {}
    for x in seq:
        while x:
            i = x.bit_length()-1
            if i not in out:
                out[i] = x
                break
            x ^= out[i]
    return dict(sorted(out.items(), reverse=True))


def intersect(A, B):
    rows = tuple(A.values())
    ker = linear_map_kernel(reduce_mod(B, x) for x in rows)
    out = []
    for v in ker:
        x = 0
        while v:
            h = v.bit_length()-1
            x ^= rows[h]
            v ^= 1 << h
        out.append(x)
    return row_span(out)


def multiply(s, a):
    # w_J は各座標が単項式または零。積の各項は XOR で加える。
    ans = 0
    while s:
        i = s.bit_length()-1
        ans ^= a << i
        s ^= 1 << i
    return ans


def feasible(n, d, data, r):
    L = r+1
    s = d*L
    e0 = [1 << (L*i) for i in range(d)]
    W = {h: 1 << h for h in range(s-1, -1, -1)}
    while True:
        old = len(W)
        by_edge = [[] for _ in range(n)]
        cache = {}
        for J,c,mask in data:
            if c > r:
                continue
            if (c,mask) not in cache:
                w = sum(1 << (L*i+c) for i in range(d) if (mask >> i) & 1)
                b = e0 + [w]
                # a e_i, a w が全て W に入るため deg a <= r-c。
                ker = linear_map_kernel(
                    sum(reduce_mod(W, u << h) << (s*i) for i,u in enumerate(b))
                    for h in range(L-c))
                cache[c,mask] = [multiply(u,a) for u in b for a in ker]
            for e in J:
                by_edge[e].extend(cache[c,mask])
        for generators in by_edge:
            W = intersect(W, row_span(generators))
            if any(reduce_mod(W,x) for x in e0):
                return False
        if len(W) == old:
            return True


def radius(n,d,data):
    hi = sum(c for J,c,u in data)
    lo = -1
    assert feasible(n,d,data,hi)
    while hi-lo > 1:
        r = (lo+hi)//2
        if feasible(n,d,data,r):
            hi = r
        else:
            lo = r
    return hi


def run(n,d,cmax,seed):
    rng = Random(seed)
    data = []
    for J in combinations(range(n),d):
        missing = [a for a in range(d) if a not in J]
        if missing:
            c = rng.randint(1,min(cmax,3))
            mask = rng.randint(1, (1 << len(missing))-1)
            mask = sum(1 << a for i,a in enumerate(missing) if mask >> i & 1)
        else:
            c,mask = cmax,(1 << d)-1
        data.append((J,c,mask))
    ans = radius(n,d,data)
    print(n,d,"seed",seed,"largest",cmax,"joint",ans,"sum",sum(c for J,c,t in data))
    assert cmax <= ans <= sum(c for J,c,t in data)


if __name__ == "__main__":
    for n,d,c in [(5,2,1), (5,2,53), (6,2,7), (7,3,1), (7,3,19)]:
        run(n,d,c,seed=1443)
```

```text
5 2 seed 1443 largest 1 joint 1 sum 10
5 2 seed 1443 largest 53 joint 54 sum 72
6 2 seed 1443 largest 7 joint 7 sum 35
7 3 seed 1443 largest 1 joint 1 sum 35
7 3 seed 1443 largest 19 joint 19 sum 92
```

</details>

<details>
<summary>一部門を除去した検査と行列式の消去</summary>

[有限計算で支持された予想] 独立検査。一〜三成分で全ての欄と一つ抜いた場合を比較する。二成分五要求では整数、六要求では二元体で、(14.9) とは別に行列式の積を集め、異なる応答の包に戻るかを試す。

```python
from itertools import combinations, product
from math import comb


def insert(basis, x):
    while x:
        i = x.bit_length()-1
        if i not in basis:
            basis[i] = x
            return True
        x ^= basis[i]
    return False


def span(seq):
    basis = {}
    for x in seq:
        insert(basis, x)
    return list(basis.values())


def intersect(A, B):
    # 上位に像、下位に逆像を記録する。
    size = max((v.bit_length() for row in (A, B) for v in row), default=0)
    basis = {x.bit_length()-1+size: x << size for x in B}
    assert len(basis) == len(B)
    out = []
    for x in A:
        y = (x << size) ^ x
        while y.bit_length() > size:
            i = y.bit_length()-1
            if i not in basis:
                basis[i] = y
                break
            y ^= basis[i]
        else:
            out.append(y)
    return out


def operator_basis(n, d, omit=0):
    js = list(combinations(range(n), d))[omit:]
    N = len(js)
    U = []
    for i in range(N):
        U.append([sum(1 << (h*d**(i+1)+a*d**i+l+a*d**N)
                      for a in range(d))
                  for h in range(d**(N-i-1)) for l in range(d**i)])
    rounds = 0
    while True:
        before = sum(map(len, U))
        for e in range(n):
            common = span(x for J, u in zip(js, U) if e in J for x in u)
            for i, J in enumerate(js):
                if e not in J:
                    U[i] = intersect(U[i], common)
        rounds += 1
        if before == sum(map(len, U)):
            break
    dim = len(span(x for u in U for x in u))
    assert all(len(span(x for J,u in zip(js,U) if e in J for x in u)) == dim
               for e in range(n))
    print("F2 fixed point", n, d, "omitted", omit, "rounds", rounds,
          "slot dimensions", sorted(set(map(len, U))), "total", dim)
    return dim


def matchings(L):
    if not L:
        yield ()
        return
    for i, j in enumerate(L[1:], 1):
        for rest in matchings(L[1:i]+L[i+1:]):
            yield ((L[0], j),)+rest


def bracket_space(n, over_Z):
    # 根を {0,1} に固定し、他の各頂点が共通頂点になる外積因子を一つ以上要求。
    js = list(combinations(range(n), 2))[1:]
    L = len(js)
    free = range(L) if L % 2 else [-1]
    indices = {sum(1 << i for i in c): a
               for a,c in enumerate(combinations(range(L), L//2))}
    basis, mats = {}, []
    pairs = total = 0
    for z in free:
        for M in matchings([i for i in range(L) if i != z]):
            total += 1
            need = set(range(2,n))
            for x,y in M:
                need.difference_update(set(js[x]) & set(js[y]))
            if need:
                continue
            pairs += 1
            terms = [sum(1 << x for x in q) for q in product(*M)]
            if over_Z or insert(basis, sum(1 << indices[i] for i in terms)):
                mats.append(terms)
    print("brackets", n, "total", total, "covering", pairs, "retained", len(mats))
    return mats


def substitute(n, j, mats):
    js = list(combinations(range(n),2))
    a,b = js[j]
    perm = [a,b] + [i for i in range(n) if i not in (a,b)]
    ix = [js.index(tuple(sorted((perm[s],perm[t])))) for s,t in js[1:]]
    for mat in mats:
        yield [sum(1 << k for i,k in enumerate(ix) if (x >> i) & 1) for x in mat]


def unit_reduce(basis, row):
    # 既存ピボットは単元。整数上の等式・生成を確認するため、除算しない。
    for pivot,b in basis.items():
        coeff = row.get(pivot, 0)
        if not coeff:
            continue
        for i,x in b.items():
            y = row.get(i,0) - coeff*x
            if y:
                row[i] = y
            else:
                row.pop(i, None)
    return row


def integer_span(rows):
    basis = {}
    while rows:
        left = []
        for row in rows:
            r = unit_reduce(basis, row)
            if not r:
                continue
            pivot = next((i for i,x in r.items() if abs(x) == 1), None)
            if pivot is not None:
                basis[pivot] = {i:x*r[pivot] for i,x in r.items()}
            else:
                left.append(r)
        assert len(left) < len(rows), "unit pivots exhausted"
        rows = left
    return basis


def bracket_verify(n, over_Z):
    N = comb(n,2)
    r = (N-1)//2
    js = list(combinations(range(n), 2))
    mats = bracket_space(n, over_Z)
    index = {sum(1 << i for i in c) + (b << N): a
             for a,(b,c) in enumerate(
                 (b,c) for b in (0,1) for c in combinations(range(N), r+b))}
    basis = {}
    rows = []
    tested = 0
    for j,J in enumerate(js):
        # 頂点の置換により e=0 と根 {1,2} だけで十分。
        if 0 not in J and J != (1,2):
            continue
        if J == (1,2) and over_Z:
            basis = integer_span(rows)
        for u in substitute(n,j,mats):
            if over_Z:
                v = {index[x | (b << N) | (b << j)]: (-1)**i.bit_count()
                     for i,x in enumerate(u) for b in (0,1)}
                if 0 in J:
                    rows.append(v)
                else:
                    assert not unit_reduce(basis, v)
                    tested += 1
            else:
                v = sum((1 << index[x]) ^ (1 << index[x | (1 << N) | (1 << j)])
                        for x in u)
                new = insert(basis, v)
                if 0 not in J:
                    assert not new
                    tested += 1
    print("Z" if over_Z else "F2", "bracket transfer", n, "one weight rank",
          len(basis), "verified rows", tested)
    return len(basis)


if __name__ == "__main__":
    for n,d,expected in [(3,1,1), (3,2,2), (4,2,0), (5,2,204), (4,3,3)]:
        assert operator_basis(n,d) == expected
        assert operator_basis(n,d,omit=1) == 0
    assert bracket_verify(5,over_Z=True) == 102
    assert bracket_verify(6,over_Z=False) == 1220
```

```text
F2 fixed point 3 1 omitted 0 rounds 1 slot dimensions [1] total 1
F2 fixed point 3 1 omitted 1 rounds 2 slot dimensions [0] total 0
F2 fixed point 3 2 omitted 0 rounds 2 slot dimensions [1] total 2
F2 fixed point 3 2 omitted 1 rounds 2 slot dimensions [0] total 0
F2 fixed point 4 2 omitted 0 rounds 3 slot dimensions [0] total 0
F2 fixed point 4 2 omitted 1 rounds 3 slot dimensions [0] total 0
F2 fixed point 5 2 omitted 0 rounds 3 slot dimensions [54] total 204
F2 fixed point 5 2 omitted 1 rounds 3 slot dimensions [0] total 0
F2 fixed point 4 3 omitted 0 rounds 2 slot dimensions [1] total 3
F2 fixed point 4 3 omitted 1 rounds 2 slot dimensions [0] total 0
brackets 5 total 945 covering 195 retained 195
Z bracket transfer 5 one weight rank 102 verified rows 195
brackets 6 total 135135 covering 23787 retained 321
F2 bracket transfer 6 one weight rank 1220 verified rows 321
```

</details>

<a id="barriers-12"></a>
### 14.12　成分を増やしたときの二つの壁

[反証済み no-go] **多数決を積み重ねる方法。** $D\ge2$、$n>D+1$。
(14.7) の表で、根の $D+1$ 個の子が扱える要求集合を $E_i$ とする。
どの要求も少なくとも $D$ 個の子に現れる。
二つの子に共通する $D$ 個の要求があれば、それぞれの子の中にその $D$ 個を含む葉が要る。
実際、一つの要求につき一つまでしか子を落とさないので、$D$ 個を全部含む子を下へたどれる。
その葉の部門は一意であり、二度使うことになる。重複がなければ
$$
     n\binom D2\ \le\ \sum_{i<j}|E_i\cap E_j|\
                  \le\ \binom{D+1}2(D-1).
$$
これは $n\le D+1$ を強制する。従って $D\ge2$ での (14.7) の全域で木の費用は合計を超える。
$D=1$ なら木は二つの集合の和集合を取るだけで、各単点を一度ずつ使えば合計で足りる。
(14.7) が反証されたわけではない。二成分では木に限る強化が誤りと分かっており、
高次元でも木による一手には同じ損失が必ずある。

[反証済み no-go] **一つの点だけ残して $D$ 本ずつ割り当てる方法。**
体上で点 $a$ に接する全入力が超平面 $H$ に入るとする。
(14.2) の解の値は $H$ に入るので、$a$ に接しない $J$ に対する
$U\cap C_J$ の元はこの代入で零である。各点 $x\ne a$ での分解から、必ず
$$
            U(v)\ \subseteq\
            \bigcap_{x\ne a}\operatorname{span}\{v_J:\{a,x\}\subseteq J\}.
                                                                            \tag{14.13}
$$
(14.9) をそのまま一般化し、$a$ に接する出力を選び、残りの各点に
その点に接する $D$ 本を割り当てて行列式を掛けるとする。
$D=3,n=7$ で $a=1$、出力 $123$、点 $2,\ldots,7$ の順に
$$
 (234,235,236),\ (237,345,346),\ (245,246,247),\
 (256,257,356),\ (267,367,456),\ (347,357,457)
$$
と置ける。各組に標準基底を順に与え、1 と 4 に接する全ての欄には第二標準基底、
残りの 1 に接する欄には第一標準基底を与える。余りの一次形式は 1 を返すように取る。
出力は第一標準基底だが (14.13) で $x=4$ とすれば第二標準基底の倍数でなければならない。

[反証済み no-go] この失敗は $D\ge3,\ n\ge2D+1$ の全域に及ぶ。
$a$ を除く $m=n-1$ 点のそれぞれに、その $m$ 点の中の $D$ 元部分集合を
重複なしに $D$ 本ずつ割り当てられる。実際、$t$ 点のどれかに接する集合は、
接続数を一集合あたり最大 $D$ 回まで数えても $t\binom{m-1}{D-1}/D$ 個以上ある。
$\binom{2D-1}{D-1}\ge D^2$ は $D=3$ で $10\ge9$、以後は左辺の増加比が
$2(2D+1)/(D+1)$、右辺が $(D+1)^2/D^2$ なので保たれる。
各点を $D$ 個ずつに複製し Hall の定理を使えばよい。
出力に含まれない $x$ を選び、同じ二つの基底とその張る平面を含む超平面で上の例が通る。
二成分では超平面が一次元であり、まさにここが変わる。
破れたのは全てのこうした割当てを許せるという強化である。
(14.7) そのものを反証するには、(14.13) を含む全ての制限に耐える別の空間の存在まで排除する必要がある。

[有限計算で支持された予想] **独立な検査。** 独立の反証側は、二成分では出力辺 $ab$ を一つの組として、
$a,b$ のいずれかに接する二辺の行列式を一つ、ほかの各点に二辺の行列式を一つずつ許した。
(14.9) より許す組が広い。この方式の局所的な入れ替えも、三成分での失敗も
以下で検算した。一般次元で成立するという根拠には数えない。

<details>
<summary>独立の分解検査と七要求での制限違反</summary>

[有限計算で支持された予想] 三点 $a,b,e$ のそれぞれだけに接する辺を 0〜2 本とし、点の間の三辺と合わせて七本以下。$e$ と $ab$ に割り当てる二組の組み替えを整数上で調べる。末尾で三成分の反例の全ての欄を検査。

```python
from itertools import combinations, product


def cases():
    for extra in product(range(3), repeat=3):
        E = ('ab', 'ae', 'be') + tuple(x for x, n in zip('abe',extra) for _ in range(n))
        if len(E)<=7:
            yield E


def data(E):
    stars = {a:{j for j,e in enumerate(E) if a in e} for a in 'abe'}
    for j in [0] + sorted(stars['e']):
        J = E[j]
        A,B = ([stars['a'], stars['b']] if len(J)==1 else
               [stars[J[0]] | stars[J[1]], stars[next(a for a in 'abe' if a not in J)]])
        for u in combinations(sorted(A-{j}),2):
            for v in combinations(sorted(B-{j}-set(u)),2):
                for t in product(range(2), repeat=len(E)-5):
                    k = sum((b<<i) for i,b in zip(sorted(set(range(len(E)))-{j,*u,*v}),t))
                    c = {}
                    for h,z in product(range(2),repeat=2):
                        s = k | (1<<u[h]) | (1<<v[z])
                        c[s]=c[s|(1<<j)]=(-1)**(h+z)
                    yield (j,u,v,k),c


def addmul(x,y,s):
    for a,b in y.items():
        x[a]=x.get(a,0)+s*b
        if x[a]==0:
            del x[a]


def check(E):
    pivots={}
    targets=[]
    for (j,u,v,k),c in data(E):
        if not j:
            targets.append(c)
            continue
        while c:
            a=max(c)
            if a not in pivots:
                if c[a]<0:
                    c={b:-y for b,y in c.items()}
                pivots[a]=c
                break
            row = pivots[a]
            q,r=divmod(c[a],row[a])
            addmul(c,row,-q)
            if r:
                pivots[a],c=c,row
    for x in targets:
        while x:
            a=max(x)
            if a not in pivots or x[a]%pivots[a][a]:
                return False,len(targets)
            addmul(x,pivots[a],-x[a]//pivots[a][a])
    return True,len(targets)


def d3_obstruction():
    """D=3 で一つの二元集合と残りの一元集合に行列式を割り当てる案を検査。"""
    labels = {''.join(t) for t in combinations("1234567", 3)}
    i = "123"
    blocks = (
        ("234", "235", "236"),
        ("237", "345", "346"),
        ("245", "246", "247"),
        ("256", "257", "356"),
        ("267", "367", "456"),
        ("347", "357", "457"),
    )
    assert len(set().union(*blocks)) == 18
    value = {J: 0 if "1" in J else 2 for J in labels}
    for e, group in zip("234567", blocks):
        for a, J in enumerate(group):
            assert J in labels and e in J and "1" not in J
            value[J] = a
    for J in labels:
        if "1" in J and "4" in J:
            value[J] = 1
    assert all(tuple(value[J] for J in block) == (0, 1, 2) for block in blocks)
    assert value[i] == 0
    assert {value[J] for J in labels if "1" in J} == {0, 1}
    assert {value[J] for J in labels if "1" in J and "4" in J} == {1}


if __name__ == '__main__':
    total = 0
    for E in cases():
        ok, count = check(E)
        assert ok, E
        total += count
    assert total == 462
    print("D=2, Z", total, "identities verified")
    d3_obstruction()
    print("D=3, n=7, failed determinant ansatz verified")
```

```text
D=2, Z 462 identities verified
D=3, n=7, failed determinant ansatz verified
```

</details>

### 14.13　全次元での正の例と、費用の検査の広げ方

[紙上証明済み・査読通過] **重なりの大きい任意の次元。** $D\ge2,\ m\ge2$ とする。
$s=Dm+1$ 個の部門から $s-m$ 個を選んだ全ての場合を要求名とする。
各名について選ばれた部門はその要求を試す。
$D$ 要求に共通する部門を任意に指定した一つだけにできる。
実際、残りの $Dm$ 個を $m$ 個ずつに分け、順に一組ずつ外せばよい。
どの $D$ 要求にも共通部分がある。
一つの出力欄と $D$ 本ずつの $m$ 組に分け、出力の列に各組の行列式を掛けた全ての写像を取る。
要求に出力欄が含まれないなら、少なくとも一組が丸ごと含まれる。
(13.12) でその組の列を出力にし直せば、全ての項がまたこの形になる。
係数 1 の代入もある。従って $H_k=L_k=\sum c_I$ である。

[紙上証明済み・査読通過] この表の樹形での費用は任意の重みで合計を超える。
重複なしに全ての要求を保証できるなら全ての葉が必要で内部頂点は $m$ 個である。
内部頂点が $t$ 個の部分木は高々 $t+1$ 枚の葉を無効にすれば根を無効にできる。
葉だけなら一枚。内部なら、二つの子を選び帰納的にその両方を無効にすればよい。
$t\ge2$ では、内部頂点を持つ子を少なくとも一つは選ばずに済むので $t$ 枚で足りる。
よって全体で $m$ 枚までの葉を落とせばよく、それを外す要求があるから矛盾する。
これは §14.6 の五欄の例を全次元で説明する。
(14.7) で一つの要求に応じられる欄の割合は $D/n$ であり、ここでの $(s-m)/s$ より小さい。

[紙上証明済み・査読通過] **最小性の検査。** 二成分で、同じ欄を重複させずに使う木が存在しないのに
(14.2) が通る例の最小欄数は五つである。
四欄以下について、要求を応じられる欄の集合として書き、包含極小な行だけを残す。
二行は必ず交わる。単集合があれば一欄で足りる。全ての欄を含む行しかなくても同様である。
三欄以下で残る場合は三欄のうち二欄以上に現れる要求しかなく、木で足りる。
四欄の場合、二欄だけの行の集合は、無いか、一点を共有するか、三角形である。
無いならどの三欄でもよい。三角形なら相交わる全ての行はその三欄のうち二つ以上を含む。
一点を共有する場合にその点を含まない行がなければ一欄で足りる。
二欄行が一つまたは二つなら共通点と相手を含む三欄を選べば、全ての三欄以上の行も二欄以上で受けられる。
残る場合は、番号を付け替えて $12,13,14,234$ の四行となる。これは下記の単元消去で零に落ちる。
欄の複製も最初から別の欄と数えている。

<details>
<summary>少数の欄に対する独立の探索</summary>

[有限計算で支持された予想] 三〜五欄、六欄では極小な失敗のうち五行まで。記載の最後の七〜八欄の形では三要求を含む一欄と、それぞれを第四の要求と組にする三種の欄の重複を並べる。消去では単元だけを使用し、五欄の正例は §14.6 で構成した。

```python
from collections import Counter
from itertools import combinations, permutations
from heapq import heappop, heappush
from itertools import combinations


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def tree(rows, costs):
    # 費用の昇順に確定。同一の子状態が2回あればその子だけで済む。
    todo = [(c, sum(1 << i for i, r in enumerate(rows) if r >> j & 1))
            for j, c in enumerate(costs)]
    todo.sort()
    done = {}
    while todo:
        price, a = heappop(todo)
        if a in done:
            continue
        if a == (1 << len(rows)) - 1:
            return price
        for b, c in combinations(done, 2):
            z = a & b | a & c | b & c
            if z not in done and z != a:
                heappush(todo, (price + done[b] + done[c], z))
        done[a] = price


def pairings(x):
    if not x:
        yield frozenset()
        return
    i = x & -x
    for j in bits(x ^ i):
        for rest in pairings(x ^ i ^ j):
            yield rest | {i | j}


def matching(rows, n):
    # 出力0とjの対を v_j、残りの対を行列式とする。偶数欄では末尾に固定ベクトルを足す。
    rs = [1 | r << 1 for r in rows]
    family = {m for m in pairings((1 << (n + 1 + (n % 2 == 0))) - 1)
              if all(any(p & r == p for p in m) for r in rs)}
    assert family
    # Plücker 関係。4位置上の3通りのうち2つが生成されれば残る1つも生成される。
    triples = {frozenset((m - {p, q}) | t for t in pairings(p | q))
               for m in family for p, q in combinations(m, 2)}
    triples = [t for t in triples if t <= family]
    for r in rs:
        good = {m for m in family if any(p & 1 and p & r == p for p in m)}
        while good != family:
            more = set().union(*(t for t in triples if len(t & good) >= 2))
            assert more - good
            good |= more
    return len(family)


def add(x, a, y):
    z = x.copy()
    for i, b in y.items():
        z[i] = z.get(i, 0) + a * b
        if not z[i]:
            del z[i]
    return z


def eliminate(cols, split=None):
    # split 指定時は前後の列空間の交わり。全ピボットが ±1 なので任意の可換環で有効。
    bases, common = {}, []
    for j, x in enumerate(cols):
        v = x if split is not None and j < split else {}
        for i, (y, w) in bases.items():
            if i in x:
                a = -x[i] * y[i]
                x, v = add(x, a, y), add(v, a, w)
        if x:
            i = next(i for i in x if abs(x[i]) == 1)
            bases[i] = x, v
        elif v:
            common.append(v)
    return eliminate(common) if split is not None else [x for x, _ in bases.values()]


def bound(rows, n):
    # W_j は常に U∩C_j を含む。最下位ビットが出力。C_j の基底は2成分が共に1。
    w = [[{v: 1, v | j | 1: 1} for v in range(1 << (n + 1)) if not v & (1 | j)]
         for j in bits((1 << (n + 1)) - 2)]
    history = []
    while True:
        size = tuple(map(len, w))
        if history and size == history[-1]:
            return history
        history.append(size)
        for r in rows:
            q = [x for i, c in enumerate(w) if r >> i & 1 for x in c]
            for i, c in enumerate(w):
                if not r >> i & 1 and c:
                    w[i] = eliminate(c + q, len(c))





def minimal(n, limit):
    # 要求のうち包含極小な行だけを残す。単点行があれば対交差性から1葉で済む。
    rows = [r for r in range(1, (1 << n) - 1) if r.bit_count() >= 2]
    neighbors = [sum(1 << j for j, r in enumerate(rows) if r & s not in (0, r, s))
                 for s in rows]
    leaves = [sum(1 << i for i, r in enumerate(rows) if r >> j & 1) for j in range(n)]
    maj = lambda a, b, c: a & b | a & c | b & c
    trees = set(leaves)
    for a, b, c in combinations(leaves, 3):
        t = maj(a, b, c)
        trees.add(t)
        trees.update(maj(t, x, y) for x, y in combinations(set(leaves)-{a, b, c}, 2))
    ok = [sum(1 << i for i, t in enumerate(trees) if t >> j & 1) for j in range(len(rows))]
    all_trees = (1 << len(trees)) - 1
    orbit = [[sum(1 << p[i] for i in range(n) if r >> i & 1) for r in rows]
             for p in permutations(range(n))]
    seen, counts = set(), Counter()

    def visit(xs, choices, remaining):
        if not remaining:
            for x in xs:  # 1行除いても木が存在しない場合は極小でない。
                mask = all_trees
                for j in xs:
                    if j != x:
                        mask &= ok[j]
                if not mask:
                    return
            rs = tuple(rows[j] for j in xs)
            if rs not in seen:
                seen.update(tuple(sorted(p[j] for j in xs)) for p in orbit)
                possible = any(bound(rs, n)[-1])
                if possible:
                    assert n == 5 and len(rs) == 10 and all(r.bit_count() == 3 for r in rs)
                counts[len(rs), possible] += 1
        elif len(xs) < limit:
            for bit in bits(choices):
                i = bit.bit_length()-1
                choices ^= bit
                visit(xs+(i,), choices & neighbors[i], remaining & ok[i])
    visit((), (1 << len(rows))-1, all_trees)
    print(n, '欄 (極小行数, U候補あり) ごとの同型類数', dict(counts))


if __name__ == '__main__':
    for n in range(3, 7):
        minimal(n, 5 if n == 6 else 1 << n)
    # E=4、abc が1欄、他が ad,bd,cd の反復になる7～8欄の全7類。
    stars = 0
    for i in range(1, 6):
        for j in range(1, i+1):
            for k in range(1, j+1):
                cols = [7]+[9]*i+[10]*j+[12]*k
                if len(cols) not in (7, 8):
                    continue
                rows = [sum(1 << a for a, r in enumerate(cols) if r >> b & 1) for b in range(4)]
                assert not any(bound(rows, len(cols))[-1])
                stars += 1
    assert stars == 7
    print('abc, ad, bd, cd 型 7～8欄、全7類で U=0')
```

```text
3 欄 (極小行数, U候補あり) ごとの同型類数 {}
4 欄 (極小行数, U候補あり) ごとの同型類数 {(4, False): 1}
5 欄 (極小行数, U候補あり) ごとの同型類数 {(4, False): 4, (10, True): 1}
6 欄 (極小行数, U候補あり) ごとの同型類数 {(4, False): 14, (5, False): 8}
abc, ad, bd, cd 型 7～8欄、全7類で U=0
```

</details>

<a id="cascade"></a>
### 14.14　複数段の変更と実際の選択を先に定める（追加検算前）

[開予想] **より強い判別。** §13.14 の各段で候補の名前と次の読取りを共有し、
先に発行した差の二乗、異なる二つの差の積、定数項も後段の発行の一部にする。
低い段を確定する際に高い段の入力は見えない。
第 $b$ 段の補正項 $Q_e^b$ は、先に確定した低い段の現状態および全候補の値の
全次数 $d_b\ge1$ 以下の多項式とする。係数の半径は $g_b\ge0$ 以下。
第一段に補正項はない。自由な内部変数は、後段がその値を読むなら候補としても発行する。
各段で要求の名前は同じで、各要求の入力の型、各候補の行先は段ごとに固定する。
以下の下界でも一段あたり一種類の型でよい。
各段単独で補正項を外し、総次元 $D_b$ 個の要求を一緒に扱う試験には全て
上限 $c_{b,J}$ が報告されているとする。試験は個々の入力のサンプルでなく、
**次の要求も読取りも毎回外から任意に選べる**無期限の保証である。

[開予想] $n\ge2D_b+1$ を各段で仮定する。どこまでを一括して受け入れられるか。
各段の半径の総額を $C_b=\sum_J c_{b,J}$ とする。全てのこのような系を受け入れるのに必要な
最小半径は最終段までの次の数になると予測する。
$$
             r_1=C_1,\qquad r_b=C_b+g_b+d_b r_{b-1}\quad(b\ge2).             \tag{14.14}
$$
一段での値が (14.7) である。整数係数での二段目を必ず非線形にした場合からも、
一段の本命を逆に導けると予測する。一つずつの実装ではこれより狭くてよい。

| 同じ入力で競わせるもの | 予測 | 判別点 |
| --- | --- | --- |
| 先の変更を式の引数として受け取る説 (14.14) | 第一段二成分・五要求、第二段一成分、全試験 1、二乗と係数の移動 1 なら 26 | 一つの実行で同時に 26 を必要とする系がなければ上界は鋭くない |
| 二つの費用の大きい方だけを請求する説 | 同じ条件で $\max(2\cdot10+1,5)=21$ | 低い段が広がってから新しい読取りが選ばれ、第二段単独の費用も加われば失敗 |
| 次の発行が分かってから最初の発行を調整できる説 | どの段を先に確定しても同じ予備で足りる | 同じ候補値と全体の積の関係でも、選ぶ順番で最小値が変われば失敗 |

[開予想] **主たる選択を固定する。** §12.7 の一括の通常枠は一部門 1,056 バイト。
同じ提出を基に、区画を移した後に差分を引き継ぐ集計器を、
個別の組の試験結果だけで常設の接点に受け入れるかも、出荷前に決める。
第一段は三成分、要求は七種類、三種類ずつの全ての組で上限 1。
第二段は一成分で各種類の上限 1、係数の移動は 1、積は二次まで。
第一段 35、第二段 78 までをそれぞれ担当できる通常運用と、
木の方法で手配できる広域運用を比べる。
各組が一段まで引き受け、集計側で二入力分と係数の移動を引き受ける積算である。
このとき一つの入力がいつか途絶える例だけで安く済むなら、一律の採用保証を与えたとは数えない。
(14.7) から通常運用での受入れが初めて保証され、(12.1) から分担変更の必要性が決まると予測する。
どちらかを無条件の部分結果だけで決められたら、その部分を未解決の設計判断から外す。

### 14.15　一般の購入表を一系で測る

[紙上証明済み・査読通過] **半径ごとの普遍的な試験。** §14.11 の「一本」を増やせば、
$H_k=L_k$ の一般形を仮定せずに、任意の購入表で $H_k$ それ自体を測れる。
全要求が少なくとも一つの部門に入るとする。半径 $r$ に対し (14.5) で
各部門に変数の列を $N\ge r+1$ 本用いた系の必要半径を $R^{(N)}$ とすれば
$$
                     H_k\le r\quad\Longleftrightarrow\quad R^{(N)}\le r .
                                                                            \tag{14.15}
$$
特に $T$ が有限なら $N=T+1$ で $H_k=R^{(N)}$ となる。

[紙上証明済み・査読通過] 右向きは §14.5。左向きでは同節の多重次数で分けた $W$ から、
各変数列の次数が 0 または 1 の部分を全て取る。列の $D$ 個の座標をひとまとめにした次数である。
任意の対象系で部門ごとの閉じた部分加群 $W'_I$ を取り、各変数列 $X_{Ia}$ に
対応する $W'_I$ の任意の元を代入する。全ての結果とその各型への射影の
$k$ 線形包を取る。これは標準基底を含み、半径は重み付き次数から $r$ 以下である。

[紙上証明済み・査読通過] 要求 $e$ を受けて、代入する前に (14.5) の分解をその次数で取る。
変数列 $a$ を使う項では係数 $u_{Ia}$ はその入力に依存しない。
出力 $b=a$ の同じ次数の項が $W$ に入るので、代入する列を
$W'_I$ の任意の別の元に替えても、得られる値が先の包に入る。
標準基底の項なら $b$ に未使用の変数列を一つ選ぶ。
出力はまだ各次数 1 以下であり、この新しい列に同じく任意の元を代入できる。
各入力を要求の型に射影し、その $W'_I$ 内の応答を取り、
代入済みの $u_{Ia}$ を掛けて足せば、元の射影に対する全ての発行が先の包に入る。
以上は (13.7) の線形関係に対する計算である。
体でなくても、最高次数だけから係数 1 を取り出さずに済む。

[紙上証明済み・査読通過] **任意の非零状態からの下限。** 体上、$T$ が有限で $N>T$ とする。
(14.5) の変数列の各座標を $x_{Ia,l}^{c_I}$ と書いた多項式環で、
単位入力を含む条件を外しても、非零状態からいつまでも応答すれば半径 $H_k$ 以上に達する。
さもなければ半径 $H_k-1$ 以内で応答を続けられる状態全体を使う。
$x$ の各指数を $c_I$ で割った余りに従って分け、非零な一成分から共通の単項式を除く。
この除去と分離は、(14.5) の積が全て $X_{Ia,l}=x_{Ia,l}^{c_I}$ によるため応答と両立する。

[紙上証明済み・査読通過] 最高の重み付き次数の中で、使う変数列の個数が最大の非零成分を取る。
標準基底の寄与は消える。次数 2 以上の列 $a$ からの寄与もない。
その場合には $b$ に未使用の列を選び、重みを保ったまま使う列の個数を一つ増やせるからである。
まだ次数 2 以上の列が残るならそれは係数のみに使われる。
そのような列について非零の係数が残る単項式を固定し、その係数を全ての元で取る。
次数 1 の列だけの非零空間が得られ、$b=a$ の出力により (14.2) を満たす。
従って (14.4) から必要な重みは $H_k$ 以上である。
単位入力から始めないとき、一般の環でこの最後の非零だけを使うことはできない。
ただし §14.11 の表なら、同節の次数の議論から、非零な任意の開始状態でも下限 $C$ は得られる。
一本の場合にも余りを分けてから行えばよい。

<a id="nonlinear-cost"></a>
### 14.16　非線形な引渡しで、先の費用は消えない

[紙上証明済み・査読通過] **合計の規則。** 段ごとに部門の表を変えてよい。各 $T_b$ は有限とする。
まず (14.14) の右辺で $C_b$ の代わりに (14.1) の $H_{k,b}$ を使う。
これなら無条件に上界であり、**体上では正確な最悪値**である。
各段が全ての $D_b$ 元部分集合の表なら、もとの (14.14) は一般の $k$ でも下界であり、
(14.7) が真であれば上界とも一致する。従って (14.7) の主要項は、
任意次数の積を繰り返し取るとき、そのたびに次数倍される。

[紙上証明済み・査読通過] **上界。** 上界の計算で使う数を $h_1=H_{k,1}$、
$h_b=H_{k,b}+g_b+d_b h_{b-1}$ と書く。
各段の補正項を外した閉じた部分加群 $W_b$ の半径を $H_{k,b}$ 以内に取れる。
第一段に $W_1$、以後の各段に
$$
                  S_{g_b+d_b h_{b-1}} W_b                                   \tag{14.16}
$$
を用いる。段が進むにつれて $h_b$ は減らないので、それまでのどの確定値を使ってもよい。
標準基底が $W_b$ にあり、補正項の各成分は前の因子に入る。
元の応答に同じ因子を掛けて線形部分を処理し、補正項を加える。
(13.14) の観測順のまま半径 $h_b$ 以内を保てる。式を掛け合わせる際に
後続の候補名の匿名化も、符号を持つ項の単調性も用いない。

[紙上証明済み・査読通過] **下界の実装。** 段ごとに変数を分けた一つの多項式環を使う。
各段を続けるための候補の一群を作り、その段の中で (14.5) の全ての読取りを可能にする。
この候補群で他の段の発行は零とする。段 $b-1$ から $b$ への引渡し用に
第 $b-1$ 段の各成分 $l$ ごとにさらに一候補を加える。この候補の第 $b$ 段は
$$
                      z_b^{g_b}(x^{b-1}_l)^{d_b}\mathbf e_1                 \tag{14.17}
$$
だけである。$z_b$ は新しい位置の生成元。他の段は零である。
どの候補も現在の一組の発行に含み、外からその後一つを選べるようにする。
候補名は最初から固定する。
各段単独では、追加した候補は補正項を外すと零なので局所の上限を全て満たす。
引渡し用の行で $P_e^b,G_e^b$ は零行である。これは
$(P_e^b,G_e^b)$ の具体的な一例であり、手続き自体には制限を置いていない。

[紙上証明済み・査読通過] **違う段の変数をあらかじめ使う戦略も許す。**
まず体上、各段 $N_b=T_b+1$ で (14.5) を取る。
将来の段の変数を零にして見る。最初は第一段の単位入力である。
第 $b$ 段に入る時、過ぎた段の変数と $z_2,\ldots,z_b$ に関する
次数 $t$ のある単項式の係数が、第 $b$ 段の変数の多項式ベクトルとして非零とする。
第一段なら $t=0$ でよい。その段を続ける候補では、式がその段の変数しか使わないから、
この係数を取る操作自体が (14.5) の応答を与える。
元の履歴を内部で追ってよい。よって §14.15 により、ある有限の選択の後、
その係数に次数 $H_{k,b}$ 以上の単項式が現れる。初期状態で既にあればその場でよい。
発行のいずれかに現れたら外部はそれを次状態にできる。
このとき、将来の変数を零にした現状態に総次数 $t+H_{k,b}$ 以上の成分がある。

[紙上証明済み・査読通過] その成分で (14.17) を選ぶ。さらに先の変数を零にしたまま、
次の段の変数もここだけ零にして見れば、整域上で総次数は正確に次数倍され、
さらに $g_{b+1}$ 増す。この非零係数は次の段の変数を戻しても消えない。
よって新しい $t$ を $g_{b+1}+d_{b+1}(t+H_{k,b})$ 以上にして続けられる。
補正を前払いするつもりで未来の変数に依存させてもこの下界は下がらない。
下界はある外部選択を使う。全ての履歴で必ず費用を使い切るという主張ではない。

[紙上証明済み・査読通過] **一般の係数と逆向き。**
全ての $D_b$ 元部分集合の表では、各段で §14.11 の一本の系を使い、
剰余体へ送って同じ議論を $C_b$ で行えば一般の $k$ で (14.14) の下界を得る。
さらに $k=\mathbb Z$ の二段、$D_2=1$、任意に固定した $d_2\ge2$ でも、
(14.14) の上界を全系で示せば第一段の (14.7) が全係数環で従う。
実際に第一段の整数での (14.11) が $R^*>C_1$ なら、未来の変数を零にした第一段で
ある読取りを選び $C_1+1$ 以上が必要になる。第二段の引渡し後は整数のまま、
非零の係数から §14.15 末尾の下限 $C_2$ が必要になる。
よって最終半径は $g_2+d_2(C_1+1)+C_2$ 以上になり矛盾する。
逆向きに法を変えるときは二乗の単射性を仮定せず、整数係数で得た (14.2) の等式を送る。

### 14.17　予備を使い切るまでの手順を数える

[紙上証明済み・査読通過] **出力の一つの係数だけを追う。** §14.11 の系では、合計 $C$ より小さい半径は、
無期限を待たず **$C(C+1)/2$ 回以内** で破れる。この主張は既に任意の非零開始状態で通る。
今、非零の単項式を一つ選び、その総次数を $t<C$、出力の成分番号を $l$ とする。
部門 $J$ ごとの次数が $c_J$ 未満である部門 $A$ が存在する。
$A=\{e_1,\ldots,e_D\}$ を一つ固定する。
この単項式で $e_a\in J$ を満たす $x_{J,a}$ の次数の合計を $m$ とする。

1. 要求 $e_l$ を出す。現在の係数に非零に寄与する項を一つ取る。
   応答の係数自体は、標準基底を使う候補から読める。
2. その項が標準基底を使っていれば、同じ係数を変数列に掛ける読取りを選ぶ。
   非零のまま次数は $t+c_J$ に上がる。$C$ 未満なら最初に戻り、新しく $A$ を決めてよい。
3. その項が変数列なら $J\ne A$ である。
   $e_{a'}\notin J$ となる $a'$ を選び、同じ列を返す候補の第 $a'$ 成分を追う。
   単項式で $x_{J,l}^{c_J}$ を $x_{J,a'}^{c_J}$ に取り替えた係数は非零であり、
   $t$ は同じで $m$ が $c_J$ 減る。部門ごとの次数は変わらない。
   $A$ の順番を保ったまま $l=a'$ として手順 1 に戻る。

[紙上証明済み・査読通過] 同じ $t$ では $m\le t$ だから高々 $t+1$ 回で次の次数に移る。
一成分では手順 3 はなく $C$ 回で足りる。
同じ候補の中で違う成分を追うのは内部の計算であり、外部が実際に選ぶのは候補の名前だけである。
零因子があっても単項式の掛け算で係数は消えない。
§14.16 の引渡しでは、段ごとに前の単項式の係数を取ったゲームでこの手順を使い、
さらに一回ずつ (14.17) を選ぶ。冪を取る箇所は剰余体に送ってから検査する。

[紙上証明済み・査読通過] **§14.14 の判別結果。** 五要求の例では二成分の 10 と一成分の 5 がどちらも確定し、
$10\cdot 2+1+5=26$ が最小の一律保証となる。ある一つの系で、任意の実装に対して
高々 $55+1+5=61$ 回で 26 に届く。両段を重ねたときは大きい方だけでよいとする 21 は反証される。
七要求三成分の 35 と第二段の 78 は下限までであり、$630+1+7=638$ 回以内に
少なくともここまでを必要とする。対応する木による上限は 73 と 154 である。

[反証済み no-go] **同じ試験に通る一系で発行順を入れ替える。**
§13.14 の $tx-uv$ は上段単独で発散する。ここでは §14.14 の五要求で
両段とも試験上限 1 のまま、個別の系の最小半径を比較する。
$S=k[t]$ で $t$ の次数を半径とする。各段一つの型、次元は順に 2 と 1、全ての要求で二候補を用いる。
第一段では $(u,v)$ を自由に選び、両候補に同じ対を発行する。第二段は現状態 $x$ から
$$
                 y_1=x,\qquad y_2=t x+t^2 z-tuv
$$
を発行する。内部の $z$ は第二段で自由に選べる。補正項 $-tuv$ の全次数は 2、係数の半径は 1 である。
$t^2$ は内部値に掛かる行列 $G$ の成分である。
第一段の発行を零にすれば第二段は $x=0,1,t$ の範囲で続けられる。
$x=t$ なら $z=-1$、それ以外では $z=0$ とすればよい。これで全ての局所試験と
元の順序での全体の上限 1 が通る。初期の第一段を同じにして第二段を $0,1$ とすると、
第一段の発行は共通である。二つの内部値をそれぞれ $z_0,z_1$ と書くと、
$y_2$ の差は $t+t^2(z_1-z_0)$ であり、一次の係数は 1 で消えない。
少なくとも片方には半径 1 以上が必要になる。

[反証済み no-go] 逆順なら、第二段が先に $(y_1,y_2)=(x,0)$ を発行し、$z=0$ とする。
第一段はこの発行を見て $(u,v)=(1,y_1)$ とする。どちらを読まれても
$x$ は零か 1 のままであり、全発行が半径零で済む。従って選択順が変わっても
同じ系の最小値が変わらないという説が破れる。全系で最大を取った 26 の値が
順序によって変わるとまではいえない。

<details>
<summary>同じ上限で発行順だけを変えた場合</summary>

[有限計算で支持された予想] 法 2, 3, 4, 5, 6, 9 で定数の $u,v$ を全列挙する。$t^2z$ は任意の $z$ で一次係数に寄与しない。上界の二戦略では係数を二次まで持ち、どの後続でも八期にわたり閉じることを調べる。五つの要求は同じ式なので、毎期二つの読取りを調べれば足りる。

```python
from itertools import product


def test(q):
    zero, one, t = (0,0,0), (1,0,0), (0,1,0)
    def packet(x,u,v,z):
        # For the displayed strategies x has degree at most 1 and u,v,z are scalars.
        assert x[2] == 0
        return x, (0, (x[0]-u*v)%q, (x[1]+z)%q)

    # At radius 0 the linear coefficient of t^2 z vanishes for any polynomial z.
    joint = [(u,v) for u,v in product(range(q),repeat=2)
             if all(packet(x,u,v,0)[1][1]==0 for x in (zero,one))]
    assert not joint
    direct = {zero,one}
    reverse = {zero,one}
    for _ in range(8):
        d,r = set(),set()
        for x in direct:
            d.update(packet(x,0,0,-int(x==t)))
        for x in reverse:
            y = (x,zero)
            assert packet(x,1,y[0][0],0) == y
            r.update(y)
        direct,reverse=d,r
        assert direct == {zero,one,t} and reverse == {zero,one}
    print(q, 'common choices at radius 0', len(joint), 'states', len(direct), len(reverse))


for q in (2,3,4,5,6,9):
    test(q)
```

```text
2 common choices at radius 0 0 states 3 2
3 common choices at radius 0 0 states 3 2
4 common choices at radius 0 0 states 3 2
5 common choices at radius 0 0 states 3 2
6 common choices at radius 0 0 states 3 2
9 common choices at radius 0 0 states 3 2
```

</details>

<details>
<summary>合成する木と、下限に達する外部選択の回数</summary>

[有限計算で支持された予想] 木では子ごとに外す要求数を正の部分に分ける。重複して外せず、どの子でも外さないものは一つの子で外してもよい。手順の検査は次数の組だけを使った緩い上限を計算し、法 2, 3, 4, 6, 9 では一つの係数に寄与できる全ての値の組を検査する。左から要求数、成分数、第一段下限、木、回数、二乗かつ一移動・第二段一成分での下限、木、回数。

```python
from itertools import combinations, product
from math import comb
from functools import lru_cache

def weighted(n,D,c):
    # t: total degree, m: degree matched to a missing D-set.
    C=sum(c)
    lengths=[]
    costs=set(c)
    for t in range(C-1,-1,-1):
        row=[]
        for m in range(t+1):
            a=[0 if t+w>=C else lengths[C-1-t-w][-1] for w in costs]
            if D>1:a+=[row[m-w] for w in costs if w<=m]
            row.append(1+max(a))
        lengths.append(row)
    assert lengths[-1][0]<=C*(C+1)//2
    return lengths[-1][0]

def universal(n,D):
    # Each demand can be absent from at most one child.
    @lru_cache(None)
    def T(m):
        if m<=D:return 1
        def distribute(rest,t,lim):
            if t==0:
                if rest==0:yield ()
            else:
                for a in range(lim,rest//t+1):
                    for p in distribute(rest-a,t-1,a):yield (a,)+p
        return min(sum(T(m-a) for a in p) for p in distribute(m,D+1,1))
    C=comb(n,D)
    return C,T(n),weighted(n,D,[1]*C)

for n,D in [(5,2),(6,2),(7,3),(8,3),(9,4),(11,5)]:
    h,t,w=universal(n,D)
    assert h<t
    print(n,D,'lower, tree, turns',h,t,w,'layered',2*h+1+n,2*t+1+n,
          'turns',w+1+weighted(n,1,[1]*n))
for n,D,c in [(4,2,[1,2,4,1,3,1]),(5,2,[1]*9+[17]),(7,3,[2]*34+[5])]:
    print(n,D,'weighted',sum(c),weighted(n,D,c))

for m,n,D in [(2,7,3),(3,5,2),(4,5,2),(6,4,2),(9,4,2)]:
    slots=list(combinations(range(n),D))
    A=tuple(range(D))
    l=0
    J=[s for s in slots if A[l] in s and A!=s]
    # The first coefficient is the sum of standard terms.
    count=0
    for u in product(range(m),repeat=1+len(J)):
        if sum(u)%m==0:continue
        if not u[0]:
            assert any(u[i+1] and any(a not in s for a in A)
                       for i,s in enumerate(J))
        count+=1
    print('mod, n, D, active coefficients',m,n,D,count)
```

```text
5 2 lower, tree, turns 10 13 55 layered 26 32 turns 61
6 2 lower, tree, turns 15 21 120 layered 37 49 turns 127
7 3 lower, tree, turns 35 73 630 layered 78 154 turns 638
8 3 lower, tree, turns 56 136 1596 layered 121 281 turns 1605
9 4 lower, tree, turns 126 501 8001 layered 262 1012 turns 8011
11 5 lower, tree, turns 462 4051 106953 layered 936 8114 turns 106965
4 2 weighted 12 78
5 2 weighted 26 351
7 3 weighted 73 703
mod, n, D, active coefficients 2 7 3 16384
mod, n, D, active coefficients 3 5 2 54
mod, n, D, active coefficients 4 5 2 192
mod, n, D, active coefficients 6 4 2 180
mod, n, D, active coefficients 9 4 2 648
```

</details>

<a id="release-12"></a>
### 14.18　どの集計器を、どの再配分で受け入れるか

[開予想] **対象とする変更。** §12.7 の三表の更新で旧区画 $s$ の担当が
$P(s)$ へ移る。ここで $P=CBA$ の上位 13 ビットを見ている。
照合用の引継ぎ記録は、案件、旧区画、移管先をキーとし、両方から読める。
重複して処理しないよう、動かなかった区画にはこの記録を作らない。
移した区画を一つも通らずに旧経路の監視を縮小することはできない。
設定 B の承認後、実際に選ばれた組の**移管したどの区画**からの一件の変更にも
同じ範囲で応じる必要がある。同じ移管の有無が試験対象を決め、
移管先が異なれば別の顧客の集計値に付け替えることはできない。

[開予想] **常設接点。** 差分の再計算を引き受けるサービスに、顧客ごとに異なる集計器を接続する。
例えば第一段に件数、数量、金額の符号付き訂正を持ち、後段で組合せの数や
金額の二次モーメントの訂正を引き継ぐ。符号付きの追加・取消しは足し、
同じ日の値の積だけでなく、二つの遅れを足して分類する結合を扱う。
例として起点から完了までの二つの作業区間を結合し、合計所要日数別に集計する場合、
一方の所要日数別件数が $p$、他方が $q$ なら、合計 $h$ 日の組数は
$\sum_i p_i q_{h-i}$ である。両者が変わると
$p\,\delta q+\delta p\,q+\delta p\,\delta q$ が必要になる。

[開予想] 今回受ける七種類は入荷、出荷、返品、取消し、再送、再照合、過去分の再集計のような
入力の区別である。同じ区画の履歴でどの順でも来る。現在の種類を見て、
旧版と移管先の読取り先が照合に使う全候補を発行する。
どの名前の結果を次の再処理の基準にするかは、後続が後で指定する。
一つの指定を両段に共通に用いる。既に発行した値は照合に使われるので後から取消せない。
七種類のうちどの三種類を同時に支援しても第一段で一日の追加、
第二段単独では各種類ごとに一日の追加までという試験に合格した集計器が対象である。
顧客固有の手続きは全ての組に通る実装へ変更してよい。固定するのは発行値の間の Law である。
特定の七種類に特別な行列を割り当てる制限はない。

[開予想] **単位と採否。** 位置は現在の基準からの追加の遅れであり、
$t$ 倍は区間の一日延長である。移管前の全件の年齢を上から押さえる量ではない。
日数ごとに区間の内訳も記録できる。例えば作業種別ごとの回数をキーに残し、
合流時に回数を足す。$b_i$ をその種別の回数を一つ増やす操作とすると、
日数以外のキーを区別する集計が $k=\mathbb Z[b_1,\ldots,b_m]$、
$S=k[t]$ である。入力の全体を再読せず接続できるよう、
発行値は実際のキー別の差分を復元できなければならない。
内訳を落として金額の総和だけを後から合わせることは別の観測になる。
キーを使わない顧客も、条件分岐、引数、相殺、任意の可逆な圧縮を使う実装も対象になる。

[開予想] 接点の採用時に、全顧客について初めに手配する再計算の範囲を決める。
一案件・一つの入力訂正あたり通常は第一段 35 日分、第二段 78 日分の追加を扱う。
広域では 73 日分と 154 日分を扱う。この二案での予約料を一段・一日あたり 1 単位とし、
狭い方に収まることを保証できるかで 113 と 227 のどちらを手配するかが決まる。
日ごとの担当範囲は、各候補を照合側で復元したときに非零の行が属する日で測る。
圧縮の仕方や一時保管場所には依存せず、先の日の分を待ち行列に入れてもその日が対象になる。
この範囲の予約と別に、処理するデータ自体の従量料金を課す。
この例は、局所の担当範囲だけで共通の部品を選べるかを決めるための料金設定である。
現場の処理時間、料金水準、顧客の実績とはしていない。

<a id="one-time-axis"></a>
### 14.19　日数だけを制限しても残る未決定部分

[紙上証明済み・査読通過] **採用保証との同値。** 七種類の上記メニューの通常運用で、
全ての合格した集計器を受け入れられることは、(14.7) の **$D=3,n=7$ の成立と同値**である。
「全て」は、各実装が接点に適合するやり方を一つ選べることを意味する。
一つの未知の行列を全ての顧客に一律に掛けることではない。
候補は種類ごとに 256 個まで、作業種別は 112 個までとした部分でも同値である。
この二つに上限を置かなくても同じである。十分性は (14.16) と一成分での確定値による。
現在無条件に保証できるのは広域の方である。

[紙上証明済み・査読通過] **必要性。** §14.11 の整数係数の第一段を取る。
$35\times3=105$ 個の異なる変数 $x_a$ を $t b_a$ で置き換える。
$t$ の次数が $h$ 以下で応じられるなら、各発行から
$$
                t^i b^\beta,\quad i=|\beta|
                  \quad\text{の項だけを取り}\quad
                t^i b^\beta\longmapsto x^\beta
$$
とすれば元の系に半径 $h$ で応答できる。
この操作は $t b_a$ による積と標準基底を保ち、全ての自己継続用の読取りで通る。
履歴を記憶していても元の実行に同じ外部選択を与えて追えばよい。
逆に元の戦略を置換して使える。第一段の最大日数だけを比べても、
$h=35$ の一律保証から (14.11) で主張が従う。
候補数は各要求に $\binom62$ 個の部門、各々に $4^2$ 通りの (14.5) があるため 240 である。

[紙上証明済み・査読通過] **第二段の予約だけでも判別できる。** 第二段の単独部分には各要求一つずつの
新しい種別 $b'_1,\ldots,b'_7$ を使い、$t b'_e$ で同じ一成分の系を作る。
四候補を使う。引渡しは (14.17) で $z_2=t$、三候補でよい。合計 247 候補である。
第一段を続ける間は $b'_e$ を全て零として見る。この状態である成分の最高次数を $h$ とすると、
その引渡しで $t^{2h+1}$ の係数は非零である。第二段の継続では、
$$
                    t^i(b')^\gamma,\qquad i-|\gamma|=2h+1
$$
の項を抜き出す。$t b'_e$ の積がこの差を保つので、その係数を第一段の種別の多項式とし、
$(b')^\gamma$ を位置の単項式として扱える。次数零に非零の係数を持つ状態から、
§14.17 の一成分の手順でさらに 7 が必要になる。従って第二段だけでも少なくとも
$2h+8$ 日を要する。第一段で 35 が足りなければ第二段の 78 も足りない。
逆に (14.7) が真のとき、この一系で両方の予約を使い切る。
これは零因子環で二乗が零になる可能性に依存しない、整数上の必要性である。

[紙上証明済み・査読通過] ここには最初から最悪の集計器一種だけを認める要件はない。
(14.5) は試験に合格した任意の集計器を受け入れるという仕様に含まれる。
例えば一つの要求を複数の担当へ分解して発行し、担当内の変換前と変換後を
それぞれ別の名前で再照合できる仕様である。
一回の入力に続く実行だけで必要性が出るため、多数の入力で使える共用処理を禁じる必要はない。
複数の入力を対応付けて利益を得る場合も、他を零とした実行を扱う。
内訳を持たない一変数の整数多項式だけに制限する場合や、無期限の対応を求めず
一定の時点から旧結果を書き替えられる場合に、同じ同値は主張しない。

### 14.20　接点で実際に検査するものと費用

[紙上証明済み・査読通過] **設計時の入力。** 受入れ側は、発行段階、入力名、全候補名と行先、接点での
$(P_e^b,G_e^b,Q_e^b)$ と位置の生成元を受け取る。
開発部門は第一段の 35 組と第二段の 7 種類のそれぞれで、
標準基底を含むことと、各生成元での応答および各発行先を同じ加群で表す係数を渡す。
受入れ側は各生成元の半径、これらの有限個の等式、各段から読める値を照合する。
補正項 $Q_e^b$ は低い段の現状態と既に発行した値を変数とする多項式として受け取る。
同類項をまとめ、これらの変数についての全次数が $d_b$ 以下であることと、
各非零係数の位置の半径が $g_b$ 以下であることを**別々に**照合する。
§14.18 の第二段なら全次数が 2 以下で、各係数を作業種別の多項式を係数とする
$t$ の多項式と見て、その次数が 1 以下であることを調べる。
$t x_1x_2$ はこの二条件を満たす。$t^{155}x_1^2$ は二次でも後の条件で落ちる。
作業種別の指数は日数に足さず、その記録の費用は別に数える。
§14.18 では整数係数の多項式の積和と係数比較でよい。
局所の合格証明がないときや既存のプログラムがその式を実行するか分からないときは、
この検査だけで出荷しない。個別の実装を観測した有限件の結果から普遍的な性質を推定してはいない。

<details>
<summary>入力についての次数と係数の日数を個別に検査</summary>

[有限計算で支持された予想] 二入力と一つの作業種別。六通りの日数、三通りの内訳、各入力の指数 0〜4 で、相殺する項を取り除いてから二条件を照合する。

```python
# A term has the form (coefficient, day, tag count, exponents of two inputs).
# Collect like terms over Z before testing the two bounds.
def degrees(terms):
    p = {}
    for a,h,k,i,j in terms:
        m = h,k,i,j
        p[m] = p.get(m,0) + a
    nz = [m for m in p if p[m]]
    return max([0] + [i+j for h,k,i,j in nz]), max([0] + [h for h,k,i,j in nz])

for h in (0,1,2,35,78,155):
    for k in (0,1,170):
        for i in range(5):
            for j in range(5):
                d,g = degrees([(1,h,k,i,j),(9,220,3,4,5),(-9,220,3,4,5)])
                assert (d<=2 and g<=1) == (i+j<=2 and h<=1)
for row in [(1,1,0,1,1),(1,155,0,2,0),(1,0,0,3,0),(1,1,170,1,1)]:
    d,g = degrees([row])
    print(row, 'input degree',d,'days',g,'allowed', d<=2 and g<=1)
```

```text
(1, 1, 0, 1, 1) input degree 2 days 1 allowed True
(1, 155, 0, 2, 0) input degree 2 days 155 allowed False
(1, 0, 0, 3, 0) input degree 3 days 0 allowed False
(1, 1, 170, 1, 1) input degree 2 days 1 allowed True
```

</details>

[紙上証明済み・査読通過] 通常運用で使う (14.2) は、整数上の生成元と分解の一組だけを接点側で用意し、
§14.4 と (14.16) で部門ごとの列を代入する。整数の有限列と等式の組を大きさ順に調べれば、
(14.7) が真なら必ず生成元と分解が見つかる。時間の実用的な上限は得ていない。
見つかった後に等式の再検査だけで済むことと、今その組があることを区別する。
広域運用の列は (13.12) から無条件に得られる。
実行時には状態を生成元の係数の和として保持し、現在の種類に応じた各発行先への係数を掛ける。
補正項は (14.16) の前の因子と標準基底で加える。
次を指定されたらその候補の係数を引き継ぐ。全候補は照合のため出力するが、
まだ選ばれていない将来の全実行を列挙する必要はない。

[開予想] **従量費。** 経路表は §12.8 と同じ専用枠に置く。
集計側の実行環境は別に、組立てと検査から数えて、
保存 1 バイト・一日につき 1、転送・読出し・書込みの各 1 バイトにつき 1、
演算の処理ビット数 1 につき 1 の従量料金とする。計算量の単位には固定した二進の
逐次加算と筆算による乗算を使え、幅の増加、分岐や索引の参照も含める。
係数の大きな分解、プログラム、証明書とその検査、一時的な表や前の版の保管も対象である。
同じ式を $a$ 個の候補で使えば、共有する表は一つでも読出しと発行は $a$ 個分数える。
例えば $N$ 個の列で状態を保持する場合、一要求・一候補の引継ぎ係数は
密に持てば $N^2$ 個、更新一回で高々 $N^2$ 回の係数の積と和が要る。
二つの内訳の結合は展開前にそれぞれ $u,v$ 行あれば素朴には $uv$ 組である。
顧客は実際に組み立てた式の容量、実行ごとの従量費を負担する。
日ごとの担当範囲は固定して買い、それ以外の費用はその使用量で精算する。
組立て時間・行数・金額にも一律の上限がある顧客にはこの採用保証はそのまま使えない。
例えば 105 種の一日移動だけでも、35 日以内の異なる内訳は
$\binom{140}{35}$ 通りあり得る。一律に密な表を配備できるとは考えない。

[紙上証明済み・査読通過] **局所の最小値が全て同じ実装を比べる。**
別の合格例として、符号 $\sigma_e\in\{1,-1\}$、第一段の今の値 $(a,b,c)$ に対し
全ての候補に $(a,b,f)$、$f=c+\sigma_e t b$ を発行する。
第二段の状態 $h$ に対し $h=r+t u$ と分けて
$$
                   r,\quad tr,\quad u,\quad tu,\quad t f^2,\quad t f b
$$
を別々の候補として発行する。第二段単独では最後の二候補が零である。
$r$ は $h$ の定数項、$u$ は残りを一日戻したものとすればよい。
第一段は単位入力から一日までに留まり、第二段単独も一日までで足りる。
それぞれ $b=1$、$h=1$ から少なくとも一日が要る。
全体は三日で足り、$b=1,c=0$ の $t f^2$ からこの値が必要である。

[紙上証明済み・査読通過] §14.19 の系も各試験の最小値は全て 1 である。第一段では
単位入力の定数項に寄与する標準基底の係数が必要でその列の別の読取りで一日進む。
第二段単独も同様である。両系とも 247 候補にそろえるなら六候補に同じ発行値の
別名を足せる。全 42 件の局所最小値を見ても、三日でよい場合と少なくとも 78 日要る場合を
区別できない。特定の集計器を読み込んで三日と判定できたことでは、
通常の担当範囲のまま新たな申請を常に引き受けるという約束を検証できない。

[有限計算で支持された予想] 六候補の例を一件、下記の選択順で 104 期処理した。
期ごとに案件・旧区画・移管先・版・入力名の 4 バイトずつと長さ 8 バイト、
非零行ごとに候補名・段・成分・日数・整数部の長さの各 4 バイトと符号付き整数の最短バイト数を数える。
この転送本体だけでも 1,570 行、35,926 バイト、同じ実行を 1,024 件行うと 36,788,224 バイトである。
識別子などが 4 バイトを超えるときは拡張分も課金する。
承認の 1,056 バイトには審査側からの選び直しの手掛かりが入り、
この数値は選び直しが終わった後の差分の転送量である。

<details>
<summary>小さい集計器と日数の検査</summary>

[有限計算で支持された予想] 七種類の入力の偶奇で符号を決め、二段で全候補を発行する。開始時は第一段の第二成分と第二段で一件ずつ、期を 0 から数えて $(5i+4)\bmod 6$ 番を引き継ぐ。最後に三種類の回数と一日移動の組で §14.19 の射影を調べる。

```python
from itertools import combinations,product
from math import comb

def plus(x,y):
    r=x.copy()
    for i,a in y.items():r[i]=r.get(i,0)+a
    return {i:a for i,a in r.items() if a}
def delay(x,h=1,c=1):
    return {i+h:c*a for i,a in x.items() if i+h>=0 and c*a}
def multiply(x,y):
    z={}
    for i,a in x.items():z=plus(z,delay(y,i,a))
    return z
def emit(a,b,c,h,e):
    D=plus(c,delay(b,1,1 if e%2==0 else -1))
    r={i:x for i,x in h.items() if i==0}
    u=delay(h,-1)
    assert h==plus(r,delay(u))
    outputs=[r,delay(r),u,delay(u),delay(multiply(D,D)),delay(multiply(D,b))]
    return [(a,b,D,f) for f in outputs]

one={0:1}
zero={}
def lag(x):return max(x,default=0)
for J in combinations(range(7),3):
    # e_C at lag 1 plus all three standards generate the base module.
    lower=[(one,zero,zero),(zero,one,zero),(zero,zero,one),
           (zero,zero,delay(one))]
    for e in J:
        for x in lower:
            for a,b,c,h in emit(*x,zero,e):
                assert lag(a)==lag(b)==0 and lag(c)<=1 and lag(h)<=3
        for h in (one,delay(one)):
            assert all(lag(w[3])<=1 for w in emit(zero,zero,zero,h,e))
print('local tests',comb(7,3),7,'joint lags',
      [lag(p) for p in emit(zero,one,zero,zero,0)[4]])

# One eight-byte framing field per batch of named outputs after five
# 32-bit fields. Each nonzero row adds 20 bytes and a signed integer.
def nbytes(x):
    return 1+((x if x>=0 else ~x).bit_length()//8)
def meter(steps):
    X=(zero,one,zero,one)
    count=total=0
    mx=0
    for i in range(steps):
        W=emit(*X,i%7)
        total+=28
        for w in W:
            for p in w:
                mx=max(mx,lag(p))
                for a in p.values():
                    count+=1
                    total+=20+nbytes(a)
        X=W[(i*5+4)%6]
    return count,total,mx

for length in (1,104,638):
    count,b,h=meter(length)
    print('epochs, rows, bytes, 1024 copies, lag',length,count,b,b*1024,h)

def cascade(h,d,move,second):
    return d*h+move+second
for h in (34,35,36,73):
    print('first,second,normal',h,cascade(h,2,1,7),cascade(h,2,1,7)<=78)
print('labels and keys used',comb(6,2)*16+4+3,comb(7,3)*3+7)

# A day records only a delay. Verify explicitly that the coefficient
# projection commutes with each typed shift on and off the diagonal.
for deg,a,b,c in product(range(10),range(6),range(5),range(4)):
    for s in (0,1,2):
        v=(a,b,c)
        w=tuple(x+(i==s) for i,x in enumerate(v))
        assert (deg==sum(v))==(deg+1==sum(w))
        assert (deg-sum(v))==(deg+1-sum(w))
print("projection commutes with all sampled shifts")
```

```text
local tests 35 7 joint lags [0, 0, 1, 3]
epochs, rows, bytes, 1024 copies, lag 1 16 364 372736 3
epochs, rows, bytes, 1024 copies, lag 104 1570 35926 36788224 3
epochs, rows, bytes, 1024 copies, lag 638 9758 223894 229267456 3
first,second,normal 34 76 True
first,second,normal 35 78 True
first,second,normal 36 80 False
first,second,normal 73 154 False
labels and keys used 247 112
projection commutes with all sampled shifts
```

</details>

<a id="tests-12"></a>
### 14.21　一般の合流と冪零元に対する反証試験

[反証済み no-go] **局所の最大値への置換。** 別に反証を試した側から、
$S=\mathbf F_2[t,\epsilon]/(t^{12},\epsilon^2)$ に三つの要求
$$
      A(a,b)=(0,ta),\quad B(a,b)=(0,\epsilon a),\quad
      C(a,b)=(b+tu,u)
$$
が得られた。各対なら半径 1 で済む。$A,C$ では $b$ の $t$ の係数を $u$ で相殺して
第一成分を定数にできる。$B,C$ では $u=0$ でよい。
全てを使うと $(1,0)$ から $B,C$ を選んだところで、半径 1 なら $u$ は定数に限られ、
$A$ によって $t\epsilon+t^2u$ が残る。従って少なくとも 2 必要である。
二つだけなら反例にならず、三つで既に失敗する。$A,B$ と同じ要求名をもう一つずつ区別しても同じである。

[有限計算で支持された予想] 反証側の四種類の二元体代数での検査は、
$23$ 周期の逆を持つ移動、上記の冪零元、$t,t^4$ を使う $t^{45}=0$ の移動、
二変数で総次数 12 以上を零とする移動を比較した。
生成した 99,776 件の関係から、どの二つでも成功し全体では半径 1 で止まらない組を探した。
前二者から抽出した計 400 組はいずれも 2 となる。
また法 6 の巡回する系で一つの試験上限が 2,048 のとき、
三成分・七要求で合計 2,082、実際の最小値は 2,052 となる。
いずれも全ての部門をちょうど一度使う最悪例の上界までは判定していない。

[有限計算で支持された予想] **段の間の積。** 別の五つの有限環では、第一段の一つの要求に対する
制御でその変数の上限を超える分を消し、第二段ではさらに別の変数を使う。
標数の冪を次数とする場合に、目標の単項式を逆向きに追って、自由な制御項で消せないことを確かめた。
両段一成分で (14.14) の 9、17、22、18、13 がそれぞれ最小となった。
ほかに二候補で上下の初期入力を変えたとき、低い段が高い段を観測しない
条件を保って、混合項を許す 64 系を検査した。上界への反例は得られなかった。
冪零元を許すと非零の差を二乗しても消えるので、単なる次数の掛け算を任意の環での
個別実装の下限に使う方法はここでも失敗する。

<details>
<summary>四種類の環と長い巡回路の検査</summary>

[有限計算で支持された予想] 出力列に対する線形の式 $\sum L_i y_i=Hx$ で制御を表す。単位入力で解けるので、各基底入力への解と核の生成元を取れば (13.7) に移れる。半径 1 では二つの入力を含む部分空間の候補が 67 個である。末尾は二〜四成分、法 6。

```python
from itertools import product, combinations
from random import Random
from math import comb
from collections import Counter
import sys


def bits(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x ^= bit


def act(cols, x):
    z = 0
    while x:
        b = x & -x
        z ^= cols[b.bit_length() - 1]
        x ^= b
    return z


def mod(piv, x):
    while x:
        row = piv.get(x.bit_length())
        if not row:
            break
        x ^= row
    return x


def span(vecs):
    piv = {}
    for x in vecs:
        x = mod(piv, x)
        if x:
            piv[x.bit_length()] = x
    return piv


def canonical(vecs):
    piv = span(vecs)
    result = []
    for i in sorted(piv):
        x = piv[i]
        for y in reversed(result):
            if x & (1 << (y.bit_length() - 1)):
                x ^= y
        result.append(x)
    return tuple(result)


def elements(vecs):
    out = [0]
    for x in vecs:
        out += [x ^ y for y in out]
    return out


def subs(dim):
    layers = {()}
    for i in range(dim):
        extra = set()
        for old in layers:
            for x in range(1 << i, 2 << i):
                extra.add(canonical(old + (x,)))
        layers.update(extra)
    return sorted(layers, key=lambda v: (len(v), v))


class FiniteMonoid:
    """Finite commutative F_2-algebra with optional square-zero monomials."""
    def __init__(self, name, size, monomial, generators):
        self.name = name
        self.s = size
        self.unit = 1
        self.mult = tuple(tuple(0 if (k := monomial(i, j)) is None else 1 << k
                                for j in range(size)) for i in range(size))
        self.gens = generators
        self.filtration = [(0,)]
        reached = {0}
        while len(reached) < size:
            frontier = {k for i in reached for j in generators
                        if (k := monomial(i, j)) is not None}
            assert frontier - reached
            reached |= frontier
            self.filtration.append(tuple(sorted(reached)))
        self.mul_cache = {}

    def mult_table(self, a):
        if a not in self.mul_cache:
            self.mul_cache[a] = tuple(act(row, a) for row in self.mult)
        return self.mul_cache[a]

    def matrix(self, rows):
        return tuple(sum(self.mult_table(a)[i] << (r*self.s)
                         for r, a in enumerate(col))
                     for col in zip(*rows) for i in range(self.s))

    def ball(self, d, radius):
        return tuple(1 << (i*self.s + j) for i in range(d)
                     for j in self.filtration[min(radius, len(self.filtration) - 1)])


def make_ring(name):
    if name == 'laurent':
        return FiniteMonoid(name, 23, lambda i, j: (i+j) % 23, [1, 22])
    if name == 'sparse':
        return FiniteMonoid(name, 45, lambda i, j: i+j if i+j<45 else None, [1, 4])
    if name == 'dual':
        def dual(i, j):
            return i+j if (i % 12)+(j % 12)<12 and i+j<24 else None
        return FiniteMonoid(name, 24, dual, [1, 12])
    if name == 'plane':
        exps = [(n-i, i) for n in range(12) for i in range(n+1)]
        idx = {ij:i for i, ij in enumerate(exps)}
        def plane(i, j):
            a,b = exps[i]
            c,d = exps[j]
            return idx.get((a+c,b+d))
        return FiniteMonoid(name, len(exps), plane, [1, 2])
    raise ValueError(name)


def winning(ring, d, game, radius):
    """Greatest simultaneous controlled-invariant subspace inside the ball."""
    W = ring.ball(d, radius)
    init = ring.ball(d, 0)
    while True:
        W0 = W
        for L, H in game:
            lift = span(act(l, w) for l in L for w in W)
            if any(mod(lift, act(H, x)) for x in init):
                return False
            aux = {h:(v, 0) for h,v in lift.items()}
            keep = []
            for x in W:
                r, w = act(H, x), x
                while r:
                    b = r.bit_length()
                    if b not in aux:
                        aux[b] = r, w
                        break
                    v, u = aux[b]
                    r ^= v
                    w ^= u
                else:
                    keep.append(w)
            W = tuple(keep)
        if len(W0) == len(W):
            return True


def signatures(ring, d=2, seed=482, more=4):
    rnd = Random(seed)
    s = ring.s
    E = ring.ball(d, 0)
    F = ring.ball(d, 1)
    tail = tuple(x for x in F if x not in E)
    subspaces = [E + tuple(act(tail, w) for w in U) for U in subs(len(tail))]
    assert len(subspaces)==67
    codes = {}
    N = 0
    valid = 0
    choices = []
    choices.append(((tuple(1 << i for i in range(s*d))),))
    x, y = (1 << i for i in ring.gens)
    for row in [(1,x), (1,y), (x,y), (1,x^y), (1,x^1), (1,x^y^1), (1^x,y), (1^x,1^y)]:
        choices.append((ring.matrix([row]),))
    # Three coupled scalar constraints for two jointly issued candidates.
    # A different row for each candidate creates joint rather than per-output freedom.
    Ix = (1,0)
    Iy = (0,1)
    for _ in range(more):
        a,b,c,f,g,h = rnd.choices([0,1,x,y,1^x,1^y,x^y,1^x^y], k=6)
        choices.append((ring.matrix([Ix,Iy,(a,b)]),ring.matrix([(c,f),(g,h),Ix])))
    for L in choices:
        lf = canonical(act(l, f) for l in L for f in F)
        images = [(span(act(l, w) for l in L for w in W), W) for W in subspaces]
        projections = [act(lf, i) for i in range(1 << len(lf))]
        if len(lf) > 7:
            samples = [tuple(rnd.choices(projections, k=d)) for _ in range(3500)]
        else:
            samples = product(projections, repeat=d)
        entry = {}
        def hcol(v):
            if v not in entry:
                words = []
                u = v
                while u:
                    words.append(u & ((1<<s)-1))
                    u >>= s
                entry[v] = tuple(sum(ring.mult_table(a)[i] << (j*s)
                                     for j,a in enumerate(words)) for i in range(s))
            return entry[v]
        cache = {}
        for v in projections:
            cache[v] = sum(1<<i for i, (im,W) in enumerate(images) if not mod(im,v))
        for a,b in samples:
            N += 1
            sig = 0
            possible = cache[a] & cache[b]
            if not possible:
                continue
            H = hcol(a) + hcol(b)
            for i in bits(possible):
                im,W = images[i]
                if all(not mod(im,act(H, w)) for w in W[d:]):
                    sig |= 1<<i
            if sig:
                valid += 1
                if sig not in codes:
                    codes[sig] = []
                bucket = codes[sig]
                if len(bucket)<40:
                    bucket.append((L,H))
                elif rnd.randrange(16)==0:
                    bucket[rnd.randrange(40)] = L,H
    return codes,N,valid


def search(name, target=200, more=4):
    R = make_ring(name)
    codes, total, valid = signatures(R, more=more)
    keys = list(codes)
    rnd = Random(735)
    triples = [(a,b,c) for a,b,c in combinations(keys,3)
               if (a&b) and (a&c) and (b&c) and not (a&b&c)]
    print(name, 'radius-max',len(R.filtration)-1,'maps',total,'locally-valid',valid,
          'signatures',len(codes),'bad-triples',len(triples), flush=True)
    tally = Counter()
    if triples:
        for _ in range(target):
            z = list(rnd.choice(triples))
            for _ in range(2):
                z.append(rnd.choice([w for w in keys if all(w&v for v in z)]))
            game = [rnd.choice(codes[v]) for v in z]
            assert all(winning(R, 2, pair, 1) for pair in combinations(game, 2))
            assert not winning(R, 2, game, 1)
            r = next((i for i in range(2,12) if winning(R,2,game,i)),12)
            tally[r] += 1
            if r>10:
                print(name,'COUNTEREXAMPLE', repr(game))
                break
    print(name,'five-letter games minimum',dict(tally),flush=True)


def hand_examples():
    # The shrunk witness uses A(a,b)=(0,t a), B(a,b)=(0,eps a) and
    # C(a,b)=(b+t u,u) on F2[t,eps]/(t^12,eps^2). Duplicate A,B for n=5.
    R=make_ring('dual')
    t,eps=(1<<i for i in R.gens)
    I=(R.matrix([(1,0),(0,1)]),)
    A=(I,R.matrix([(0,0),(t,0)]))
    B=(I,R.matrix([(0,0),(eps,0)]))
    C=((R.matrix([(1,t)]),),R.matrix([(0,1)]))
    for game in [(A,B,C),(A,B,C,A,B)]:
        assert all(winning(R,2,pair,1) for pair in combinations(game,2))
        assert not winning(R,2,game,1)
        assert winning(R,2,game,2)
    print('explicit dual triple and its five-letter extension: exact minimum 2')


def cycle(d,n,large):
    """k=Z/6; S=k[X_1,...,X_m,T]/(X_i^(a_i+1),T^(C+2)).
    Action i<m moves vector component 0 to 1 and multiplies by X_i.
    The remaining d-1 actions form the fixed return chain 1,...,d-1,0.
    """
    m=n-d+1
    powers=(large,)+(1,)*(m-1)
    zero=(0,)*m
    def reach(J):
        visited=set((j,zero) for j in range(d))
        pending=list(visited)
        radius=0
        while pending:
            j,w=pending.pop()
            for i in J:
                if i<m and j==0 and w[i]<powers[i]:
                    z=(1,w[:i]+(w[i]+1,)+w[i+1:])
                elif i>=m and j==i-m+1:
                    z=((j+1)%d,w)
                else:
                    continue   # zero, absorbing
                if z not in visited:
                    visited.add(z);pending.append(z)
                    radius=max(radius,sum(z[1]))
        return radius,len(visited)
    local=[reach(J)[0] for J in combinations(range(n),d)]
    C=sum(local)
    actual,count=reach(range(n))
    assert C==comb(n,d)-1+large and actual==sum(powers)
    assert actual<=C
    print('Z/6 cycle D,n,largest c_J',d,n,large,'all local',dict(Counter(local)),
          'reachable nonzero',count,'exact minimum',actual,'C',C)


if __name__=='__main__':
    for name in sys.argv[1:] or ['laurent','dual','sparse','plane']:
        search(name)
    hand_examples()
    for par in [(2,5,1),(2,5,1024),(3,7,2048),(4,9,512)]:
        cycle(*par)
```

```text
laurent radius-max 11 maps 23216 locally-valid 2120 signatures 168 bad-triples 5481
laurent five-letter games minimum {2: 200}
dual radius-max 12 maps 23984 locally-valid 2462 signatures 126 bad-triples 314
dual five-letter games minimum {2: 200}
sparse radius-max 13 maps 26288 locally-valid 795 signatures 56 bad-triples 0
sparse five-letter games minimum {}
plane radius-max 11 maps 26288 locally-valid 794 signatures 54 bad-triples 0
plane five-letter games minimum {}
explicit dual triple and its five-letter extension: exact minimum 2
Z/6 cycle D,n,largest c_J 2 5 1 all local {1: 10} reachable nonzero 32 exact minimum 4 C 10
Z/6 cycle D,n,largest c_J 2 5 1024 all local {1: 9, 1024: 1} reachable nonzero 16400 exact minimum 1027 C 1033
Z/6 cycle D,n,largest c_J 3 7 2048 all local {1: 34, 2048: 1} reachable nonzero 98352 exact minimum 2052 C 2082
Z/6 cycle D,n,largest c_J 4 9 512 all local {1: 125, 512: 1} reachable nonzero 65664 exact minimum 517 C 637
```

</details>

<details>
<summary>二段の全到達状態と初期選択を隠した計算</summary>

[有限計算で支持された予想] 最初の五例は全ての制御に対する下界を逆向きに検査。次の二候補の検査では、第一段の状態と、違う高い段の初期入力に対応する二つの状態を一緒に保持し、観測に応じた選択の有無を判定。最後に双対数と打切りのある環で非零元全てについて次数低下を調べる。

```python
from collections import Counter, deque
from itertools import product
from math import prod
from functools import lru_cache
from random import Random


def saturation(p, d, c, q, g):
    """All runs of a particular policy, and an all-policy dual obstruction.
    Ring F_p[X_i,T_i,W], quotient by X_i^(d*c_i+2), T_i^(q_i+2), W^(g+2).
    e fixed, candidates 0=carry and 1=read, same free input a for both low outputs
      y_0 = y_1 = X_e x + X_e^(c_e+1) a
      z_0 = T_e z + T_e^(q_e+1) b,  z_1 = W^g y_1^d.
    Both local linear games have obvious truncation policies at costs c_e,q_e.
    """
    n = len(c)
    assert len(q) == n and n>=3 and p in (2,3,5)
    h=d
    while h % p == 0:
        h //= p
    assert h==1           # exact additive Frobenius check in these instances
    cap = tuple(d*v+1 for v in c) + tuple(v+1 for v in q) + (g+1,)
    one = (0,)*len(cap)
    def add(a,i,k=1):
        if a is None or a[i]+k > cap[i]:
            return None
        return a[:i] + (a[i]+k,) + a[i+1:]
    def trunc(a,i,hi):
        if a is None or a[i] >= hi:
            return None
        return add(a,i)
    def read(a):
        if a is None: return None
        return tuple(d*u for u in a[:-1]) + (d*a[-1]+g,)
    def weight(x):
        return sum(x) if x is not None else 0

    # Independent local checks via enumerating monomials in the invariant.
    for e in range(n):
        for i, v in [(e,c[e]),(n+e,q[e])]:
            for a in range(v+1):
                s=add(one,i,a)
                out=trunc(s,i,v)
                assert weight(out)<=v
                if out is None:
                    assert add(s,i)==add(one,i,v+1)
    # All joint runs over all words e,j, and independent initial alternatives.
    reached = set(product((one,None),repeat=2))
    todo = deque(reached)
    high = 0
    while todo:
        x,z = todo.popleft()
        for e in range(n):
            y = trunc(x,e,c[e])
            t = trunc(z,n+e,q[e])
            for b in (t,read(y)):
                if b is not None: assert all(i<=j for i,j in zip(b,cap))
                high = max(high,weight(y),weight(b))
                if (y,b) not in reached:
                    reached.add((y,b)); todo.append((y,b))
    assert high==sum(q)+d*sum(c)+g
    # Pull the target coefficient back along the fixed word.  Each control acts
    # by a monomial shift. Check all monomial columns of the input map.
    lower = [i for i,v in enumerate(c) for _ in range(v)]
    upper = [n+i for i,v in enumerate(q) for _ in range(v)]
    target = tuple(d*v for v in c) + q + (g,)
    assert sum(target)==high
    def pull_word(indices, target, costs):
        for i in reversed(indices):
            preceding = target[:i] + (target[i]-1,) + target[i+1:]
            assert preceding[i]>=0 and add(preceding,i)==target
            for f in product(*(range(v+1) for v in cap)):
                assert add(f,i,costs[i]+1)!=target
            target=preceding
        return target
    target = pull_word(upper,target,c+q)
    # Readout across one of the low outputs for the LAST letter of lower.
    pre = []
    for f in product(*(range(v+1) for v in cap)):
        if read(f)==target: pre.append(f)
    assert len(pre)==1
    assert pull_word(lower,pre[0],c+q)==one
    print('sharp',p,d,c,q,g,'ring F_p-dim',prod(v+1 for v in cap),
          'reachable',len(reached),'exact minimum',high,'ring max radius',sum(cap))


# Exact imperfect-information safety games over R=F2[t]/t^11.
MASK=(1<<11)-1
@lru_cache(None)
def mul(x,y):
    u=0
    while y:
        if y&1: u ^= x
        x <<= 1
        y >>= 1
    return u & MASK


def evalq(coeff,x,y0,y1):
    # Alphabet 1, x, y0, y1, x², y0², y1², x y0, x y1, y0 y1.
    vals=(1,x,y0,y1,mul(x,x),mul(y0,y0),mul(y1,y1),
          mul(x,y0),mul(x,y1),mul(y0,y1))
    ans=0
    for c,v in zip(coeff,vals):
        ans ^= mul(c,v)
    return ans


def exact_minimum(game,g):
    """Both stages alone have P=(a+t,t), G=(t²,t²) for a=0 or 1.
    Each e has independent lower a and upper b.  The upper Q is arbitrary
    quadratic with coefficients in the specified ball.  The lower stage sees
    neither the initial upper choice nor subsequent upper states.
    """
    assert len(game)==3 and 9+g < 11
    for radius in range(1,4+g):
        cap = 1 << (radius+1)
        ball = range(cap)
        # For given state z and Q, all admissible candidate pairs, since
        # the control freely changes exactly the bits above t in output 1.
        @lru_cache(None)
        def pairs(a,z,q0,q1):
            delta=(z if a else 0)^q0^q1
            if delta>=cap: return ()
            return tuple((b^delta,b) for b in range(((z<<1)^q1)&3,cap,4))

        lows = {}
        for e,(a,b,Q0,Q1) in enumerate(game):
            for x in ball:
                lows[e,x]=[(u,v,evalq(Q0,x,u,v),evalq(Q1,x,u,v))
                           for u,v in pairs(a,x,0,0)]
        init={(x,0,1) for x in (0,1)}
        W=set(product(ball,repeat=3))
        while True:
            old=W
            def ok(x,z0,z1):
                for e,(a,b,_,_) in enumerate(game):
                    safe=False
                    for u,v,q0,q1 in lows[e,x]:
                        right=pairs(b,z1,q0,q1)
                        if not right: continue
                        for j,k in pairs(b,z0,q0,q1):
                            if any((u,j,l) in old and (v,k,m) in old for l,m in right):
                                safe=True
                                break
                        if safe: break
                    if not safe: return False
                return True
            W={state for state in old if ok(*state)}
            if not init.issubset(W): break
            if len(W)==len(old):
                return radius
    raise AssertionError('exceeded sharpened independent-stage bound')


def partial_information():
    rng=Random(5139)
    for g in (0,1):
        tally=Counter()
        for it in range(32):
            def q():
                return tuple(rng.randrange(1<<(g+1)) for _ in range(10))
            game=tuple((rng.randrange(2),rng.randrange(2),q(),q()) for e in range(3))
            tally[exact_minimum(game,g)] += 1
        print('quadratic, hidden upper state, g',g,'exact minima',dict(tally),flush=True)


def naive_probe():
    """Check the dangerous direct d-th-power test on dual coefficients.
    k=F2[eps]/eps², S=k[t]/t^5; coefficient eps has old radius zero.
    R=Z[u,w] maps to S[w]/(w^L-t), u->eps.
    """
    L=13
    def degree(x):
        return max((i%5 for i in range(10) if x>>i & 1),default=0)
    def multiply(x,y):
        out=0
        for i,j in product(range(10),repeat=2):
            if x>>i & 1 and y>>j & 1 and i%5+j%5<5 and i//5+j//5<2:
                out ^= 1<<(i+j)
        return out
    def times(f,g):
        h=Counter()
        for (a,b),c in f.items():
            for (x,y),z in g.items():
                h[a+x,b+y]+=c*z
        return h
    def project(f):
        ans=0
        for (a,b),c in f.items():
            if b%L==0 and a<2 and b//L<5 and c%2:
                ans ^= 1<<(5*a+b//L)
        return ans
    losses=Counter()
    for x in range(1,1024):
        f=Counter({(i//5,L*(i%5)):1 for i in range(10) if x>>i & 1})
        assert project(f)==x
        dn=max(a+b for a,b in f)
        assert L*degree(x)<=dn<=L*degree(x)+1
        z=x
        h=f
        for d in range(2,6):
            z=multiply(z,x)
            h=times(h,f)
            assert project(h)==z
            assert max(a+b for a,b in h)==d*dn
            if degree(z)<d*degree(x): losses[d]+=1
    print('direct degree losses among 1023 nonzero dual-coefficient elements',dict(losses),
          'free-lift losses 0')


if __name__=='__main__':
    for case in [(2,2,(1,1,1),(1,1,1),0),
                 (3,3,(2,1,1),(1,1,2),1),
                 (2,4,(1,1,2),(1,2,1),2),
                 (5,5,(1,1,1),(1,1,1),0),
                 (2,2,(1,1,1,1),(1,1,1,1),1)]:
        saturation(*case)
    partial_information()
    naive_probe()
```

```text
sharp 2 2 (1, 1, 1) (1, 1, 1) 0 ring F_p-dim 3456 reachable 81 exact minimum 9 ring max radius 16
sharp 3 3 (2, 1, 1) (1, 1, 2) 1 ring F_p-dim 21600 reachable 165 exact minimum 17 ring max radius 24
sharp 2 4 (1, 1, 2) (1, 2, 1) 2 ring F_p-dim 51840 reachable 165 exact minimum 22 ring max radius 29
sharp 5 5 (1, 1, 1) (1, 1, 1) 0 ring F_p-dim 18522 reachable 81 exact minimum 18 ring max radius 25
sharp 2 2 (1, 1, 1, 1) (1, 1, 1, 1) 1 ring F_p-dim 62208 reachable 289 exact minimum 13 ring max radius 22
quadratic, hidden upper state, g 0 exact minima {2: 32}
quadratic, hidden upper state, g 1 exact minima {3: 32}
direct degree losses among 1023 nonzero dual-coefficient elements {5: 1020, 3: 1012, 4: 1012, 2: 980} free-lift losses 0
```

</details>

<a id="orthogonal"></a>
### 14.22　同じ出荷判断での二方向の切り分け

[開予想] **H2 の二成分。** 第 10 回の (12.1) の第三の説と (14.7) を一対とする。
前者は許可を繰り返し組にして使えるときの配布費、後者は同じ部門の
局所的な補正を繰り返し使えるときの波及費である。いずれも結果を見てから
共有相手を変更できることだけを数えると誤る。一つは直積の全ての組に対し
同じ三つの添字を整合させる。もう一つは後で読むどの候補についても
同じ応答の空間を保つ。真偽が論理的に独立だという主張はしていない。

[紙上証明済み・査読通過] **接点全体の合格条件。** 事前に、運用の範囲と三部門の発行単位を選ぶ。
集計器の仕様と試験は経路表の提出から独立に登録し、各移管先で共用できる。
審査した三表から選び直すまでに提出内容に応じて変えた設定、集計器、データ、
プログラムは、判定側に読める全ビットを §12.7 の枠に算入する。
出荷後の従量処理にはこの枠を適用しない。合格には次の二つが必要十分である。

1. どの提出からも、独立に選び直せる許可を配布でき、各案件に移管が残る。
2. どの合格した集計器でも、今期発行したどの移管先の値からも、買った担当範囲内で処理を続けられる。

[紙上証明済み・査読通過] 十分性では、各案件について受理した実変換の組を一版として確定し、
$s,P(s)$ のキーごとに検査を済ませた応答を使う。テーブルの全件を再結合して
新しい検査をする必要はない。稼働時に区画を特定する通常の表の参照は必要である。
この仕様では一件の入力に対する照合を要求し、独立なキーの訂正は別の行として扱う。
複数の区画を同時に読む結合にまでこの十分性を広げない。

[紙上証明済み・査読通過] 逆に、集計器を §14.20 の小さい一種に固定しても、どの区画がどこへ動くかは
独立な三表全体にわたる。承認の際に集計器を使っても、読める情報で定まる各者の
許可集合の積は、移管が一件も残らない組を含めない。§12.9 の必要性がそのまま通る。
一方、全区画が移る一つの正当な提出を選び、そのままの組を選び直す。
どの分担でもこの組を許す必要がある。全移管先に同じ申請の集計器を指定し、
一つだけの旧区画に単位入力を置く。他の区画の付帯情報や表の全内容を読めても、
この区画のための任意の履歴戦略に含められる。一律の保証なら §14.19 の必要性が通る。
区画を一つも移さない選択や、別名の区画に未処理の差を記録して逃れる選択は、
もとの照合そのものを失う。

[紙上証明済み・査読通過] **一方だけを変えた測定。** 発行単位と提出の全関係を保ち、二段の式を §14.19 と
§14.20 で替える。全ての承認料金、各移管先、全 42 件の試験上限が一致するのに、
第二段を三日までとしたとき一方が通り他方は失敗する。
逆に式と各 $P$ ごとの実際の発行・読取りの全関係を保ち、三表の管理を直結から
$U,V,P$ に替える。各候補の先の全ての波及費用は一致する。
§13.18 の通り、後者は出口だけで移管を確認できる。前者には、
一案件でも同一の記録だけでは足りない。従って一方の**全ての**性能を
知っても他方の成否は復元できない。値を片方の外部へ書き写した比較を使っていない。

[開予想] **予想が動かす採用判断。** 判定規則は §12.9 の経路表の費用と §14.18 の日数の予約を
ともに満たすこととし、保証できる案で予約と審査件数をそれぞれ少なくする。
従量料金を加えた個別顧客の総額を一律に最小化できるとはいわない。
次の表は全件同じ発行単位で、通常の配布枠が 1,056 バイトの場合である。
「未決」は必要性も不可能性も現在の無条件の結果で確定していないことを示す。

| 固定した案 | 無条件 | (14.7) のみ | (12.1) のみ | 両方なら |
| --- | --- | --- | --- | --- |
| 直結または振替表、通常の日数 | 未決 | 未決 | 不可 | 不可 |
| 直結または振替表、広域の日数 | 未決 | 未決 | 不可 | 不可 |
| $U,V,C$ または累積三表、通常の日数 | 未決 | 可 | 未決 | 可 |
| $U,V,C$ または累積三表、広域の日数 | 可 | 可 | 可 | 可 |

[開予想] 両方なら、通常の日数 113 単位で集計器の受入れを保証し、
経路の選び直しごとに審査を追加せずに通せる分担として、四方式では $U,V,C$ を採用する。
振り直し 512 回で 1,536 件の審査である。予想を確認する前に狭い方で出荷できると
断言してはいけない。通常の配布枠を 2,080 バイトに上げた場合は
振替表の 513 件が無条件に実現できるが、日数の保証はなお (14.7) を要する。
配布枠を戻して §12.16 のように提出前に移行先を固定し、移行を $U,V,C$ に限れば、
(12.1) で少なくとも 54 件の移行が必要となり、563 件で足りることは無条件である。
間の最小件数を決めたとはいわない。
(14.7) が別の次元で破れた場合や (12.1) が別の許容関係で破れた場合、
ここで比較した案の採否が全て逆になるともいわない。

[紙上証明済み・査読通過] **累積三表も案件ごとに混ぜる場合。** 同じ規則で $U,V,C$ へ $m$ 件、
$U,V,P$ へ $p$ 件を移す。残りは直結または振替表。累積三表の全入力を
通常枠の一組に固定し、各者の許可をその入力に合うものに限る。
残りの候補の積に対する安全性と被覆は保たれ、審査情報は元の一括分まで使える。
従って (12.1) を仮定すれば §12.16 の条件付きエントロピーと二者の情報量の和から
$$
       (1024-m-p)\log_2\alpha + m\le12672,\qquad
       \alpha=8191(1-2/8192)
$$
が必要である。$m+p\le49$ では第一項だけで超過する。
また $M=m+2p$ とすれば左辺は
$(1024-M)\log_2\alpha+M+p(\log_2\alpha-2)$ であり、$M\le53$ なら超過する。
よって**移行案件が少なくとも 50 件、管理を移す表が少なくとも 54 枚**である。
累積表では出口 $P$ だけを読めばよく、二者の情報量下限をその案件に加えなかった。
この式は 50 件で実装できることを示さない。二つの下限は同時にも取れない。
実際に $m+p=50$ を代入すると $m\le10$、従って $M\ge90$ が必要になる。
$M=54$ で不等式を通るのは $(m,p)=(54,0)$ だけである。

[紙上証明済み・査読通過] **抽象化との関係。** 公開の一括変換を変えない中間の振り直しでは、
部門内でしか使わないラッパーは公開要求の増分 $\Delta E=0$ で、
そのままの一単位の変更だけで入口の後を替えると最終変換も変わる。
二つの独立な管理単位の修正が必要である。これに対し同じ版での逆変換を隣が参照する
振替表と $U,V,C$ は、一つの設定で両側が動き $\tau$ を 2 から 1 にする。
$\Delta E=0$ は三者共通である。後二者のどちらを選べるかが通常の配布枠で初めて分かる。
修復費の順位と、直交した二つの保証を混同しない。C の一般の非線形な
公開写像に対する最適な中間抽象の必要十分条件はここからは出ない。

### 14.23　七要求以上で実際に消える成分を探す

[紙上証明済み・査読通過] **一色についての必要条件。** 次の二つは (14.7) の三成分以上だけを渡した独立の反証から得た。
体上で $v_J f\in U\cap C_J$ を一つ選び、$f$ が非零となる標準基底入力を取る。
$J$ を空欄、他の欄の基底番号を色とする。色 $d$ の欄全体を $F_d$ とする。
$J$ に色 $d$ を入れて、要求 $e\notin J$ で分解し、第 $d$ 成分を比べると、
$F_d$ のうち $e$ を含むどれかの欄を新しい空欄にできる。
新しい組もある係数の非零な入力である。このとき
$$
  \#\{K\in F_d\cup\{J\}:K\cap A\ne\varnothing\}\ \ge\ |A|
                     \qquad(A\subseteq E,\ |A|\le n-D+1).                    \tag{14.18}
$$

[紙上証明済み・査読通過] $d$ 以外の $D-1$ 色に異なる点を一つずつ割り当てる。
空欄に無い点をその色で要求すると、その点を含むその色の欄が一つ減り、
ほかの色の欄はそのままである。従って $F_d$ を変えずに、指定した $D-1$ 点を空欄にそろえられる。
(14.18) が破れるとする。$A$ と交わる $F_d$ の欄を $|A|-2$ 以下にできる。
初めに空欄が $A$ と交わらないなら、色 $d$ で一度 $A$ の一点を要求すればよい。
ほかの色を使って $A$ の外の $D-1$ 点を空欄にそろえる。
すると、空欄と、$A$ と一点だけで交わる $F_d$ の欄とで覆わない $A$ の点がある。
色 $d$ でその点を要求すると、$A$ と二点以上で交わる $F_d$ の欄が一つ減る。
$A$ と交わる $F_d$ の欄の総数は増えない。これを続けることは不可能である。
従って各色の個数は少なくとも $n-D$ になる。

[紙上証明済み・査読通過] **欄の一部を特殊化する方法。** 任意の欄を幾つか非零の定ベクトル $x_J$ に替え、
その欄の $C_J$ を $x_J$ と残る全入力の多重線形形式との積に置き換えると、
もとの (14.2) からこの縮小系の非零解の存在が従う。
各欄を $x_J+t y_J$ にし、$y_J$ は独立な変数とする。
$U$ の全ての値のうち最も低い $t$ 次数で、さらに非零となる $y$ の単項式を一つ選び、
その係数を空間全体で取る。展開に最高次の元の写像が現れるため空間全体が零にはならない。
固定した欄の項で $x_J\ne0$ だから、そのスカラー因子がさらに低い次数を持つことはない。
このため分解の各項は、固定した欄なら $x_J$ の倍、残した欄ならもとの形である。
単に $x_J$ を代入するだけだと §14.9 のように空間全体が消える場合もある。

[紙上証明済み・査読通過] **線形消去とは違う測り方。** 点 $e$ に線形形式 $h_e$ を置き、
欄 $J$ で $(h_i)_{i\in J}$ が基底でない場合は共通の核にある非零のベクトルに固定する。
残る各欄ではこの基底の双対基底を入力に使う。
選んだ双対基底ベクトルに対応する $p\in J$ を、その欄の向きとする。
空欄 $J$ に向き $p$ を指定し、そのベクトルに対し $h_e$ が非零なら、
$e$ での分解に $h_e$ を掛けることで、向きが $e$ の可変欄を新しい空欄にできる。
$e=p$ なら同じ空欄でよく、固定欄は全て零を返す。
従ってこの移動を続けられる向きの数が、空欄に対応する写像の次元の上界である。

[紙上証明済み・査読通過] 特に $D+1$ 点で任意の $D$ 本が基底になるように取り、残りを零にする。
各可変欄を欠けた一点 $i$ で呼び、向きを $i\to p$ と書く。
空欄を根とすれば、残るのは根に向かう木だけである。
実際、根に到達しない成分があれば、根からその成分へ向けて、旧根を要求する。
これに応じられる新しい空欄は旧根を指していた点に限られる。
その点に至る点の数は、旧根に至った点の数より真に少ない。従ってこのままでは続かない。
木であれば根から出した矢印で一つできた閉路のうち、根に入る矢印を取り除けばまた木である。
向きの数は各根で Cayley の $(D+1)^{D-1}$ となる。
これは可変欄を残した検査の上界であり、(14.2) で使う整数の生成元数ではない。

[有限計算で支持された予想] **独立検算の到達点。** 三成分七要求で
$|F_d\cup\{J\}|=4,5$ の全ての配置を一色について調べた。
前者は全滅し、後者の 324,632 組から 191,436 組が残る。
(14.18) と一色だけの移動検査は全件一致する。
二元体で上の線形形式を使い、可変欄数 1, 4, 7, 8 の三成分と、5 の四成分で
縮小した (14.6) を調べた。可変欄ごとの次元は向きによる上界と一致した。
全 35 欄での整数上の成功を判定したわけではない。
縮小では失われる他の欄どうしの関係を復元する手順がない。

<details>
<summary>三成分七要求の一色の検査</summary>

[有限計算で支持された予想] その色で空欄を動かす操作と、ほかの色で二点を空欄にそろえる操作を反復する。補集合を使って別途 (14.18) を照合する。

```python
from itertools import combinations
from math import comb


def bit_parts(mask):
    while mask:
        b=mask&-mask
        mask ^= b
        yield b


def mask(xs):
    return sum(1<<j for j in xs)


def check(n,d,k):
    slots=[mask(C) for C in combinations(range(n),d)]
    ridges=[mask(C) for C in combinations(range(n),d-1)]
    slot_bits=[1<<i for i in range(len(slots))]
    points=dict(zip(slot_bits,slots))
    facets={b:mask(j for j,r in enumerate(ridges) if r&s==r) for b,s in points.items()}
    target=(1<<n)-1
    all_ridges=(1<<len(ridges))-1
    states={sum(C):sum(C) for C in combinations(slot_bits,k)}
    print('D',d,'n',n,'|F|',k,'initial',len(states),'states',len(states)*k)
    while True:
        live={}
        for F,holes in states.items():
            seen=0
            for b in bit_parts(holes):
                seen |= points[b]
            if seen==target:
                live[F]=holes
        covered={}
        for F,holes in live.items():
            for b in bit_parts(holes):
                E=F^b
                covered[E]=covered.get(E,0)|facets[b]
        good={E for E,B in covered.items() if B==all_ridges}
        after={}
        for F,holes in live.items():
            candidates=sum(b for b in bit_parts(holes) if (F^b) in good)
            if candidates:
                after[F]=candidates
        print('  union all',len(live),'E allowed',len(good),'F retained',len(after),'states',sum(v.bit_count() for v in after.values()),flush=True)
        if states==after:
            break
        states=after
    # Direct Hall checks, independent of the game.
    restrictions=[]
    for t in range(d-1,n):
        for T in combinations(range(n),t):
            y=mask(T)
            nested=sum(b for b in slot_bits if points[b]&~y==0)
            bound=k-n+t
            if bound<0 or nested.bit_count()>bound:
                restrictions.append((nested,bound))
    count=0
    for C in combinations(slot_bits,k):
        F=sum(C)
        ok=all((F&R).bit_count()<=bound for R,bound in restrictions)
        assert states.get(F,0)==(F if ok else 0), F
        count+=int(ok)
    print('  Hall exactly',count,'of',comb(len(slots),k))
    return count


if __name__=='__main__':
    assert check(7,3,4)==0
    assert check(7,3,5)==191436
```

```text
D 3 n 7 |F| 4 initial 52360 states 209440
  union all 22820 E allowed 4305 F retained 22820 states 80640
  union all 12180 E allowed 840 F retained 8400 states 12600
  union all 840 E allowed 0 F retained 0 states 0
  union all 0 E allowed 0 F retained 0 states 0
  Hall exactly 0 of 52360
D 3 n 7 |F| 5 initial 324632 states 1623160
  union all 221396 E allowed 48020 F retained 221396 states 1085420
  union all 199836 E allowed 46200 F retained 199836 states 982380
  union all 191436 E allowed 46200 F retained 191436 states 957180
  union all 191436 E allowed 46200 F retained 191436 states 957180
  Hall exactly 191436 of 324632
```

</details>

<details>
<summary>線形形式の核を使った縮小</summary>

[有限計算で支持された予想] 各線形形式を二進数のビットで表し、省略した点では零とする。共通核では整数値の最も小さい非零のビット列に固定する。次元の列と、可変欄、異なる定数欄の順の次元を表示する。

```python
import itertools


def reduce_row(x, b):
    while x:
        p = x.bit_length()-1
        if p not in b:
            break
        x ^= b[p]
    return x


def add(x, b):
    x = reduce_row(x, b)
    if x:
        b[x.bit_length()-1] = x


def space(xs):
    b = {}
    for x in xs:
        add(x, b)
    return b


def intersection(b, c, n):
    # Compute all combinations of c that lie in b.
    if len(c)>len(b):
        b,c = c,b
    r = {}
    out = {}
    for z in c.values():
        y = z
        while y:
            p = y.bit_length()-1
            if p in b:
                y ^= b[p]
            elif p in r:
                t,w = r[p]
                y ^= t
                z ^= w
            else:
                r[p] = (y,z)
                break
        if not y:
            add(z,out)
    return out


def masked_tensor(d, m, label):
    """Positive labels encode a fixed vector, negative labels encode a variable slot."""
    n = d**m
    if label > 0:
        x = sum(1<<(k*n) for k in range(d) if (label>>k)&1)
        return space(x<<j for j in range(n))
    pos = -label-1
    stride = d**pos
    first = sum(1<<(k*(n+stride)) for k in range(d))
    return space(first<<(j%stride + (j//stride)*stride*d) for j in range(n//d))


def largest(d, edges, trace=False):
    m = -min(edges.values())
    n = d**(m+1)
    labels = set(edges.values())
    stars = [frozenset(t for j,t in edges.items() if e in j) for e in sorted(set().union(*edges))]
    stars = sorted({s for s in stars if not any(z<s for z in stars)}, key=lambda s: (sum(t>0 for t in s),len(s)))
    C = {i:masked_tensor(d,m,i) for i in labels}
    U = {j:1<<j for j in range(n)}
    dimensions=[n]
    while True:
        W = U
        for star in stars:
            P = space(x for i in star for x in C[i].values())
            assert len(P)<=len(U)
            if len(P)<n:
                W = intersection(W, P, n)
            if not W:
                break
        if len(U)==len(W):
            break
        U=W
        dimensions.append(len(U))
        if not U:
            break
        C={i:intersection(U,b,n) for i,b in C.items()}
        if trace:
            print(' ',len(U),[len(C[i]) for i in sorted(labels)],flush=True)
    return dimensions, [len(C[i]) for i in sorted(labels)] if U else []


def specialize(d,n,covectors,mode=0):
    # v_J constrained by h_i(v_J)=0 for all i in J. Zero covector imposes no condition.
    h = tuple(covectors)+(0,)*(n-len(covectors))
    assert len(h)==n
    edges = {}
    idx=0
    for J in itertools.combinations(range(n),d):
        allowed=[v for v in range(1,1<<d) if all(not ((h[i]&v).bit_count()%2) for i in J)]
        if allowed:
            edges[J]=allowed[mode%len(allowed)]
        else:
            idx-=1
            edges[J]=idx
    return edges


def trial(d,n,h,mode=0,trace=False):
    edges=specialize(d,n,h,mode)
    dimensions,sizes=largest(d,edges,trace)
    print('D',d,'n',n,'h',h,'mode',mode,'free',-min(edges.values()),'dims',dimensions,'parts',sizes,flush=True)
    return dimensions,sizes


if __name__=='__main__':
    checks=[
        (3,7,(1,2,4),[9,3],[1]),
        (3,7,(1,2,4,7),[243,147,123,114],[16]*4),
        (3,7,(1,2,4,7,7),[6561,4593,3555,3009,2850],[306]*6+[256]),
        (3,7,(1,2,4,3,5),[19683,14939,12805,9754,9082,8886,8874],[874]*4+[942]*4),
        (4,9,(1,2,4,8,15),[4096,2476,1936,1596,1556],[125]*5),
    ]
    for d,n,h,expected,free_parts in checks:
        dimensions,parts=trial(d,n,h)
        assert dimensions==expected and parts[:len(free_parts)]==free_parts
```

```text
D 3 n 7 h (1, 2, 4) mode 0 free 1 dims [9, 3] parts [1, 1, 1, 1]
D 3 n 7 h (1, 2, 4, 7) mode 0 free 4 dims [243, 147, 123, 114] parts [16, 16, 16, 16, 26, 26, 26, 26, 26, 26]
D 3 n 7 h (1, 2, 4, 7, 7) mode 0 free 7 dims [6561, 4593, 3555, 3009, 2850] parts [306, 306, 306, 306, 306, 306, 256, 550, 550, 860, 550, 860, 860]
D 3 n 7 h (1, 2, 4, 3, 5) mode 0 free 8 dims [19683, 14939, 12805, 9754, 9082, 8886, 8874] parts [874, 874, 874, 874, 942, 942, 942, 942, 1842, 3006, 1842, 3006, 1842, 1842]
D 4 n 9 h (1, 2, 4, 8, 15) mode 0 free 5 dims [4096, 2476, 1936, 1596, 1556] parts [125, 125, 125, 125, 125, 236, 236, 236, 236, 236, 236, 236, 236, 236, 236]
```

</details>

<details>
<summary>向きによる独立検査</summary>

[有限計算で支持された予想] 一般位置の $D+1$ 点を $D=3,4,5,6$ で検査する。三成分の五点は一般位置での必要条件だけを数え、続いて二元体の 7 欄と 8 欄での必要条件を計算する。

```python
from itertools import combinations


def game(d, n, h=None):
    subsets=list(combinations(range(n), d))
    if h is not None:
        def dual(S,p):
            return next((v for v in range(1,1<<d) if all((h[e]&v).bit_count()%2==(e==p) for e in S)),0)
        subsets=[J for J in subsets if all(dual(J,p) for p in J)]
    k=len(subsets)
    total=d**k
    powers=[d**j for j in range(k)]
    positions=[[(x//u)%d for u in powers] for x in range(total)]
    available=[sum(1<<j for j, t in enumerate(digits) if not t) for digits in positions]
    missing=[[sum(1<<x for x in range(n) if x not in S and
                    (h is None or (h[x]&dual(S,p)).bit_count()%2)) for p in S] for S in subsets]
    hist=[sum(x.bit_count() for x in available)]
    while True:
        next_available=available[:]
        for x,digits in enumerate(positions):
            current=0
            heads=0
            for j,t in enumerate(digits):
                if available[x-t*powers[j]]&(1<<j):
                    current |= 1<<j
                    heads |= 1<<subsets[j][t]
            while current:
                bit=current&-current
                j=bit.bit_length()-1
                if missing[j][digits[j]]&~heads:
                    next_available[x-digits[j]*powers[j]] &= ~bit
                current ^= bit
        count=sum(x.bit_count() for x in next_available)
        if count==hist[-1]:
            break
        hist.append(count)
        available=next_available
        if not count:
            break
    print('D',d,'N',n,'total states',hist,flush=True)
    if h is None:
        assert all(a%k==0 for a in hist)
        print('  per fixed hole',[a//k for a in hist])
    if h is not None:
        by_hole=[sum(1 for mask in available if mask & (1<<j)) for j in range(k)]
        print("  h",h,"by hole",by_hole,flush=True)
        return by_hole
    return [{J: J[t] for J,t in zip(subsets, digits) if J!=subsets[0]}
            for x,digits in enumerate(positions) if available[x]&1]


def rooted_tree(phi,n):
    out={(set(range(n))-set(J)).pop():p for J,p in phi.items()}
    for x in out:
        for _ in range(n):
            if x not in out:
                break
            x=out[x]
        else:
            return False
    return True


if __name__=='__main__':
    for d in (3,4,5,6):
        winners=game(d,d+1)
        assert all(rooted_tree(z,d+1) for z in winners)
        assert len(winners)==(d+1)**(d-1)
    winners=game(3,5)
    assert len(winners)==13014
    assert game(3,5,(1,2,4,7,7))==[256]+[306]*6
    assert game(3,5,(1,2,4,3,5))==[942]*4+[874]*4
```

```text
D 3 N 4 total states [108, 76, 64]
  per fixed hole [27, 19, 16]
D 4 N 5 total states [1280, 875, 685, 625]
  per fixed hole [256, 175, 137, 125]
D 5 N 6 total states [18750, 12606, 9636, 8136, 7776]
  per fixed hole [3125, 2101, 1606, 1356, 1296]
D 6 N 7 total states [326592, 217217, 164479, 133189, 120169, 117649]
  per fixed hole [46656, 31031, 23497, 19027, 17167, 16807]
D 3 N 5 total states [196830, 162910, 149230, 135550, 131290, 130210, 130150, 130140]
  per fixed hole [19683, 16291, 14923, 13555, 13129, 13021, 13015, 13014]
D 3 N 5 total states [5103, 2959, 2416, 2092]
  h (1, 2, 4, 7, 7) by hole [256, 306, 306, 306, 306, 306, 306]
D 3 N 5 total states [17496, 12504, 9596, 7632, 7308, 7264]
  h (1, 2, 4, 3, 5) by hole [942, 942, 942, 942, 874, 874, 874, 874]
```

</details>

### 14.24　どの仮定を使ったか

[反証済み no-go] **試験と発行。**
(14.7) の $D$ 元部分集合を一つでも試験から外すと §14.4–5 で
$H_k=\infty$ になる。これは上限値を正整数に固定しても起こる。
より直接には、外した組の要求だけで成分 $1$ から $2$、順に $D$ から $1$ へ
一つずつ辺を進ませ、ほかの成分を零にする。一つの辺だけに $t$ を掛ける。
組の外は恒等とする。どの試験でも循環できず半径 1、全体では繰り返すたびに一日進む。
一成分なら一つの自己辺だけで同じである。要求数を減らしても常に合計でよいという強化は、
二成分四要求、一般に $D\ge2,n=D+2$ で失敗する。
$n=D$ なら一部門、$n=D+1$ なら (13.12) 一回で足りる。
よって最初の失敗の場所は決まる。$D\ge3$ の $D+3\le n\le2D$ はここからは決まらない。

[反証済み no-go] **上限が零のとき。** 二成分五要求で $12,13,45$ だけを半径零、
残りを 1 とした試験を考える。全ての要求が一つは零の試験に入る。
各要求について、当該型の標準基底への半径零の応答を $k$ 線形に延ばせば、
全ての型で $S_0$ の成分だけを用いて続けられる。従って $H_k=0$ で、合計の 7 より小さい。
半径零の二組だけでは五点を覆えない。$c_I>0$ は下限の側で使っている。

[反証済み no-go] **次の名前が先に分かるとき。**
補正を確定する前に次に読む一つの名前が分かるとする。
$2\le D<n$ の §14.11 の系では、各要求を受ける部門は $\binom{n-1}{D-1}\ge2$ 個。
その読取りを持たない部門で標準基底により表現し、指定先に零を渡せる。
未選択の候補も全部発行して課金してなお、第二期からは零、初期は $\max_J c_J$ までで足りる。
同じ一系が合計を強制するという下界は消える。全系に対する先読みの上界ではない。
逆に、名称から入力の違いを消したときの変更は §13.19 の (101) で起きる。
異なる指定が後から選ばれる二つの出力を同じ値にすれば、差が 1 である条件さえ満たせない。

[反証済み no-go] 一成分なら一要求につき一部門しかない。
$X_i=x_i^{c_i}$ とし、順に全ての要求 $i=1,\ldots,n$ を一回ずつ、
そのつど標準基底の係数を変数列に掛けた候補を読むと先に知らせる。
$p_0=1$ とすれば、自由に選べる係数 $v_i$ に対し
$$
         p_{i-1}=u_i+X_i v_i,\qquad p_i=X_i u_i=X_i p_{i-1}-X_i^2 v_i .
$$
従って $(X_1^2,\ldots,X_n^2)$ を法として $p_i=X_1\cdots X_i$。
右辺の単項式の係数は必ず 1 である。全列を先に知らせても合計が要り、
先を知らないときの上界と一致する。最大一つ分で済むという説明は二要求で既に破れ、
(14.7) の範囲では三要求から破れる。

[反証済み no-go] **積が次の同じ段に戻るとき。**
一成分三要求で $S=k[t]$ とし、要求を
$$
                  x\longmapsto x(1+t-x),\qquad
                  x\longmapsto x^2,\qquad x\longmapsto x
$$
にする。各一要求は初期の 1 と 0 から半径 1 以内で済む。最初の写像は 1 を $t$ にし、
$t$ を保つ。その後で平方を繰り返せば $t^{2^j}$ になる。
同じ段の状態を掛け合わせて戻せる形にまで (14.14) を広げると、
次数二、非零な任意の係数環で既に有界性を失う。
二つの実質的に異なる要求で足りる。一次までの同次な場合は一成分で (14.7) が確定している。
発行順を替えると、§13.14 では有界性が、§14.17 では試験に通る一系の最小半径が変わる。

[反証済み no-go] **合流する順序。** 一成分、三要求を $a,b,1$ の左乗算とし、
$k\langle a,b\rangle/(a^2,b^2)$ を語長で測る。各一要求では半径 1、
交互に選ぶと長さ $j$ の語が残る。連続する同じ文字のない語が $k$ 上の基底だからである。
可換な場合は長さ三以上の積は単位を除けば消える。
(14.7) の可換性を取り除いた主張は、順序以外を変えずに破れる。
非可換な固定系での記録量を扱った §11 の結果とは対象が違う。

<details>
<summary>同じ段での乗算と移動順序を別々に外す</summary>

[有限計算で支持された予想] 七つの係数環で三要求の全ての語を八期まで計算する。有限計算では次数 1,024 を超える項を捨てるが、この長さではそこまで達しない。非可換な例では九期までの語で、そこまでの最大半径を求める。

```python
from itertools import product
def extend(k,p,cap):
    def Z(x):return {i:a%k for i,a in x.items() if a%k and i<=cap}
    def times(a,b):
        c={}
        for i,x in a.items():
            for j,y in b.items():
                c[i+j]=c.get(i+j,0)+x*y
        return Z(c)
    def update(a,e):
        if e==0:
            u={i:-x for i,x in a.items()}
            u[0]=u.get(0,0)+1
            u[1]=u.get(1,0)+1
            return times(a,Z(u))
        return times(a,a) if e==1 else a
    def run(x,word):
        for e in word:x=update(x,e)
        return x
    for x in (Z({0:1}),{}):
        assert all(max(run(x,[e]*p),default=0)<=1 for e in range(3))
    assert run({0:1},[0]+[1]*(p-1))=={2**(p-1):1}
    return max(max(run({0:1},w),default=0) for w in product(range(3),repeat=p))
for k in (2,3,4,5,6,8,9):
    print('self-dependent',k,[extend(k,p,1024) for p in range(1,9)])
def radius(word):
    s=''
    for e in word:
        if e=='c':continue
        if s and s[0]==e:break
        s=e+s
    return len(s)
print('noncommuting',
      [max(map(radius,product('abc',repeat=p))) for p in range(1,10)])
```

```text
self-dependent 2 [1, 2, 4, 8, 16, 32, 64, 128]
self-dependent 3 [1, 2, 4, 8, 16, 32, 64, 128]
self-dependent 4 [1, 2, 4, 8, 16, 32, 64, 128]
self-dependent 5 [1, 2, 4, 8, 16, 32, 64, 128]
self-dependent 6 [1, 2, 4, 8, 16, 32, 64, 128]
self-dependent 8 [1, 2, 4, 8, 16, 32, 64, 128]
self-dependent 9 [1, 2, 4, 8, 16, 32, 64, 128]
noncommuting [1, 2, 3, 4, 5, 6, 7, 8, 9]
```

</details>

<a id="compare-12"></a>
### 14.25　どの問題がどこまで動くか

[開予想] **AAT での対象。** Atom には変更元、区画、発行する版、入力種別、候補名、
集計の段、位置とその値がある。Law には移管先の違い、合計や候補間の差、
選び直した後の積と読取り、先の発行の不可逆性がある。
実現はこの条件を満たす複数部門の変更とその後の全ての履歴への応答である。
観測は審査時の全提出、選び直す部門での自分の候補と受信記録、
確定後の今期の入力、後で選ばれる一つの名前に分かれる。
抽象化で捨ててよいのは、残した値から全ての必要な応答を作り直せる部分である。
非単調な許可、三つ以上の値、同じ入力の複数回の変更、区画を戻す閉路、
実際に掛け合わせる低い段の差、整数と冪零元のどれでも一方の費用だけで全体を判定しない。

[開予想] **A の元の問い。** [n1029 §9.1 と末尾の残る問題](../../docs/note/n1029_locality_of_irreversible_change.md) は、
(101) の破綻を避けられる非線形な相対修復の特徴付けを問う。
同じく、次の判断が分かる前に今の修復を確定し、すべての読取りにわたる最大半径を測った。
§13.19 で (101) を含む観測順を保ち、§13.14 では段階に分かれる非線形の場合に
有界かどうかを既に判定した。それだけでは、局所試験の情報だけで
**指定した範囲のまま**部品を替えてもよいかは出ない。
(14.7) が示されれば、各段の局所試験の上限から全体に対する有限半径 $r$ での
一律の延長可能性が $r\ge r_{\rm last}$ で決まり、その最悪値は (14.14) になる。
三成分七要求では、例えば 78 日までの保証が 154 日の保証と異なる。
[§14.26](#foreknowledge) で、全知の場合からの増分も同じ仮定で決定する。
未知の接続先と同じ手続きのまま何期でも続けられるという十分性が中心であり、
(14.5) という一つの厳しい系は下限を達成する側にだけ使う。
任意の観測制約や非線形帰還、非周期に指定された時刻表、[一般の A13](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md)
は未解決である。

[開予想] **B の元の問い。** [n1033 §7.4 X1](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md)
の三角形で現在は総和 $3/2$ と $2$、共通率 $1/2$ と $2/3$ の間が問題である。
§11 の部分結果で下から押し上げ、(12.1) なら §12.6 のように全ての奇数長で
上側の達成値に一致する。承認時に一件の候補をどの許可にも入れられることも、
別の二部門と同時にその許可を何度も使えることも残る。§12.13 の整数の三次式では
特定の群の表現の次数が 1 であっても、測定する量は $d$ とともに増える。
§12.14 で許容関係全体での条件とモーメントの仮定を外した場合を比較した。
B1 や全ての交差変更の証明書のサイズを決定したという主張はしない。
C の固有の難問、特に混在からの最適な退路や一般の導来ブローアップを
動かしたとも数えない。

[開予想] **最も近い道具との距離。**
ある状態空間 $W$ に対する $A W\subseteq W+\operatorname{im}B$ は制御不変性そのものである。
この条件を使うことや、前像を反復して勝てる範囲を求めることを新規性に数えない。

- [状態フィードバックと外乱分離の定式化](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Optimization/Control/DisturbanceDecoupling.lean#L14-L40)
  は体上の有限次元の一つの $W$ について、線形なフィードバックを作れるかを扱う。
  [Rungger–Tabuada の書誌と内容の整理](https://github.com/stanleybak/reachability_benchmarks/blob/d0e5833e929d6677d65f4a0e910b0344d5d00367/literature/rungger2017-computing-robust-controlled-invariant/README.md)
  では外乱に対する不変集合を近似する。
  [有限オートマトンでの制御器の論文の抄録](https://github.com/haozhangcn/paper-eess/blob/7d2012a61c101e321e24411da1ab89b5fcb35763/2021/202109/20210928.md#L76-L77)
  では制御器も変数に加えた空間で不変集合を記述する。
  ここでは、局所的には別々の $W_J$ が存在するとしか分からず、
  位置の方向の数、係数、補正の自由度、読取り先の数が変わっても通用する
  **最良の一律半径**を求める。各 $J$ の勝てる範囲の共通部分では、
  発行先が再びその共通部分に入る保証がない。和では次の要求に応じられない項が残る。
- 行列式の交換、Hall の定理、加群の積や体の拡大、決定性のゲームは既知の手段である。
  $C_j$ を動かしながら同じ空間の中で全ての要求に対する再分解を要求した点に違いがある。
  ただ成分の移動や組ごとの被覆を数えると (14.8) に届かない。
  (14.5) で任意の履歴戦略からこの形を取り戻すことと、全ての組に対する
  合計の主張は別である。新しい名前を付けた空間の中だけで費用を定義していない。
- [テンソルに付ける価格の研究計画における三角形の例](https://github.com/TauCetiProject/TauCetiRoadmap/blob/eed7cc903d57749fcda64002d81d2b9d20debc79/TauCetiRoadmap/SpectralPointsOfPlacedTensors/README.md)
  と同様に、行列積を三つの共有添字で書けること自体は既知である。
  (12.1) の難所は §12.15 の通り、その場で全入力を見て選んだ番号で三部門の
  許可を繰り返し組み合わせられるところにある。共有する一つの文字に払う費用や
  三つの通信路の積の制限だけでは (12.3) の入力ごとの最大を移せない。

[開予想] 以上の比較は、挙げた定式化、抄録、書誌と各節で参照した範囲に限る。
可換環上の多次元制御、部分観測の切替え、行列式イデアルの積の表現、
三者の情報計算量・関数圧縮やテンソルの漸近スペクトルについて全面調査はしていない。
同じ一般性での既出性を否定するものではない。
ここで $n\ge2D+1$ は、任意の一要求を保留しても、残りの試験に共通の要求を一つも持たない
二部門がある、という対称な余裕に相当する。一部門 $J$ と一要求 $e\notin J$ を指定しても、
その両方を避けるもう一部門を選べる。二成分の全解と $D+2$ 要求での失敗だけから
この余裕が全ての次元で必要とも、十分とも結論できない。
(14.7) の三成分以上が残るのは、重なる要求ごとに (14.13) の制限を
同時に守ったまま、全ての出力を再分解する方法がまだないためである。

<a id="foreknowledge"></a>
### 14.26　同じ履歴の全てを知ると何が安くなるか

[開予想] **二つの最悪値の差。** [n1029 の (19) と §9.1 の (101)](../../docs/note/n1029_locality_of_irreversible_change.md)
で比較する、先の分からない修復と、先を全て知る修復を §14.14 の段階的な Law で測る。
実装に課すのは発行値についての条件であり、分岐や過去の保存を許す。
一つの系 $F$ について、正の期数 $N$ までの全ての非空の履歴を用いる。
§13.2 に従い任意の期で停止してよく、停止後は発行しない。停止の予告は与えない。
$N=\infty$ では無限の履歴に加え、有限のどの期で停止する履歴も含める。
履歴 $w$ には初期変更、要求と読取りの列を含める。各段で初期変更は零または単位とし、
全段零も許す。初期変更も列も全てを動かす。決めた列は出力にかかわらず有効である。

- $A_N(F)$ は一つの因果的な戦略で全履歴を処理するときの最小の一律半径。
- $B_N(F)$ は各 $w$ で全履歴を知る解の最小半径を求めてから、全ての $w$ で上限を取った値。
  読まれなかった候補も両方に含む。ここでは全知の側に初期変更の全てを与えてよい。

[開予想] $A_N-B_N$ を問う。先を知らせた場合と知らせない場合のそれぞれで、
全履歴を引き受けるために必要な予備を比べる。同じ戦略で履歴ごとの最良値との差を
どれだけに抑えられるかは、一般にはこれより強い要求になる。

[開予想] **二段とも同じ次元のときの帰結。**
$2\le D,\ n\ge2D+1$、両段とも全ての $D$ 要求で上限 1、
$d_2=2,\ g_2=0$ とする。$C=\binom nD$ とおく。
この全系で、(14.7) が真なら
$$
      \max_F\big(A_N(F)-B_N(F)\big)=3C-1
          \qquad\big(N\ge C(C+1)+1\big).                                    \tag{14.19}
$$
下界は無条件である。例えば三成分七要求で **全知の最悪値 1、因果的には少なくとも 105**。
1,261 期以降の差の最大値を 104 と確定する上界が未証明である。

[紙上証明済み・査読通過] **上界の証明。** (14.7) なら (14.14) により $A_N\le3C$。
$B_N\ge1$ ならこれでよい。$B_N=0$ なら第一段の各型、各単位入力と各要求に、
半径零で全ての候補を埋める一手が存在する。各要求が指定する入力型を各段で取り、
第一段の単位と第二段の零から始めて一手で停止する履歴を使えばよい。
第一段は線形なので、これらを $k$ 線形に延ばして先を知らずに常に零の半径で処理できる。
§14.16 で第一段の上限を零にすれば第二段も $C$ 以内であり、$3C-1$ 以下である。

[紙上証明済み・査読通過] **下界の証明。** 各段に違う変数で §14.11 の一列の系を取り、(14.17) で
現状態の各成分の二乗を次の段に渡す。他の段の出力には零を入れる。
全知なら今期の読取りだけで足りる。各段でその名前を使う部門を避け、
別の部門の標準基底に渡す。引渡しの候補が指定されたときはどこでもよい。
§14.24 の先読みの検査の通り、継続には零が渡り、引渡しなら零か単位が渡る。
どの段でも全候補の半径は 1 以内である。非零の初期変更を持つ履歴では、
最初に単位を表す標準基底の係数がどれか一つは非零の定数項を持つ。
その係数を変数列に掛けた候補も発行するから、最小半径は各履歴でちょうど 1。
他方、先を知らなければ §14.16–17 により、第一段で $C$、その二乗を渡して
第二段でさらに $C$ が必要である。これは第一段を単位入力で始めて
$C(C+1)/2+1+C(C+1)/2$ 回以内に起こせ、残りを任意に延ばせる。
従って (14.19) は、非零の初期変更で始まる全ての履歴で全知の最小半径が 1 となる
系に限っても同じ値を取る。さらにこの部分族について、**非零の初期変更で始まる履歴だけ**で
同じ因果戦略と履歴ごとの全知の解の半径差を比べても、戦略を最適化したときの
全系での最大値は (14.7) の下で $3C-1$ である。実際、各履歴で引く値は 1 で一定であり、
$3C$ の一律上界と、今の非零開始の下界が使える。全段零の初期変更を含めて
系ごとに二つの差が等しいとは仮定しない。

[紙上証明済み・査読通過] **逆向き。** $N=\infty$ の (14.19) を整数上で示すだけで、
同じ $D,n$ の (14.7) が全係数環で従う。実際、整数上で §14.11 の第一段の半径が
$C$ を超えるなら、未来の変数を零にした第一段で $C+1$ 以上が必要になる。
整数での二乗と §14.17 の任意の非零入力からの下限を使い、第二段で
$2(C+1)+C$ 以上となる。$B_\infty=1$ だから (14.19) と矛盾する。
この逆向きでは有限の指定期数での失敗は仮定しない。
元の (101) は発散し、局所試験を通らない。ここで決まるのは、局所で続けられる系での
因果性の費用であり、(101) を含む任意の非線形系の有界性の分類は残る。

[開予想] **実際に比較する二段の接点でも同じ問いが残る。**
§14.18–20 の整数上の申請範囲では、第一段三成分、第二段一成分、
七要求、$d_2=2,g_2=1$ である。この範囲で
$$
              \max_F\big(A_N(F)-B_N(F)\big)=77
                          \qquad(N\ge638)                                   \tag{14.20}
$$
が (14.7) の三成分七要求から従う。下界は無条件、無期限の等式からは逆も従う。
上界では $B_N\ge1$ なら $78-1$ でよい。$B_N=0$ なら同じ議論で
第一段は零日、第二段は $7+1=8$ 日までで足りる。

[紙上証明済み・査読通過] **一成分での反例を踏まえた構成。** §14.19 の第一段の 240 候補を保ち、
第二段の単独部分は $w_e=t b'_e$ とし、二つの担当 $i=0,1$ から
$$
        h=r_0+r_1+w_e(u_0+u_1),\qquad
        r_i,\ w_e r_i,\ u_i,\ w_e u_i
$$
の右の八候補を発行する。各要求だけなら $1,w_e$ の包で続けられる。
第一段の現状態 $x$ から第二段への引渡しは、今度は $t x_1x_2$ の一候補だけとする。
どの候補でも指定のない段の値は零である。全 249 候補、112 種別であり、
一件の発行値の大きさは通信と記憶の料金に入る。
次の名前が分かれば、第一段はその部門を、第二段はその担当を避けて定数で表せる。
初期の $x$ は零か単位なので引渡しでも零であり、初期に一日まで、以後は零である。
非零の初期変更ならどちらかの段で必ず一日を要する。

[紙上証明済み・査読通過] 先を知らないときは $b'=0$ として第一段の単位入力から始める。
§14.19 により 35 日以上を要する。実際にその期に選ぶ候補を、
同じ係数を変数列に掛けたものにできる。標準基底に掛けた出力で高い次数が現れたなら、
同じ係数のまま変数列に替えることでさらに一日進むからである。
変数列に掛けた出力では全三成分が同じ最高次数 $h_0\ge35$ を持つ。
そこで次の期に引渡しを選ぶ。整数の多項式環だから $t x_1x_2$ の最高次数は
$2h_0+1$ で、まだ $b'$ を含まないその次数の係数が非零である。
$b'$ の変数を戻してこの項を追い、第二段で異なる七要求を順に出す。
まだ使っていない $b'_e$ を含まない項には $w_e u_i$ は寄与できない。
どちらかの $r_i$ に非零の係数が残り、$w_e r_i$ を選ぶたび一日進む。
よって少なくとも $2h_0+8\ge78$ 日を要する。
§14.17 により 35 を強制するまで 630 回以内なので、計 638 回以内である。

[紙上証明済み・査読通過] さらに (14.7) のこの場合が偽なら、§14.11 と §14.19 の対角成分の取出しにより、
無期限の第一段で 36 以上が必要になり、第二段で少なくとも 80 日を要する。
上の全知の値はなお 1 だから、無期限の (14.20) に反する。
第二段の分担と引渡しを選ぶのは下界のためであり、上界は申請範囲の全ての Law に適用される。
この一系を採用することを申請の条件にはしていない。

[反証済み no-go] **停止時点を落とす場合。** ちょうど $N$ 期まで発行する履歴に限ると、
$B_N=0$ から全ての要求の第一手を半径零で処理できるとはいえない。
二段とも一成分の稼働型と一成分の終端型で、五要求は全て稼働型で受ける。
各一候補で、第一段は四要求で零を返して稼働型に戻り、残る一つは $t x$ を終端型に返す。
第二段は同じ型の遷移で常に零、補正も零とする。各試験の上限 1 を満たす。
二期以上続けば初期変更は最初に消える。一期で終わる履歴には単位から一日を要するものがある。
従って (14.19) の上界で一手を取り出すときには、停止までの列も試験に残している。

<details>
<summary>終了する型と、二つの下限を同時に満たす移行案の検査</summary>

[有限計算で支持された予想] 停止を含む場合と長さを固定する場合を 112 期まで比較する。移行は §14.22 の必要条件を整数で比較し、案件数または表数が 54 以下の全組を調べる。

```python
from itertools import product
from fractions import Fraction

# The effect of excluding terminal histories from exact-length histories.
# Requests 0,..,3 reset x to zero, 4 sends t x to a terminal type.
# -1 denotes zero, otherwise x=t^k.
def terminal():
    states={(x,0) for x in (-1,0)}
    prefix=0
    for N in range(1,113):
        finished=set()
        extendible=set()
        for x,cost in states:
            for e in range(5):
                if e==4:
                    terminal_output=-1 if x==-1 else x+1
                    finished.add((terminal_output,max(cost,terminal_output)))
                else:
                    extendible.add((-1,cost))
        maxR=max(c for x,c in finished|extendible)
        prefix=max(prefix,maxR)
        if N in (1,2,111):print('N, exact, including stops',N,maxR,prefix)
        assert prefix==1
        assert maxR==int(N==1)
        states=extendible


def mixed():
    alpha = Fraction(8191*8190,8192)
    # m is the number of U,V,C cases and p that of U,V,P cases.
    def allowed(m,p):
        return alpha**(1024-m-p) <= 2**(12672-m)
    first = min(((m+p,m+2*p,m,p) for p in range(55) for m in range(55-p)
                 if allowed(m,p)))
    second = min(((m+2*p,m+p,m,p) for p in range(28) for m in range(55-2*p)
                  if allowed(m,p)))
    print('min cases then tables, m, p',first)
    print('min tables then cases, m, p',second)
    assert first == (50,90,10,40)
    assert second == (54,54,54,0)
    assert [(m,p) for p in range(28) for m in range(55-2*p)
            if allowed(m,p)] == [(54,0)]


terminal()
mixed()
```

```text
N, exact, including stops 1 1 1
N, exact, including stops 2 0 1
N, exact, including stops 111 0 1
min cases then tables, m, p (50, 90, 10, 40)
min tables then cases, m, p (54, 54, 54, 0)
```

</details>

[有限計算で支持された予想] **査読での別計算。** 一成分の先読み、二成分の四要求、
七要求の縮小、三部門の重なる許可、表と日数の計算を別々に確かめた。
(14.19) と (14.20) の検算で列挙したのは、次の名前が先に分かるときの一手である。
三成分以上の因果的な上界を計算で示したとはしない。

<details>
<summary>次の候補が分かるときの二段の全入力と一成分の重み</summary>

[有限計算で支持された予想] 両段の次元をそろえ、二〜四成分で全要求・次の候補・初期変更を列挙する。出力の記号 $-1$ は変数列。下限と期数の表示は (14.19) の式の代入。末尾で一成分の式の自由係数に掛かる全ての単項式を調べる。

```python
from itertools import combinations, product
from math import comb


def trial(d, n):
    # States 0 or one of the d standard basis vectors in each of two stages.
    types = list(range(1, d+1))
    basis = [0] + types
    tests = list(combinations(range(n), d))
    steps = transfers = 0
    for e in range(n):
        owners = [I for I in tests if e in I]
        # Columns 1,...,d are constant. Column 0 is the variable vector.
        names = [(stage, I, a, b) for stage in (0,1) for I in owners
                 for a in basis for b in basis]
        names += [(2, None, l, 1) for l in types]
        for name in names:
            stage, owner, a, b = name
            # No knowledge of the other state is needed to choose the owner.
            I = next(J for J in owners if J != owner)
            # Each side contributes the constant vector x_a e_a.
            for x, y in product(basis, repeat=2):
                steps += 1
                # Store just the nonzero emissions. Value -1 is the variable column.
                packet = {}
                for j, z in enumerate([x, y]):
                    if z:
                        for col in basis:
                            packet[j, I, z, col] = col or -1
                        assert packet[j, I, z, z] == z
                for l in types:
                    square = int(x == l)**2
                    if square:
                        packet[2, None, l, 1] = square
                v = packet.get(name, 0)
                assert (-1 in packet.values()) == bool(x or y)
                if stage == 2:
                    transfers += 1
                    assert v == int(a == x)**2
                else:
                    assert v == 0
                assert v in basis
    C = comb(n, d)
    print(d, n, 'steps', steps, 'transfer tests', transfers, 'causal lower', 3*C,
          'gap lower', 3*C-1, 'periods', C*(C+1)+1)


for d, n in ((2,3), (2,5), (3,7), (4,9)):
    trial(d, n)

for n, w in [(2,(1,1)), (3,(1,2,4)), (4,(3,2,4,1))]:
    # p_i = X_i p_(i-1) - X_i^2 v_i. Expand the coefficients of each v_i
    # and verify that no admissible monomial can contribute to the target.
    p = {None:(0,)*n}
    for i,c in enumerate(w):
        def add(m, a):
            return m[:i]+(m[i]+a,)+m[i+1:]
        p = {j:add(m,c) for j,m in p.items()}
        p[i] = add((0,)*n,2*c)
        target = w[:i+1] + (0,)*(n-i-1)
        assert p[None] == target
        assert all(j is None or any(a>b for a,b in zip(m,target)) for j,m in p.items())
    print('D=1', w, 'minimum', sum(w))
```

```text
2 3 steps 1026 transfer tests 54 causal lower 9 gap lower 8 periods 13
2 5 steps 3330 transfer tests 90 causal lower 30 gap lower 29 periods 111
3 7 steps 54096 transfer tests 336 causal lower 105 gap lower 104 periods 1261
4 9 steps 630900 transfer tests 900 causal lower 378 gap lower 377 periods 16003
D=1 (1, 1) minimum 2
D=1 (1, 2, 4) minimum 7
D=1 (3, 2, 4, 1) minimum 10
```

</details>

<details>
<summary>七要求・249 候補の一手と移行費の別計算</summary>

[有限計算で支持された予想] 第一段と第二段の全ての初期変更と次の読み方 13,944 通り。木で必要な費用を分割で調べ、混在時の必要条件は整数で検査する。対数の表示は小数第六位まで。

```python
from itertools import combinations, product
from math import log2, comb

# 木の全ての割り当てを、外す個数の並べ替えで一つにまとめて下から計算。
def tree(D, n):
    cost = [1] * (D+1)
    for m in range(D+1, n+1):
        choices = {(0,) * (D+1)}
        for _ in range(m):
            choices = {tuple(sorted(p[:i]+(p[i]+1,)+p[i+1:]))
                       for p in choices for i in range(D+1)}
        cost.append(min(sum(cost[m-t] for t in p) for p in choices if min(p)))
    return cost

for D, n in [(2, 5), (3, 7)]:
    T = tree(D, n)[n]
    C = comb(n, D)
    print('n D first_lo first_hi second_lo second_hi turns',
          n, D, C, T, 2*C+n+1, 2*T+n+1, C*(C+1)//2+n+1)

# 六候補の例では第一段の c は一日の項だけなので係数一つで処理。
def size(x):
    n = 1
    while not -2**(8*n-1) <= x < 2**(8*n-1):
        n += 1
    return n

c = rows = packet = 0
h = (1, 0, 0, 0)
for i in range(638):
    c += (-1)**(i%7)
    candidates = [(h[0],0,0,0), (0,h[0],0,0),
                  h[1:]+(0,), (0,)+h[1:], (0,0,0,c*c), (0,0,c,0)]
    nonzero = [v for w in candidates for v in (1,c)+w if v]
    packet += 28 + sum(20+size(v) for v in nonzero)
    rows += len(nonzero)
    h = candidates[(5*i+4)%6]
    if i+1 in (1,104,638):
        print('epochs rows bytes 1024copies', i+1, rows, packet, 1024*packet)

# 通常枠で U,V,C へ移す件数。整数で比較。
q = 8192
n = 1024
A = (q-1)*(q-2)
log_alpha = log2(A/q)
bits = 12*1056
def safe(m, p):
    # m 件は U,V,C、p 件は U,V,P（独立承認の情報量下界を課さない）。
    return A**(n-m-p) <= q**(n-m-p) * 2**(bits-m)
assert not safe(53,0) and safe(54,0)
assert not safe(0,49) and safe(0,50)
assert all(not safe(m,p) for m in range(54) for p in range((53-m)//2+1))
print('log2 gamma <=', round(bits - n*log_alpha, 6))
print('53,54 residuals', [round((n-m)*log_alpha + m-bits, 6) for m in (53,54)])
remaining = [n]
while remaining[-1]:
    remaining.append(remaining[-1]*3//4)
def E(k):
    return 2*k+sum(min(v,k) for v in remaining[2::2])
x, y, z = 196, 207, 58
head = 26*(len(remaining)-1)
print('mix', n-(x+y+z), head+E(x+y+z)+13*x+14*y+z,
      head+E(n)+n+13*x+12*z, head+E(n)+n+12*y+13*z)

# §14.19 の第一段に、同じ遅れを持つ二つの送り先と二次の引渡し一つを足す。
# 第一段の 240 行、第二段の 8 行、引渡しの 1 行から 1 行を先に指定。
# 最初の入力は下段の零か三成分の単位変更、上段の零か一。
# 一期後の状態を零にでき、全出力は一日以内であることを全件検査。
# この一手ではゼロを None、単位を ()、日数と種別の積 t b_a を (a,) と表す。
def local_foreknowledge():
    groups = list(combinations(range(7),3))
    total = 0
    for e in range(7):
        depts = [i for i,g in enumerate(groups) if e in g]
        lower = [(1,j,a,b) for j in depts for a,b in product(range(4),repeat=2)]
        upper = [(2,j,a,b) for j in range(2) for a,b in product(range(2),repeat=2)]
        names = lower+upper+[(3,0,0,0)]
        assert len(names)==249
        for low, high in product(range(-1,3), [0,1]):
            x = [int(low==i) for i in range(3)]
            for read in names:
                chosen = next(j for j in depts if (1,j)!=read[:2])
                second = next(i for i in range(2) if (2,i)!=read[:2])
                outputs = {}
                # p = sum(v_ja u_ja)。a=low の標準基底だけ使う。
                back = [0]*3
                for label in lower:
                    _,j,a,b = label
                    if j==chosen and a==low:
                        if a==b: back[a] += 1
                        for i in range(3):
                            if i==b: outputs[label,i]=()
                            if b==3: outputs[label,i]=(3*j+i,)
                assert back==x
                # h = r_0+r_1 + t b'_e(u_0+u_1)。
                back = 0
                for label in upper:
                    _,i,a,b = label
                    if i==second and a==0 and high:
                        if a==b: back+=1
                        outputs[label,3] = (105+e,) if b else ()
                assert back==high
                if x[0]*x[1]:
                    outputs[(3,0,0,0),3]=(-1,)
                assert all(name!=read and len(key)<=1 for (name,_),key in outputs.items())
                if low>=0 or high:
                    assert any(len(key)==1 for key in outputs.values())
                total += 1
    print('one-step lookahead: requests, candidates, keys, checks',7,249,112,total)

local_foreknowledge()
# 引渡しの後、異なる b'_e を次々に一回ずつ使う。
# 追っている単項式にはまだ b'_e がない。対応する r_i のいずれかは必ず非零。
for m in [2,3,4,5,6,9]:
    for a,b in product(range(m),repeat=2):
        if (a+b)%m:
            assert a or b
```

```text
n D first_lo first_hi second_lo second_hi turns 5 2 10 13 26 32 61
n D first_lo first_hi second_lo second_hi turns 7 3 35 73 78 154 638
epochs rows bytes 1024copies 1 16 364 372736
epochs rows bytes 1024copies 104 1570 35926 36788224
epochs rows bytes 1024copies 638 9758 223894 229267456
log2 gamma <= -639.458934
53,54 residuals [3.486939, -8.512533]
mix 563 8187 8192 8186
one-step lookahead: requests, candidates, keys, checks 7 249 112 13944
```

</details>

<details>
<summary>係数の双対を使う検算と三部門の重なる許可</summary>

[有限計算で支持された予想] 二元体上で (14.2) の係数に対する制約を増やす。七要求での縮小と一色の配置、先読みする一成分の平方零商を併せて検査。三部門では符号行列 8 個、各部門に共通入力のある異なる二許可を置く 13,824 通り。二次モーメント、許可される直積、(12.2) と (12.3) の特定の重みを分数と整数で調べる。

```python
from itertools import combinations, product
from collections import Counter
from math import prod, comb
from fractions import Fraction

# Dual obstruction propagation over F_2. Work in coefficient-dual bases.
# If P annihilates W, then (W cap C_j)^perp consists of vectors
# whose contraction at j is in the contraction of P at j.
def bits(n):
    while n:
        t=n&-n
        yield t.bit_length()-1
        n-=t

def insert(rows,x):
    while x:
        j=(x&-x).bit_length()-1
        if j not in rows:
            rows[j]=x
            return True
        x^=rows[j]
    return False

def perp(n,equations):
    r={}
    for x in equations: insert(r,x)
    free=[i for i in range(n) if i not in r]
    cols={i:1<<i for i in free}
    for i in sorted(r, reverse=True):
        x=r[i]^(1<<i)
        for j in free:
            if (x&cols[j]).bit_count()%2:
                cols[j]|=1<<i
    return tuple(cols.values())

def dual(columns,stars,n):
    def contract(col,v):
        return sum(1<<j for j,m in enumerate(col) if (m&v).bit_count()%2)
    def extend(col,w):
        result=0
        for j in bits(w):
            result^=col[j]
        return result
    P={}
    rounds=[]
    while True:
        tests=[tuple(extend(col,w) for w in perp(len(col),(contract(col,v) for v in P.values()))) for col in columns]
        before=len(P)
        for star in stars:
            for row in perp(n,(test for j in star for test in tests[j])):
                insert(P,row)
        rounds.append(n-len(P))
        if len(P)==before:
            return n-len(P),list(map(len,tests)),rounds

def tensor(d,n,counts,duplicate=False):
    edges=list(combinations(range(n),d))
    if duplicate: edges.append(edges[0])
    s=len(edges)
    basis=tuple(x for x in product(range(d),repeat=s-1) if tuple(x.count(j) for j in range(d))==counts)
    rows={}
    def coeval(j,x):
        return sum(1<<rows.setdefault((a,x[:j]+(a,)+x[j:]),len(rows)) for a in range(d))
    cols=[tuple(coeval(j,x) for x in basis) for j in range(s)]
    stars=[[j for j,e in enumerate(edges) if i in e] for i in range(n)]
    return dual(cols,stars,len(rows))

def small_dual():
    for n,dup,expected in [(3,False,[0,2]),(4,False,[0,0,0]),(4,True,[0,0,0,12]),(5,False,[0,0,0,0,102])]:
        c=comb(n,2)-1+dup
        vals=[tensor(2,n,(c-i,i),dup) for i in range(1+c//2)]
        assert [x[0] for x in vals]==expected
        print('A dual',n,dup,expected,vals[-1][-1])
    assert tensor(3,4,(1,1,1))[0]==3
    print('A dual 3 4',tensor(3,4,(1,1,1)))

def reduced():
    d,n=3,7
    h=[1,2,4,7,0,0,0]
    stars=[set() for i in range(n)]
    free=0
    for I in combinations(range(n),d):
        v=next((x for x in range(1,8) if all((x&h[i]).bit_count()%2==0 for i in I)),None)
        if v is None:
            free+=1
            v=-free
        for i in I: stars[i].add(v)
    assert free==4
    labels=sorted(set().union(*stars))
    rows={(a,x):i for i,(a,x) in enumerate(product(range(d),product(range(d),repeat=free)))}
    cols=[]
    for l in labels:
        if l>0:
            cols.append([sum(1<<rows[a,x] for a in bits(l)) for x in product(range(d),repeat=free)])
        else:
            j=-1-l
            cols.append([sum(1<<rows[a,x[:j]+(a,)+x[j:]] for a in range(d)) for x in product(range(d),repeat=free-1)])
    stars=[[labels.index(l) for l in star] for star in stars]
    ans=dual(cols,stars,len(rows))
    print('A contracted',d,n,ans)
    assert ans[0]==114 and ans[1][:free]==[16]*4

def hall():
    # k=n-d+1. Hall is equivalent to |union T|>=d-1+|T| on all nonempty T subset slots.
    d,n=3,7
    edges=[sum(1<<i for i in I) for I in combinations(range(n),d)]
    counts=[0]*(n-d+2)
    def visit(start,j,subsets):
        counts[j]+=1
        if j==n-d+1:return
        for pos in range(start,len(edges)):
            grew=[(u|edges[pos],t+1) for u,t in subsets]
            if all(x.bit_count()>=d-1+t for x,t in grew):
                visit(pos+1,j+1,subsets+grew)
    visit(0,0,[(0,0)])
    assert counts[-1]==191436
    print('A one-color sparse families',counts)

def lookahead():
    # D=1, n=2,3, quotient by x_i^2. Bit position m=monomial support m.
    for n in (2,3):
        def mul(p,i):
            return sum(1<<(m | 1<<i) for m in bits(p) if not m&(1<<i))
        states={1}
        radii=[]
        for i in range(n):
            states={mul(p^mul(u,i),i) for p in states for u in range(1<<(1<<n))}
            assert states=={1<<((1<<(i+1))-1)}
            radii.append(max(m.bit_count() for p in states for m in bits(p)))
        print('A anticipatory D=1',n,radii,'departments per request',comb(n-1,0))
        assert radii[-1]==n
    for d in range(2,6):
        for n in range(d+1,13):assert comb(n-1,d-1)>1

def wall():
    a=[1,16,16,16,16]
    b=[2,25,25,25,25]
    R=lambda i,j: not i or not j or i==j
    P=lambda i,j: Fraction(1) if R(i,j) else Fraction(-1,20)
    mass=sum(Fraction(a[i]*b[j],sum(a)*sum(b)) for i,j in product(range(5),repeat=2) if R(i,j))
    fourth=sum(Fraction(a[i]*b[j]*a[k]*b[l],(sum(a)*sum(b))**2)*P(i,j)*P(k,j)*P(k,l)*P(i,l)
               for i,j,k,l in product(range(5),repeat=4))
    assert mass**2-4*fourth==Fraction(33,1221025)
    print('B fourth-moment barrier',mass,fourth,mass**2-4*fourth)

def trace():
    H=[x for x in product((-1,1),repeat=4) if x[0]*x[2]+x[1]*x[3]==0]
    n=len(H)
    assert n==8 and all(sum(h[i]*h[j] for h in H)==n*(i==j) for i,j in product(range(4), repeat=2))
    def tr(x,y,z):
        return sum(x[2*a+b]*y[2*b+c]*z[2*c+a] for a,b,c in product(range(2),repeat=3))
    T={(i,j,k):tr(H[i],H[j],H[k]) for i,j,k in product(range(n),repeat=3)}
    U={x for x,v in T.items() if v==4}
    fibers={tuple(i for i in range(n) if (i,j,k) in U) for j,k in product(range(n),repeat=2)}
    fam=sorted(fibers.union((i,) for i in range(n)))
    assert all(len(f)==2 for f in fibers)
    # All dictionaries of two distinct, overlapping permissions in each department.
    dictionaries=[(x,y) for x,y in combinations(fam,2) if set(x)&set(y)]
    box={abc:frozenset(product(*abc)) for abc in product(fam,repeat=3)}
    box={abc:B for abc,B in box.items() if B<=U}
    bmax=weighted=overlap=signed=0
    # Check (12.3) with sqrt(q_i)=(3,4)/5 (ordered), and (12.2) with uniform weights.
    for dims in product(dictionaries,repeat=3):
        entries={}
        total=0
        for signs in product(range(2), repeat=3):
            abc=tuple(a[i] for a,i in zip(dims,signs))
            if abc not in box:continue
            weight=prod(3+i for i in signs)
            total+=len(box[abc])
            for u in box[abc]:
                entries[u]=max(entries.get(u,0),weight)
        if total>len(entries):
            overlap+=1
            if any(T[t]<0 for t in product(*(set(x)|set(y) for x,y in dims))): signed+=1
        bmax=max(bmax,len(entries))
        weighted=max(weighted,sum(entries.values()))
    assert (16*bmax)**2<=n**6*8 and 16*weighted<=n**3*125
    print('B full-rank',Counter(T.values()),'fibers',len(fibers),'dictionaries',len(dictionaries)**3,
          'overlap',overlap,'negative',signed,'max cover',bmax,'max weighted',Fraction(16*weighted,125*n**3))

def fees():
    # Use exact arithmetic for the mixed adoption cut and reserved budget.
    q=8192
    alpha=Fraction((q-1)*(q-2),q)
    assert alpha**(1024-53)*2**53>2**12672>=alpha**(1024-54)*2**54
    ns=[1024]
    while ns[-1]:ns.append(ns[-1]*3//4)
    def cost(a):return sum(2+sum(i<=x for x in ns[2::2]) for i in range(1,a+1))
    a,b,c=196,207,58
    sizes=[(len(ns)-1)*26+cost(n)+z for n,z in [(461,13*a+14*b+c),(1024,1024+13*a+12*c),(1024,1024+12*b+13*c)]]
    assert sizes==[8187,8192,8186]
    print('B mixed 53 rejected 54 not rejected',sizes)
    # Values of the tree by selecting sets of omitted points rather than partitions of n.
    for d,n in [(2,4),(2,5),(2,6),(3,7)]:
        table={j:1 for j in range(d+1)}
        for j in range(d+1,n+1):
            best=10**9
            for assign in product(range(d+1),repeat=j):
                hist=Counter(assign)
                if len(hist)==d+1:best=min(best,sum(table[j-v] for v in hist.values()))
            table[j]=best
        s=comb(n,d)
        print('A tree',d,n,s,table[n],2*s+n+1,2*table[n]+n+1)

if __name__=='__main__':
    lookahead()
    small_dual()
    reduced()
    hall()
    wall()
    trace()
    fees()
```

```text
A anticipatory D=1 2 [1, 2] departments per request 1
A anticipatory D=1 3 [1, 2, 3] departments per request 1
A dual 3 False [0, 2] [2, 2]
A dual 4 False [0, 0, 0] [12, 6, 0, 0]
A dual 4 True [0, 0, 0, 12] [33, 25, 15, 12, 12]
A dual 5 False [0, 0, 0, 0, 102] [212, 122, 102, 102]
A dual 3 4 (3, [1, 1, 1, 1], [3, 3])
A contracted 3 7 (114, [16, 16, 16, 16, 26, 26, 26, 26, 26, 26], [147, 123, 114, 114])
A one-color sparse families [1, 35, 595, 6405, 46200, 191436]
B fourth-moment barrier 61/221 23248/1221025 33/1221025
B full-rank Counter({0: 256, -4: 128, 4: 128}) fibers 8 dictionaries 13824 overlap 896 negative 896 max cover 4 max weighted 13/250
B mixed 53 rejected 54 not rejected [8187, 8192, 8186]
A tree 2 4 6 7 17 19
A tree 2 5 10 13 26 32
A tree 2 6 15 21 37 49
A tree 3 7 35 73 78 154
```

</details>

<details>
<summary>整数の双対を使う消去と先読みを許す場合</summary>

[有限計算で支持された予想] 四要求で単元だけを使って消去し、自由な多項式を一成分で二〜五要求、法 2, 3, 4, 6, 9 で扱う。日数別の密な係数列による転送量の計算、零の上限の試験で五点を覆う最小個数の検査を併記。

```python
from itertools import combinations, product
from collections import defaultdict

# Integral dual test. Each echelon step is by an integral unit.
# A dual vector is a row indexed by (input colors, output).
def independent(rows):
    used={}
    for z in rows:
        z=dict(z)
        for j,row in used.items():
            if j in z:
                multiple=z[j]
                for k,l in row.items():
                    z[k]=z.get(k,0)-l*multiple
                    if z[k]==0:
                        del z[k]
        if z:
            pivot=min(k for k in z if abs(z[k])==1)
            used[pivot]={k:v*z[pivot] for k,v in z.items()}
    return used

def annihilator(dim,rows):
    # Solve by substitution in reverse creation order.
    rr=independent(rows)
    for i in range(dim):
        if i not in rr:
            x={i:1}
            for j,R in reversed(rr.items()):
                val=-sum(x.get(k,0)*c for k,c in R.items())
                if val:x[j]=val
            yield x

def check_K4():
    edges=list(combinations(range(4),2))
    cs=[]
    for j in range(6):
        cs.append([(v,v|(1<<j)|64) for v in range(64) if not v>>j&1])
    stars=[[j for j,e in enumerate(edges) if i in e] for i in range(4)]
    dual=[]
    rounds=[]
    for n in range(5):
        # u in W cap C_j is a copy along j of t with sum_a dual(t,j=a,o=a)=0.
        bases=[]
        for cells in cs:
            rows=({i:v.get(a,0)+v.get(b,0) for i,(a,b) in enumerate(cells)
                   if v.get(a,0)+v.get(b,0)} for v in dual)
            bases.append([{k:t for i,t in T.items() for k in cells[i]} for T in annihilator(32,rows)])
        dual=list(independent((v for star in stars for v in
                 annihilator(128,(b for j in star for b in bases[j])))).values())
        rounds.append(128-len(dual))
        if len(dual)==128:break
    print('Integral dual K4',rounds)
    assert rounds==[28,12,0]

def lookahead_poly(n,k):
    # Direct check in the free ring forced degree n, allowing arbitrary u_i.
    # Keep monomials of degree <=n, cap never affects this projection.
    # At n=3 this exact formula is cheaper than iterating all k^20 controls.
    monomials=[m for m in product(range(n+1),repeat=n) if sum(m)<=n]
    key=(1,)*n
    def shift(m,i):
        return m[:i]+(m[i]+1,)+m[i+1:]
    # Track coefficients of (1, symbolic control at stage i, monomial m).
    def times(p,i):
        return {shift(m,i):x for m,x in p.items() if sum(m)<n}
    p={(0,)*n:{'constant':1}}
    for i in range(n):
        # If u denotes the coefficient of variable column, u0 = p - x_i u,
        # p(next) = x_i u0. Substituting every possible u symbolically.
        p=times(p,i)
        for m in monomials:
            if sum(m)<=n-2:
                p.setdefault(shift(shift(m,i),i),{})[i,m]=-1%k
    assert p[key]=={'constant':1}
    return p[key]

def transfer():
    # Each polynomial encoded as a dense tuple of four coefficients.
    # With the prescribed input b=1, the linear column is a count times t.
    m=0
    history=(1,0,0,0)
    nb=nrows=0
    for i in range(638):
        m+=1 if (i%7)%2==0 else -1
        a,b,c,d=history
        ys=[(a,0,0,0),(0,a,0,0),(b,c,d,0),(0,b,c,d),(0,0,0,m*m),(0,0,m,0)]
        payload=[1]*6+[m]*6+[q for Y in ys for q in Y]
        payload=[q for q in payload if q]
        nrows+=len(payload)
        def nbyte(x):
            for k in range(1,12):
                if -2**(8*k-1)<=x<2**(8*k-1):return k
        nb+=28+20*len(payload)+sum(map(nbyte,payload))
        history=ys[(5*i+4)%6]
        if i+1 in [1,104,638]:
            print('Two-layer run',i+1,nrows,nb,nb*1024)
        if i==103:assert (nrows,nb)==(1570,35926)

if __name__=='__main__':
    check_K4()
    for n in [2,3,4,5]:
        for k in (2,3,4,6,9):
            assert lookahead_poly(n,k)=={'constant':1}
        print('Free anticipatory',n,'leading 1')
    transfer()
if __name__=='__main__':
    edges=list(combinations(range(5),2))
    # D=2 n=5 is the smallest multi-component case n>=2D+1.
    # Cost-free tests force every unit response into the scalar span of units.
    covers=[F for F in combinations(edges,3) if set().union(*F)==set(range(5))]
    assert not any(set().union(*F)==set(range(5)) for F in combinations(edges,2))
    print('Zero-cost covers at n=5',len(covers),covers[0],'H=0, C=',len(edges)-3)
```

```text
Integral dual K4 [28, 12, 0]
Free anticipatory 2 leading 1
Free anticipatory 3 leading 1
Free anticipatory 4 leading 1
Free anticipatory 5 leading 1
Two-layer run 1 16 364 372736
Two-layer run 104 1570 35926 36788224
Two-layer run 638 9758 223894 229267456
Zero-cost covers at n=5 30 ((0, 1), (0, 2), (3, 4)) H=0, C= 7
```

</details>

<a id="round-twelve"></a>
### 14.27　第 12 回の判定

[開予想] **二つの予想を確定する。** 第 10 回の (12.1) 第三説と第 12 回の (14.7) を、
H2 の直交する二成分として採る。両方とも一般形の証明が残る。
§14.22 の切り分けを満たす同一の移管で、(14.20) の 77 日は二つの最悪半径の差、
113 単位は二段それぞれの担当範囲の合計、1,056 バイトは一部門の承認情報の上限である。
一つの数値に換算せず、それぞれの保証を同時に課した。

[開予想] **予想の系譜。** 同時に通る変更の集合だけでは、発行後に誰が何を選ぶかを落とす。
第 7–8 回で観測の順と応答の位置を分け、第 9 回で非可換移動の記録量と承認の下界を得た。
第 10 回は一つの許可の大きさ → 三重積 → 記録ごとの許可の再利用と三つの共有添字。
第 11–12 回は各方向の試験 → 同じ応答で守れる試験 → 同じ局所補正からの再分解。
これがそれぞれ (12.1) の第三説と (14.7) に至った。主張の強さを決めるのは
いずれも**後で変えられない選択を、許される全ての組で共有すること**である。

[反証済み no-go] **対立する説明。** B は最大直積が五値の加法で、任意の三重積が二値の例で破れた。
A は二成分四要求で担当移動が 6、真の値は 7。五要求では木が 13、真の値は 10。
段の費用の大きい方だけ取る説の 21 も、二乗を通すと実際に 26 まで必要である。
H1 の一つの性能から他方を復元する説明と、両者の改善は必ず相反するという強い H3 を採らない。
より一般の共通構造や、個別の費用間の下界関係が存在し得ることは残る。

[開予想] **7 条件の照合。** 直交する各成分を別々に調べ、同じ出荷で片方の条件だけを変えた。

| 条件 | A　有界波及 | B　並列統合 |
| --- | --- | --- |
| 1　多世界 | §§14.6–11, 14.17, 14.21, 14.23–26。独立の係数消去、一般の合流、冪零、積、読取り順。七要求の縮小は必要条件まで | §§12.3–5, 12.10–14, 14.26。符号、非一様分布、重複、整数式、非可換合成 |
| 2　鋭さ | §14.24。試験欠落、零の上限、先読み、同じ段への帰還、合流順を個別に変更 | §§12.13–14。許可全体での値と二次モーメントの条件を外すと破れる。整数例は非退化を示す |
| 3　証明の壁 | §§14.8–13。二成分の全解。木では葉の重複が不可避、単純な割当ては超平面への制限に反する | §§12.4–5, 12.10–12。階数一と位相の部分証明。エントロピーの数値だけでは足りず、一部門を消す強化も失敗 |
| 4　新規性・統一 | (14.2) が担当と木の両方のずれを測る。体上で任意の戦略から同じ空間を回収 | (12.3) が重なる許可と入力ごとの選択を同時に扱う。既知の道具と調査範囲は §§12.15, 14.25 |
| 5　波及 | n1029 の先読みの費用。(14.19) と (14.20) の無期限の等式から逆向きも通る | n1033 X1 の全奇数長。許可の重なりを残したまま (12.6) から共同率を決定 |
| 6　工学 | §14.19。合格した集計器を通常の担当範囲で一律に受けられるか | §§12.9, 14.22。同じ配布枠で、現在の三つの発行単位を維持できるか |
| 7　三査読 | 中心・部分とも通過 | 中心・部分とも通過 |

[開予想] **目標固有の照合。**

| G-144 §5 | 対応する実体 |
| --- | --- |
| 1　一般性 | §14.25 の Atom、Law、実現、変更、観測、抽象化。三値以上の候補を個別に扱い、閉路・非単調な許可・段をまたぐ多項式の積・整数係数を残す |
| 2　二設定 | §§14.22, 14.26, 12.6。移管が同じまま集計器だけ、全ての移管後の応答が同じまま分担だけを変えた。既存の因果的な半径と独立承認の記録量に直接帰結する。C と A13 は数えない |
| 3①　交換・統合 | §§14.18–22。局所の生成元と発行先の等式、42 試験と一括の許可を照合する。移管先ごとの読取りを先に固定せず、確定後の各変更で全接続を再検査せずに済む |
| 3②　中間抽象 | §§12.7–9, 14.22。同じ公開変換、$\Delta E=0$ で修復に二表要る部門内の表現変更と、一表で済む二案を比較。後二案のどちらを使えるかを B、必要な集計範囲を A が決める |
| 第 5・6 問 | ここでの $\tau$ は入口の振り直し一件の最小横断数。表の組の変換は同じ公開値を保つ。大域近似率や一般の持ち上げの存在は別問題 |
| 第 8 問 | §§11.12–16, 12.8。二版を保持し、同じ版での読取りと旧版へ戻す費用を課す。多世代の最適な退路には広げていない |
| G-143 | §29.2 の列の延長と、発行後の全選択で閉じる今回の条件を比較した。§35.7 の桁損失は、ここで数えた発行情報量や半径からは決定していない |

[開予想] **独立査読。** 構築時の検討履歴を共有せず、同じ二予想の組と部分結果を分けて検査した。
初回は厳密性と新規性の両者が一成分の先読み (§14.24) に重大な指摘を出した。
再査読第一巡では、§14.26 の終端型に対する第一手の取り出しに厳密性の指摘が残った。
途中で停止する全履歴と、非零開始で履歴ごとに比べる範囲を明記した。
工学では復元した行の日数の数え方と、異なる分担を混ぜるときの案件数と管理表数を分けた。
第二巡での最終判定は次の通りである。

| 査読 | 中心予想 H2 の対 | 部分結果 |
| --- | --- | --- |
| 厳密性・反証 | No major findings。二種類ずつの証明の失敗と本命を区別 | No major findings。整数での双対消去、最高次数の係数、一手での停止、逆向きの量化を確認 |
| 新規性・波及 | No major findings。A の量的な前進と B の共同率を認める。一般分類と文献上の優先性は留保 | No major findings。全知と因果の最悪値の差、非零開始での比較、位置と候補の保持を確認 |
| 工学 | No major findings。二つの一律保証が独立の採否に効く。実行時間・総額には及ばない | No major findings。249 候補の一手、50 案件なら少なくとも 90 枚、54 枚なら累積三表を使えないことを確認 |

[開予想] **引継ぎ。** 残すのは (14.11) の整数係数での一系、(14.19)–(14.20) の因果性の費用、
(12.3) の最大の評価である。退けたのは一つの対応表や担当の移動だけで
全ての選択の整合を表す説明である。次に証明を試すなら、三成分七要求で
全 35 欄を一度ずつ使うとき、(14.13) を全ての点で同時に保つ (14.2) の
整数係数の生成元と分解があるか。B では符号の相殺が残るまま、重なる許可の
どれで最大を取るかが入力ごとに変わる (12.3) が残る。

<a id="old-evidence"></a>
## 付録

[反証済み no-go] [第 1〜6 回の仮説・反例・紙上の導出・有限検算と判定の訂正](evidence/G-144-cycles-01-06.md)。
旧 (7.1) と (7.20) の同値性だけで二領域に波及するとした判定を撤回した。

<a id="word-window"></a>
## 15　一日に何を持ち越せるか

### 15.1　申請ごとの計算に戻る（第 13 回）

[開予想] **残す結果。** A の局所試験と有界性の同値、(14.11) の帰着、(14.20) の因果性の費用への含意、
B の (12.1) 第三説と X1 への含意を残す。二予想はいずれも未証明である。

[反証済み no-go] **退けた説明。** §14.19 の 35 日には第一段の作業種別だけでも
$\binom{140}{35}$ 個の内訳が入り得る。これらが全て必要だという下界はない。
圧縮できる保証も、$3^{36}$ 個の座標を持つ空間での整数の分解を実用時間で構成する保証もない。
従量費を別に記すだけでは 113 単位での配備にはならない。§14.22 の二つの性能の区別は残るが、
この出荷例で A に関する実行可能な配備を認定した部分は撤回する。

[開予想] **次に判別する一問。** 日ごとの値を実際に持てる長さの語に固定し、
各申請で使える領域と一手の計算量を先に決めても、局所試験だけによる**一律の採用保証**と、
実行できる系で必要になる日数の間に、未知の法則が残るか。

| 既存の問い | 一致する観測と既知の範囲 | 観測が落とす選択 |
| --- | --- | --- |
| A　n1029 の (19) と (101) | §14.17 の一系では、同じ試験に通っても発行順で 1 と 0 | 次の入力・読取りが判明する前に、全候補にどの位置の値を残すか |
| B　n1033 の X1 | 同じ振り直し一件に一表。§12.9 の直結に振替表を足す案と $U,V,C$ の案 | 承認後の各部門が、元の表の選択を独立に続けられるか |
| C　n1027 の中間抽象 | 同じ公開要求を保つ。部門内の表現変更と共有の振替表はともに $\Delta E=0$ | 実際に隣の読取りへ作用できるか。振り直すのに二表と一表。一般の存在条件は未解決 |

[開予想] どの候補にも同じ補正を再利用できるためには、何をまだ別々に読み出せるかを保つ必要がある。
A で遅れの内訳を別々に読める系と、同じ日に行き着く補正を足し合わせる系は、
一手の移動量だけを見れば同じである。後者では遅れが重なると、ある桁未満の差が失われる場合もある。
B で重なる許可を一つと数えると誤ったのと同じく、どの後続で再利用できるかを記録する。

### 15.2　位置ごとの係数を残す三説（検算前）

[開予想] **条件。** §13.2 と (13.7) の発行を使う。まず位置は $S=k[t]$ の次数とする。
$k$ は非零可換 Artin 局所環、極大イデアル $\mathfrak m$ の冪が初めて零になる指数を $h$ とする。
体では $h=1$、$w$ ビットの加減乗算を下位 $w$ ビットで読む場合は $h=w$ である。
全ての $D$ 要求の無期限の試験で正の上限 $c$ を共通に課す。要求が少なければ全体で試す。
まず $c=1$。単位変更を含む各試験の応答空間は、全型を合わせ $V=k^D$ として
$$
                    V+tU_I,\qquad U_I\subseteq V
$$
と書ける。定数項を引けるからである。今ある差に使う係数と、
その係数で同じ試験から今後発行する全ての値を結ぶ。

[開予想] 一つの型で、要求 $e$ ごとに $I\ni e$ のどれか、または複数を使う。
$B_I$ を $V+tU_I$ の生成列（標準基底を含む）とし、(14.5) と同じく
$$
         x=\sum_{I\ni e,a} b_{Ia}u_{Ia},\qquad
         y_{Iab}=b_{Ib}u_{Ia}\quad(b_{Ia},b_{Ib}\in B_I) .                    \tag{15.1}
$$
これを調べる。$u_{Ia}$ は多項式。一度選んだ係数をどの列へも使う。
各 $I$ の試験は $B_I$ の包のままで通る。この系に対する上限が全ての申請に移るか、
実際に小さな代替の発行規則でも同じ下限が出るかを分ける。

[開予想] 全要求数と全規則を動かした場合の最悪半径を $F_D(k,c)$ と書く。
候補は次の三つである。各説は上限とそれを使い切る系の双方を予測する。

1. 位置が一軸なら全ての係数を同じように合わせられる。$F_D(k,1)=1$。
2. 消えずに済む桁が一つでもあれば各日一つずつ使い切れる。$F_D(k,1)=h$。
3. 同じ種類の補正を使うと同じ位置に戻せる。新たな一日には**異なる係数のイデアル**が要る。
   イデアルが一列に並ぶとき、$F_D(k,1)$ は
   $b(h)=\max\{r\ge1:r(r-1)/2<h\}$。一般には一成分での最悪値が全次元の上限になる。

| 同じ試験での判別入力 | 1 | 2 | 3 | 調べること |
| --- | --- | --- | --- | --- |
| 法 8、一成分、$U_I=(1),(2),(4)$ | 1 | 上限 3 | 上限 2 | (15.1) の必要値と全イデアル族での最大。2 日なら一日説が失敗し、全族で 2 以下なら二番も失敗 |
| 法 8、二成分、三〜五要求、各対の $U_I$ を独立に変える | 1 | 上限 3 | 上限 2 | 一つでも 3 日を要せば、係数のイデアルだけでは足りない |
| 二元体の $a^2=b^2=0$、$ab\ne0$。一成分で $(1),(a),(b)$ | 1 | 上限 3 | 一成分を別に計測 | $h=3$ のまま、比較できないイデアルで日数が伸びるか |

[開予想] **独立の入力と格上げ。** 体上で $c>1$ も調べる。
同程度の移動を合わせる場合と、一つだけ短い移動を混ぜる場合では、
最大値 $c$ だけでよいという予測と、次数の隙間を埋めるため $2c-1$ を要するという予測が分かれる。
一成分で $B_I=\{1,t^5\},\{1,t^4\}$ を使い、別に二成分の非対角の列も調べる。
整数係数、複数の移動、低い段の値を掛ける後続、次の読取りの有無でも条件を外して比較する。

### 15.3　同じ遅れの中での違い（反例と次の検算前の比較）

[反証済み no-go] **二成分での反例。** $k=\mathbb Z/8$、$V=k^2$。
$A=2V,\ B=k\oplus 2k,\ C=2B$ とする。(15.1) の各対へ
$$
             (U_{12},U_{13},U_{14},U_{23},U_{24},U_{34})
                          =(A,B,B,C,V,B)
$$
を入れる。一成分では全てのイデアルを使っても 2 日で足りるが、この例は 3 日を要する。

[反証済み no-go] **再現。** 半径 $r$ を固定し、あと何期もつかを次数別に測る。
最初は次数 $0,\ldots,r$ ごとに $X_j=V$、他の次数は零とする。
$I$ のどの発行先も使えるよう、$u_{Ia}$ の $j$ 次の係数を
$$
       P_{I,j}=\{a\in k:aV\subseteq X_j,\ a U_I\subseteq X_{j+1}\}
$$
から取る。$j<0$ の $P_{I,j}$ は零である。一期延ばすには同時に
$$
       X'_j=\bigcap_e \sum_{I\ni e}\left(P_{I,j}V+P_{I,j-1}U_I\right)
                                                                            \tag{15.2}
$$
に替える。一つの発行先には一つの係数と一つの列しか使わないので、次数を一つずつ処理できる。
どの候補も後続として採用される可能性があり、逆に個々の候補から先は別々に続けられる。
従ってこの計算は相殺、分岐、履歴を許した最小値を与える。
降下が止まれば同じ分解を繰り返せる。$X_0$ が $V$ より小さくなればある標準基底で失敗する。

[反証済み no-go] $r=2$ では $(X_1,X_2)$ が
$(V,V),(V,B),(V,A),(V,C),(B,C),(A,4V)$ の順になり、次の要求 4 で定数全体を保てなくなる。
$r=3$ では $(V,V,A,4V)$ を次数 0 から順に置けばよい。要求 1–3 では $A,C$ のいずれかを
使い定数の列で表し、要求 4 では $V$ を使い正次数分を $t$ 倍の列から出せる。
§15.2 の一成分との違いは、第 1 座標に使える係数が、
**同時発行される第 2 座標の行先**によっても制限されることにある。

<details>
<summary>法 8 の反例と、三要求での全部分加群</summary>

[有限計算で支持された予想] 整数の組を直接列挙し、同じ種類の対を置換でまとめる。三要求では辺の任意の置換が頂点の置換から来る。法 8 の 9,139 通りには 3 日を要するものがなく、要求数について (15.1) で最小となる。

```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter

def check(q):
    V=frozenset(product(range(q), repeat=2))
    zero=frozenset({(0,0)})
    @lru_cache(None)
    def plus(x,y):
        if x<=y:return y
        if y<=x:return x
        return frozenset(((i+k)%q,(j+l)%q) for i,j in x for k,l in y)
    @lru_cache(None)
    def mult(x,c):
        return frozenset((i*c%q,j*c%q) for i,j in x)
    @lru_cache(None)
    def row(u,x,y):
        # All coefficients of one copy of the standard and delayed columns.
        a=b=zero
        for c in range(q):
            v,w=mult(V,c),mult(u,c)
            if v<=x and w<=y:
                a=plus(a,v)
                b=plus(b,w)
        return a,b
    @lru_cache(None)
    def admissible(u,prev,x,nxt):
        return plus(row(u,x,nxt)[0],row(u,prev,x)[1])
    def run(n,d,r,trace=False):
        ed=list(combinations(range(n),2))
        W=[V]*(r+1)
        while True:
            if trace:print([len(w) for w in W])
            if W[0]!=V:return False
            A=[zero]+W+[zero]
            fresh=[]
            for j in range(1,r+2):
                ok=V
                for e in range(n):
                    s=zero
                    for I,u in zip(ed,d):
                        if e in I:s=plus(s,admissible(u,*A[j-1:j+2]))
                    ok=ok & s
                fresh.append(ok)
            if fresh==W:return True
            W=fresh
    # Generate the additive subgroups by closure under adding one element.
    lines={frozenset((a*x%q,a*y%q) for a in range(q)) for x,y in V}
    modules={zero}
    while True:
        new={plus(l,m) for l in lines for m in modules}
        if new==modules:break
        modules=new
    count=Counter()
    for d in combinations_with_replacement(modules,3):
        count[next(r for r in range(4) if run(3,d,r))]+=1
    print('modulus, modules, triangles',q,len(modules),sorted(count.items()))
    B=frozenset((i,j) for i,j in V if j%2==0)
    A=mult(V,2)
    C=mult(B,2)
    data=(A,B,B,C,V,B)
    for r in range(4):
        print('four',q,r,run(4,data,r,q==8 and r in (2,3)))
for modulus in (2,4,8):
    check(modulus)
```

```text
modulus, modules, triangles 2 5 [(0, 5), (1, 30)]
four 2 0 False
four 2 1 True
four 2 2 True
four 2 3 True
modulus, modules, triangles 4 15 [(0, 15), (1, 521), (2, 144)]
four 4 0 False
four 4 1 False
four 4 2 True
four 4 3 True
modulus, modules, triangles 8 37 [(0, 37), (1, 6174), (2, 2928)]
four 8 0 False
four 8 1 False
[64, 64, 64]
[64, 64, 32]
[64, 64, 16]
[64, 64, 8]
[64, 32, 8]
[64, 16, 4]
[16, 16, 4]
four 8 2 False
[64, 64, 64, 64]
[64, 64, 64, 32]
[64, 64, 64, 16]
[64, 64, 64, 8]
[64, 64, 32, 8]
[64, 64, 16, 4]
four 8 3 True
```

</details>

[開予想] **この反例に使わなかった判別。** 係数のイデアルが一列に並ぶ場合にも、
一回の遅れに要する桁の損失は座標の数だけ同じ値を繰り返せるのか。
積の効果が一つずつ増える一成分と、同じ減り方を二度使った法 8 の二成分をともに含める。
$h$ を固定して別の要求数で調べ、次の三候補を競わせる。いずれも $F_D(k,1)$ の上限での等号を予測する。

1. 二成分以上なら任意の $h$ で $h$ 日を使い切れる。
2. 一つの損失を $D$ 回まで使えるとし、
   $b_D(h)=\max\{r:\sum_{i=1}^{r-1}\lceil i/D\rceil<h\}$。
3. 二成分で同じ損失を二度使えたのは最初の一桁だけで、
   その後は一成分と同じく損失が増える。二成分で損失列は $1,1,2,3,4,\ldots$。

| 判別入力（$D=2$） | 第一説 | 第二説 | 第三説 |
| --- | --- | --- | --- |
| 法 16 | 4 | 3 | 3 |
| 法 128 | 7 | 5 | 4 |
| 8 ビット語 | 8 | 5 | 5 |

[開予想] 一つの具体的な列で上限を超えればその説は失敗。
小さい要求数を試して上限に届かないだけでは失敗としない。
全要求数を一つの有限検査へ戻せるかを、対角の例と、座標ごとのイデアルの和に分かれない例で調べる。
特に係数の損失を測るため、(15.2) の一段でどの入力が初めて消えるかを、
消える成分への制限を外向きの候補からたどる方法でも検査する。

### 15.4　どの試験の係数を使い回せるか

[開予想] **(15.1) での上限を移す。** $c=1$ で (15.2) が $X_0=V$ を保ったまま止まったとする。
各 $I$ には、もとの試験で一手延ばせる状態のうち無期限に保てるものの $k$ 線形包
$W_I=V+tU_I$ を使う。型が複数なら型ごとの直和。列は一つの型に属するように取れる。
各 $X_j$ も型の直和である。$t^j a$ 倍した $B_I$ の列には
同じ $t^j a$ 倍を施した局所応答を使う。$a\in P_{I,j}$ ならそれが発行する全候補も
$\sum t^j X_j$ に入る。任意の入力を (15.2) の当該要求の和に分解し、
必要な型への射影を取って応答を足せばよい。
逆に (15.1) は標準基底の列で入力等式を消去でき、(13.7) の形になる。
従ってこの最大値を測れば全規則に共通する最良上限が分かる。
この段階では候補数を動かしている。配備で実際に必要な数は別に検査する。

[開予想] **係数を比べられるとき。** 以後しばらく $\mathfrak m=(\pi)$、
イデアルが $\pi^i k$（$0\le i\le h$）となる環を使う。
体の場合は $\pi=0$ でよい。$T(j)=j(j-1)/2$ と置く。一成分について
$$
             F_1(k,1)=\min\{r\ge1:T(r+1)\ge h\}.                        \tag{15.3}
$$
実際 $X_j=\pi^{T(j)}k$ で足りる。$U_I=\pi^d k$ があれば、
$j\ge1$ で $d\le j-1$ のときは前の次数から遅れた列で生成でき、
$d\ge j$ のときはその次数の定数の列で生成できる。定数項からは $X_1=k$ を使う。
逆に全イデアルを一つずつ要求する。$X_j=\pi^{a_j} k$ とすれば $a_0=a_1=0$、
$a_j<h$ のとき $d=\max(0,a_j-a_{j-1}+1)$ の要求で遅れた列が届かず、
$a_{j+1}\le a_j+d$ となる。よって初めて $h$ に達するまで
$a_{j+1}-a_j\le j$。非零項の数え方が一致する。

[反証済み no-go] §15.2 の第一説は法 8 の一成分、第二説も同じ一成分で破れた。
第三説の全次元への延長は §15.3 で破れた。さらに各対の遅れを一本だけにしても破れる。
頂点を $0,1,2,3$ として順に $01,02,03,12,13,23$ で
$e_2,e_1,e_2,\pi e_1,e_2,\pi e_2$ を使う。
$h=3$、半径 2 なら $P_{I,2}U_I=0$ より全て $P_{I,2}\subseteq(\pi)$。
頂点 1、2 でそれぞれ第 1、2 成分を見れば $X_2\subseteq\pi V$。
さらに頂点 3 で $X_2$ の第 1 成分は $(\pi^2)$ 以下である。
頂点 1 では $P_{I,1}\subseteq(\pi)$ となり、$X_1$ の第 1 成分も $(\pi)$ 以下である。
すると全辺で $P_{I,1}\subseteq(\pi)$。同様に第 2 成分も $(\pi)$ 以下になり、
頂点 0 で $X_0=V$ に反する。

<a id="rank-two-delay"></a>
### 15.5　二成分では最初の一桁だけを二度使える

[開予想] **§15.3 の三説の判別。** 二成分では次の等号を示せる。
$$
        F_2(k,1)=\min\{r\ge1: T(r)+1\ge h\}.                           \tag{15.4}
$$
法 16 では 3、法 128 では 4、8 ビット語では 5。順に第一説、第二説が消え、第三説が残る。

[開予想] **上限の証明。** $U\subseteq V=k^2$ は
$U=\pi^a(k v+\pi^l V)$、$0\le a\le a+l\le h$ と書ける。
非零なら最小の桁 $a$ を持つ列を一つ取り、$\pi^a$ を除いた原始列 $v$ を基底に延ばし、
他の列から第一成分を消せばよい。零のときは $a=h,l=0$。
$v$ の向きは $\pi^l$ を法とする単数倍までの情報を持つ。
最初の $d$ 桁の向きとは $d\le l$ に対する $k v+\pi^d V$ のこととする。
各要求 $e$ から出る全辺に共通する最長の向きを $L_e$ とする（長さは $|L_e|$）。
どの二要求も一辺を共有するから、二つの $L_e$ は短い方の長さまで一致する。
全てを延ばす原始列 $v_*$ を固定し、$P_d=k v_*+\pi^d V$ と置く。
「一致」は所定の長さまで情報を持つことも要求する。

[開予想] 各 $e$ での $a$ の最大を $p_e$ とする。
$p_e=0$ の要求での $|L_e|$ の最大を $b_0$ とする（なければ 0）。
$b\ge b_0$ とする。$d\le b$ までの向きが $v_*$ と一致し、かつ $a\le b-d$ である辺が
各要求に一つずつあるような最大の $d$ を $d_b$ とする。
正の $d$ がなければ 0。$d$ は $\max_e |L_e|$ 以下に限る。
$$
      A_b=b-d_b,\qquad N_b=\pi^{A_b}P_{d_b}.
$$
$b_0$ を与える要求との共通辺により $d_{b_0}=b_0$、各要求は $N_{b_0}$ 内の辺を持つ。
$b_0=0$ なら $N_0=V$ で同じ。$d_{b+1}-d_b$ は 0 または 1 である。
長さを一つ減らせば前の $b$ で同じ条件が通るためである。

[開予想] 各要求について、$N_b$ に入るように各辺の $U$ を個別にスカラー倍して張る和を $M$ とする。
次の二点が鍵である。

- $M+\pi^b V=N_b$。$d_b>0$ なら一致する辺で先頭を作れ、$d_b=0$ なら直ちに成り立つ。
- $M\ne N_b$ なら $p_e\ge1$、かつ **ある辺がそのまま $N_{b+1}$ に入る**。

[開予想] 二点目を示す。$M\ne N_b$ なら $b<h$ である。
まず $a>A_b$ の辺があれば、その $U$ が $N_{b+1}$ に入る。
実際、基底を $v_*$ とその補で取る。第一成分は既に $\pi^{A_b+1}$ の倍数である。
第二成分に桁 $b$ 以下のものがあれば、この辺を必要なだけ $\pi$ 倍して第二成分の最小の桁を
$b$ にできる。$d_b>0$ なら先頭の列を引いて第二成分の桁 $b$ を残せる。
$d_b=0$ では $a>b$ に反する。従って第二成分も $\pi^{b+1}$ の倍数でよい。

[開予想] 残る場合は全辺で $a\le A_b$ である。$d_b=0$ なら、
正規化した列の剰余が全空間を張れば $\pi^b$ 倍で十分なので、
全辺の向きが一桁以上一致する。$d_b>0$ なら全辺が $d_b+1$ 桁まで一致しなければならない。
一致が $d_b$ 桁未満の辺は、第二成分の最小の桁を $b$ に合わせると第一成分が
$\pi^{A_b+1}$ の倍数となる。一致がちょうど $d_b$ 桁までの辺しかない場合も含め、
$\pi^{A_b}$ に合わせた第一成分と $\pi^b$ に合わせた第二成分を剰余で見て、
異なる向きが二つ、または両成分を独立に作れる辺があれば $M=N_b$ になるからである。
従って $|L_e|\ge d_b+1$、共通の向きは $v_*$ に沿う。
この要求との共通辺は全要求で使える。もし $p_e<A_b$ なら $d_b$ の最大性に反し、
$p_e=0$ かつ $A_b=0$ なら $b_0\le b$ に反する。
よって $p_e=A_b\ge1$、$d_{b+1}=d_b+1$ であり、$a=p_e$ の辺を使えばよい。

[開予想] $X_0=V$ とし、第 $j$ 日には $b=b_0+j-1$ について
$X_j=\pi^{s}N_b$ を置く。$s$ はそれまでの $b$ の和。
前日から遅れた列で $\pi^s M$ を出せる。足りないときだけ、当日の定数の列の係数に
$\pi^{s+b}$ を使う。そのための辺は二点目にあり、翌日の全候補も保てる。
最後の $r$ 日目には $s+b\ge T(r)\ge h-1$ だから、
$p_e\ge1$ であることから $\pi^{s+b}U=0$ となる辺を使えば、翌日は零にできる。
これで (15.2) の各次数を生成した。

### 15.6　下限を使い切る族

[開予想] $r\ge2$ で $h\ge T(r-1)+2$ とする。要求は $*,0,\ldots,r-1$ の $r+1$ 個。
$(a,b)$ で $U=\pi^a k\oplus\pi^b k$ を表して
$$
 U_{*,0}=(0,0),\quad U_{*,i}=(1,i)\ (i\ge1),\qquad
 U_{i,j}=(0,\max(1,j-1))\quad(0\le i<j\le r-1).                         \tag{15.5}
$$
$X_j=(s_j,b_j)$ と書く。対角の場合、(15.2) は対角のまま止まる。
$X_0=V$ が保てて半径 $r-1$ で済むと仮定する。$s_0=b_0=0,\ s_r=b_r=h$ である。

[開予想] 要求 0 から $s_1=0$。一般に $s_j\le b_{j-1}$ かつ $s_j<b_j$ なら、
要求 $*$ で第一成分の桁 $s_j$ を作れない。
定数の列にも遅れた $(0,0)$ にも第二成分の制限があり、
残る $(1,i)$ には前日の係数が $\pi^{b_{j-1}}$ の倍数という制限がある。従って $b_1=0$。
$j=1,\ldots,r-1$ で帰納的に $b_j\le T(j)$、$b_j-b_{j-1}\le j-1$ とする。
$i=1+\max(0,b_j-b_{j-1})\le j$ を要求する。
第二成分の桁 $b_j<h$ は、遅れた $(1,i)$ からは届かない。
他の遅れた列も $i=1$ なら届かず、$i>1$ なら $s_j>b_{j-1}$ なので
その列の第一成分を $X_j$ に入れるために余分な一桁が要り、やはり届かない。
従って定数の列で係数の桁 $b_j$ が使える。
$(1,i)$ の辺なら $s_{j+1}\le b_j+1,\ b_{j+1}\le b_j+i$、
他の辺なら $s_{j+1}\le b_j$ なので上の要求 $*$ により $b_{j+1}\le b_j$。
どちらでも帰納を進められるが、最後には $s_r\le T(r-1)+1<h$ となり矛盾する。
$r=1$ の下限は一つの遅れ $U=V$ で十分である。

<details>
<summary>係数と部分群を直接列挙する</summary>

[有限計算で支持された予想] 法 2、4、8、二成分。三要求は各三辺に重複を許す順不同の全割当て。四要求は §15.3 の入力を同じ整数から作る。各半径での停止可否と、法 8 では各次数に残る状態数を示す。

```python
from itertools import combinations, combinations_with_replacement, product
from functools import lru_cache
from collections import Counter

def check(q):
    V=frozenset(product(range(q), repeat=2))
    zero=frozenset({(0,0)})
    @lru_cache(None)
    def plus(x,y):
        if x<=y:return y
        if y<=x:return x
        return frozenset(((i+k)%q,(j+l)%q) for i,j in x for k,l in y)
    @lru_cache(None)
    def mult(x,c):
        return frozenset((i*c%q,j*c%q) for i,j in x)
    @lru_cache(None)
    def row(u,x,y):
        # All coefficients of one copy of the standard and delayed columns.
        a=b=zero
        for c in range(q):
            v,w=mult(V,c),mult(u,c)
            if v<=x and w<=y:
                a=plus(a,v)
                b=plus(b,w)
        return a,b
    @lru_cache(None)
    def admissible(u,prev,x,nxt):
        return plus(row(u,x,nxt)[0],row(u,prev,x)[1])
    def run(n,d,r,trace=False):
        ed=list(combinations(range(n),2))
        W=[V]*(r+1)
        while True:
            if trace:print([len(w) for w in W])
            if W[0]!=V:return False
            A=[zero]+W+[zero]
            fresh=[]
            for j in range(1,r+2):
                ok=V
                for e in range(n):
                    s=zero
                    for I,u in zip(ed,d):
                        if e in I:s=plus(s,admissible(u,*A[j-1:j+2]))
                    ok=ok & s
                fresh.append(ok)
            if fresh==W:return True
            W=fresh
    # Generate the additive subgroups by closure under adding one element.
    lines={frozenset((a*x%q,a*y%q) for a in range(q)) for x,y in V}
    modules={zero}
    while True:
        new={plus(l,m) for l in lines for m in modules}
        if new==modules:break
        modules=new
    count=Counter()
    for d in combinations_with_replacement(modules,3):
        count[next(r for r in range(4) if run(3,d,r))]+=1
    print('modulus, modules, triangles',q,len(modules),sorted(count.items()))
    B=frozenset((i,j) for i,j in V if j%2==0)
    A=mult(V,2)
    C=mult(B,2)
    data=(A,B,B,C,V,B)
    for r in range(4):
        print('four',q,r,run(4,data,r,q==8 and r in (2,3)))
for modulus in (2,4,8):
    check(modulus)
```

```text
modulus, modules, triangles 2 5 [(0, 5), (1, 30)]
four 2 0 False
four 2 1 True
four 2 2 True
four 2 3 True
modulus, modules, triangles 4 15 [(0, 15), (1, 521), (2, 144)]
four 4 0 False
four 4 1 False
four 4 2 True
four 4 3 True
modulus, modules, triangles 8 37 [(0, 37), (1, 6174), (2, 2928)]
four 8 0 False
four 8 1 False
[64, 64, 64]
[64, 64, 32]
[64, 64, 16]
[64, 64, 8]
[64, 32, 8]
[64, 16, 4]
[16, 16, 4]
four 8 2 False
[64, 64, 64, 64]
[64, 64, 64, 32]
[64, 64, 64, 16]
[64, 64, 64, 8]
[64, 64, 32, 8]
[64, 64, 16, 4]
four 8 3 True
```

</details>

<details>
<summary>二成分の上限構成を検査する</summary>

[有限計算で支持された予想] $h$、剰余体の要素数、要求数、部分加群数、検査数の順。向きは最初に $q+1$ 通り、以降各桁で $q$ 通り。三要求は同じ辺を重複させた全多重集合、四要求は多重集合を列挙した順で辺に置いた一配置ずつを調べる。後半は種 581、2–10 要求で近い向きと別方向を混ぜる。出力は $h,q$、(15.4) と件数。各要求・各次数の生成等式を個別に検査する。

```python
from itertools import combinations, product, combinations_with_replacement
from random import Random

def common(x,y):
    return next((i for i,(s,t) in enumerate(zip(x,y)) if s!=t),min(len(x),len(y)))

def times(u,p,h):
    a,b,L=u
    a,b=min(h,a+p),min(h,b+p)
    return (a,b,L[:b-a])

def need(u,x):
    a,b,L=u
    s,t,P=x
    return max(0,s-a,t-b,t-a-common(P,L))

def plus(x,y):
    a,b,L=x
    s,t,P=y
    if s<a:return plus(y,x)
    q=min(b,t,s+common(P,L))
    return (a,q,L[:q-a])

def radius(h):
    r=1
    while r*(r-1)//2+1<h:r+=1
    return r

def check(U,h,n):
    V=(0,0,())
    Z=(h,h,())
    inc=[[u for I,u in zip(combinations(range(n),2),U) if e in I] for e in range(n)]
    # The path shared by every incident direction, without the initial powers.
    def stem(A):
        l=A[0][2]
        return l[:min(common(l,x) for a,b,x in A)]
    paths=[stem(A) for A in inc]
    P=max(paths,key=len)
    assert all(P[:len(x)]==x for x in paths)
    start=max([len(stem(A)) for A in inc if max(u[0] for u in A)==0]+[0])
    X=[V]
    past=0
    for b in range(start,start+radius(h)):
        if past>=h:
            X.append(Z)
            continue
        l=max(d for d in range(min(b,len(P))+1)
              if d==0 or all(any(a<=b-d and L[:d]==P[:d] for a,t,L in A) for A in inc))
        X.append(times((b-l,b,P[:l]),past,h))
        past+=b
    X.append(Z)
    for j,x in enumerate(X[:-1]):
        for A in inc:
            s=max(x[1],min(need(u,X[j+1]) for u in A))
            span=(s,s,())
            if j:
                for u in A:
                    span=plus(span,times(u,max(X[j-1][1],need(u,x)),h))
            assert span==x,(n,h,j,x,span,U,X,A,start,P)
    return True

def allmods(h,q):
    for a in range(h+1):
        yield a,a,()
        for b in range(a+1,h+1):
            for L in product(range(q+1),*([range(q)]*(b-a-1))):
                yield a,b,L

rng=Random(581)
for h,q,n in ((2,2,4),(3,2,3),(3,3,3),(4,2,3)):
    M=list(allmods(h,q))
    print('combinations',h,q,n,len(M),
          sum(check(U,h,n) for U in combinations_with_replacement(M,n*(n-1)//2)))
for h,q in ((4,3),(7,2),(8,2),(16,2),(32,2),(64,5),(81,17)):
    C=0
    for i in range(700):
        n=rng.randint(2,10)
        def path():
            return (rng.randrange(q+1),)+tuple(rng.randrange(q) for j in range(h-1))
        root=path()
        def edge():
            a=rng.choice([rng.randrange(h+1),0,0,1]) if i%3!=0 else 0
            t=rng.randrange(h-a+1)
            s=rng.choice([0,1,t,rng.randrange(t+1)]) if i%2==0 else i%9
            return a,a+t,(root[:s]+path()[s:])[:t]
        U=[edge() for _ in combinations(range(n),2)]
        C+=check(U,h,n)
    print('mixed',h,q,radius(h),C)
```

```text
combinations 2 2 4 15 38760
combinations 3 2 3 37 9139
combinations 3 3 3 76 76076
combinations 4 2 3 83 98770
mixed 4 3 3 700
mixed 7 2 4 700
mixed 8 2 5 700
mixed 16 2 6 700
mixed 32 2 9 700
mixed 64 5 12 700
mixed 81 17 14 700
```

</details>

### 15.7　成分、位置、桁を同時に増やす（次の検算前）

[開予想] **対立の更新。** 先の反例が見たのは、ある成分のために選んだ係数が、
同じ候補の束にある別の成分へも使えるかどうかである。
二成分では先頭が一つと残りが一つだった。残りが複数あれば、そのうち一つずつを
先頭へ回して同じ桁を節約できるのか。§15.6 の例に使わなかった入力で区別する。
$D\ge2$、$\pi^h=0$、$c=1$ について $F_D(k,1)=\max\{r:L_D(r)<h\}$ と書いて比較する。
いずれも $L_D(1)=0$。

1. 先頭を一つ残せば成分の数によらない。$L_D(r)=1+T(r-1)$（$r\ge2$）。
2. 一桁の損失のまま $D$ 回使える。その後は一つずつ増やす。
   $L_D(r)=\min(D-1,r-1)+T(\max(1,r-D+1))$。
3. 三成分以上では同じ向きの列を使い切った後も向きを回せる。$D\ge3$ で $L_D(r)=r-1$。

| 同じ入力 | 1 | 2 | 3 |
| --- | --- | --- | --- |
| 三成分、法 16 | 3 | 4 | 4 |
| 三成分、法 32 | 4 | 4 | 5 |
| 三成分、16 ビット語 | 6 | 7 | 16 |
| 四成分、法 32 | 4 | 5 | 5 |

[開予想] 一つでも上限を超えればその説を退ける。ある成分だけを守る要求と
残る成分の整合を迫る要求をどう混ぜるかを変える。どの成分にも共通に残る部分を
求め、その部分が一桁進むたびどの列を使い直せるかでも調べる。
位置の幅 $c$ も動かす。一桁に複数の位置があっても同じ損失列を使えるなら
$(F_D(k,1)+1)c-1$、位置が二つ以上あるだけで同じ桁の別の使い方を任意回作れるなら
$(h+1)c-1$。一成分、$c=2$、法 8 と法 16 ではそれぞれ 5 と 7、7 と 9。
次数が離れた二列、同じ列に複数の次数が共存する場合の双方で調べる。
一つの例が中間の値を取ったら、下界と全入力の上界を区別する。

<a id="artin-width"></a>
### 15.8　一日の幅も、係数が一列に並ぶことも外す

[開予想] **一様上限と等号を与える環。** §15.2 の全ての非零可換 Artin 局所環と
全ての $D,c\ge1$ に対して
$$
                   F_D(k,c)\le (h+1)c-1.                                 \tag{15.6}
$$
各 $h,D,c$ で等号を取る環と規則がある。体なら常に $2c-1$ が最良である。
この主張は試験での応答に次数ごとの分解を要求しない。

[開予想] **反転して足す。** $z=t^{-1},\ \kappa=k/\mathfrak m$ として
$$
  A=\sum_{a=0}^{h-1}z^{-ac}\mathfrak m^a k[[z]]\subset k((z)).
$$
剰余は $\kappa[[z]]$、核は冪零で、$\mathfrak m k[[z]]\subset z^c A$。
各試験の状態の包を $W_I\subseteq k[t]^D$ とする。$M_I=z^c W_I(z^{-1})$ の
剰余の各成分の最小付値を $d_I$ と置く。定数の列から $0\le d_I\le c$。
$\Lambda_I=z^{-d_I}A M_I$ は $A^D$ に入り、剰余で付値零の成分を持つ。
要求 $e$ について、$e\in I$ である試験から取った
$$
   T=\sum_I z^{r_I}\Lambda_I,\qquad r_I\ge0,\qquad \min_I r_I=0
$$
という有限和の族を作る。一部の試験だけ使ってよい。この族は同じ条件の重み付きの和で閉じ、
どの $D$ 族にも共通元がある。

[開予想] **全族に共通の和。** この形の $D+1$ 個の加群 $T_i$ を取る。
各 $T_j$ の生成列は $z^{q_j}x_j$ の形、$q_j=r_I-d_I,\ x_j\in M_I$。
$i$ 以外の各 $T_j$ から一列ずつ取った剰余の行列式の最小付値を $p_i$ とする。
定数由来の列を選べるため有限である。任意のそのような行列式は、剰余を取る前から
$z^{p_i}A$ に入る。実際、重みを外した列の行列 $B$ の剰余の Smith 指数を $s_l$ とし、
零には無限大を使う。剰余での行列操作を $k[[z]]$ に持ち上げると、
各行が $z^{\min(c,s_l)} A$ に入る。持ち上げの誤差は $\mathfrak m k[[z]]$ に入るからである。
一方 $[\bar B\mid z^c\mathrm{Id}]$ の最大次数の小行列式の付値の最小は
$\sum_l\min(c,s_l)$。置き換えた各列には同じ重みを持つ同じ試験の定数由来の列を割り当てられる。
従って $p_i\le\sum_{j\ne i} q_j+\sum_l\min(c,s_l)$ である。

[開予想] 最小値を取る行列式は $z^{p_i}$ と $A$ の単元の積になる。
選んだ第 $j$ 列を $T_i$ の任意の生成列に替えた行列式は $z^{p_j}A$ に入る。
従って Cramer の公式で、$v_i=p_i-\min_j p_j$ と置けば
$$
         z^{v_i}T_i\subseteq\sum_{j\ne i}z^{v_j} T_j .
$$
総和はどの一項を除いても変わらず、剰余で付値零の成分があるため、
どの表示にも重み零の項が残る。共通元のない極小な要求集合から $D+1$ 個を指定し、
そのうち一つずつを外した残りの全要求に共通する加群を $T_i$ に使うと、
この和は全ての要求の族に入って矛盾する。

[開予想] **係数列に戻す。** 共通元 $T$ を取ると、各要求におけるその表示で
$$
 \{x\in k[t]^D:z^{2c-1}x\in T\}
     =\sum_{I}\sum_{a=0}^{h-1}\mathfrak m^a
        \sum_{0\le j\le (a+1)c-1+d_I-r_I}t^j W_I .
$$
右から左は代入。逆は級数を展開して $t$ の非負次数部分を取る。
負のシフトから残る次数 $c-1$ 以下の部分は、重み零の試験の標準基底のシフトで作れる。
従って左辺が定数を含み、どの要求でも型に合わせて局所応答を足して閉じられる。
$T\subseteq A^D$ から次数は (15.6) 以内となる。

[開予想] **等号。** 任意の体 $K$ で $k=K[a_1,\ldots,a_{h-1}]/(a_1^2,\ldots,a_{h-1}^2)$。
一成分で次の各行を別の要求とする。合同はその法の任意の倍数を加えられる (13.7) の形である。
$$
 f:\ y\equiv t^{c-1}x\bmod t^c,\qquad
 e:\ y\equiv t^c x\bmod t^{2c},\qquad
 u_i:\ y=a_i t^c x .
$$
一つずつなら $c$ で済む。$1$ から $f,e,u_1,\ldots,u_{h-1}$ の順に要求すれば
$(h+1)c-1$ 次の係数は $a_1\cdots a_{h-1}\ne0$ に固定される。
$D>1$ では各作用で最終成分を読み先頭だけへ書く。
隣り合う成分の間で一つの値だけを次に移す $D-1$ 個の別要求を足す。
一つでも移動が抜ければ作用の出力に次の作用をつなげられない。
移動が全部あれば一試験には作用は一種類までである。全要求では間に全移動を挟める。
この下限には一候補で足りる。体上 $c=5$ の §15.2 の二列でも
$1$ から $\{1,t^4\}$、次に $\{1,t^5\}$ の順で (15.1) の係数のどれかに
非零の四次項が残るよう、最初は定数の係数を $t^4$ に掛けた候補を選ぶ。次に九次の候補が出る。

<details>
<summary>級数による上限を有限の制御と照合する</summary>

[有限計算で支持された予想] (13.7) の各要求を行列として入れ、指定範囲の出力を保てる最大部分加群を消去で求める。有限多項式で制御するため指定範囲の後で過去の係数を零に戻せることも調べる。下記の cross は全状態・全候補の列挙との照合、sharp は 12 系での全部分集合・上限・一つ小さい値、scalar は二元体上の一成分の全対、random は種を固定した混標数・積や零化を含む系。前提が通った場合だけ (15.6) を検査する。

```python
"""Finite-state falsification, independent of any lattice proof. Python 3.10+.
k = (Z/p^a)[u_i]/(u_i^caps[i]); optional truncation by total u degree.
P,G are column lists of terms (output slot, t-degree, monomial number, coefficient).
No external dependencies.
"""
from itertools import combinations, product
from collections import Counter
from random import Random
from functools import lru_cache
import sys

class Ring:
    def __init__(self,p,a=1,caps=(),cut=None):
        self.p,self.a,self.q=p,a,p**a
        M=[v for v in product(*(range(d) for d in caps)) if cut is None or sum(v)<cut]
        self.h=a+max(map(sum,M))
        self.s=len(M)
        index={v:i for i,v in enumerate(M)}
        self.units=[index[tuple(int(i==j) for j in range(len(caps)))] for i in range(len(caps))]
        self.mul=[[index.get(tuple(x+y for x,y in zip(u,v))) for v in M] for u in M]
        self.label=f'{p}^{a}/{caps}'+(f'<{cut}' if cut else '')
        self.weight={p**i:a-i for i in range(a)}
    def expand(self,cols,r):
        def one(col,b):
            v={}
            for row,j,c,k in col:
                z=self.mul[c][b]
                if z is not None:
                    i=(j*r+row)*self.s+z
                    v[i]=(v.get(i,0)+k)%self.q
            return {i:k for i,k in v.items() if k}
        return [one(c,b) for c in cols for b in range(self.s)]

def addmul(v,u,s,q,offs=0):
    for i,b in u.items():
        k=i+offs
        d=(v.get(k,0)+s*b)%q
        if d: v[k]=d
        else: v.pop(k,None)

def insert(B,v,R):
    # Highest coordinate is pivot. Nonunit pivots have nonzero annihilators.
    # Their multiples must be inserted as additional relations.
    q=R.q
    while v:
        i=max(v); b=B.get(i)
        if b is not None and v[i]%b[i]==0:
            addmul(v,b,-(v[i]//b[i]),q)
            continue
        d=1
        while v[i]%(d*R.p)==0: d*=R.p
        lam=pow(v[i]//d,-1,q)
        if lam!=1: v={k:(x*lam)%q for k,x in v.items()}
        B[i]=v
        if d!=1:
            z={}
            addmul(z,v,q//d,q)
            insert(B,z,R)
        if b is None: break
        v=b.copy()

def contains(B,v,R):
    v=v.copy()
    while v:
        i=max(v); b=B.get(i)
        if b is None or v[i]%b[i]: return False
        addmul(v,b,-(v[i]//b[i]),R.q)
    return True

def length(B,R):
    return sum(R.weight[v[i]] for i,v in B.items())

class Request:
    def __init__(self,R,D,m,P,G):
        self.R=R; self.d=D*R.s; self.m=m; self.r=self.d*m
        self.P=R.expand(P,D*m)
        self.G=R.expand(G,D*m)
        self.l=max((max(w)//self.r for w in self.G if w),default=0)
        self.pdeg=max((max(w)//self.r for w in self.P if w),default=0)
        self.memo={}
    def controls(self,b):
        # Exact polynomial input bound. Beyond output degree N, inputs follow
        # a homogeneous zero-output relation on the last l control vectors.
        # Histories reaching zero within j steps form an increasing chain of
        # submodules in (Z/p^a)^(l*#cols). Its length is at most a*l*#cols.
        # A polynomial control reaches zero history, hence can stop by N+length.
        if b in self.memo: return self.memo[b]
        B={}; n=(b+1)*self.d; N=b+self.pdeg
        bound=N+self.R.a*self.l*len(self.G)
        for j in range(bound+1):
            for g in self.G:
                insert(B,{n+j*self.r+i:x for i,x in g.items()},self.R)
        self.memo[b]={i:v for i,v in B.items() if i<n+(N+1)*self.r}
        return self.memo[b]
    def step(self,W,b):
        # Compute W intersect Pre(W), for ALL m outputs simultaneously.
        n=(b+1)*self.d; B=self.controls(b).copy()
        for w in W.values():
            for a in range(self.m):
                insert(B,{n+(i//self.d)*self.r+a*self.d+i%self.d:x for i,x in w.items()},self.R)
        for w in W.values():
            v=w.copy()
            for i,x in w.items(): addmul(v,self.P[i%self.d],x,self.R.q,n+i//self.d*self.r)
            insert(B,v,self.R)
        return {i:v for i,v in B.items() if i<n}

def win(reqs,b):
    d,R=reqs[0].d,reqs[0].R
    W={i:{i:1} for i in range(d*(b+1))}
    while True:
        old=length(W,R)
        for e in reqs:
            W=e.step(W,b)
            if any(not contains(W,{i:1},R) for i in range(d)): return False
        new=length(W,R)
        if new==old: return True
        assert new<old

def shiftadd(v,w,j,k=1): return v+[(i,x+j,c,b*k) for i,x,c,b in w]
def shape(R,D,m,rng,source,target,deg,mon,coef,mod,disguise=False,frame=None):
    # Coupled candidates y, y+x, y-x (plus one shared free control).
    if frame is None: row,col=source,target
    else: row,col=frame[1][source], [r[target] for r in frame[0]]
    def direction(j,z,u):
        return [(h*D+i,j,z,x*u) for h in range(m) for i,x in enumerate(col) if x*u%R.q]
    P=[]
    for i,x in enumerate(row):
        v=direction(deg,mon,x*coef)
        for h in range(1,m): v.append((h*D+i,0,0,(-1)**(h+1)))
        P.append(v)
    G=[direction(mod,0,1)] if mod is not None else []
    if m>1:
        G.append([(h*D+rng.randrange(D),rng.randrange(2),0,1) for h in range(1,m)])
    if disguise and G:
        # Invertible polynomial column operations and an affine change of u.
        if len(G)>1:
            G[0]=shiftadd(G[0],G[1],5)
            G[1]=shiftadd(G[1],G[0],3)
        P=[shiftadd(v,G[0],2,i+1) for i,v in enumerate(P)]
    return Request(R,D,m,P,G)

def random_frame(R,D,rng):
    M=[[int(i==j) for i in range(D)] for j in range(D)]
    N=[r.copy() for r in M]
    if D==1: return M,N
    for _ in range(4*D):
        i,j=rng.sample(range(D),2); x=rng.randrange(1,R.q)
        M[i]=[(a+x*b)%R.q for a,b in zip(M[i],M[j])]
        for r in N: r[j]=(r[j]-x*r[i])%R.q
    assert all((sum(x*y for x,y in zip(r,c))-(i==j))%R.q==0 for i,r in enumerate(M) for j,c in enumerate(zip(*N)))
    return M,N

def sharp():
    rng=Random(15013)
    # Square-zero variables give one deterministic shift per nilpotent layer.
    # An extra p mod p^2 acts as another square-zero variable in mixed char.
    for R,D,c,m,mask in [
        (Ring(2),1,1,1,False), (Ring(3),2,4,3,True),
        (Ring(5),3,3,3,True), (Ring(7),4,5,2,True), (Ring(2),7,3,1,True),
        (Ring(2,1,(2,)),2,2,2,True), (Ring(3,1,(2,2)),2,3,2,True),
        (Ring(2,1,(2,2,2)),1,2,1,False), (Ring(2,2),3,3,3,True),
        (Ring(3,2,(2,)),2,2,2,True), (Ring(2,2,(2,2)),2,2,2,False),
        (Ring(5,1,(2,2)),2,1,2,False)
    ]:
        frame=random_frame(R,D,rng)
        def term(i,j,g,s=0,x=1,u=None):
            return shape(R,D,m,rng,i,j,g,s,x,u,mask,frame)
        edges=[term(i,i+1,0) for i in range(D-1)]
        actions=[term(D-1,0,c-1,u=c),term(D-1,0,c,u=2*c)]
        actions.extend(term(D-1,0,c,s=j) for j in R.units)
        if R.a==2: actions.append(term(D-1,0,c,x=R.p))
        F=edges+actions
        vals=[win(S,c) for S in combinations(F,D)]
        b=(R.h+1)*c-1
        z=(all(vals),win(F,b-1),win(F,b))
        assert z==(True,False,True),(R.label,D,c,z)
        print('sharp',R.label,'D,c,m,n',D,c,m,len(F),'subsets',len(vals),'minimum',b,flush=True)

def rem(x,g):
    if not g: return x
    while x.bit_length()>=g.bit_length():
        x^=g<<(x.bit_length()-g.bit_length())
    return x

def prod(x,y):
    z=0
    while y:
        if y&1: z^=x
        x<<=1; y>>=1
    return z

@lru_cache(maxsize=4096)
def edges2(e,b):
    # Explicit finite set semantics, no linear algebra or witness hypothesis.
    a,g=e; n=1<<(b+1)
    table={}
    for y in range(n):
        v=rem(y,g); table[v]=table.get(v,0)|(1<<y)
    return tuple(table.get(rem(prod(a,x),g),0) for x in range(n))

def explicit(E,b):
    T=[edges2(e,b) for e in E]
    n=1<<(b+1); live=(1<<n)-1
    while live&2:
        W=live
        for r in T:
            v=live
            while v:
                i=v&-v; v-=i
                if not r[i.bit_length()-1]&live: live^=i
        if W==live: return True
    return False

def scalar():
    for c,deg in [(1,3),(2,4),(3,6)]:
        allE=[(a,g) for g in range(1,1<<(deg+1)) for a in range(1<<(g.bit_length()-1))]
        allE.extend((a,0) for a in range(1<<(deg+1)))
        A=[e for e in allE if explicit([e],c)]
        def terms(x): return [(0,j,0,1) for j in range(x.bit_length()) if x>>j&1]
        R=Ring(2)
        req={e:Request(R,1,1,[terms(e[0])],[terms(e[1])] if e[1] else []) for e in allE}
        for e in allE: assert win([req[e]],c)==(e in A)
        pairs=bad=tight=0
        for pair in combinations(A,2):
            pairs+=1
            if explicit(pair,c): continue
            bad+=1
            assert explicit(pair,2*c-1),pair
            tight+=int(not explicit(pair,2*c-2))
            if bad%47==1:
                for b in range(c,2*c):
                    assert explicit(pair,b)==win([req[e] for e in pair],b)
        print('scalar c',c,'relations',len(allE),'locally feasible',len(A),'pairs',pairs,'fail at c',bad,'sharp above c',tight,flush=True)

def random_request(R,D,c,rng):
    m=rng.choice([1,1,2,3])
    row=[rng.randrange(R.q) for i in range(D)]; row[rng.randrange(D)]=1
    col=[rng.randrange(R.q) for i in range(D)]; col[rng.randrange(D)]=1
    deg=rng.randrange(c+1)
    mod=rng.choice([c,c+1,c+1,2*c,None])
    mon=rng.choice([0,0,rng.randrange(R.s)])
    coef=rng.choice([1,1,rng.randrange(1,R.q)])
    if rng.randrange(4):
        return shape(R,D,m,rng,row,col,deg,mon,coef,mod,rng.randrange(12)==0)
    # Non-separable batch constraints with sparse, gapped P and G.
    slots=D*m
    def column(maxdeg,k):
        return [(rng.randrange(slots),rng.randrange(maxdeg+1),rng.randrange(R.s),
                rng.randrange(1,R.q)) for _ in range(k)]
    P=[column(c,rng.randrange(1,4)) for _ in range(D)]
    G=[column(2*c+1,rng.randrange(1,4)) for _ in range(rng.randrange(3))]
    return Request(R,D,m,P,G)

def random_trials():
    rng=Random(2026123013)
    for R,count in [
        (Ring(2),600),(Ring(3),400),(Ring(7),200),
        (Ring(2,2),200),(Ring(3,3),120),(Ring(2,1,(3,)),120),
        (Ring(2,1,(2,2),2),100),(Ring(3,1,(2,2)),80),
        (Ring(2,2,(2,)),80),(Ring(2,1,(2,2,2),2),60)
    ]:
        C=Counter()
        for _ in range(count):
            D=rng.choice([1,2,2,3]); n=D+rng.choice([1,1,2]); c=rng.randrange(1,4)
            F=[random_request(R,D,c,rng) for _ in range(n)]
            if not all(win(S,c) for S in combinations(F,D)): continue
            C['premise']+=1
            if not win(F,c): C['exceed_c']+=1
            b=(R.h+1)*c-1
            assert win(F,b),(R.label,D,n,c)
            C['confirmed']+=1
        print('random',R.label,'h',R.h,'N',count,dict(C),flush=True)

def explicit_batch(R,D,E,b):
    # Direct enumeration. Each request has one control and a monic degree-1
    # coefficient at its first output, and deg(P)<=1. Hence deg(u)<=b.
    q=R.q; d=D*R.s; n=(b+1)*d
    total=q**n
    def images(A,step,width,size):
        def image(idx):
            v=[0]*size
            for j in range(width):
                x=idx%q; idx//=q
                if x:
                    for i,y in A[j%len(A)].items():
                        k=i+(j//len(A))*step
                        v[k]=(v[k]+x*y)%q
            return v
        return [image(i) for i in range(q**width)]
    def transitions(e):
        r=e.r; m=e.m; size=(b+2)*r
        X=images(e.P,r,n,size)
        U=images(e.G,r,(b+1)*R.s,size)
        table=[]
        for x in X:
            opts=set()
            for u in U:
                if any((x[i]+u[i])%q for i in range(size-r,size)): continue
                dest=0
                for y in range(m):
                    k=0
                    for j in range(n-1,-1,-1):
                        i=(j//d)*r+y*d+j%d
                        k=k*q+(x[i]+u[i])%q
                    dest|=1<<k
                opts.add(dest)
            table.append(opts)
        return table
    graphs=[transitions(e) for e in E]
    live=(1<<total)-1
    while True:
        old=live
        for g in graphs:
            for i,opts in enumerate(g):
                if live>>i&1 and not any(v&live==v for v in opts):
                    live^=1<<i
        if old==live:
            return all(live>>(q**(R.s*j))&1 for j in range(D))

def cross():
    rng=Random(38013)
    for R,D,b,count in [(Ring(2),2,1,200),(Ring(3),1,2,120),
                        (Ring(2,2),1,2,100),(Ring(2,1,(2,)),1,2,100),
                        (Ring(2,1,(2,2),2),1,1,40)]:
        successes=0
        for _ in range(count):
            E=[]
            for _ in range(rng.choice([1,2,3])):
                m=rng.choice([1,2,3])
                def col():
                    return [(rng.randrange(m*D),rng.randrange(2),rng.randrange(R.s),rng.randrange(1,R.q))
                            for _ in range(rng.randrange(1,5))]
                P=[col() for j in range(D)]
                G=[[(0,1,0,1)]+[t for t in col() if t[:2]!=(0,1)]]
                E.append(Request(R,D,m,P,G))
            expected=explicit_batch(R,D,E,b)
            successes+=expected
            assert expected==win(E,b),(R.label,D,b)
        print('cross-validation',R.label,'D,b',D,b,'cases',count,'winning',successes,flush=True)

if __name__=='__main__':
    phases={'cross':cross,'sharp':sharp,'scalar':scalar,'random':random_trials}
    for key in (sys.argv[1:] or phases): phases[key]()
```

```text
cross-validation 2^1/() D,b 2 1 cases 200 winning 38
cross-validation 3^1/() D,b 1 2 cases 120 winning 53
cross-validation 2^2/() D,b 1 2 cases 100 winning 56
cross-validation 2^1/(2,) D,b 1 2 cases 100 winning 53
cross-validation 2^1/(2, 2)<2 D,b 1 1 cases 40 winning 29
sharp 2^1/() D,c,m,n 1 1 1 2 subsets 2 minimum 1
sharp 3^1/() D,c,m,n 2 4 3 3 subsets 3 minimum 7
sharp 5^1/() D,c,m,n 3 3 3 4 subsets 4 minimum 5
sharp 7^1/() D,c,m,n 4 5 2 5 subsets 5 minimum 9
sharp 2^1/() D,c,m,n 7 3 1 8 subsets 8 minimum 5
sharp 2^1/(2,) D,c,m,n 2 2 2 4 subsets 6 minimum 5
sharp 3^1/(2, 2) D,c,m,n 2 3 2 5 subsets 10 minimum 11
sharp 2^1/(2, 2, 2) D,c,m,n 1 2 1 5 subsets 5 minimum 9
sharp 2^2/() D,c,m,n 3 3 3 5 subsets 10 minimum 8
sharp 3^2/(2,) D,c,m,n 2 2 2 5 subsets 10 minimum 7
sharp 2^2/(2, 2) D,c,m,n 2 2 2 6 subsets 15 minimum 9
sharp 5^1/(2, 2) D,c,m,n 2 1 2 5 subsets 10 minimum 3
scalar c 1 relations 101 locally feasible 39 pairs 741 fail at c 0 sharp above c 0
scalar c 2 relations 373 locally feasible 135 pairs 9045 fail at c 768 sharp above c 768
scalar c 3 relations 5589 locally feasible 599 pairs 179101 fail at c 16576 sharp above c 4864
random 2^1/() h 1 N 600 {'premise': 160, 'confirmed': 160, 'exceed_c': 2}
random 3^1/() h 1 N 400 {'premise': 93, 'confirmed': 93, 'exceed_c': 2}
random 7^1/() h 1 N 200 {'premise': 48, 'confirmed': 48, 'exceed_c': 3}
random 2^2/() h 2 N 200 {'premise': 48, 'confirmed': 48, 'exceed_c': 1}
random 3^3/() h 3 N 120 {'premise': 34, 'confirmed': 34}
random 2^1/(3,) h 3 N 120 {'premise': 41, 'confirmed': 41}
random 2^1/(2, 2)<2 h 2 N 100 {'premise': 39, 'confirmed': 39, 'exceed_c': 2}
random 3^1/(2, 2) h 3 N 80 {'premise': 30, 'confirmed': 30, 'exceed_c': 1}
random 2^2/(2,) h 3 N 80 {'premise': 31, 'confirmed': 31}
random 2^1/(2, 2, 2)<2 h 2 N 60 {'premise': 22, 'confirmed': 22, 'exceed_c': 1}
```

</details>

<a id="fixed-words"></a>
### 15.9　三成分以上と要求数を固定した場合

[開予想] **一日動く場合の式。** イデアルが一列に並ぶ環で全要求数 $n\ge D$ も固定すると、最悪値は
$$
   \min(n-D+1,r_D),\quad r_1=\min\{r\ge1:T(r+1)\ge h\},\quad
   r_D=\min\{r\ge1:1+T(r)\ge h\}\quad(D\ge2).                               \tag{15.7}
$$
§15.7 の第一説が残った。三成分、法 16 で第二説と第三説を同時に退ける。
以下では二成分での向きの比較の代わりに、一桁だけ広げたとき残せる部分空間を使う。

[開予想] **各要求の二つの役割。** $Z\subseteq V$ に対して
$$
 a_I(Z)=\min\{a\ge0:\pi^a U_I\subseteq Z\},\qquad
 G_e(Z)=\sum_{I\ni e}\pi^{a_I(Z)} U_I .
$$
$G_e(Z)$ は $Z$ に入り、包含に関して単調である。
$0\le s\le h$ で $C_s$ を全要求について $Z=G_e(Z)+\pi^sV$ を満たす最大の $Z$ とする。
$V$ から一要求ずつ右辺で縮め、全てが止まったところが最大解である。
$C_0=V,\ \pi C_s\subseteq C_{s+1}\subseteq C_s$。
最初の包含は $\pi C_s$ が自身の各右辺に入ることから、
二つ目は $C_{s+1}+\pi^s V$ に同じ論法を使えばよい。
不足する要求と、どの辺も収まらない要求を
$$
      R_s=\{e:G_e(C_s)\ne C_s\},\qquad
      A_s=\{e:\forall I\ni e,\ U_I\not\subseteq C_s\}
$$
と置く。$R_h$ は空である。鍵は
$$
             R_s\cap A_{s+1}=\varnothing,\qquad
             A_s\ne\varnothing\ \Longrightarrow\ C_s\subseteq\pi V .        \tag{15.8}
$$

[開予想] **一桁の縮小。** $Z=C_{s+1}$ として $W=(Z:\pi)/Z$ を見る。
$Z:\pi=\{v\in V:\pi v\in Z\}$ である。
$W$ は剰余体上で次元が $D$ 以下、等号なら $Z\subseteq\pi V$。
実際、$Z$ の列の最小の桁から行と列を消去して得る基本因子で、
指数が正の座標だけが一次元ずつ寄与する。
$Y/Z\subseteq W$ を
$$
           \phi_e(Y/Z)=(G_e(Y)+\pi^{s+1}V)/Z
$$
に縮める。分子は $Z$ を含む。零以外の共通固定点は $Z$ の最大性に反する。
$W$ から始め、真に縮む要求を選んで零まで続ける。使った全ての要求を含む任意の辺 $I$ は
$U_I\subseteq Z$ を満たす。実際 $a=a_I(Z)>0$ なら
$(\pi^{a-1}U_I+Z)/Z$ という非零部分空間が初めから各縮小の後まで残る。

[開予想] $e_0\in A_{s+1}$ があるとする。零までの列に使った要求と $e_0$ の合計が
$D$ 種類以下なら共通辺があり矛盾する。どの列も $D$ 回かかり、各回で次元がちょうど一つ下がり、
$e_0$ は一度も出ない。特に $C_{s+1}\subseteq\pi V$ である。$A_0$ は空なので二つ目が従う。
次に $B=(\pi^sV+Z)/Z$ を毎回 $\phi_e$ の結果に足す。
$\pi C_s\subseteq Z$ なので、$W$ から縮めると $C_s/Z$ で止まる。
この列の真の縮小はどれも $B$ を足さずに同じ結果を得る。
それ以前に同じ列が取れたとすると、次の真の縮小も $B$ を足す前に次元は一つしか下がらず、
足してなお縮むには足す前に既に $B$ が含まれているからである。
従って $C_s/Z$ でも $\phi_{e_0}$ は縮められない。すなわち
$G_{e_0}(C_s)+\pi^{s+1}V=C_s$。後の項は $\pi C_s$ に入るから、
$\pi^h=0$ まで繰り返して $G_{e_0}(C_s)=C_s$ を得る。これで (15.8) を示した。

[開予想] **何桁ずつ進めるか。** 初回は全要求を対象に、次からは直前に選んだ $s$ に対する
$R_s$ を対象にする。対象が空なら終える。空でなければ対象と $A_{s_j}$ が交わらない
最大の $s_j$ を選ぶ。(15.8) から $s_1\ge0$、以後は一つ以上増える。
$$
              X_0=V,\qquad X_j=\pi^{s_1+\cdots+s_{j-1}} C_{s_j} .
$$
各要求の $G_e$ の部分は前日の位置からの列で出せる。不足する $\pi^{s_1+\cdots+s_j}V$ は、
次に対象となる要求で、そのまま $C_{s_{j+1}}$ に収まる辺の定数の列で出せる。
初めの定数全体にも同じ論法が使える。従って (15.2) に必要な生成ができる。
$s_j<h$ なら $s_j+1$ で初めて使えなくなる対象の要求があり、
それ以後の対象には一度も入れない。最後に対象の要求を一つ取れば、
それ以前に使えなくなった全要求を避ける $D$ 元の辺がある。従って日数は $n-D+1$ 以下。
$s_1<h$ なら $A_{s_1+1}\ne\varnothing$ より $j\ge2$ では
$X_j\subseteq\pi^{1+T(j-1)}V$。これで $D\ge2$ の上限を得る。
$D=1$ には (15.3) も使う。

[開予想] **等号。** $m=\min(n-D+1,r_D)$ とする。$m=1$ は全辺で $U=V$ とする。
一成分では指数 $0,\ldots,m-1$ の要求だけで (15.3) の帰納が最後まで通る。
$D\ge2$ なら要求を $P,Y_1,\ldots,Y_{D-1},E_0,\ldots,E_{m-2}$、
基底を $x,y_1,\ldots,y_{D-1}$ とする。いずれも余分な要求には恒等の応答を用意してよい。
$$
 U_I=
 \begin{cases}
       k x & P\notin I,\\
       \pi k x & I=\{P,Y_1,\ldots,Y_{D-1}\},\\
       \pi k x+\pi^i k y_l & \text{その他}.
 \end{cases}                                                              \tag{15.9}
$$
最後の行では入っている $E_i$ の最小添字を $i$、抜けている $Y_l$ の最大添字を $l$ とする。

[開予想] 半径 $m-1$ で (15.2) が定数を保つとし、$q_j$ を $\pi^{q_j}V\subseteq X_j$
となる最小の桁とする。$q_0=0,\ q_m=h$。
$Y_l$ の辺には $y_l$ 成分がないため、$X_j$ の各 $y_l$ 成分は $(\pi^{q_j})$ に入る。
$P$ から $x$ 成分は $(\pi^{\min(q_j,q_{j-1}+1)})$ に入る。
$E_0$ の全辺には単元成分があるので、$X_1$ にそのいずれかが入り $q_1=0$。
$1\le j\le m-2$ で $q_j-q_{j-1}\le j-1$、$q_j\le T(j)<h$ と仮定する。
$E_j$ で $y_1$ があるのは、欠けた $Y_l$ が $Y_1$ だけ、従って葉が $E_j$ だけの辺である。
その係数の桁は $j$ なので、前日からは $y_1$ の桁 $q_j$ に届かない。
このため $\pi^{q_j}U_I\subseteq X_{j+1}$ となる辺 $I\ni E_j$ がある。
$P\notin I$ なら $x$ の制限から $q_{j+1}\le q_j$。
$P\in I$ ならある $y_l$ から $q_{j+1}\le q_j+j$。これで帰納が進む。
最後に $Y_1$ の全辺には $x$ の桁が 1 以下の列があり、$y_1$ はない。
従って $h\le q_{m-1}+1\le T(m-1)+1<h$ となって矛盾する。

<details>
<summary>三成分以上で (15.7) と (15.8) を直接調べる</summary>

[有限計算で支持された予想] 法 $2^h$ と二元体の切断多項式で生成部分加群の全要素を列挙し、(15.8) と (15.2) の停止位置を検査する。sheared は (15.9) に共通の基底変換を施した例、random は指定した個数の任意生成列を使ったときの最小半径の分布。対角 1,200 件は別に桁で (15.2) を計算し、$C_s$ を用いた構成の費用と照合する。tight は $D,h,n,m$ と、$m-1$ 日で定数の各成分に残った桁の下限。

```python
from itertools import combinations, product
from random import choice, random, randrange, sample, seed
from collections import Counter
from functools import lru_cache
def edges(n,d):
    return list(combinations(range(n),d))
def norm(U,n,d,h,g_verbose=False,depth=8):
    vv=edges(n,d)
    es=[[i for i,I in enumerate(vv) if e in I] for e in range(n)]
    def G_e(z):
        a=[max(0,max(x-y for x,y in zip(z,u))) for u in U]
        b=[[min(h,v+t) for v in u] for u,t in zip(U,a)]
        return [tuple(map(min,zip(*(b[i] for i in ie)))) for ie in es]
    C=[]; R=[]
    for s in range(h+1):
        z=(0,)*d if s==0 else C[-1]
        while True:
            g=G_e(z)
            y=tuple(min(s,max(k)) for k in zip(*g))
            if y==z:break
            z=y
        C.append(z);R.append(tuple(e for e,ge in enumerate(g) if ge!=z))
    def w(t):
        return [max((s for s,z in enumerate(C) if all(x<=y for x,y in zip(z,u))),default=-1) if t else min(u) for u in U]
    def bound(t):
        bu=w(t)
        be=[max(bu[i] for i in ie) for ie in es]
        return [min((be[e] for e in r), default=h) for r in R+[tuple(range(n))]]
    a=bound(1);b=bound(0)
    if g_verbose:print('C',C,'R',R,'A',a,'B',b,sep='\n')
    T=[b[-1]]; dp={-1:0}
    for j in range(depth):
        dp={s:max(v for i,v in dp.items() if a[i]>=s)+s for s in range(max(a[i] for i in dp)+1)}
        T.append(min(h,max(v+b[i] for i,v in dp.items())))
        if T[-1]>=h:break
    return T
def direct(U,n,d,h,r):
    vv=edges(n,d);es=[[i for i,I in enumerate(vv) if e in I] for e in range(n)]
    X=[(0,)*d]*(r+1)+[(h,)*d]
    while True:
        a=[[max(max(x),max(t-s for t,s in zip(y,u))) for u in U] for x,y in zip(X,X[1:])]
        Y=[]
        for j in range(r+1):
            z=tuple(max(min(min(a[j][i],(a[j-1][i] if j else h)+U[i][k]) for i in ie) for ie in es) for k in range(d))
            Y.append(z)
        Y.append((h,)*d)
        if X==Y:return X
        X=Y
def random_test(n,d,h,reps):
    cnt=Counter();stored={}
    for _ in range(reps):
        U=[tuple(randrange(h+1) for j in range(d)) for i in edges(n,d)]
        T=norm(U,n,d,h)
        r=len(T)-1
        if T[-1]<h:print('long',U,T);break
        assert not any(direct(U,n,d,h,r)[0]),(U,T)
        assert r==0 or any(direct(U,n,d,h,r-1)[0]),(U,T)
        cnt[r]+=1
        if r not in stored:stored[r]=U
    print(n,d,h,sorted(cnt.items()))
def family(d,h,k):
    n=d+k+1
    U=[]
    for I in edges(n,d):
        if 0 not in I:
            u=[0]+[h]*(d-1)
        else:
            u=[1]+[h]*(d-1)
            miss=[x for x in range(1,d) if x not in I]
            if miss:
                u[max(miss)]=min(i-d for i in I if i>=d)
        U.append(tuple(u))
    return U,n
def best(h):
    r=1
    while 1+r*(r-1)//2<h:r+=1
    return r

"""Enumerate modules concretely over Z/(2^h) and F_2[t]/t^h."""
from itertools import combinations
from functools import lru_cache
from collections import Counter
from random import Random

class Model:
    def __init__(self,d,h,polynomial):
        self.d=d;self.h=h;self.poly=polynomial
        self.q=1<<h;self.mask=self.q-1;self.nv=1<<(h*d)
        self.V=tuple(1<<(i*h) for i in range(d))
        self.Top=(1<<self.nv)-1
        self.layers=tuple(tuple(self.shift(x,s) for x in self.V) for s in range(h+1))
        self.span=lru_cache(maxsize=1024)(self.span)
    def add(self,x,y):
        if self.poly: return x^y
        return sum((x+(y&(self.mask<<(i*self.h))))&(self.mask<<(i*self.h)) for i in range(self.d))
    def shift(self,x,s):
        return (x<<s)&sum(((self.mask<<s)&self.mask)<<(i*self.h) for i in range(self.d))
    def span(self,basis):
        elements=[0];M=1
        for x in basis:
            if M>>x&1:continue
            if self.poly:
                for s in range(self.h):
                    y=self.shift(x,s)
                    if M>>y&1:continue
                    extension=[z^y for z in elements]
                    elements.extend(extension)
                    M|=sum(1<<a for a in extension)
            else:
                old=elements[:];y=x
                while not (M>>y&1):
                    extension=[self.add(z,y) for z in old]
                    elements.extend(extension)
                    M|=sum(1<<a for a in extension)
                    y=self.add(y,x)
            if len(elements)==self.nv:break
        assert len(elements)==M.bit_count()
        return M
    def solve(self,U,n,check=True):
        d,h,V=self.d,self.h,self.V
        H=list(combinations(range(n),d))
        inc=[[i for i,I in enumerate(H) if e in I] for e in range(n)]
        powers=[tuple(tuple(self.shift(x,s) for x in b) for s in range(h+1)) for b in U]
        def val(M,v):
            return next(i for i,gens in enumerate(v) if all(M>>x&1 for x in gens))
        def join(e,q,p):
            gens=set(self.layers[q])
            for i in inc[e]:gens.update(powers[i][p[i]])
            gens.discard(0)
            if set(V)<=gens:return self.Top
            return self.span(tuple(sorted(gens)))
        def iterate(r):
            X=[self.Top]*(r+1)+[1]
            while True:
                A=[[max(val(M,self.layers),val(N,v)) for v in powers] for M,N in zip(X,X[1:])]
                Y=[]
                for j in range(r+1):
                    y=self.Top
                    for e in range(n):
                        y&=join(e,min(A[j][i] for i in inc[e]),A[j-1] if j else [h]*len(H))
                    Y.append(y)
                Y.append(1)
                if Y==X:return X
                assert all((x&y)==y for x,y in zip(X,Y))
                X=Y
        def C(s):
            Z=self.Top
            while True:
                a=[val(Z,v) for v in powers]
                W=self.Top
                for e in range(n):W&=join(e,s,a)
                if W==Z:break
                Z=W
            return Z,{e for e in range(n) if join(e,h,a)!=Z},{e for e in range(n) if min(a[i] for i in inc[e])>0}
        if check:
            cs=[C(s) for s in range(h+1)]
            for s in range(h):
                Z,R,_=cs[s];T,_,A=cs[s+1]
                assert not R&A
                if A:assert (T&self.span(self.layers[1]))==T
                assert (T&Z)==T
        for r in range(best(h)+1):
            X=iterate(r)
            if X[0]==self.Top:return r
        raise AssertionError((d,h,self.poly,U))
    def shear(self,u):
        v=[]
        for j,s in enumerate(u):
            x=self.V[j]
            if j+1<self.d:x=self.add(x,self.V[j+1])
            if j>0:x=self.add(x,self.shift(self.V[0],1))
            v.append(self.shift(x,s))
        return tuple(v)
def run(d,h,N):
    rand=Random(d+11*h)
    for poly in (False,True):
        model=Model(d,h,poly)
        r=best(h);U,n=family(d,h,max(0,r-2))
        actual=model.solve(tuple(model.shear(u) for u in U),n)
        assert actual==r
        counts=Counter()
        for _ in range(N):
            n=d+1+rand.randrange(2)
            U=[tuple(model.shift(rand.randrange(model.nv),rand.randrange(h+1)) for _ in range(rand.randrange(1,d+1))) for i in combinations(range(n),d)]
            counts[model.solve(U,n)]+=1
        print('D',d,'h',h,'ring','F2[t]' if poly else 'Z2','sheared',actual,'random',sorted(counts.items()))
if __name__=='__main__':
    for x in ((3,1,50),(3,2,150),(3,3,80),(3,4,20),(4,2,50),(4,3,8)):
        run(*x)

seed(14143)
for d in (3,4):
    for n in range(d+1,d+4):
        random_test(n,d,5,200)
for d,h in [(3,4),(3,5),(3,16),(4,5),(4,16),(5,8),(6,5)]:
    r=best(h)
    U,n=family(d,h,r-2)
    z=direct(U,n,d,h,r-1)[0]
    assert any(z) and not any(direct(U,n,d,h,r)[0])
    print('tight',d,h,n,r,z)
```

```text
D 3 h 1 ring Z2 sheared 1 random [(0, 32), (1, 18)]
D 3 h 1 ring F2[t] sheared 1 random [(0, 22), (1, 28)]
D 3 h 2 ring Z2 sheared 2 random [(0, 32), (1, 111), (2, 7)]
D 3 h 2 ring F2[t] sheared 2 random [(0, 43), (1, 97), (2, 10)]
D 3 h 3 ring Z2 sheared 3 random [(0, 16), (1, 61), (2, 3)]
D 3 h 3 ring F2[t] sheared 3 random [(0, 11), (1, 65), (2, 4)]
D 3 h 4 ring Z2 sheared 3 random [(0, 5), (1, 15)]
D 3 h 4 ring F2[t] sheared 3 random [(1, 18), (2, 2)]
D 4 h 2 ring Z2 sheared 2 random [(0, 19), (1, 28), (2, 3)]
D 4 h 2 ring F2[t] sheared 2 random [(0, 15), (1, 32), (2, 3)]
D 4 h 3 ring Z2 sheared 3 random [(1, 6), (2, 2)]
D 4 h 3 ring F2[t] sheared 3 random [(0, 2), (1, 6)]
4 3 5 [(1, 137), (2, 63)]
5 3 5 [(1, 195), (2, 5)]
6 3 5 [(1, 200)]
5 4 5 [(1, 134), (2, 66)]
6 4 5 [(1, 200)]
7 4 5 [(1, 200)]
tight 3 4 5 3 (2, 2, 2)
tight 3 5 6 4 (1, 1, 1)
tight 3 16 8 6 (5, 5, 5)
tight 4 5 7 4 (1, 1, 1, 1)
tight 4 16 9 6 (5, 5, 5, 5)
tight 5 8 9 5 (1, 1, 1, 1, 1)
tight 6 5 9 4 (1, 1, 1, 1, 1, 1)
```

</details>

<a id="width-failure"></a>
### 15.10　一つの係数で複数の日を動かす

[開予想] **一般の幅の検査。** (15.1) の列を $V\subseteq W_I\subseteq k[t]^D_{\le c}$
の任意の生成列とする。半径 $r$ で必要十分な条件は、$V\subseteq X\subseteq k[t]^D_{\le r}$ で
$$
          X=\sum_{I\ni e}(X:W_I)W_I\quad(\forall e),\qquad
          (X:W)=\{f\in k[t]: f W\subseteq X\} .                            \tag{15.10}
$$
積は積の $k$ 線形包である。§14.11 と §15.4 の議論は列を替えても同じである。
特に $D=1$ で全要求数を動かすなら、**全ての $W$ で同じ $X$ が使えるか**を問える。
$X=k[t]_{\le r}$ から $X\mapsto(X:W)W$ で真に縮むものを一つずつ選ぶ。
各段で全ての解を含み、$k$ 上の長さが有限だから有限個の要求で成否が決まる。
失敗の証人に要する要求数は高々 $(r+1)\operatorname{length}_k k$ である。

[反証済み no-go] **§15.7 後半の両説を同じ入力で落とす。**
一成分、$h=3,c=2$。$W_{ab}=\langle 1,\pi^a t,\pi^b t^2\rangle$ と書く。
$r=5$ で次数ごとの桁の下限を $000000$ から始める。$W_{01},W_{11},W_{01},W_{11},W_{10},W_{01}$
の順で (15.10) の右辺を取ると
$$
           000001,\ 000011,\ 000012,\ 000112,\ 010112,\ 111112 .
$$
従って最初の単位が入らない。下記の上限から、実際は 6。予測は 5 と 7 であった。
$h=4,c=2$ では 7。二成分へ広げると $h=4,c=2$ の比例説の 7 も破れる。
五要求で、最初の四要求の間では全て $V+\langle t^2 e_2\rangle$、
第五の要求からの四辺では $V$ に順に
$\langle\pi t e_1\rangle,\langle t e_2,t^2 e_1\rangle,\langle\pi t^2e_1\rangle,\langle\pi t^2e_2\rangle$
を加えれば 8 が必要である。

[有限計算で支持された予想] さらに、$\mathbb F_2[\pi]/(\pi^9)$ では一成分、$c=2$ で、
日ごとに別の係数を使える全 $W_{ab}$ なら 10、日を結ぶ任意の $W$ を許すと 11 である。
どの次数にどの桁があるかに加え、同じ係数を動かしたとき他の次数との間に残る合同を測る必要がある。

<details>
<summary>日付ごとの制約を強制する最小の要求数</summary>

[有限計算で支持された予想] 一成分、$c=2$ で全 $W_{ab}$ の部分族を小さい順に調べ、半径 5、6 を破る最小の要求集合と変化した桁だけを出す。次に全 $W_{ab}$ の必要日数を求め、二成分五要求の同じ検査を行う。

```python
from itertools import product, combinations
from functools import lru_cache
@lru_cache(None)
def clamp(h,a,b):
    r=len(a)-1
    c=len(b)
    a=a+(h,)*c
    b=(0,)+b
    u=[max(a[i+d]-b[d] for d in range(c+1)) for i in range(r+1)]
    g=tuple(min(h,min(u[i-d]+b[d] for d in range(min(i,c)+1))) for i in range(r+1))
    return g
def trial1(h,r,F):
    a=(0,)*(r+1)
    reasons=[]
    while 1:
        old=a
        for b in F:
            g=clamp(h,a,b)
            if g!=a:
                reasons.append((b,g))
                a=g
                if a[0]: return reasons
        if a==old: return None
def minimal(h,c,r):
    W=list(product(range(h+1),repeat=c))
    for L in range(1,len(W)+1):
        for F in combinations(W,L):
            tr=trial1(h,r,F)
            if tr: return F,tr
from itertools import product,combinations
from functools import lru_cache
from random import Random
from collections import Counter
@lru_cache(None)
def proj(h,a,b):
    r=len(a)-1
    c=len(b)
    a=a+((h,h),)*c
    b=((0,0),)+b
    u=[max(a[i+d][x]-b[d][x] for d in range(c+1) for x in (0,1)) for i in range(r+1)]
    g=tuple(tuple(min(h,min(u[i-d]+b[d][x] for d in range(min(i,c)+1))) for x in (0,1)) for i in range(r+1))
    return g
def trial(h,r,G,history=None):
    a=((0,0),)*(r+1)
    while 1:
        old=a
        for F in G:
            Y=[proj(h,a,b) for b in F]
            g=tuple((min(x[0] for x in T),min(x[1] for x in T)) for T in zip(*Y))
            if g!=a:
                if history!=None: history.append((F,g))
                a=g
                if a[0]!=(0,0): return False
        if a==old: return True
def makegraph(H,n):
    G=[set() for _ in range(n)]
    for b,(j,k) in zip(H,combinations(range(n),2)):
        G[j].add(b);G[k].add(b)
    return tuple(map(tuple,G))

for h,c,r in [(3,2,5),(4,2,6)]:
    W,trace=minimal(h,c,r)
    print('minimal',h,c,r,W,trace)
for h in (3,4,9):
    W=list(product(range(h+1),repeat=2))
    print('all separated',h,next(r for r in range(3,2*h+2) if not trial1(h,r,W)))
h=4
others=[((1,h),(h,h)),((h,0),(0,h)),((h,h),(1,h)),((h,h),(h,1))]
G=makegraph([others[i] if j==4 else ((h,h),(h,0)) for i,j in combinations(range(5),2)],5)
for r in range(7,10):print('two coordinates',r,trial(h,r,G))
```

```text
minimal 3 2 5 ((0, 1), (1, 0), (1, 1)) [((0, 1), (0, 0, 0, 0, 0, 1)), ((1, 1), (0, 0, 0, 0, 1, 1)), ((0, 1), (0, 0, 0, 0, 1, 2)), ((1, 1), (0, 0, 0, 1, 1, 2)), ((1, 0), (0, 1, 0, 1, 1, 2)), ((0, 1), (1, 1, 1, 1, 1, 2))]
minimal 4 2 6 ((0, 0), (1, 0), (1, 1), (1, 2)) [((1, 1), (0, 0, 0, 0, 0, 1, 1)), ((1, 2), (0, 0, 0, 0, 0, 1, 2)), ((1, 1), (0, 0, 0, 0, 1, 1, 2)), ((1, 2), (0, 0, 0, 0, 1, 2, 3)), ((1, 1), (0, 0, 0, 1, 1, 2, 3)), ((1, 0), (0, 1, 0, 1, 1, 2, 3)), ((0, 0), (1, 1, 1, 1, 1, 2, 3))]
all separated 3 6
all separated 4 7
all separated 9 10
two coordinates 7 False
two coordinates 8 True
two coordinates 9 True
```

</details>

<details>
<summary>次数間の合同を消さずに検査する</summary>

[有限計算で支持された予想] 二元体上の $\pi^h=0$。二日では剰余類の代表を三角形に取り、全 $W$ について (15.10) を繰り返す。各 $h$ の列挙数、最小半径、次数の高い方から消去した先頭の桁。三日では $h=4,5$ で最初の座標への射影と核と持ち上げの剰余を全て取り、(15.11) の $X$ が閉じることを調べる。

```python
from itertools import product
from functools import lru_cache
def reduce_f2(B,x):
    while x:
        u=B.get(x.bit_length())
        if not u: break
        x ^= u
    return x
def normal(B,x):
    rem=0
    while x:
        lead=x.bit_length()
        u=B.get(lead)
        if u: x ^= u
        else:
            u=1<<(lead-1)
            rem |=u
            x ^=u
    return rem
def add(B,x):
    x=reduce_f2(B,x)
    if x: B[x.bit_length()]=x
def submod(h):
    for a,b in product(range(h+1),repeat=2):
        for y in range(0,1<<b,1<<max(0,a+b-h)):
            yield a,b,y
def matrix(h,r,triple):
    a,b,y=triple
    m=(1<<h)-1
    return [( ((m & (1<<(i+a))) <<h) | ((m & (y<<i))<<(2*h)), (m & (1<<(i+b)))<<(2*h)) for i in range(h)]
def image(h,r,B,triple):
    P=matrix(h,r,triple)
    gap=h*(r+3)
    C={}
    ker={}
    for x in B.values():
        q=x
        y=z=0
        while q:
            i=q.bit_length()-1
            d=i//h
            y ^= P[i%h][0]<<(h*d)
            z ^= P[i%h][1]<<(h*d)
            q ^= 1<<i
        cond=normal(B,y) | normal(B,z)<<gap
        while cond:
            u=ker.get(cond.bit_length())
            if not u:
                ker[cond.bit_length()]=(cond,x,y,z)
                break
            cond^=u[0]
            x^=u[1];y^=u[2];z^=u[3]
        else:
            add(C,x);add(C,y);add(C,z)
    return C
def desc(h,r,B):
    piv=[(i-1)//h for i in B]
    a=''.join(str(h-piv.count(i)) for i in range(r+1))
    nond=[(k,bin(v)) for k,v in B.items() if v&(v-1) and normal(B,1<<(k-1))]
    return (a,nond) if nond else a
def maximal(h,r,log=False,ordered=True):
    B={i+1:1<<i for i in range(h*(r+1))}
    W=sorted(submod(h),key=lambda x:x[2]) if ordered else list(submod(h))
    while 1:
        ln=len(B)
        for triple in W:
            C=image(h,r,B,triple)
            if len(C)<len(B):
                if log: print(triple,desc(h,r,C))
                B=C
                if normal(B,1): return None
        if ln==len(B): return B
from itertools import product,combinations
def powersub(h,c):
    if c==0:
        yield ()
        return
    for a in range(h+1):
        for G in powersub(h,c-1):
            m=(1<<h)-1
            vals=[(m&(p<<j))<<(h*i) for g in G for j in range(h) for i,p in enumerate(g)]
            B={}
            for g in G:
                for j in range(h):
                    add(B,sum((m&(p<<j))<<(h*i) for i,p in enumerate(g)))
            nr=[tuple(0 for _ in range(c-1))]
            for i in range(c-1):
                for j in range(h):
                    if h*i+j+1 not in B:
                        nr += [v[:i]+(v[i] | (1<<j),)+v[i+1:] for v in nr]
            for v in nr:
                u=sum(((p<<(h-a))&m)<<(h*i) for i,p in enumerate(v))
                if not normal(B,u):
                    yield (((1<<a)&m,)+v,) + tuple((0,)+g for g in G)
def calculate(h,a,W,check=True):
    m=(1<<h)-1
    c=len(W[0]); r=len(a)-1
    b=tuple(min([h]+[(x&-x).bit_length()-1 for x in D if x]) for D in zip(*W))
    gap=h*(r+c+1)
    B={}
    for j in range(r+1):
        for i in range(a[j],h):
            add(B,1<<(h*j+i))
    mask=((1<<gap)-1)^sum(B.values())
    C={}; ker={}
    P=[tuple(sum(((v<<i)&m)<<(h*(k+1)) for k,v in enumerate(w)) for w in W) for i in range(h)]
    for j in range(r+1):
        for i in range(a[j],h):
            z=[1<<(h*j+i)]+[p<<(h*j) for p in P[i]]
            cond=sum((p&mask)<<(gap*d) for d,p in enumerate(z[1:]))
            while cond:
                u=ker.get(cond.bit_length())
                if not u:
                    ker[cond.bit_length()]=(cond,z)
                    break
                cond^=u[0]
                z=[p^q for p,q in zip(z,u[1])]
            else:
                for w in z:
                    add(C,w)
    if len(C)<len(B):
        return (W,b,desc(h,r,C),[i for i,v in enumerate(a) if normal(C,1<<(h*i+v))])

for h in (1,2,3,4,5,6,7,8,9):
    for r in range(3,2*h+2):
        B=maximal(h,r)
        if B:
            print('pair',h,len(list(submod(h))),r,desc(h,r,B))
            break
for h,c in [(4,3),(5,3)]:
    a=[0]*(2*c)+[1]*c+[s for s in range(2,h-1) for _ in range(c-1)]+[h-1]*(c-2)
    for i,W in enumerate(powersub(h,c)):
        assert not calculate(h,a,W)
    print('triple',h,len(a)-1,i+1)
```

```text
pair 1 5 3 0000
pair 2 15 5 000011
pair 3 37 6 0000112
pair 4 83 7 00001123
pair 5 177 8 000011234
pair 6 367 8 000011234
pair 7 749 9 0000112345
pair 8 1515 10 00001123456
pair 9 3049 11 000011234567
triple 4 11 4387
triple 5 13 22308
```

</details>

<a id="residue-size"></a>
### 15.11　位置の超過を次の一桁で相殺する

[開予想] **一成分の強化。** イデアルが一列に並ぶ環で、剰余体の大きさを $q$ とする。
有限とは限らない。
$$
 \begin{aligned}
 h\ge3,\ c\ge2:\quad & F_1(k,c)\le (h+1)c-h+1 ,\\
 h\ge4,\ c\ge3:\quad & F_1(k,c)\le H=(h+1)c-h .
 \end{aligned}                                                             \tag{15.11}
$$
後者は $q\ge h-3$ なら等号。予想のために上限の立て方と下限の両方を述べる。

[開予想] **上限。** 桁の下限 $\alpha_i$ を次数 $i=0,1,\ldots$ に並べ、
0 を $2c$ 個、1 を $c$ 個、$2,\ldots,h-1$ を順に各 $c-1$ 個使う。
二行目では末尾の $h-1$ を一個減らす。以降は $h$。最後の非零の位置を $r$ とし、
$X$ を $E_i=\pi^{\alpha_i}t^i$ の包とする。任意の $W$ について $P=(X:W)$ と置く。
$X/\pi X$ を、桁の下限が大きい順、同じ桁なら低い次数から順に $P W$ の像で生成する。
これで $X=PW+\pi X$ から $\pi^h=0$ を使い $X=PW$ が従う。

[開予想] $W$ の正次数の全係数のうち最小の桁を $b$ とし、これを取る最大の次数を $m$ とする。
そのような列 $w$ は定数項を引いて使う。正次数がなければ自明である。
$i$ を固定し $s=\alpha_i$ とする。

- $b\ge2$ なら $c$ 歩での増加は高々 2 なので $E_i\in P$。
- $b=1$ なら $E_i\notin P$ の場合だけ考える。$\alpha_{i+m}\ge s+2$ が必要である。
  各桁の幅から $1\le s\le h-2$、$m=c$、ただし末尾を縮めたときの $s=h-2$ では
  $m=c-1$ もある。いずれも $\alpha_{i-m}\le s-1$。
  $f=\pi^{s-1}t^{i-m}$ は $P$ に入る。$m$ を超えた項がある場合も一歩だけで、
  その項の桁は 2 以上である。$fw$ から $E_i$ の単元倍を取れる。
  低次にある同じ桁の項と、高次のより大きい桁の項は順序で既に生成済みであり、
  各位置で下限を超える項は剰余で消える。
- $b=0$ なら $i<m$ では $E_i\in P$、$i\ge m$ では $f=\pi^s t^{i-m}$ を使う。
  $m$ を超える項の桁は 1 以上、進む距離は $c-1$ 以下なので、
  下の例外以外では $f\in P$。$fw$ の同じ順序の消去でよい。

[開予想] **例外の一手。** 末尾を縮め、$m=1$、$i$ が桁 $h-2$ の最後で、
$c$ 次の係数の最小の桁が 1 のときだけ、$i+c-1=r+1$ に達する。
$W$ で一次の係数と $c$ 次の係数を $\pi$ で割ったものを、それぞれ剰余体で読む。
両者が独立なら前者を 0、後者を 1 にした列に $\pi^{h-3}t^{i-c}\in P$ を掛ければよい。
従属なら全列で後者が前者の $\lambda$ 倍なので、$\lambda$ を $k$ に持ち上げ、
$$
                f=\pi^{h-2}t^{i-1}-\lambda\pi^{h-1}t^r
$$
を使う。$r+1$ 次の二項が打ち消し合い、さらに先は全て零。よって $f\in P$ であり、
一次の係数が単元の $w$ を使って同じ消去ができる。

[開予想] **下限に必要な要求。** 二行目の条件、$q\ge h-3$ の下で $r=H-1$ として、
全ての次の列 $w$ について $W=\langle 1,w\rangle$ を要求する。
$$
 t^c,\quad t^{c-1},\quad \pi t^c,\quad\pi t^{c-1},\quad \pi t^{c-2},\quad
 t+\lambda\pi t^c .                                                        \tag{15.12}
$$
最後は剰余が互いに異なる $\max(1,h-4)$ 個の単元を使う。
$X$ は任意の解とする。$\beta_i$ を $X$ の $i$ 次の係数の最小の桁とし、$i>r$ なら $h$。
$j\ge0$ ごとに
$$
   A_1=2c-1+j,\qquad A_2=A_1+c,\qquad
   A_s=A_{s-1}+c-1\quad(3\le s\le h-2),\qquad D'=A_{h-2}+c-2 .
$$
全ての $s$ で $\beta_{A_s}\ge s$ を $j$ の大きい方から示す。
$\beta_{A_s+1}\ge s$ は使ってよい。
$w=\pi t^{c-2}$ で $f\in(X:W)$ なら $f$ の $D'+1$ 次の係数は $(\pi^{h-1})$ に入る。
$D'+1+c-2>r$ だからである。$wf$ の同じ次数には $A_{h-2}+1$ 次から一桁進んだものが入る。
従って $\beta_{D'+1}\ge h-1$。

[開予想] $w=t+\lambda\pi t^c,\ f\in (X:W),\ g=wf$ とする。
係数を下添字で表す。$g_{A_s+1}$ を $s=1$ から順に見ると $f_{A_s}\in(\pi^s)$。
$s=2$ では $f_{A_1+1}$、以後は $f_{A_{s-1}}$ を使う。
また $g_{D'+c}=\lambda\pi f_{D'}=0$ と $g_{D'+1}\in(\pi^{h-1})$ から
$f_{A_{h-2}-1}\in(\pi^{h-2})$。ここで
$$
          R_\lambda(x)=\sum_{s=2}^{h-2}(-\lambda\pi)^{h-2-s}x_{A_s}
$$
と置く。$R_\lambda(f)$ は $(\pi^{h-2})$ に入る。
$R_\lambda(g)$ でも途中の項が消え、両端の $f_{A_{h-2}-1}$ と
$(-\lambda\pi)^{h-4}\lambda\pi f_{A_1}$ だけなので同じである。
(15.10) より全ての $x\in X$ でこの合同が成立する。

[開予想] $h=4$ ならこれで $\beta_{A_2}\ge2$。
$h\ge5$ では $w=\pi t^{c-1},\ u\in(X:W),\ v=wu$ とすれば
$v_{A_2}=\pi u_{A_1+1}\in(\pi^2)$、それ以降は $v_{A_s}=\pi u_{A_{s-1}}$ である。
$R_\lambda(v)$ の合同から
$$
             \sum_{s=2}^{h-3}(-\lambda\pi)^{h-3-s}u_{A_s}\in(\pi^{h-3}) .
$$
$\lambda$ の次数は $h-5$ 以下。異なる剰余の $h-4$ 点で行列式が単元だから、
各係数は $(\pi^{h-3})$ に入り、$u_{A_s}\in(\pi^s)$。
$R_\lambda(u)$ で $s=h-2$ も従う。$v$ でも同じ下限を満たし、従って
$\beta_{A_s}\ge s$ が $s\ge2$ で分かった。$w=\pi t^c$ で $\beta_{A_1}\ge1$ となる。
これで帰納が閉じる。最後に $j=0$ で $w=t^c$ を使うと
$\beta_{c-1}\ge1$、さらに $w=t^{c-1}$ で $\beta_0\ge1$ となり矛盾する。


### 15.12　合同が残す自由度を測る（追加の検算前）

[開予想] 同じ桁の下限でも、(15.12) の最後の列は位置を結ぶ。
下限の証明で、剰余体の全ての非零点で消える次数 $h-5$ 以下の多項式の空間は
有限体なら次元 $u=\max(0,h-q-3)$。無限体では $u=0$ とする。
これは試験を通過した場合に分離しきれなかった係数の数である。
実際に何日減らせるかはまだ分からない。一成分、$h\ge4,c\ge3$ で
次の三説を比較する。

1. ほかの要求も試すと合同の残りを全て分離できる。$H$。
2. 一度でも自由度が残ると先端を一日短くできる。$H-\min(1,u)$。
3. 自由度一つごとに一日短くできる。$H-u$。

[開予想] 小さい二元の例 $h=6,c=4$ の一部の列では次数 21 に
日をまたぐ合同を持った $X$ が残った。これを構築に用いなかった次の入力で判別する。
左から $q,h,c$。列を追加してなお予測値より小さい全域解があればその説の等号を退け、
どんな有限個の列でも予測を超えればその説の上限を退ける。
一部の列だけで成功しても上限とはしない。

| 入力 | 第一説 | 第二説 | 第三説 |
| --- | --- | --- | --- |
| $2,7,6$ | 41 | 40 | 39 |
| $2,8,4$ | 28 | 27 | 25 |
| $3,8,5$ | 37 | 36 | 35 |
| $2,16,7$ | 103 | 102 | 92 |

[開予想] 一つの次数を動かす列、(15.12) の二つの次数を混ぜた列、
三つ以上の次数と複数の列を混ぜた場合を比べる。
同じ $q,h$ の整数と等標数の切断、二成分で一方から他方の値を読む場合にも押し広げる。

<a id="reverse-coefficients"></a>
### 15.13　先頭からの検査と、末尾からの検査

[開予想] **二つの次数を結ぶ列が、別の日に及ぼす作用。**
$R=k[[t^{-1}]],\ K=k((t^{-1}))$ と置く。
今は環が一列のイデアルを持つ場合を考える。
各座標に定数を含む $W_I$ から $L_I=RW_I\subset K^D$ を作る。
$M\subset K^{1\times D}$ に対し $ML_I$ は行と列の内積の $R$ 線形包とする。
$M=R^{1\times D}$ から始めて、次の右辺による拡大を止まるまで行う。
$$
            M\ \longleftarrow\
              \sum_e\ \bigcap_{I\ni e}\{x:x L_I\subseteq M L_I\}.           \tag{15.13}
$$
一成分、全ての $W$ については $L=RW$ として、$Q=R$ から
$$
            Q\ \longleftarrow\ (Q L:L)=\{x:xL\subseteq QL\}                \tag{15.14}
$$
で真に拡大できるものを一つずつ選んでよい。毎回 $Q$ は環である。
右辺は $QL$ を掛け算で保つ元全体だからである。
多成分での $M$ は行の加群であり、環であることを要しない。

[開予想] **停止。** (15.8) までの桁だけの計算と違い、考えるのは個々の係数を
掛けても全候補の読取りが同じ範囲に収まるかどうかである。どの更新も単調で元を含む。
各入力が (15.10) の解 $X$ を持ち半径が $r$ なら、全過程で
$$
                             M X\subseteq t^r R .                         \tag{15.15}
$$
実際、入力を各 $e$ で (15.10) により分解する。$f\in(X:W_I)$ なら
$f M L_I\subseteq t^r R$ が既に成り立っている。
更新後の各行で、その行に対応する要求の分解を使えばよい。
$V\subseteq X$ より $M\subseteq t^r R^{1\times D}$ であるから、(15.6) より有限長の範囲内で止まる。
任意個の $W$ も同様で、各有限列にこの議論を使える。
どの順番でも真の拡大がなくなったときの結果は最小の共通固定点である。
この議論で一般の $k$ についても有限長と上限さえあれば必要条件を得る。

[開予想] **逆向き。** $M$ の最大の次数を $d$ とする。
$$
       r=2c-1+d,\qquad
       X=\{x\in k[t]^D:Mx\subseteq t^r R\}                                \tag{15.16}
$$
で十分である。実際、$R$ 加群の対を内積の $t^{r+1}$ の係数で取り、
直交を $\perp$ と書く。係数が消えればそれより高い次数も全て消える。
$t^{-1}$ の作用で係数を順に読めるからである。
両側とも $t^{-a}R$ と $t^aR$ の対応する直和で挟める場合には
二重直交で戻り、和と共通部分は入れ替わる。
二つの切断の間の有限自由加群で、係数を逆順に組にした完全な対になる。
最小の桁を順に選び行列を対角化すれば、各成分で $(\pi^i)$ と
$(\pi^{h-i})$ が互いの零化イデアルであることに帰着する。
和と共通部分の入替えは、和の直交が共通部分であることに二重直交を適用する。

[開予想] $Y=M^\perp$ と置くと $(M L_I)^\perp=(Y:L_I)$ であり、
$\{x:x L_I\subseteq M L_I\}$ は $(Y:L_I)L_I$ の直交である。
(15.13) の停止時には各要求についてその共通部分が $M$ に等しい。
従って $Y=\sum_{I\ni e}(Y:L_I)L_I$。
多項式の入力をこの和で表し、$W_I$ の列に掛ける級数を非負次数で切る。
$M$ の最大次数が $d$ だから $Y$ は $t^{2c-1} R^D$ を含み、
$t^{c-1}R\subseteq(Y:L_I)$。切った分もこの商に入り、指示した列との積の
非負次数部分は $c-1$ 次以下で、定数の列に掛けていつでも戻せる。
従って $X=Y\cap k[t]^D$ で (15.10) が成立する。

[開予想] **一成分での下限。** $Q$ が $\pi^{h-1}t^b$ を含む最大の $b$ を取る。
試験に $W=\langle1,t^c\rangle,\langle1,t^{c-1}\rangle$ を含める。
定数 1 から二番目、次に最初の要求で剰余体上の $2c-1$ 次に非零の係数を残せる。
$c=1$ は最初だけでよい。(15.15) でこの係数を読むと
$$
                     2c-1+b\le F_1(k,c)\le 2c-1+d .                      \tag{15.17}
$$
この下限には $Q$ を作った有限個の列と上の二列しか使わない。
長さ 1 の違いも次数を読んだ下限であり、情報を符号化する手段に依存しない。


[開予想] **どの $W$ でも通るかの有限検査。** 一成分で (15.14) を進め、候補の $Q$ を得たとする。
$Q\subseteq A=\sum_{i=0}^{h-1}\pi^i t^{ci} R$ が成り立つ。
実際 $AL=t^m A$ である。剰余での最大次数 $m$ の列を $t^m$ で割ると
$A$ の単元になり、全列が $t^m A$ に入るからである。
$x L\subseteq QL$ なら $x A L\subseteq A L$ なので $x\in A$ となる。
さらに拡大する $L$ が一つでもあれば、商 $(QL:L)/Q$ の非零元の中に
$\pi$ と $t^{-1}$ の両方を掛けると零になるものがある。どちらも商では冪零だからである。
従って
$$
        x\notin Q,\quad \pi x,\ t^{-1}x\in Q
$$
を $Q$ を法として検査すれば十分である。$t^{-1}x\in Q$ により $x$ の次数は $d+1$ 以下で、
この商は剰余体上で次元 $h$ 以下である。実際、$Q$ は $k[[t^{-1}]]$ 上有限生成で有限な極を許した加群であり、$\operatorname{length}_k Q/t^{-1}Q=h$。
$R\subseteq Q$ と有限長の $Q/R$ を使えば、$Q/t^{-1}R$ の長さを二通りに数えて従う。

[開予想] 各 $x$ について $L=t^cR$ から
$$
                  L\ \longleftarrow\ \{w\in L:xw\in QL\} .                \tag{15.18}
$$
$x\notin QL$ になれば定数 1 が残らないから失敗である。
そうでないまま止まればその $L$ で拡大できる。
$R\subseteq L\subseteq t^c R$ は常に $W=L\cap k[t]$ から作れる。
真の解は各段階で残るので、この降下で巨大な部分加群の集合を列挙する必要がない。


[有限計算で支持された予想] **判別。** $\mathbb F_2[\pi]/(\pi^h)$ で §15.12 の
$h=7,c=6$ は 38、$h=8,c=4$ は 24。ともに事前の三説より小さく、
全ての $W$ を使う上限と、二つまでの次数の列を使う下限が一致する。
他方 $h=6,c=3$ は 15、$h=6,c=4$ は 21。
同じ一つの未分離の自由度でも、日数を減らせる場合と減らせない場合がある。
残る二入力では全 $W$ までの一致をここで主張しない。

### 15.14　二つの位置からどう拡大が始まるか（検算前）

[開予想] **一成分の競合。** 構成に使った例で、次数ごとの下限と、係数を結ぶ合同の両方が
(15.14) の一つの環に残った。閉じるのに必要な列の種類を次のように比較する。

1. 単項式に、最も離れた二位置 $t+\lambda\pi t^c$（全単元 $\lambda$）を足せばよい。
2. 二つの任意の正次数の項を持つ一列ずつでよい。
3. 多くの次数を結ぶか複数の列を同時に使うほうが真に大きな環を生む。

[開予想] 一列 $w$ の試験では $W=\langle1,w\rangle$ を取る。零項を許す。
第一説が下限を落とす場合と、第二説が全入力と一致する場合を切り分ける。
比較は極の最大次数だけでなく、$Q/R$ 自体について行う。$b=d$ かも独立に検査する。
二元体で $h=7,c=6$ の単項式と $\lambda=1,1+\pi^i$ だけでは 37、
任意の二位置を足すと 38 に達した。一番目で選べる全ての単元に広げても差が残るか、
構成に使わなかった二進の整数や奇素数で同じ縮約が通るかを測る。
二番目より三番目が大きくなる例が一つでもあれば、何を同時に動かす必要があるかを測り直す。

[開予想] **多成分への格上げ。** (15.7) は $h\ge2,\ D\ge2$ なら
$F_D(k,1)=1+F_1(k/(\pi^{h-1}),1)$ とも書ける。
桁の最後にある自由度を一回余計に使えることを、一般の幅に拡張できるか。
先の幅 2、$h=4$ での二成分の 8 が、$2+6$ と $7+1$ の両方で読めた。
$F_D(k,c)$ の厳密値について次の予測を区別する。

| 説 | 全入力で予測する最大値 | $D=2,h=4,c=3$ | $D=2,h=5,c=4$ |
| --- | --- | --- | --- |
| 成分内で異なる日を混ぜれば全ての桁を伸ばせる | $(h+1)c-1$（$c\ge2$） | 14 | 23 |
| 最後の一桁を一成分の検査から外し、試験の幅を一度足す | $c+F_1(k/(\pi^{h-1}),c)$ | 13 | 20 |
| 幅が大きくても一日しか増えない | $1+F_1(k,c)$（$c\ge2$） | 12 | 20 |

[開予想] この表の $h=3$ の一成分の値には上限 (15.11) と、
$W=\langle1,w\rangle$ で $w=t^c,t^{c-1},\pi t^c,\pi t^{c-1}$ の四要求を使う。
半径 $4c-3$ と仮定する。$j\ge0$ を降順に $A=2c-1+j,\ B=A+c$ とし、
$\pi t^{c-1}$ の要求で $B$ 次の係数が $(\pi^2)$ に入る。
$B+c-1>4c-3$ で、もう一項は $A+1$ 次から来るためである。
次に $\pi t^c$ で $A$ 次が $(\pi)$ に入り帰納が閉じる。残る二要求で定数が落ちる。
$h=4,5$ の数は (15.11) による。全ての辺で列の位置と向きを独立に変え、
一成分の最悪例を使う列と、余分な一成分に異なる遅れを課す列も組み合わせる。
これらの説は、単に一例が予測より小さいだけでは退けない。
