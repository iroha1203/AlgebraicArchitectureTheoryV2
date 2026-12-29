# G-144　後続の変更が分かる前に、どの修復手段を共有できるか

[研究目標](../goals/G-144-aat-change-containment-and-structural-decoupling.md) ・ [AAT の第 4・7 問](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md)

<a id="overview"></a>
## 今回の変更が届く範囲と、独立に出荷できる範囲

[紙上証明済み・査読通過] **第 11 回。** 先の読取りを知らずに候補をまとめて発行する。
各段の未処理の差の総次元を $D$ とすれば、**どの $D$ 要求に限っても有界なら全要求でも有界**。
測定する付値と要求を組にした試験も $D$ 個で足りる。二変数だけで $D-1$ 個では失敗する。
[定理と混合行列式](#joint-valuations) ・ [非線形な補正と観測順](#ordered)
・ [104 期の交換](#handover)

[開予想] **設定 B の大予想**は [三部門の (12.1)](#trace-cost)。
承認記録のエントロピーの和を $S$、基準積分布からの相対エントロピーを $L_*$ とする。
候補の行列の二次モーメントを所定の形に抑え、全許可上で積の跡が $\lambda>0$ なら
$S+2L_*\ge4\log_2\lambda$。成立すれば X1 の全奇数長で承認率が決まり、
8,192 区画・1,024 件、一部門 1,056 バイトでは少なくとも 54 件の分担変更が必要になる。
[壁](#obstructions-10) ・ [主判断](#primary-choice) ・ [B 単独の判定](#round-ten)

[開予想] **全体は未達。** 有界性の定理から所定の期間に必要な半径をどこまで抑えられるか。
[査読と 7 条件・固有要件](#round-eleven) ・ [第 9 回の非可換な固定系](#local-choices)

[反証済み no-go] [第 6 回の達成判定](#verdict)は撤回した。
(7.20) は C 固有の障害を動かさず、(7.1) は可換群で主要項を失い、当時の採否は無条件で決まった。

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
| B　[§3](#splice) | 各案については許可を得られる | 別の部門の候補が変わっても手元の許可を使えるか |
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
$\mathrm{SL}_2(\mathbb F_q)$、偶標数での [X1](#reach) では $\log_2 q$ 単位で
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
一地点一件につき各記録 $c=\max(1,\lceil\log|U|\rceil)$ ビット以下の追加であり、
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
を作る。この群で同じ左剰余類に入る $g,h\in B_0$ の各対に対し、
$hg^{-1}$ の生成元とその逆元での表示を一つ用意する。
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
従って先の有限の道の推論が全て使え、$B_0$ 内で色が一致することと同じ左剰余類に入ることが一致する。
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
 \begin{aligned}
   \lambda^2\mu(U)&\le\sqrt{M_1M_2M_3},                                       \tag{12.2}\\
   \lambda^2 \sum_x\mu(x)
      \max_{z\in D:\,x_i\in B_i(z_i)\ \forall i}
           \sqrt{q_1(z_1)q_2(z_2)q_3(z_3)}&\le1.                                \tag{12.3}
 \end{aligned}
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
空の許可を除き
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
$\mathbb E T^4\le27d^6$ を得る。絶対値が $\sqrt{54}d^{3/2}$ を超える部分の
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

[開予想] **先に通る順序。** 零環でない可換 Noether 環について
$$
                            G\ \le\ L_k\ \le\ T,\qquad H_k\ \le\ L_k .          \tag{14.3}
$$
$G$ への向きでは、$U$ の写像のある基底入力で、出力のある座標が非零となる所を一つ取る。
入力の基底番号を各欄の担当とし、非零な出力の番号を現在の担当とする。
要求の後に (14.2) の分解を取る。その座標を零以外にする項が必ずある。
その項の $j$ は現在の担当と同じ番号を持ち、そこをどう替えても $f$ の値は同じである。
従ってその項自体を次に使えば、相手が選んだ新しい番号で非零を保てる。

[開予想] $T$ からは、葉では恒等写像を使い、各頂点で子の写像の値を
(13.12) の列として全ての $\Delta_a t_a$ の包を取る。
要求を持たない子が一つあればその番号の項を除いて生成できる。
$t_a$ が応答するならその分解を使え、掛けた行列式は他の子の欄だけを使う。
各子での全評価の $k$ 線形包が $V$ なら、多重線形性と標準基底での (13.12) により
親でもそうなる。従って (14.2) が成り立つ。

[開予想] $H_k$ への上界は次の通りである。各 $I_j$ の保証から (13.7) で閉じる
$k$ 部分加群 $W_j$ を取る。型を直和し、各生成元は一つの型だけに属するように取る。
$U$ の写像に各 $W_j$ の列を代入した値全体の $k$ 線形包を $W$ とする。
代入は $S$ 係数へ延長して行う。$W$ は各型の直和である。
一つの要求で (14.2) の分解を取れば、一つの型だけに属する列のスカラー倍から生成できるからである。
またこの分解に出る $v_j f$ について、$f$ の基底入力での値に任意の標準基底を掛けたものが $W$ に入る。
これらの係数は全て合わせて単位イデアルを生成するから、標準基底は全て $W$ に入る。
任意の現在の要求で分解し直したとき、$v_j$ の応答に $f$ の値を掛ければ、
現れる全ての発行先も同じ $W$ に入る。$v_j$ を取り替えても他の入力を使う $f$ は変化しない。
自由係数には同じスカラー倍を使う。半径は購入額の和以下である。

[開予想] **必要な被覆。** $D$ 個以下の要求の集合がどの $I$ にも入らなければ、
相異なる担当をその要求それぞれに割り当てる。最初の担当がこれらの一人でなければ、
最初の応答の後でその一人に替える。毎回今の担当の要求を出し、選んだ欄にない要求の担当へ移す。
その欄は二度と応じられなくなるので $G=\infty$。逆は §13.12 の木による。
この場合 $H_k$ も無限大であることは次節で確認する。

### 14.5　任意の応答戦略を多重線形空間へ戻す

[開予想] **体上の正確な答え。** $k$ が体なら、任意の $D$、任意の購入表、任意の正整数費用について
$$
                               \boxed{ H_k=L_k }.                              \tag{14.4}
$$
下限には、初めから一つの型だけを使う。出力を取る選択肢は多く、
一つの要求の全ての読取りが後続になり得る。上の節の上界の構成から出発せず、
§14.3 の交換を繰り返す系からこの空間自体を取り出す。

[開予想] 半径 $r\ge0$ での保証を仮定する。各部門 $I$ について、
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

[開予想] **次数の分離。** $X_{Ia,l}=x_{Ia,l}^{c_I}$ とし、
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

[開予想] **これ以上列を増やせない所を取る。**
各新しい列を高々一回だけ用いる次数のうち、$W_\alpha\ne0$ で重み
$\sum_{Ia}c_I\alpha_{Ia}$ 最大のものを一つ選ぶ。
最初は標準基底がある。この重みは $r$ 以下なので各部門には未使用の新しい列が残る。
$W_\alpha$ の元に各要求で応答し、先のように次数を選ぶ。
$a$ が標準基底であれば、$b$ に未使用の新しい列を選んだとき、
$u_{Ia}\ne0$ なら今より重い、かつ各列を高々一回使う非零状態ができる。
変数の冪を掛けることは単射なので、これは不可能である。
従って表現に使う $a$ は今ある新しい列のいずれかだけである。

[開予想] $W_\alpha$ を、使った列を変数とする多重線形写像の空間と読む。
$p$ の分解に現れる各 $v_{Ia}u_{Ia}$ は $b=a$ という実際の候補であり、
同じ $W_\alpha$ に属する。しかも $u_{Ia}$ はその列の変数を一つも含まない。
従って $U=W_\alpha$ として (14.2) を得る。非零空間なので体ではこれで十分である。
購入費は $r$ 以下であり、上界と合わせて (14.4) となる。
無限大の場合も各 $r$ に対して同じ論証ができる。

[開予想] **係数環を替えるとき。** (14.5) の構成も次数の分離も体を必要としない。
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

[開予想] **線形空間の検査。** 体上の固定欄で $W=\sum C_j$ から始め、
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

[開予想] **係数を変える。** (14.4) は体を部分環に持つ任意の $k$ で成り立つ。
多重線形写像の係数を準同型で送れば (14.2) の分解も係数の単位イデアルも保たれる。
像の係数で生成して使えばよい。体の拡大での可否は両方向で一致する。
(14.6) が有限回の和と交わりで停止し、体の拡大はこれらを保つからである。
部分体に上界、剰余体に下界を適用して挟めばよい。
この範囲には非被約環や、素標数または有理数上で定義された非線形な関係を持つ環も入る。
整数や一般の混標数については、この論法だけでは足りない。

[開予想] **四要求の費用の決定。** 二成分で全ての対を一度ずつ、計六欄使う場合、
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

[開予想] 例えば $12$ を二度買うと、$123$ と $124$ をそれぞれ三辺で保証し、
$34$ と合わせて三つのうち二つに現れる要求を取ればよい。
従って **$D=2$、四要求なら**
$$
                 H_k=L_k=T=\sum_I c_I+\min_I c_I .                           \tag{14.8}
$$
§14.7 の $4,5$ をまとめた六部門の場合、(14.2) での二条件は同じである。
下界には二つの要求を同じ式としてよく、上界の木では両方に同時に応じられる。
従ってそれぞれ費用 1 ならやはり 7 である。

[開予想] **要求を一つ、成分を一つ減らす。** $D\ge2$ とする。
体上で (14.2) の解があるなら、要求 $e_*$ を含む欄だけを残し、その各欄から $e_*$ を削り、
残りの要求に対して $D-1$ 成分で解がある（使えない欄は除く）。
実際、$e_*$ に対応できない欄を外側と呼ぶ。
$U$ の非零な基底係数のうち、外側で入力が第 $D$ 基底**以外**の個数が最小のものを選ぶ。
出力が第 $D$ 成分なら $e_*$ によって分解し、§14.4 のように
今使える一欄と出力をともに第 1 成分へ移す。外側の個数は変わらない。

[開予想] 外側の入力をその基底のまま全て固定し、内側のうち第 $D$ 基底だった欄も固定する。
残る入力と出力を最初の $D-1$ 成分に制限・射影した空間は非零である。
各要求での分解のうち、固定した第 $D$ 基底の項は射影で零になる。
外側で他の番号に固定した欄の項が残るなら、その項のその入力と出力だけを第 $D$ 成分へ替えられ、
先の最小性に反する。従って内側の可変な欄からの分解だけが残る。
割り当てのない欄は固定した非零係数での入力を代入すればよい。
余った使用可能な欄を戻すには、その各欄に一つの座標関数を掛ける。
こうして主張を得る。

[開予想] **全ての $D\ge2$ での差。** $n=D+2$、全ての $D$ 元部分集合の表では、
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

[開予想] **係数を分けて測る。** 五要求を今度は列の空間から交わり、
二元体とは独立に、整数・有理数・奇標数でも検査した。整数では行の最高の位置をそろえ、
係数が割り切れない間だけ互除法を続ける。後に加えた側の成分を同時に記録しておくと、
消えた列から両側の交わりが求まる。最後の判定では単に階数を比較せず、
更新前の列が全て更新後の整数の包に戻ることも確かめる。
重み $(5,4)$ の階数 102 だけが残り、出力係数の最大公約数は 1 となった。
重み $(6,3)$ では担当の移動で残る 235 通りからどの非零の写像も得られない。
従って (14.7) の適用範囲の中でさえ、成功する担当の配置を選んでから
その位置の係数を非零として持ち上げる方法は常には通らない。

[開予想] **行列式で直接測る。** 全ての辺を一つずつと出力記号 $o$ を並べ、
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

### 14.10　二成分の全ての要求数を解く

[開予想] **一つの点だけ残す。** (14.7) は $D=1,2$ で成り立つ。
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

[開予想] **どの要求にも分解できる。** $x\notin r$ のときだけ調べればよい。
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

[開予想] **完全な費用表。** $D=2$ の全ての二要求を試験する場合、二要求では一部門、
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

### 14.11　一部門につき変数の列を一本にする

[開予想] **全ての $D$ 元部分集合を試す場合の、独立の下界と逆向き。**
この表では、係数環を問わず、重みの選び方にもよらず、(14.7) の二つの等号は同値である。
さらに (14.5) で各部門に新しい列をただ一本だけ置いた**一つの系**で、
半径が合計以内であるかだけを問えばよい。この系の半径を $R^*$ と置き、$C=\sum_J c_J$ と書くと
$$
 C\le R^*\le H_k\le L_k,\qquad
 R^*=C\quad\Longleftrightarrow\quad H_k=C\quad\Longleftrightarrow\quad L_k=C .
                                                                            \tag{14.11}
$$
この主張には $n\ge D$ だけでよい。任意の重み一組での成立から全ての重みでの成立が従う。

[開予想] **直接の証明。** 各部門 $J$ の変数列を $v_J$、標準基底と合わせた $k$ 線形包を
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

[開予想] 重み付き次数が最高の非零成分 $W_\alpha$ を一つ取る。
(14.12) で標準基底に掛けられた係数がその次数に寄与すれば、
同じ係数を変数列に掛けてさらに高い次数の非零の元ができる。
従って $W_\alpha$ は、各 $e$ で $J\ni e,\ \alpha_J\ge1$ の項 $v_J a$ に分解でき、
これらの項も $W_\alpha$ に入る。ここでは一つの列を二回以上使っていてもよい。

[開予想] 任意の $A=\{e_1,\ldots,e_D\}$ に対し $\alpha_A=0$ と仮定する。
$e_l\in J$ である変数 $X_{J,l}$ だけの総次数を数え、
$W_\alpha$ の非零係数を持つ単項式でのその最小値を $d$ とする。
各項 $v_Ja$ について、$J\ne A$ だからある $l$ で $e_l\notin J$ となる。
その第 $l$ 成分を見ると、$a$ の全ての単項式のこの次数は $d$ 以上である。
しかし各 $l$ で要求 $e_l$ を選んで分解し、第 $l$ 成分を見ると必ず数える変数が一つ掛かる。
全ての成分の最小値が $d+1$ 以上となり矛盾する。従って全部門で $\alpha_J\ge1$。
同じ議論は要求を制限したとき、その中の全ての $D$ 元部分集合について通る。
特にこの系は各部門について $R_J=c_J$ を実現する。

[開予想] 半径 $C$ で足りれば、最高の多重次数は全部門ちょうど 1 に限られる。
その成分は (14.2) を満たす。しかもその全係数が真のイデアルに入るなら、
それを含む極大イデアルで割って $W$ の像を取ると、標準基底を含み (14.12) を満たすのに
最高次数が $C$ より低くなる。これは今の下界に反する。
従って係数は単位イデアルを生成する。これで (14.11) が従う。
このとき得た (14.2) には費用が現れない。
全ての係数環を一度に扱うには、整数上で重み 1 の場合を解けば十分である。
一本の列というのは全部門を一度ずつ使う下限との一致を調べるためであり、
これを超える費用を測るときに何本あっても同じとはいっていない。

[開予想] **有限の検査の意味。** 有限個の変数と有限個の欄で、どんな接続規則にも十分かを調べられる。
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
これは $n\le D+1$ を強制する。従って (14.7) の全域で木の費用は合計を超える。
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

[開予想] **独立な検査。** 別の反証担当者は、二成分では出力辺 $ab$ を一つの組として、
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

[開予想] **重なりの大きい任意の次元。** $D\ge2,\ m\ge2$ とする。
$s=Dm+1$ 個の部門から $s-m$ 個を選んだ全ての場合を要求名とする。
各名について選ばれた部門はその要求を試す。
$D$ 要求に共通する部門を任意に指定した一つだけにできる。
実際、残りの $Dm$ 個を $m$ 個ずつに分け、順に一組ずつ外せばよい。
どの $D$ 要求にも共通部分がある。
一つの出力欄と $D$ 本ずつの $m$ 組に分け、出力の列に各組の行列式を掛けた全ての写像を取る。
要求に出力欄が含まれないなら、少なくとも一組が丸ごと含まれる。
(13.12) でその組の列を出力にし直せば、全ての項がまたこの形になる。
係数 1 の代入もある。従って $H_k=L_k=\sum c_I$ である。

[開予想] この表の樹形での費用は任意の重みで合計を超える。
重複なしに全ての要求を保証できるなら全ての葉が必要で内部頂点は $m$ 個である。
内部頂点が $t$ 個の部分木は高々 $t+1$ 枚の葉を無効にすれば根を無効にできる。
葉だけなら一枚。内部なら、二つの子を選び帰納的にその両方を無効にすればよい。
$t\ge2$ では、内部頂点を持つ子を少なくとも一つは選ばずに済むので $t$ 枚で足りる。
よって全体で $m$ 枚までの葉を落とせばよく、それを外す要求があるから矛盾する。
これは §14.6 の五欄の例を全次元で説明する。
(14.7) では、どの二つの異なる要求の指定にも同じ組み替えを使えるほどには欄が重ならない。

[開予想] **最小性の検査。** 二成分で、同じ欄を重複させずに使う木が存在しないのに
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

<a id="old-evidence"></a>
## 第 1〜6 サイクルの結果と検算

<a id="old-overview"></a>
## 閉路をもつ並列承認の予想

[開予想] **承認を共有すると、どこまで修復が安くなるか。**
中央で一つの承認を選ぶと、各部門はその範囲で相手を読まずに候補を替えられる。
例えば複数の変換を合成した結果を検査するとき、隣の二部門が同じ点を受け渡す。
この二部門を別々に監査すれば両方が点を記録する。一緒に監査すれば点は一つで済む。
ところが変更を届ける集計先には、それぞれの部門が別の値を選べる。
この二種類の情報が同じ記録をどれだけ使うかを、一つの不等式で測る。

[開予想] **中心式の最短の形。** 長さ 2 以上の巡回語を有限個使う。
語ごとに非自明な有限群を選び、各位置にその群の元を独立な入力欄として置く。
隣り合う位置は別部門で、離れた位置や異なる語に同じ部門が何度現れてもよい。
一部門内では全ての値をまとめて一候補とする。承認は各部門の非空な許可範囲の直積で、
その中のどの入力でも各語の積が単位元と異なる。任意の空でない承認表の和集合を $U$、
全入力での一様確率を $\mu$ とする。
$M_I$ は部門集合 $I$ が表から読み取れる**許可範囲の組の種類数**。
$I$ に価格 $u_I\ge0$ を与える。辺は巡回語の隣り合う位置ごとに一本とし、末尾と先頭も結ぶ。同じ二部門の間の辺も重ねて数える。
一辺の価格は、そのどちらかの端に触れる全ての
$I$ の価格を一度ずつ加え、1 で切ったもの。各語 $w$ で最も高い二辺を外した総額を $F_w$、
その群の非自明な複素既約表現の最小次元を $D_w$ とする。このとき
$$
       \boxed{\displaystyle
       -\log_2\mu(U)+\sum_I u_I\log_2 M_I
              \ \ge\ \sum_w F_w\log_2 D_w .}
$$
これは [任意の分布と出力先を含む (7.1)](#joint)、
[任意の有限 Law に対する検査 (7.2)](#repair-inspection)、
[整数上で最小横断数を 2 から 1 に下げる再設計の下界 (7.20)](#tau-equivalence)
のどれとも全称命題として同値である。最後の同値は (7.3) の枝の合併、三つの集計先、
§7.23 の欄数と実行条件を課した再設計に関するものである。**一般の場合は未証明**である。
(7.20) は個々の設計に対しては必要条件を与える。
公開された全ての要求を実行できても、発行済みの一つの承認の中で選び直せる集計先は狭まり得る。
範囲を超える変更には再承認が要る。

[開予想] **先に読みたい結果。** [六回の探索の結論と査読結果](#verdict) を末尾にまとめた。 実装を作る向き、既に証明できる逆向き、予想に依存する判定を分けた。

| 問い | ここまでに得た答え |
| --- | --- |
| 並列に変更するにはどの登録率が要るか | [§6.9](#reach)、[§7.8](#threshold)。三角形 X1 の共通率は予想の下で既知下界 $1/2$ から達成値 $2/3$ へ。四角形で共同の上限を課した場合は、三つの損の予測 $0,1,2/3$ のうち $2/3$ が無条件で最適 |
| 公開候補型で未知の接続先への A1 交換が通るか | [§7.13](#cutoff)。接続後の $C_*$ の非悪化を比べる。[§6.8](#exchange) の群の条件を満たす語に集計先を付け、全許可組を覆う表では、救済用の行を含めて三条件で判定できる。二案の試験で全案数に足りる。型を一つまとめるだけで必要な登録数が変わる |
| 既に全件を処理できるとき、一欄に下げられるか | [§7.20](#one-less)。五部門で十組中どの九組に率の上限 $23/4$ を課しても一欄で全件に届く。十組とも同じ上限にすると予想の下で処理割合の損は指数で $1/14$。[§7.21](#entropy-gap) で九組以下の同時検査の限界を証明 |
| ラッパーを足す案と、集計を共用する案をどう選ぶか | [§7.10](#choice)。三部門の出荷で 18 回までは通常の二欄を選ぶ（18 回で同額）。19 回からは集計を共用する一欄が安い。全件の判断は無条件で、安価な枠だけで 75％ を扱えないという保証は条件付き |
| どこで証明が止まるか | [§7.16](#proof-failures)。記録変数のエントロピー制約を全て使っても足りない例と、相互情報量に替えると破れる安全な行。[独立検算](#joint-tests)と[鋭さ](#sharp) |

[開予想] **探索の順序。** 最初の四回は [極大直積](#counter)、[案件の組替え](#splice)、
[中間空間](#incidence)、[試験の重み](#weighted) の順で、次の予想に何を残したかを記す。
[第 5 サイクル](#cycles) では部門単独の価格を使う [(6.10)](#central)、
[第 6 サイクル](#joint) では重なり合う部門集合を同時に調べる (7.1) を問う。
[他の問題との照合](#cross)、[先行結果との比較](#comparison) も参照されたい。
損の値は、処理できる割合 $\theta$ を $q^{-nE}$ の形で測ったときの指数 $E$ を指す（[§6.12](#exponent)）。
各証拠ラベルは、別のラベルまたは節が始まるまで、直後の表・式・導出・検算を含む。
「検算前」の予測は固定時のもの。条件付きの証明は、仮定から結論への含意だけを指す。

<details>
<summary>§§1–3　極大直積の省略、案件の組替え、部門別の再使用</summary>

<a id="first"></a>
## 1　何を別々に選び直せるか

[開予想] 有限の候補名をもつ Atom を部門別に $X_i$ とする。固定した Law を満たす実現の公開像を
$R\subseteq\prod_i X_i$ とし、まず空でない有限関係を扱う。一つの承認とは空でない
$S_i\subseteq X_i$ の組で $\prod_i S_i\subseteq R$ となるもの。各部門は承認後に自分の値を
$S_i$ 内で自由に替える。承認前に全体を調整できる。承認の族が $R$ を覆えば全ての現行案を扱える。
各 $i$ で使う異なる $S_i$ の数を $M_i$ とする。将来の要求は空でない候補集合 $L_i$ の組で、
$\prod_i L_i\subseteq R$ とする。一つの承認で $L_i\subseteq S_i$ を全て満たせるかを問う。
今の案が決まった後で承認を変更する場合は別に費用を数える。

### 1.1　判別入力と予測（検算前）

[開予想] 三説の次の強い形を比較する。極大は各辺の包含順による。隠れた型に承認の番号を一つ置き、
各 $i$ の所属関係だけで公開の $R$ を置換する。全型に等号と各値の指定を許す。
交換は [n1032 §4.1 の A1](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md) で全案数を比較する。
現在の案は一点、変更要求は独立に選べる候補の集合である。

| 検算前の予測 | 三値の $x\ne y$ を各行一本の極大直積で覆う | $xy=0$ を二値で評価し両方の極大直積を用いる |
| --- | --- | --- |
| H1　極大直積による点の被覆が共通条件 | 交換も全変更要求も通る | 両方通る |
| H2　交換を保っても、全変更要求には極大直積の全てが要る | 交換のみ通る | 両方通る |
| H3　異なる極大直積の重なりは、構造層の導来順像を保つ実装で全変更要求と両立しない | 全要求には不足 | 二つの承認を残す実装がない |

[開予想] 最初の入力で一列の要求を落とせば H1、交換を落とせば H2 の当該予測を退ける。
二番目は承認を異なる指定点として保持する固有な中間空間を構成できれば H3 を退ける。
さらに、極大直積の部分族が点を覆うだけで交換が常に通るかを、三値二部門の他の関係で試す。
全要求を扱える場合、承認番号を部門別の型へ分割して同じ辺を再利用しても交換が通るかも調べる。

### 1.2　出発点の照合

[反証済み no-go] 局所的な観測だけからの推論を退ける。以下は各原典から使う結果である。今回の紙上の主張と検算は §2 以降に分ける。

| 舞台 | 一致する観測と分かれる結果 | 固定するものと選び直せるもの |
| --- | --- | --- |
| A　[空間](../../docs/note/n1029_locality_of_irreversible_change.md) (90), (101) | 任意の有限期間の公開列も単因子も同じで、整数の係数 2 は初期位置だけで済み、3 は位置 $n$ が第 $n$ 期に必須。非線形の (101) では先読みの有無で差が発散 | 観測済みの履歴で一致する選択を要求する。次期の情報で確定値を動かせない |
| A　[交換](../../docs/note/n1031_irreversible_change_and_distributed_detection.md) §§7.4a, 9.6 | 三値に一項制約を加えても複写による矛盾表は同じ。二つの二値型をつなぐと差が出る。別例では六欄のうち一行の追加で他部門の記録が不足 | 公開型を固定し外部は任意。番号の対応を忘れた後で再取得できない。A13 は型数・値数・関係の項数から**計算できる**案数上限を問う |
| B　[独立承認](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md) X1, X6 | 同じ位数の巡回群と特殊線形群で一部門対残りの可否表は同型。共同の辞書は一方が有界で他方が発散する | 中央は全案から承認を選べる。各部門はその後自由に取り替える。中央の表の件数と各部門の辞書サイズを分ける |
| C　[硬直化](../../docs/note/n1026_archsig_v0_6_0_technical_debt_first_principles.md) Lab 2, 4, 5 | 一時仕様を撤去して Law に適合しても次の費用は履歴で異なる。別の世代混在例では完了時の 21 倍 | 基準実現と有料の変更単位を固定する。公開仕様が同じでも変更を許す内部箇所を選び直すと最小費用が動く |

[開予想] [n1040](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) 第 4 問の数値の照合には
[n1033 §7.1–4](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md#aat33-first) の式 (I) を使う。
同節の表の $k=3$ 列では、三部門共通率は $\log_2 q$ 単位で下界 $1/2$、構成 $2/3$。
n1040 第 4 問に記された $\log_2(5)/9$ と $1/3$ とは異なる。
この報告では、目標カードと X1 の原式に合わせて $\log_2 M_i/(n\log_2 q)$ を使う。
閉路上の対応番号を先に凍結する
[n1030](../../docs/note/n1030_the_cost_of_irreversible_integration.md) の記録費用とは承認を選ぶ時点が違う。

<a id="counter"></a>
## 2　同じ公開像でも、承認を分割すると交換を失う

### 2.1　全ての案数に効く反例

[反証済み no-go] **H1。** 三値の $x\ne y$ で各行の直積 $\{x\}\times(X\setminus\{x\})$ を使う。
各列を一つに固定し他方に二値を要求すると落ちる。一方、承認の番号は第 1 入力そのものなので、
どんな保存演算の組も第 1 成分を番号に使えば延びる。H2 のこの予測は通る。

[反証済み no-go] **交換だけでも極大直積の部分族では足りない。**
各型に等号と全ての一項の値指定を置く。$b$ 項保存演算は、関係の $b$ 行に各列の型の演算を施すと
関係に戻る演算族であり、値指定により冪等になる。
[n1032 A1](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md) を使うと、置換前の各公開演算族 $f$ について、
各内点が $f$ で、葉 $x_j$ への道に第 $j$ 枝が現れる順序木のうち一つで、置換後にも延びる演算を作れればよい。
逆向きは所属関係で $R$ を定義できるため自動である。

$R=\{00,01,10,12,21\}$ に次の三つを使う。

$$
 A=\{1\}\times\{0,2\},\quad B=\{0,1\}\times\{0\},\quad
 C=\{0,2\}\times\{1\}.
$$

第 1 型を 0 が底で 1 と 2 が比較不能の半束、第 2 型を鎖 $0<1<2$ とする。
各列で交わりを取ると $R$ を保つが、$A,C$ からは省いた極大直積 $\{0\}\times\{0,1\}$ 全体が出る。
所属関係を守る出力の番号がない。どの許容木でも第 $j$ 枝を反復した先の葉は $x_j$ だから交わりは不変。
任意の $b\ge2$ でも延長から引数を $(x,y,\ldots,y)$ にすれば同じ矛盾となる。

[紙上証明済み・査読通過] **採用した極大直積で全点を覆う反例では五点が最小。** 落ちる像の入る極大直積 $M$ は省略されている。
一点の極大直積は省けない。四点以下なら $M$ は一方向 $i$ の線である
（四点の面なら全体を尽くす）。各点には $i$ 値を保つ別の外点が要る。実際その点を覆う極大直積は
$i$ 以外でも変化しなければ $M$ に含まれる。従って二点ずつの場合だけを考えればよい。
選んだ極大直積が $i$ で変動すれば、$M$ に触れるものは $M$ 全体を含み、外の二点だけを結ぶものは
四点を直積にする。いずれも矛盾である。従って入力の各直積の $i$ 値は一つで、像が $M$ 内なら
一点だけになり被覆される。

[反証済み no-go] **同じ辺を同じ名前で使うとき。** $R=\{000,100,110,101\}$ で $*$ を両値と書く。
全極大直積は $C=(*,0,0),D=(1,*,0),E=(1,0,*)$。番号を各部門の辺の名前に分け、
名前の組にこの三つだけを許す。各列の最小値を使うと $(D,C),(C,E)$ の出力はいずれも
第 1 辺が両値を含むので $C$ である。よって第 2 部門で $(*,0)$ は $0$、第 3 部門で
$(0,*)$ は $0$ に写る。すると $(D,E)$ は冪等性により $(1,0,0)$ に写るしかないが、この組はない。
この一組を加えると各部門の辞書は二項のままで承認表が三行から四行になる。

[紙上証明済み・査読通過] 追加後は全案数で交換が通る。全入力直積は $100$ を含み、各辺の像も冪等性により
対応する基準値を含む。$100$ を含む安全な直積はちょうどこの四つである。各部門は相手に問い合わせず
自分の辺の像をそのまま返せばよい。入力が全て同じ辺なら各辺が単点か全体なので元の辺を返す。

[紙上証明済み・査読通過] 極大直積を全て使う分割では、二部門なら各辺が相手の許容集合を一意に決めるので極大直積の番号を復元できる。
三点以下で全てが単点なら各値に元の演算を使える。変動する直積があれば極大直積は高々二つで、
各部門の辺への写像は単射か定数。一つの番号への延長を部門別に降ろせる。従って四点、三部門が最小である。

### 2.2　重なりを残す

[紙上証明済み・査読通過] **中央に一つの型を持つ場合。** 承認族を**極大直積の全体**とする。入力直積の各辺の像の積は
$R$ に入る。出力を作る各列の入力を独立に選んでも、元の各行が直積内にあるからである。
像を含む極大直積を一つ選べば番号への延長となる。対角では元の直積を含み、極大性から一致する。
全案数を一度に扱う構成である。全変更要求の受理に各極大直積が必要なことは、それ自身を要求すれば分かる。

[反証済み no-go] 非極大な承認の追加は交換を壊し得る。
$R=\{0,1,2\}\times\{0\}$ に全体と $\{0,1\}\times\{0\}$ を置く。
第 1 型で 2 を底とし 0 と 1 が比較不能な半束の交わりを使う。
二番目の番号二つから値 2 が出るが、冪等性で番号を替えられない。
これは全ての極大直積を含む例である。

[反証済み no-go] **H3。** $xy=0$ の二値の公開解を整数上の三つの開閉成分として表す。
二つの極大直積の両方に属する $00$ 上を射影直線に、他の二点上を射影零空間にする。
各番号を該当する座標点として指定できる。固有射で、射影空間の構造層のコホモロジーから
$\mathcal O\to\mathbf R\pi_*\mathcal O$ は同型である。二つの離れた点を置くだけでは $00$ 上で関数が二つに増える。
ここで許可の名前として数えるのは指定した座標点である。射影直線全体から二つの離散的な名前を読み分ける正則写像は、連結性から存在しない。

<details>
<summary>最小例の再現。Python 3 の標準ライブラリだけで、中央の出力と部門別の全出力を別に探索する</summary>

[反証済み no-go] 最初の二行は点数・採用数・極大直積数・各点の重複数。続く二行は極大直積数と
（中央、部門別）の可否、末尾は一組追加後の可否。

```python
from itertools import product, combinations

def subsets(X):
    return [frozenset(a) for r in range(1,len(X)+1)
            for a in combinations(sorted(X),r)]

def cells(a):
    return set(product(*a))

def maxima(R):
    masks = [subsets(set(S)) for S in zip(*sorted(R))]
    safe = [a for a in product(*masks) if cells(a) <= R]
    return [a for a in safe if not any(cells(a)<cells(b) for b in safe)]

def flat(x,y):
    return x if x==y else 0

def press(R,D,f):
    assert set().union(*map(cells,D)) == R
    assert all(tuple(g(x,y) for g,x,y in zip(f,a,b)) in R
               for a,b in product(R,repeat=2))
    local = [sorted(set(a),key=sorted) for a in zip(*D)]
    def choices(i,A,B):
        W = {f[i](x,y) for x,y in product(A,B)}
        return [C for C in local[i] if W <= C and (A!=B or A==C)]
    def can(a,b,c):
        return (a!=b or a==c) and all(
            g(x,y) in C for g,A,B,C in zip(f,a,b,c)
            for x,y in product(A,B))
    central = all(any(can(a,b,c) for c in D) for a,b in product(D,repeat=2))
    V = {(i,A,B):choices(i,A,B) for i,S in enumerate(local)
         for A,B in product(S,repeat=2)}
    def ok(values):
        t = dict(zip(V,values))
        return all(tuple(t[i,A,B] for i,(A,B) in enumerate(zip(a,b))) in D
                   for a,b in product(D,repeat=2))
    return central, any(map(ok,product(*V.values())))

for R in [{(i,j) for i in range(3) for j in range(3) if i!=j},
          {(0,0),(0,1),(1,0)}]:
    D = maxima(R)
    rows = [a for a in D if len(a[0])==1] if len(R)==6 else D
    print(len(R),len(rows),len(D),
          sorted(sum(x in cells(a) for a in rows) for x in R))
R = {(0,0),(0,1),(1,0),(1,2),(2,1)}
D = maxima(R)
print(len(D),press(R,[a for a in D if a[0]!={0}],(flat,min)))
R = {(1,0,0),(0,0,0),(1,1,0),(1,0,1)}
D = maxima(R)
print(len(D),press(R,D,(min,)*3))
extra = (frozenset([1]),frozenset([0]),frozenset([0]))
print(press(R,D+[extra],(min,)*3))
```

```text
6 3 6 [1, 1, 1, 1, 1, 1]
3 2 2 [1, 1, 2]
4 (False, False)
3 (True, False)
(True, True)
```

</details>

[開予想] 残すのは全極大直積への延長と、同じ公開像での二つの最小反例である。
点の被覆だけで交換と修復の双方を保証する説明を退ける。
次の問いは **許可の共通部分をどう残せば、全案数での交換と、部門別に選んだ承認の貼り合わせの両方を回復できるか** である。

### 2.3　判定

[反証済み no-go] **第 1 サイクル。** 検査したのは §1.1 の具体化である。H1 と H3 は反例があり、
H2 で残った必要性は極大直積それ自体を要求するだけで証明できる。
独立反証は三値二部門の各半束、二値三部門の全冪等二項演算、二値四部門の最小値などで行い、
§2.1 の二例へ縮約した。独立査読の結果を分けて示す。

| 査読 | 中心 | 部分結果 |
| --- | --- | --- |
| 厳密性 | Major finding。二通りの証明が止まる強い命題には達していない | No major findings。§2.2 を極大直積の全体に限定。隠れ演算表からも二例を再確認 |
| 新規性 | Major finding。全ての直積を要求する下界は点の承認の下界に移らない | No major findings。最小反例と中央への延長 |
| 工学 | Major finding。変更費用の規則が必要 | No major findings。四点例では各辞書の大きさを保って表だけを変えられる |

[開予想] 七条件のうち、一般性と最小反例を次の候補の材料に残す。中心については 1–7 のいずれも認定に使わない。

<a id="splice"></a>
## 3　同じ部門に別々の案件を渡す

### 3.1　次の判別入力（検算前）

[開予想] 同じ辺を複数の承認で使うと、相手部門を見てから局所的な出力を決められない。
その制約を **同じ列を複数の案件の組合せで使う** 場合にも課す。公開の型を $X_i^n$ とし、
各列に同じ $R$ を課した一つの関係 $R^n$、各型の等号と全値の指定を置く。
一値型は定数を代入して除く（関係をその座標で切るので、残った型への一項制約も保つ）。
中央の番号一つを使う版と、部門別の名前と承認表を使う版を比べる。部門 $i$ の費用は
$\log_2 M_i$、一度に処理する件数は $n$。現在点の承認だけを要求し、他の承認への切替はここでは許さない。

| 説 | 四値の不等式を二件まとめたとき | 三部門で下記の $R_*$ と全ての安全な組を使うとき |
| --- | --- | --- |
| I　点の費用と交換後の費用は等しい | 両部門とも 12 項で足りれば交換にも足りる | 部門別でも交換可能 |
| II　各列の承認を独立に選べることが全て | 二案の交換で各 16 項以上 | 一件なので極大直積の辺だけで足りる |
| III　案件の組替えと、同じ辺の像を他部門で共用することが別々に効く | 12 項で点を承認できても交換には各 16 項以上 | 第 1 部門に交わりを加える必要がある |

[開予想] 最初は四値の二対二分割三通りのうち、両列で同じ分割を使い、向きを各列で自由にする。
二番目は $A=\{0,1\}, B=\{0,2\}$ とし

$$
 R_*=\{(x,j,j):0\le j<3,\quad x\in A\ (j=0,2),\ x\in B\ (j=1)\}.
$$

各辞書を極大直積の辺にし、安全な全ての組を認める。二つの後続部門で最小値を使い、
第一部門で 0 が底の平坦な半束の交わりを使う。
一つ目で 12 項と 16 項が分かれれば I、二つ目で不延長なら II を退ける。
加えて、各部門の最大許可範囲の非空な交わりを全て残せば、任意の有限関係で延長するかを試す。
列ごとの選択が費用を決める説は、三値の不等式と非可換群の積での独立な変更にも適用する。

### 3.2　どの交わりを残すか

[反証済み no-go] $R_*$ の極大直積の第 1 辺は $A,B$ だけである。後二部門は同じ $j$ を持つため
単点しかない。$A,B$ の順に入力すると、後続の $j$ が $0,1$ なら答えは $0$ で、$2,1$ なら $1$。
同じ二つの辺の像を入れる名前は $A\cap B$ に含まれなければならない。
第 1 型に $A\cap B=\{0\}$ があればこの例は回復する。従って II の後半を退ける。

[紙上証明済み・査読通過] **部分命題（全案数の構成）。** 任意の非空有限関係で、各部門の極大直積の辺を
空でない族の非空な交わりで閉じ、安全な組を全て許す。部門別の名前を使っても、全案数で元の系と交換できる。

第 $i$ 部門で、他の値 $y$ を固定した許容集合を $R_y$ と書く。空でない $R_y$ は
$R_y\times\{y\}$ を極大化した直積の辺であり、逆に極大直積の辺はこのような集合の交わりである。
共通の相手を持つ空でない $L$ の閉包を
$$
       c_i(L)=\bigcap_{y:L\subseteq R_y} R_y
$$
とする。許された直積の一辺をこの閉包に広げても安全だから、一辺ずつ全てを広げられる。
保存演算 $f$ の部門別の出力は

$$
       (S^1_i,\ldots,S^b_i)\longmapsto c_i(f_i(S^1_i,\ldots,S^b_i)).        \tag{3.1}
$$

各辺は単独で承認に現れる。実際、共通の相手の各単点を順に閉じればよい。
従って任意の入力列に §2.2 の像の積が共通の相手を与える。
各 $R_y$ は他部門を $y$ に固定しているので冪等な保存演算で閉じる。
同じ辺を反復すると像がその辺に一致し、閉包でも変わらない。
これで値指定と所属を含めて隠れた全型に延びる。逆向きは公開像の一致から従う。

[紙上証明済み・査読通過] 極大直積の異なる辺の数を $m_i$ とすると、全ての変更要求を扱うための
辞書の項数は $m_i$ 以上であり、$\min(2^{m_i}-1,2^{|X_i|}-1)$ 以下に構成できる。
例えば群 $G$ の順序積が単位元でない関係（部門数は二以上）では、
任意の空でない真部分集合 $S\subset G$ が極大直積の一辺になる。
他の一辺に $G\setminus S^{-1}$、残りに単位元を置き、極大化しても $S$ は広がらない。
従って全要求には各部門で $2^{|G|}-2$ 項が必要十分である。

[反証済み no-go] **独立反証で縮めた五点例。** $R=\{000,010,101,121,211\}$。
第 1、第 3 部門は極大直積の辺が単点で、最小値を取る。
第 2 部門の辺は $A,B,\{1\}$、演算は §2.1 の平坦な半束の交わりで、公開関係はこれらの演算で閉じる。
第 2 部門への入力 $B,\{1\}$ の像は $\{0\}$。
他の部門の対が $11,00$ なら出力は $00$ で許容集合 $A$、
$11,21$ なら $11$ で許容集合 $B$ である。$\{0\}$ の名前がなければどちらにも使える出力がない。

[紙上証明済み・査読通過] 極大直積の辺で安全な組を全部使うとき、五点は最小である。
(3.1) から反例には辞書に入らない非空の二辺の交わりが必要である。
その二辺を $P,Q$、共通の値を $a$、片方だけの値をそれぞれ $b,c$ とする。
極大性から $P$ の相手で $c$ を許さない $u$、$Q$ の相手で $b$ を許さない $v$ があり、
$(a,u),(b,u),(a,v),(c,v)$ は相異なる。四点ちょうどなら、$u,v$ が一部門だけで異なる場合、
$\{a\}\times\{u,v\}$ が極大となり交わりが入る。二部門以上で異なる場合、
辞書で作れる安全な組は $P\times\{u\},Q\times\{v\}$ だけである。
相手側は単点のまま、注目する部門は入力の辺列から相手の列を復元し、
その出力が $u,v$ のどちらかに応じ $P,Q$ を返せば、全ての保存演算が延びる。

### 3.3　二案の交換から現れる案件の分割

[紙上証明済み・査読通過] **部分命題（組替え）。** $n$ 件の $R^n$ を覆う承認表 $D$ を固定する。案件集合 $J\subseteq[n]$ で、
$J$ は第 1 案から、補集合は第 2 案から取る公開演算を全ての部門で用いる。
この演算が隠れた型に延びる $J$ の全体を $\mathcal B$ とする。表の一行は一つの直積である。
中央でも部門別でも次が成り立つ。

1. $\mathcal B$ は集合のブール代数である。その原子（最小非空元）の分割を $\mathcal P$ とする。
2. 各行の各辺は各 $P\in\mathcal P$ への列射影の直積に等しい。
3. $D$ の各行を $P$ に射影し、得られた直積の中で包含極大なものだけを $Q_P$ に残す。
   **表 $D$ は $\prod_P Q_P$ の全行を含む**。各 $Q_P$ は $R^{|P|}$ を覆う。特に
   $$
       M_i(D)\ \ge\ \prod_{P\in\mathcal P} M_i(Q_P).                         \tag{3.2}
   $$
4. 逆に任意の分割で、各部分に一つずつ点を覆う辞書を置き直積を取ると、部分を単位とする
   全ての組替えを許す。これらの組替えを要求したとき、各部門の容量上限を満たせるかは、
   部分ごとの辞書の対数費用の和が上限以下になるかで決まる。

**導出。** 入替えで補集合、組替え $s_J(s_K(u,v),v)$ で交わりが得られる。
射影は常に延びる。これらの合成を隠れた型にも同じ順で行える。
同一の承認行を二度置き、許された具体値だけを異なる二つに取ると、隠れた名前が冪等性で変わらない。
よって各辺は組替えに閉じており、各原子の値を一つずつ取り込んで 2 が出る。
違う承認行を入れたときには、出力行は組み替えた直積を**含む**。
各原子で指定した $Q_P$ の行を実現する入力行を一つずつ使えば、最終出力は全原子で指定した射影を含む。
どれも射影表の中で極大なので一致する。2 により行自体が定まる。
射影は全点を覆い、極大化でも失わない。直積の異なる辺の数は掛け算になる。
逆は部門別の名前も行も原子単位で組み替えればよい。

[紙上証明済み・査読通過] 列ごとの射影は許容木で不変である。
実際、ある列で選択された枝をたどり続ければその番号の葉に着く。
従って二案の交換なら $\mathcal P$ は単点分割である。
ここまでは $R$ に対し閉路長、単調性、次数、係数の仮定はない。
列によって関係と型が異なっても、非空な直積であれば同じ証明が通る。

### 3.4　案数と件数を分ける

[紙上証明済み・査読通過] **部分命題（打切りと容量）。** 一件の $R$ の任意の正の項数の冪等保存演算が
全部門で共通の一つの射影であるとする。任意の $n$ と承認表で、未知の全接続先での全案数の
交換に二案の検査が十分である。交換可能な一件当たりの部門別費用領域は、
一件の点被覆の費用ベクトルの凸包の上閉包に等しい。固定 $n$ では $n$ 個の平均の上閉包を取る。

実際、$R^n$ の $b$ 項演算の各出力列は一件の $bn$ 項演算と読める。
これは $R$ を保ち、全入力を同じ値にすると冪等性もある。従って一列の一案の射影である。
公開型が二値以上なら、任意の語を $b$ 回反復したときにその語に戻ることから、列はその出力列に限る。
一値型ではどの選択でも同じである。こうした全部門共通の列ごとの案の選択は、
二案の組替えの合成で作れる。これで二案から全案数へ延びる。
必要費用は (3.2)、十分性は任意の一件被覆の積、一件当たりの極限は有理比率による配分から従う。
ここで凸包を取るのは $\log_2 M_i$ のベクトルである。

[紙上証明済み・査読通過] **適用判定。** この仮定を有限表で判定するには、一件で高々
$\max(3,\max_i|X_i|)$ 項を調べれば足りる。最初の反例の項数を $b>3$ とすると、
引数を二つ同一視するたびに共通射影を得る。
入力の添字の二分割で、同じ部分では同じ値を与える。
どちらの部分から出力値を取るかは引数の同一視で一意に決まり、全部門に共通である。
一方を選ぶときその部分を勝ちとする。三分割も $b$ より小さいので同じく
ただ一つの部分を選び、二分割への全ての併合で選択は保たれる。
二つの勝ちは交わる（互いに素ならその二つと残りに分ける）。
勝ちを含む集合は勝ちである（補集合との交わりを見る）。
全体も勝ちとする。勝ちを二分すればどちらかは勝ちだから、単点の勝ちがあり、
全ての二分割がその添字を選ぶ。
二引数を同一視したどの射影もその添字を含む類を選ぶ。
$b>\max_i|X_i|$ なら、各入力は少なくとも一か所重複するので元の演算も共通射影となり矛盾。
全てが一値のときは直接成立する。この検査は任意の件数・任意の承認表を一度に扱うための十分条件である。
一般の二系を比較する A13 の有効性は残る。

[紙上証明済み・査読通過] **既知部分の切り分け。** (3.1) の閉包は形式概念分析の二重導出である。
適用判定は最小項数の非射影を同一視で調べる既知の議論と同型で、二案打切りも
[n1032 §4.2 A2](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md) に入る。
実際、各 $X_i$ に巡回群を任意に入れると、列ごとの射影は $X_i^n$ の直積群への準同型である。
ここで得た追加の制約は、**置き換える前の承認表自体に** (3.2) の全行が強制されることである。

### 3.5　非可換な閉路への適用

[紙上証明済み・査読通過] **部分命題。** 有限群 $G$、$|G|\ge3$、部門数 $k\ge2$ とする。
$R_G=\{(g_i):g_1\cdots g_k\ne 1\}$ は §3.4 の仮定を満たす。
他の部門を単位元に固定し、二部門の片方の入力と出力を逆元で読み替えると、
同じ有限集合上で不等式を保つ冪等演算対 $f,g$ になる。

入力にない値を相手の定数にすれば、出力は必ず入力中の値である。
二項で $a\ne b, f(a,b)=a$ とする。すると $c\ne a$ で $g(c,a)=c$。
従って $d\ne c$ なら $f(d,c)=d$ である（$c\ne a$）。
第三値があれば出力を第 1 引数にする異なる第 1 値から同じ議論を反復でき、
任意の異なる二値について第 1 射影になる。相手も第 1 射影となる。
逆向きは引数を交換する。

任意の項数で、二分割ごとにこの議論を使うと $f,g$ 共通の勝ちが得られる。
任意の入力で出力値が現れる添字集合が負けなら、相手はその補集合に同じ出力値を置き、
残りに別値を置くことで不等式を破れる。二つの勝ちが互いに素なら二つの入力でそれぞれの勝ちに
同じ値を置き、残りに相異なる別の二値を置いてやはり破れる。
三分割に三値を入れると一つは勝つから §3.4 と同じ議論で単点の勝ちがあり、
全入力でその射影を取る。全ての対で射影の番号が一致する。

[反証済み no-go] **説 I。** 四値の不等式は上の二部門の例である。
一件で第 1 部門の各項 $S$ に対し相手を $X\setminus S$ まで広げてよい。
各値がどの $S$ に入るかを記した集合は相互に包含不能である。さもなければ一方向の不等な組を覆えない。
三項ではそのような集合は高々三つ。四つの単点を使えば十分で、相手部門についても同じ下界になる。
二件で交換を課すと各部門に $4^2=16$ 項以上が必要で、単点とその補集合の積で達成する。
一方、任意の異なる二値は三つの二対二分割のうち二つで分かれる。
二件をともに分ける分割が一つはある。各列の向きが二通りなので $3\cdot 2^2=12$ 項で全点を覆える。
この 12 は構成値である。

[紙上証明済み・査読通過] 件数を無限にした差も残る。四値では一つの長方形は高々四点を覆い、
一方の辺が同じものをまとめられるので各部門に $3^n$ 項以上が必要。
一件で有向の二対二分割を一様に選ぶと各点の被覆確率は $1/3$ である。
$n$ 件で独立に選び、$\lceil3^n(1+n\ln12)\rceil$ 行を使えば全点を覆う表が存在する。
従って二部門とも一件当たり $\log_2 3$ ビットを 2 ビットに引き上げるのが交換の費用である。
三値では同じ数え上げで一件の最大二点に対し六点を覆う必要があり、三本の行で足りる。
交換の有無で変わらない。

<details>
<summary>組替え、共通の辺と非可換群。標準ライブラリでの再現</summary>

[有限計算で支持された予想] 一件は極大直積を組み合わせ、最初に被覆できる本数とその本数の被覆数を出す。
二件では 12 項の構成に現れる二列を全て組み替えた数も出す。36 はこの構成の組替え後の数で、
全設計での最小は 16。splice は二行の順序対の数と組替えで欠ける数。二項対は定数入力との比較から許された出力を全て調べる。
S3 は三点の対称群で二項の射影の選び方八通りを照合する。末尾は五点例の第 2 部門での出力候補と延長数。

```python
from itertools import product, combinations, permutations
from math import prod

def subs(n):
    return [frozenset(t) for k in range(1,n+1)
            for t in combinations(range(n),k)]

def cells(a):
    return set(product(*a))

def disjoint_pairs(n):
    return {(i,j) for i,j in product(range(n),repeat=2) if i!=j}

def cover(q):
    R = disjoint_pairs(q)
    X = frozenset(range(q))
    boxes = [(a,X-a) for a in subs(q) if a!=X]
    for m in range(1,q+1):
        ok = [F for F in combinations(boxes,m)
              if set().union(*map(cells,F))==R]
        if ok:
            print("one", q, m, len(ok))
            return

for q in (2,3,4,5):
    cover(q)
U = frozenset(range(4))
P = [s for s in subs(4) if len(s)==2]
D = {(a,b) for a,b in product(P,repeat=2) if a==b or a==U-b}
def two(a,b):
    return cells((a,U-a)),cells((b,U-b))
def union(F):
    return set().union(*(cells(two(*d)) for d in F))
assert union(D)==cells((disjoint_pairs(4),)*2)
print("two",len(D),len(union(D)),len({(a,b) for a,_ in D for _,b in D}))

for rows in (D,set(product((s for s in subs(4) if len(s)==1),repeat=2))):
    assert union(rows)==union(D)
    print("splice",len(rows)**2,
          sum((a,b) not in rows for a,_ in rows for _,b in rows))

X = {(0,1),(0,2)}
R = {(x,j,j) for j in range(3) for x in ([0,1] if j!=1 else [0,2])}
for add in (False,True):
    masks = sorted(X|({(0,)} if add else set()))
    partners = {A:{j for j in range(3) if all((x,j,j) in R for x in A)}
                for A in masks}
    def meet(x,y):
        return x if x==y else 0
    def choices(A,B):
        need = {meet(x,y) for x,y in product(A,B)}
        ctx = {min(i,j) for i,j in product(partners[A],partners[B])}
        return [C for C in masks if need<=set(C) and ctx<=partners[C]
                and (A!=B or A==C)]
    print("common",add,choices((0,1),(0,2)),
          prod(len(choices(a,b)) for a,b in product(masks,repeat=2)))

# Idempotent pairs on disequality, using their necessary conservativity.
for q in (2,3,4):
    X = list(product(range(q),repeat=2))
    def mates(i):
        return [j for j in X if all(x!=y for x,y in zip(i,j))]
    N = {i:mates(i) for i in X}
    count = 0
    for v in product(*(sorted(set(x)) for x in X)):
        f = dict(zip(X,v))
        count += prod(len(set(i)-{f[j] for j in N[i]}) for i in X)
    print("binary pairs",q,count)

G = list(permutations(range(3)))
def mul(a,b):
    return tuple(a[b[i]] for i in range(3))
def legal(x):
    a,b,c=x
    return mul(a,mul(b,c))!=G[0]
R = [x for x in product(G,repeat=3) if legal(x)]
print("S3",len(R),[all(legal(tuple(p[i] for i,p in zip(z,zip(x,y))))
       for x,y in product(R,repeat=2)) for z in product((0,1),repeat=3)])

R = {(0,0,0),(0,1,0),(1,0,1),(1,2,1),(2,1,1)}
assert all((min(a,d),meet(b,e),min(c,f)) in R
           for (a,b,c),(d,e,f) in product(R,repeat=2))
for doubled in (False,True):
    M = [(0,1),(0,2),(1,)] + ([(0,)] if doubled else [])
    H = {L:{(i,k) for i,k in product(range(3),range(2))
            if all((i,j,k) in R for j in L)} for L in M}
    def whole(a,b):
        U = {meet(x,y) for x,y in product(a,b)}
        V = {(min(i,j),min(x,y)) for (i,x),(j,y) in product(H[a],H[b])}
        return [d for d in M if U<=set(d) and V<=H[d] and (a!=b or a==d)]
    print("five", doubled, whole((0,2),(1,)),
          prod(len(whole(a,b)) for a,b in product(M,repeat=2)))
```

```text
one 2 2 1
one 3 3 2
one 4 4 25
one 5 4 30
two 12 144 36
splice 144 96
splice 256 0
common False [] 0
common True [(0,)] 1
binary pairs 2 4
binary pairs 3 2
binary pairs 4 2
S3 180 [True, False, False, False, False, False, False, True]
five False [] 0
five True [(0,)] 16
```

</details>

### 3.6　いま設計で変えられること

[紙上証明済み・査読通過] 二チームが別々に識別子を選ぶ二案件で、候補は各四つ、各案件で両チームの選択は重複禁止。
同じ番号の承認を受けた後は他方の入力を読めない。承認の検索と表の保管は中央が引き受ける。
各部門での登録一項を 1、二案からの組替え時には登録済みの別の行を選んでよい。その後の再承認を禁止し、違反時の費用を無限大とする。
候補は §3.5 の二件共通の分割と、案件ごとに別の一件表を使う案である。
現行の 144 通りだけを試すと前者が 24 対 32 で採用される。
接続先が二案の第 1 列と第 2 列を別々に採れることを保証すれば、後者を採用する。
前者の 24 項を組み替えただけでは 72 項になるので、一件表から設計し直す。
これは登録費であり、12 と 16 は固定長ならともに四ビットである。
A1 の意味での交換には、接続先が公開型だけを読み、値の指定・等号・接続後の照合を許すことが要る。

[紙上証明済み・査読通過] 三値では組替えを課しても率が変わらず、四値では有意な差が残る。
逆に $R_*$ では一件で既に交わりが要る。従って案件間の組替えで消える節約と、
部門別の名前が不足するために失う交換は別々に検出できる。
ただし (3.2) だけでは、**組替えを課さない** X1 の下界は出ない。
またそれ自体は内部の有料変更を一つも減らさない。

[開予想] 残すのは (3.1)–(3.2) と
二案打切りであり、点被覆の費用と全交換の費用を常に同一視する説明を退ける。
次に判別するのは、**重複する承認を通じた内部の有料変更の節約にも、組替えを課さないときの
同じ容量下界が現れるか**である。

### 3.7　判定

[紙上証明済み・査読通過] **第 2 サイクル。** 説 I と II は反証された。III の区別を
(3.1)–(3.2) で説明できる。五点例は事前に作った六点の $R_*$ と異なる独立反証の入力である。
独立反証は半束と射影の組、複数件の長方形被覆、不等号の保存演算、非可換群の二部門切片を試した。
ここで必要なのは五点での破綻、四点以下での不可能性と四値での費用差である。

| 査読 | 中心 | 部分結果 |
| --- | --- | --- |
| 厳密性 | Major finding。III の両成分には証明があり、一般の A13 に対する二つの壁は未発見 | No major findings。別計算でも二件 12 項の欠落と五点例を照合 |
| 新規性 | Major finding。A2 と重なる打切り、組替えを仮定しない X1 は残る | No major findings。元の表の強制と費用差を残す |
| 工学 | Major finding。内部で何を有料にするかで障害は変わる | No major findings。採用を逆転させる項数と組替え時点を明記 |

[開予想] 同じ公開値の $x:0\to1$ に対し $m$ 個の有料欄全てを $x$ に等置する設計と、
一欄だけを $x$、残りを 0 とする設計を比較できる。公開の全ての承認と交換は同じで、費用は $m$ と 1 に分かれる。
次には有料欄を記録して比較する。中心の七条件のうち 1・2 は部分結果で実施、3–7 は未達である。

</details>

<details>
<summary>§§4–5　構造層を保つ貼り合わせと、登録を数える検査</summary>

<a id="incidence"></a>
## 4　重なる承認と、同じ公開実現の上に置ける変更

### 4.1　事前予測

[開予想] これまで承認は有限の表に載せた。次には公開実現の空間 $X=\operatorname{Spec} A$ に
**その承認のまま動ける閉部分** $Z_d=V(I_d)$ を置く。開集合上で $\pi:Y\to X$ が $Z_d$ を経由すれば、
その開集合では承認を替えずに済む。中間抽象には固有性と $\mathcal O_X\simeq\mathbf R\pi_*\mathcal O_Y$
を要求する。§2.2 の離散例から先へ進むため

$$
     Y_D=\{(x,[z])\in X\times\mathbb P^{D-1}: I_d z_d=0\ \text{for every }d\}
$$

を試す。ここで指数は行数から 1 を引いたもの。点 $x$ の上の射影座標の数は、ちょうどその点を扱える承認の数になる。
公開状態を固定し、同じ候補に対し実際に書き替える内部欄を数える。

[開予想] 重複数に依存しない検出法を比較する。有限な各部門に全台の確率を入れ、積確率を $\mu$ とする。
$U$ は承認された直積の和集合で、$T$ はそこで 1 となる任意の実関数。外での符号も大きさも自由である。
各部門で使った辺の指示関数の張る空間へ直交射影し、そのテンソル積を $P_D$ とする。
任意の正の階数の局所直交射影 $P_i$ に対する量も用意する。

$$
 L(T)=\sup_{P_i}\frac{\|(\bigotimes_iP_i)T\|_2^2}{\sqrt{\prod_i\operatorname{rank} P_i}}.
$$

| 説 | 公開空間を三本の直線の合併とし各直線を承認とする | 一部門に二辺 $\{0,1\},\{0,2\}$、他部門に共通の全体を置き、一様分布で $T=1$ |
| --- | --- | --- |
| 点の被覆と固定した承認の指示関数だけで足りる | 三軸でも同一平面の三直線でも保存する | $\mu(U)\le\|P_DT\|_2^2$ |
| 同時に貼れる関数と、局所空間の選び直しが効く | 三軸では保存、平面で原点を通る相異なる三直線では不可能 | 固定射影は不足、$\mu(U)\le L(T)\sqrt{\prod_i M_i}$ は通る |
| 重なりの損が常に残る | 原点で全て重なるためどちらも不可能 | 辺の張る空間から外れても被覆率には達しない |

[開予想] 区別する観測は、射影座標での開被覆上の関数と高次コホモロジー、ならびに上の二つの上界である。
平面では $x,y,x-y$ の零点を用いる。三軸だけで成功し、固定射影だけが落ちれば第二説を残す。
それとは別に、三値の非対角関係、四部門の重複する星形の辺、非可換群、局所環上の二次以上の式で試す。
最も強い未決部として次を壊しにいく。承認表そのものの可否を仮定してよいが、重複数と交わり方には制限を置かない。

$$
        \boxed{\quad \mu(U)\le L(T)\sqrt{\prod_i M_i}.\quad}      \tag{4.1}
$$

[開予想] 交換については別の検出力も試す。$m\ge3,\ X=\{0,1\}^m$ とし、$S$ は全て 1 の語を除いた集合、
$a_j$ は第 $j$ ビットだけ 0 の語とする。$\{X,S\setminus\{a_1\},\ldots,S\setminus\{a_m\}\}$ と
$X$ の所属関係を全極大直積で覆い、中央に $S\times\{X\}$ を追加する。
二案で十分なら二案又は全案数、対角の追加承認が新しい障害を作れば初めて失敗するのは $m$ 案と予測する。

### 4.2　どの閉部分を通るか

[紙上証明済み・査読通過] **部分命題（承認の射影空間）。** $A$ は単位的可換環、$D$ は空でない有限集合とする。
$Y_D$ は $X$ 上固有で、$z_d\ne0$ の標準開集合では $Z_d$ を経由する。
$\mathcal O_X\to\mathbf R\pi_*\mathcal O_{Y_D}$ が同型であるための必要十分条件は

$$
 0\longrightarrow A\longrightarrow\bigoplus_d A/I_d
 \longrightarrow\bigoplus_{d<e} A/(I_d+I_e)\longrightarrow\cdots
 \longrightarrow A/\sum_d I_d\longrightarrow 0                           \tag{4.2}
$$

の完全性である。矢印は制限の交代和。$x$ の剰余体上のファイバーは $x\in Z_d$ の数を $B(x)$ とすると
$\mathbb P^{B(x)-1}$ で、0 個なら空である。

**導出。** 射影空間の閉部分なので固有であり、体上では禁止した $z_d$ が 0 となる。
各標準開集合とその有限交叉はアフィン。従って大域切断の導来関手をその Čech 複体で計算できる。
総次数 0 の Laurent 単項式 $z^\nu$ ごとに直和分解する。正、負の指数の添字集合を $P,N$ とする。
空でない $J\subseteq D$ で $z_j$ を全て可逆化した項における係数は

$$
  \begin{cases}
    A/\sum_{j\in J\cup P}I_j & (N\subseteq J),\\
    0 & (\text{それ以外}).
  \end{cases}
$$

$\nu\ne0$ なら $P,N$ はともに非空。$p\in P$ を一つ固定すると $J$ と $J\cup\{p\}$ の間の写像は恒等。
$p$ の挿入位置の符号を付けた逆写像（$p$ のない項では 0）が縮約を与える。$N$ が空でないから
$p$ を消しても空集合へ出ない。$\nu=0$ で残るものに単位を加えたのが (4.2) である。
計算は $A$ の局所化と可換で、構造層についても従う。

[反証済み no-go] **平面での不可能性。** 体 $K$ 上 $A=K[x,y]/(xy(x-y))$ とする。
最初の二直線では 0、対角線では $x$ という関数は、二直線ずつのスキームとしての交わりで一致する。
全体で最初の二直線上 0 の多項式は $xy$ の倍数で、対角線上 $x$ にはならない。
どの $\pi$ でも開集合ごとに三直線のいずれかを経由すれば、引き戻した三つの関数は
重なりで一致し、$Y$ に一つの正則関数を作る。
単位が同型で固有なら $\pi$ は全射である。実際、像の外の開集合で構造層が消えてしまう。
各直線の一般点を持ち上げれば降りた関数は指定の三つと一致するはずで矛盾。
この障害は (4.2) の最初の関数の貼り合わせにあり、射影空間を他の中間抽象に替えても消えない。
二つなら $\bigcap I_d=0$ の下で (4.2) は常に完全なので三つが最小である。
対して三本の座標軸では、定数項を共有する三つの一変数多項式はその和から定数項の二倍を引けば降りる。
高次の項も次の分解で消える。点だけの被覆では区別できない。

[紙上証明済み・査読通過] **同時に初期化できる Law。** 係数環を $B$、有限な変更箇所を $V$ とする。
各 $v$ を初期値へ戻す $B$ 代数自己準同型 $e_v:A\to A$ が冪等で互いに可換であるとする。
$S\subseteq V$ だけを使う閉部分は $\prod_{v\notin S}e_v$ の核で切る。
加群として $A=\bigoplus_{F\subseteq V} A_F$、
$A_F=\operatorname{im}(\prod_{v\in F}(1-e_v)\prod_{v\notin F}e_v)$ である。
$A_F A_H\subseteq A_{F\cup H}$ で、$S$ への制限は $F\subseteq S$ の項だけを残す。
ゆえに (4.2) は $A_F$ ごとに $F\subseteq S_d$ となる承認を頂点とした単体の増大余鎖複体になる。
**$A_F\ne0$ の全ての $F$ を覆うことが必要十分**である。
この場合は縮約が係数環上で分裂しており、$B$ の任意の変更後も保存する。
平坦性・被約性は要らない。初期化の交換則がない場合の十分性には (4.2) 自体が使える。

[反証済み no-go] 一点だけの台を保っても $A=K[u]/u^2,\ I=(u)$ では $u$ を失う。
また $B$ の変更と $X$ 上の任意の基底変換は違う。
例えば $K[x,y]/xy$ の二軸を $x=y$ に引き戻すと両イデアルが $(x)$ になり、この一例に帰着する。
従って正則関数の保存と、任意の試験環の全ての点の持ち上げは分ける。


### 4.3　局所変更を他部門と独立に実行するための必要十分条件

[紙上証明済み・査読通過] **表示と費用を固定する。** 部門 $i$ に一つ以上の入力欄を持たせる。以下で「口」と呼ぶのは
候補を一つ選ぶ入力欄で、一部門に複数あればそれらも独立に選ぶ。候補名 $v$ にその口の名前も含める。
全ての口に一つずつ候補を与える許可組の集合を $R$ とし、各候補は少なくとも一度許可されるとする。
$K$ は許可組の部分集合全体からなる単体複体。$V_i$ は部門 $i$ の候補名の集合、$V$ はその直和集合。
一つの承認は各口に非空の候補集合を指定し、その全ての組合せを許すものとする。
$S_i$ は部門内の指定の束、$S=\bigcup_i S_i$ と書く。数えるのは口別の総数ではなく、部門別に使い回す
束の種類 $M_i$ である。

[紙上証明済み・査読通過] 非零可換環 $B$ 上で、$v$ に $w_v\ge1$ 個の独立な変更値 $u_{v,j}$ を持たせる。
同じ候補の全ての欄を 0 に戻す操作を初期化とする。まず公開空間を

$$
 A_K=B[u_{v,j}]\big/\left(\ \prod_{v\in F}u_{v,j_v}:
                    F\notin K,\quad 1\le j_v\le w_v\ \right),\qquad
 X_K=\operatorname{Spec}A_K                                                   \tag{4.3}
$$

とする。重み 1 なら Stanley–Reisner 環である。これは当該変更を同時に行うことを禁ずる Law であり、
例えば候補が三つずつでただ一組を禁じるだけでも、各二者試験が通る三次障害となる。
複雑な許可表を作る前段の Law は単調でなくてよい。許否の計算を省けるとは主張しない。
一つの候補に関する他の整数多項式の応答は、例えば $r_{v,j}=u_{v,j}+u_{v,j}^2$ を追加の公開量として読める。
以下の一般化では積で書けない制約も扱う。

[紙上証明済み・査読通過] **比較対象を辞書から独立に定義する。** 任意の固有な $\pi:Y\to X_K$ で構造層の単位が同型となるものを候補とする。
特定のブローアップの形、既約性、滑らかさは要求しない。一つの剰余体上の原点の上で調べる。
点 $y$ で $u_{v,1}$ の引き戻しが局所環で 0 でないとき、その候補は $y$ のどの近傍でも消えない。
このような候補の全体を $S(y)$ とする。点での値は全て 0 であることに注意する。
次の検査を行う。

1. 異なる口で消えない候補を一つずつ任意個選べば、引き戻した $u_{v,1}$ の積も 0 でない。
   これは他部門を読まずに変更を合成するときの必要な検査である。
2. 全ての口が残った点で、各 $v\in S(y)$ の変更値の各単位方向を、それぞれ部門内の有料欄で出せる。
   他部門の欄と承認状態は凍結する。一欄は一つのスカラーであり、点ごとに固定した微分で公開量に写る。
   一部門で用意できる欄は $h_i$ 個。ここでは像に入ることを検査し、最少何欄で出せるかは別に測る。
   **既に許された組**に対しては、同じ局所手順で実際の変更も同時に実行できることを要求する。
   すなわち選択した候補の集合が $K$ の顔である場合を検査する。これだけでは独立に選び直してよいとはいえない。
3. 登録費は全ての口が残る点で得た **包含極大な**
   $S(y)$ の部門別制限の種類を一単位として測る。各極大な範囲で同じ制限に同じ局所手順を使える実装を求める。
   使用範囲を狭く告知するだけなら種類を増やさない。異なる許可リストを一つの万能プログラムで解釈しても
   リストが異なれば別に数える。登録と実行の費用を混ぜない。

[紙上証明済み・査読通過] **部分定理（任意の中間空間からの下界、逆構成付き）。**
この検査を通り、部門 $i$ の種類数が $m_i$ 以下となる中間抽象が存在するための必要十分条件は、
$R$ を覆う承認表で

$$
       M_i\le m_i,\qquad
       \sum_{v\in S_i} w_v\le h_i\quad(\text{各行、各 } i)                     \tag{4.4}
$$

となるものがあることである。必要性には 2 の一次での可解性だけでよく、十分性では
任意の $B$ 代数に値を取る同時変更まで実現し、各単位方向を一欄で出せる。

**必要性。** 体への特殊化で問題になるときは、一つの体 $k$ を持つ $B$ の素点を選ぶ。
各許可組 $F$ に沿って、その $u_{v,1}$ を全て $t$、残りを 0 として
$\operatorname{Spec} k[[t]]\to X_K$ を取る。単位と固有性から全射である。
一般点の上の一点を取り、その閉包の像は閉じているので原点上のある $y$ を含む。
$y$ の局所環で $u_{v,1}$ は $v\in F$ なら消えない。一般化した点で非零だからである。
従って $F\subseteq S(y)$。検査 1 と (4.3) から $S(y)$ 内でどの組合せを取っても許される。
有限なので極大なものだけで全許可組が覆われる。
部門ごとに $v\in S_i(y)$ の各単位方向は線形独立であり、検査 2 の同じ微分の像に入る。
階数は $h_i$ 以下。これは非線形な内部実装に対しても有効な制約である。
種類数の主張は検査 3 から従う。

**十分性。** (4.4) の表で $I_d=(u_{v,j}:v\notin S(d))$ とし $Y_D$ を作る。
初期化分解の非零部分はちょうど $K$ なので (4.2) が完全である。
原点上で $z_d\ne0$ となる行の集合を $J$ とする。その局所環では
$S(y)=\bigcap_{d\in J} S(d)$ である。含まれない座標は定義式により消える。
逆に同じ剰余体上で $[z]$ をその値に保ち、共通部分内の任意の顔の各変数を独立な不定元にできる。
従って各変数もそれらの積も消えない。検査 1 が通る。任意の $B$ 代数上の実行には $B$ 上の行の座標点を使い、一般の $y$ からの実行は $\kappa(y)$ 代数で行う。
各行の座標点では行そのものが現れ、
他の点で現れる極大な範囲は増えない。
その行で部門ごとに候補名と欄番号順に有料スカラーを割り当て、$[z]$ を固定する。
一つの口から一候補を選べば異なる口の全ての組合せが顔になるので、任意の変更値がそのまま使える。
極大でない点ではそれを含む行の手順に従い、消えた候補は値を 0 に保つ。
これはアフィンな一つの局所手順を選んでからの実行であり、どの行かを射影空間上の一つの正則関数で読む必要はない。


### 4.4　非線形と整数で残る費用差

[紙上証明済み・査読通過] (4.3) で候補ごとに **任意の局所 Law**
$B[u_{v,1},\ldots,u_{v,w_v}]/J_v$ を入れられる。各座標軸を含むとする。
今度はその Law を満たす変更だけを要求する。例えば $6u_1u_2=0$、$u_1u_2(u_1+u_2-1)=0$、
$(u_1u_2)^2=0$ が入る。前者は整数上ねじれがあり、二番目では $(2,-1)$ が許可されても
$(1,-1)$ は許されない。初期化は依然可換、各許可組の軸だけを残す試験も使える。
従って (4.4) は同じ証明で必要十分である。単位方向の独立性だけを使う必要性と、
**許可された変更全体**を同じ欄で実現する十分性を分けている。

[紙上証明済み・査読通過] **費用。** 各 $u_{v,j}$ が $p\ge2$ 箇所の公開先に同じ値として現れる Law を置く。
一箇所を主欄にし他の $p-1$ 箇所をそれに等置すれば公開空間は変わらない。
候補辺は手で編集するスカラー欄で、値が変わったもの一つを 1 とする。出力の機械的な生成は
編集に数えず、生成の導入と保守には別の固定費を課す。承認と選択済みの局所手順を凍結する。
全候補に同じ $Y_D$ を用い、直結の有料欄もその承認の範囲内だけ開ける。直結は一つの変更値ごとに
$p$ 欄を持ち、等値の組だけ実行できる。微分の定義域も等値制約を満たす接ベクトルで、
表には等値を課す前の各欄の列を示す。上限はまず直結にも十分に取る。

| 候補 | 有料欄から公開先への微分（単一の変更値） | 要求 $o=(1,\ldots,1)$ の最小費用 |
| --- | --- | --- |
| 直結 | $p$ 本の単位列 | $p$ |
| 直結に $Y_D\times\mathbb P^a$ の自由なラッパーを重ねる | 直結に零列を追加 | $p$ |
| (4.4) の承認で同じ値を配る | $o$ を一列で出す | $1$。その承認で消える候補なら不能 |

[紙上証明済み・査読通過] 直結では等置した全公開先の値を正しく出すために $p$ 箇所とも書く。
体上の一次方程式では [定理 11.8 の線形代数](../../docs/aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md)
でこの数字が $\tau(\mathcal H_o)$ であることを直接検査できる。
各座標を読む双対元が直結の各単点を強制し、後者では $\lambda(o)\ne0$ なら必ず共用列を検出する。
一般の環でもこの選択した応答は原式に代入して同じ費用になる。全ての環で体と同じ双対分離が働くとは仮定しない。
複数の口の同時要求の費用は異なる欄なので加算される。
$Y_D\times\mathbb P^a$ は構造層を保存し、各点の実現可能な要求空間の増分 $\Delta E$ は 0、
相対接次元の増分 $\Delta G$ は $a$。後者の構成では点ごとに使える候補を絞るので、
全公開要求への微分の像は承認を課す前より縮み得る。三案の間では承認が同じため、像も同じになる。[n1027 定理 3.8](../../docs/note/n1027_shigure_v2_mathematical_foundations.md)
の埋め込みの仮定をここに流用していない。$\Delta E$ だけではこの二つを選べない。
単なる複製の解消だけなら全候補に共通欄を用意する案もある。
その案は原点で禁止組も全て同時に選べてしまい、検査 1 を満たさない。
(4.4) の下界は**変更を分けて実行できる**実装にかかる。

[反証済み no-go] **構造条件を落とす試験。**
検査 1 を落とすと、二口の各二値で一組を禁じるだけで恒等射が全候補を同じ点で扱える。
一つのリストでは両口の両候補を含む必要があり、禁止組を承認してしまう。候補の出現を要求する限り
一口または二口の一方が一値ならこの破綻はない。
一欄での実現を十分性で主張するのは、承認前の選定でなく変更の時点である。
同じ微分という条件を落として候補名で実行時に回路を別々に選べば、一口二候補で一スカラーを
どちらの出力にも振り向けられる。階数 2 の下界は消える。
有料辺を変えずにラッパーを足すだけで横断数が下がるという推論は $p=2$ で既に落ちる。


### 4.5　局所射影を最適化しても失うもの

[反証済み no-go] 一部門で二辺 $\{0,1\},\{0,2\}$ を使うと、定数 1 の射影は
$(4/3,2/3,2/3)$、一様測度での二乗ノルムは $8/9$ に留まる。全体を覆い、どちらの辺も省けない。
入れ子なら大きい方、互いに素なら和で足りる。二辺の重なりと両側の差が非空である最小例である。
局所空間を選び直せばこの場合は定数の直線でよい。

[紙上証明済み・査読通過] **二部門以下での (4.1)。** 一つの直積 $C$ では各辺の指示関数が張る直線を取り、
$\mu(C)\le L(T)$ である。二部門なら片方の同じ辺を使う全ての直積を一つにまとめられる。
従って $\mu(U)\le L(T)\min(M_1,M_2)$。一般にもある $i$ で $M_i\ge\prod_{j\ne i}M_j$ なら
他の辺を全て指定してから $i$ の辺をまとめれば (4.1) が成立する。

[反証済み no-go] **三部門での (4.1)。** 独立反証では 16 元の二元部分集合 120 個を使う例が出た。
以下ではその原因を先ほどの **二辺、三つの値** まで縮める。
減らすのは重なりを作る局所パターンであって、大きな表の総サイズの最小性は主張しない。

三値を順に $\{1\},\{1,2\},\{2\}$ とし、分布を $a=(3,1,3)/7$ とする。
$C_{ij}$ は二値の表す集合が交わるとき 1、それ以外 0 とし、
$W=\operatorname{diag}(\sqrt a)\,C\,\operatorname{diag}(\sqrt a)$ とする。
$a$ に従い独立に選んだ二つが交わる確率 $s=31/49$ は $\operatorname{tr}W^2$ に等しい。
$W$ の固有値は $(2+\sqrt7)/7,3/7,(2-\sqrt7)/7$。二乗して降順に $\lambda_1,\lambda_2,\lambda_3$ とすると

$$
 \max_{1\le j\le3}\sqrt{2/j}\,(\lambda_1+\cdots+\lambda_j)/s<0.987.          \tag{4.5}
$$

二つの辺で作る和集合は、最初の二つの固有方向に収まらない。一方向だけ取っても三方向を取っても規格化で損をする。
この損が他の二部門での射影の工夫で戻らないようにする。

**構成。** $H=10^{24},\ N=H^3$ とし、第一部門の入力は一様な $g\in[H]$ と分布 $a$ の $i$。
他部門は一様な $y,z\in[N]$。各 $(g,y,z)$ で独立に確率 $b=1/1000$ で作動させ、
作動時には独立な $j\sim a$ を選ぶ。$i$ を許すのは作動して $C_{ij}=1$ のときだけ。
各 $g$ に二つの辺を登録し、$j$ 内の各番号に対応する辺を $\{y\},\{z\}$ と組み合わせる。
従って $M_1\le2H,M_2,M_3\le N$。$p=bs$ とし、作動時は $T=C_{ij}$、停止時は
$T=-b(Ca)_i/(1-b)$ とする。許可上では 1、各座標の期待値は 0 である。

**同時に全射影を抑える。** 独立な三次元ブロック $V_{gyz}=(\sqrt{a_i}T(g,i,y,z))_i$ は
長さが 1 以下で、$v_{yz}=H^{-1/2}\bigoplus_g V_{gyz}$ と置くと

$$
 \Sigma=\mathbb E v_{yz}v_{yz}^{\mathsf T}
 \ \preceq\ \frac{b}{H(1-b)}I_H\otimes W^2.
$$

停止時の外積を、作動時の二次モーメントで抑えた。階数 $r$ の直交射影 $P$ に対し
$\operatorname{tr}(P\Sigma)\le .989p\sqrt{r/(2H)}$ となる。実際、上位 $r$ 個の固有値の和を使い、
$r=0,H,2H,3H$ では (4.5)、間は折れ線と平方根の凹性を使えばよい。
$A_P$ を行 $y$、列ブロック $z$ に $P v_{yz}$ を置いた行列とする。確率 $.99$ 以上で一斉に

$$
  \|A_P\|_{\rm op}^2\le .997\,Np\sqrt{r/(2H)}                                \tag{4.6}
$$

が成立する。$y,z$ を逆にした行列も含める。以下にこの確率評価を示す。
すると他部門の階数 $l,m$ の射影を掛けた全エネルギーは、片方を恒等に戻す二通りの評価によって
$\min(l,m)\cdot .997\,p\sqrt{r/(2H)}/N$ 以下。ここで直交基底表示で $v_{yz}$ にさらに $1/N$ が掛かる。
従って $L(T)\sqrt{2HN^2}\le .997\,p$。
一方 $\mu(U)$ は $HN^2$ 個の独立な $[0,1]$ 値（作動時 $(Ca)_j$、停止時 0）の平均で、
期待値 $p$。Chebyshev の不等式で確率 $.99$ 以上で $.998\,p$ 以上となる。同時に満たす表が存在する。

<details>
<summary>確率評価 (4.6) の導出。有限の表についての存在証明</summary>

[紙上証明済み・査読通過] 実直交射影を使う。単位ベクトル $t$ と $P$ を固定し、$a'=(g,z)$ ごとに
$W_{a'}'=\sum_y t_y V_{gyz}$ とおく。これらは独立で
$\mathbb E\exp\langle u,W'_{a'}\rangle\le \exp(\|u\|^2/2)$ である（有界な和への Hoeffding の補題）。
$Q=H\|A_P^{\mathsf T}t\|^2=(W')^{\mathsf T}B' W'$、
$B'=I_N\otimes P$、$R'=Nr$ と置く。$\mathbb E Q=HN\operatorname{tr}(P\Sigma)$ である。

$Q$ をブロック対角項 $D'$ と他の項 $F'$ に分ける。
対角ブロックの跡を $w_a$ と書くと $w_a\le3,\ \sum_a w_a=R'$。
各単位方向の $2k$ 次モーメントは両側の裾 $2e^{-x^2/2}$ の積分から $2^{k+1}k!$ 以下。
ブロックを対角化して重み付き Jensen の不等式を使うと $\mathbb E (D'_a)^k\le 2^{k+1}k! w_a^k$。
指数関数を展開し、一次まで引いて残る等比級数を足すと、$0\le u\le1/12$ で
$\log\mathbb E e^{u(D'-\mathbb E D')}\le16u^2\sum_a w_a^2\le48R'u^2$。

独立な公平コインで添字の部分集合 $J$ を作ると
$F'=4\mathbb E_J (W'_J)^{\mathsf T} B'_{J,J^c} W'_{J^c}$。
指数を平均の内側に移し、$C'=B'_{J,J^c}$ とする。まず $W'_J$ の指数モーメントから
$\mathbb E\exp(8u^2\|C'W'_{J^c}\|^2)$ で抑えられる。
独立標準正規ベクトル $G$ で $\mathbb E_G e^{4u\langle G,v\rangle}=e^{8u^2\|v\|^2}$ と書き直し、
$W'_{J^c}$ の同じ指数モーメントを使えば、これは $\mathbb E_G\exp(8u^2\|C'^{\mathsf T}G\|^2)$ 以下。
特異値 $\sigma_j\le1,\sum_j\sigma_j^2\le R'$ なので対数は
$-\frac12\sum_j\log(1-16u^2\sigma_j^2)\le16R'u^2$（$16u^2\le1/2$）。
両者を Cauchy–Schwarz で合わせて $0\le u\le1/24$ で
$\log\mathbb E e^{u(Q-\mathbb E Q)}\le128 Nr u^2$。

$\gamma=10^{-6}$、$u=\min(\gamma\sqrt{H/r}/256,1/24)$ とすると
$Q-\mathbb E Q>N\gamma\sqrt{Hr}$ の確率は
$\exp[-N\min(\gamma^2 H/512,\gamma\sqrt H/48)]$ 以下。
$t$ に半径 $.001$、各階数の $P$ に Frobenius 距離で半径 $\epsilon=\gamma/(N\sqrt H)$ の網を取る。
体積比から両向きの全組数は
$2(3H)\cdot2001^N(1+2\sqrt{3H}/\epsilon)^{(3H)^2}$ 以下で、和を取っても失敗確率は $.01$ より小さい。
$\|A_P^{\mathsf T}t\|^2$ は $P$ に線形な式で書けて
$\sum_z\|\sum_y t_y v_{yz}\|^2\le N^2$。従って $P$ を戻す誤差は $\epsilon N^2$ 以下。
$t$ を戻すと二次形式の上限の $.002$ 倍以内の誤差であるから、
$(.989p+2\sqrt2\gamma)/.998<.997p$ で (4.6) が出る。

</details>

### 4.6　承認を一つ増やして初めて落ちる案数を指定する

[反証済み no-go] **二案での打切りの一般化。** §4.1 の所属関係で $F_j=S\setminus\{a_j\}$ と書く。
$b<m$ なら、任意の $b$ 個の $S$ の元はどれか一つの $F_j$ に同時に入る。
第二部門をその $F_j$ に固定すると、どの冪等保存演算でも第一部門の像は $S$ に入る。
従って追加行を反復した対角入力では追加行をそのまま出力できる。他は §2.2 の極大化で延びる。

$m$ 案では、第一部門の出力の第 $j$ ビットを $\bigwedge_{i\ne j}(x_i)_j$ とする。
第二部門は全員一致ならその集合、それ以外なら $X$ とする。ともに冪等である。
$F_j$ が全員一致した場合、第 $j$ 入力は $j$ 以外に一つは 0 を持ち、その 0 は出力に残る。
よって $R$ を保つ。ところが $(a_i)_i$ にどの許容木を適用しても、根の第 $j$ ビットは 1 になる。
0 の起源は $a_j$ しかなく、各出現からの道にある第 $j$ 枝で消えるためである。
隠れた中央の番号が全て追加行ならその行に戻らねばならず、これは不可能。
従って初めての交換失敗はちょうど $m$ 案。全ての極大直積は第二辺が $X$ を含み、
$F_j$ の部分族を自由に選ぶことで $2^m$ 通り。
共有二型と中央の型の三型、最大値数 $2^m+1$、二項関係での下界である。
[A13](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md) の**計算可能な**上限は否定しない。

<details>
<summary>二辺の損、符号付き縮約、局所環と交換。Python 3.10 以上の標準ライブラリ</summary>

[有限計算で支持された予想] local は二つの局所 Law を同時に課したときの剰余環での解数、
veto は一組を禁じた二値の組の数と極大直積の数。
gap は確率証明の定数を有理数で外から評価し、巨大な乱数表を生成していない。
縮約の符号は六行まで全探索。直線は有限体ごとに相異なる三方向全ての一次制限を検査する。
最後に追加行の対角と葉の条件を直接調べる。

```python
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from operator import and_
from functools import cache, reduce

def costs():
    # Menu of scalar probes, exact costs in two nonlinear local laws.
    for n in (2,3,4,5,6,8,9,12):
        legal = [(u,v) for u,v in product(range(n),repeat=2)
                 if 6*u*v % n == u*v*(u+v-1) % n == 0]
        assert all((0,a) in legal and (a,0) in legal for a in range(n))
        assert all(sum(x!=0 for x in [u,v]*5)
                   == 5*((u!=0)+(v!=0)) for u,v in legal)
        print("local",n,len(legal))
    # Distinct registration budgets in an all-or-nothing 3-way veto.
    star = [set(t) for t in [(0,1),(0,2)]]
    ones = (F(1),)*3
    fit = (F(4,3),F(2,3),F(2,3))
    assert all(sum(ones[i]-fit[i] for i in s)==0 for s in star)
    print("fixed",sum(x*x for x in fit)/3)
    for k in range(2,7):
        R = set(product((0,1),repeat=k))-{(1,)*k}
        boxes = [set(product(*a)) for a in product(((0,),(1,),(0,1)),repeat=k)]
        safe = [b for b in boxes if b<=R]
        maximal = [b for b in safe if not any(b<c for c in safe)]
        assert len(maximal)==k and set().union(*maximal)==R
        assert all(sum(x in b for b in maximal)==1 for x in R if sum(x)==k-1)
        print("veto",k,len(R),len(maximal))

def gap():
    s = F(31,49)
    # Strict rational upper bound for sqrt(7)
    hi = F(2645752,1000000)
    assert hi**2 > 7
    c = (11+4*hi)/49
    ratios = [2*(c/s)**2, ((c+F(9,49))/s)**2, F(2,3)]
    assert max(ratios) < F(987,1000)**2
    b = F(1,1000)
    p = b*s
    assert F(987,1000)/(1-b)<F(989,1000)
    H = 10**24
    N = H**3
    g = F(1,10**6)
    eps = g/(N*isqrt(H))
    tail = min(g*g*H/512,g*isqrt(H)/48)
    def bits(x):
        return int(x).bit_length()
    lognets = bits(6*H)+N*bits(2001)+(3*H)**2*bits(1+2*(isqrt(3*H)+1)/eps)
    assert 12*N>lognets and (tail-12)*N>7 and 2**7>100
    assert H*N*N*(p/500)**2>100
    assert (F(989,1000)*p+3*g)/F(998,1000)<F(997,1000)*p
    print("gap",s,"tail",tail,"net bits < 12N")
def bits(mask):
    while mask:
        low = mask & -mask
        yield low
        mask ^= low

def cech_test():
    tests = 0
    # Nonzero homogeneous multidegrees matter only through their sign sets.
    # The map at chart J has coefficients in A / sum_{i in J union pos} I_i.
    for n in range(1,7):
        universe = (1<<n)-1
        for pattern in product((-1,0,1),repeat=n):
            pos = sum(1<<i for i,v in enumerate(pattern) if v>0)
            neg = sum(1<<i for i,v in enumerate(pattern) if v<0)
            if not pos or not neg:
                continue
            pivot = pos & -pos
            def diff(J):
                for bit in bits(universe ^ J):
                    yield J | bit, (-1)**((J & (bit-1)).bit_count())
            def h(J):
                if J & pivot:
                    assert (J ^ pivot) | pos == J | pos
                    yield J ^ pivot, (-1)**((J & (pivot-1)).bit_count())
            for J in range(1,universe+1):
                if neg & ~J:
                    continue
                coefs = {}
                for u,v in [(h,diff),(diff,h)]:
                    for mid,a in u(J):
                        for target,c in v(mid):
                            assert target and not neg & ~target
                            coefs[target] = coefs.get(target,0)+a*c
                assert {k:v for k,v in coefs.items() if v} == {J:1}
                tests += 1
    print("II: checked dh + hd = id on",tests,"admissible signed chart terms for 1..6 ideals")
    count = 0
    for q in (2,3,5,7,11,19):
        directions = [(1,t) for t in range(q)]+[(0,1)]
        for triple in combinations(directions,3):
            # Affine-linear restrictions at degree one have rank exactly two,
            # whereas three linear branch values can be chosen independently.
            assert all((x*w-y*z)%q for (x,y),(z,w) in combinations(triple,2))
            count += 1
    print("II: checked",count,"distinct field-line triples, all have degree-one defect 1")

def operation_test():
    for m in (3,4,5):
        top = (1<<m)-1
        X = (1<<(top+1))-1
        S = X ^ (1<<top)
        a = [top ^ (1<<j) for j in range(m)]
        C = [S ^ (1<<i) for i in a]
        def u(row):
            return reduce(and_, (v | (1<<j) for j,v in enumerate(row)), top)
        @cache
        def words(mask):
            return [bit.bit_length()-1 for bit in bits(mask)]
        @cache
        def advance(j, partial, mask):
            vals = {x & (v | (1<<j)) for x in words(partial) for v in words(mask)}
            return sum(1<<v for v in vals)
        def image(row):
            vals = 1<<top
            for j,mask in enumerate(row):
                vals = advance(j,vals,mask)
            return vals
        assert u(a)==top and all(u([x]*m)==x for x in range(top+1))
        assert all(image([c]*m) == c for c in C)
        checks = 0
        for b in range(1,m):
            for row in product(range(top),repeat=b):
                assert any(i not in row for i in a)
                checks += 1
        print("III: m =",m,"checked",checks,"shorter S-tuples, unanimity preservation, bad S tuple")
        if m<=4:
            rectangles = []
            for J in range(1<<m):
                left = reduce(and_,(C[j] for j in range(m) if J>>j&1),X)
                right = 1 | (J<<1)
                rectangles.append((left,right))
            rectangles.append((S,1))
            failures = 0
            for tup in product(rectangles,repeat=m):
                left = image([l for l,r in tup])
                right = reduce(and_,(r for l,r in tup))
                if len(set(tup))==1:
                    ok = (left,right)==tup[0]
                else:
                    ok = any(not (left&~l or right&~r) for l,r in rectangles)
                if not ok:
                    assert tup == ((S,1),)*m
                    failures += 1
            assert failures==1
            print("III: m =",m,"",len(rectangles)**m,"rectangle tuples; sole failure is the extra diagonal")
        if m==3:
            # State is (evaluated value, set of coordinates with some leaf
            # reachable by a path missing its own branch).
            leaves = [(a[j],1<<j) for j in range(m)]
            def compose(children):
                value = u([c[0] for c in children])
                bad = 0
                for j,(_,mask) in enumerate(children):
                    bad |= mask & ~(1<<j)
                assert value == top^bad
                return value,bad
            nodes = leaves+[compose(c) for c in product(leaves,repeat=m)]
            good = sum(compose(c)[1]==0 for c in product(nodes,repeat=m))
            print("III: m = 3",len(nodes)**m,"rooted terms up to height 2",good,"satisfy the all-occurrences condition and all fail")

costs()
gap()
cech_test()
operation_test()
```

```text
local 2 3
local 3 6
local 4 12
local 5 9
local 6 18
local 8 28
local 9 33
local 12 72
fixed 8/9
veto 2 3 2
veto 3 7 3
veto 4 15 4
veto 5 31 5
veto 6 63 6
gap 31/49 tail 62500/3 net bits < 12N
II: checked dh + hd = id on 13104 admissible signed chart terms for 1..6 ideals
II: checked 1441 distinct field-line triples, all have degree-one defect 1
III: m = 3 checked 56 shorter S-tuples, unanimity preservation, bad S tuple
III: m = 3  729 rectangle tuples; sole failure is the extra diagonal
III: m = 3 27000 rooted terms up to height 2 125 satisfy the all-occurrences condition and all fail
III: m = 4 checked 3615 shorter S-tuples, unanimity preservation, bad S tuple
III: m = 4  83521 rectangle tuples; sole failure is the extra diagonal
III: m = 5 checked 954304 shorter S-tuples, unanimity preservation, bad S tuple
```

</details>

### 4.7　どこへ戻るか

[反証済み no-go] 三説の判別入力では貼り合わせと射影の選び直しが共に効いたが、そのまま任意の表へ
拡張した (4.1) は落ちた。第一部門の複数の固有方向に不均等に分かれた量を、
射影の階数だけでは回収できない。二つの辺の交わりを縮めてもこの仕組みは残り得る。
任意の射影を許したことと、重みを連続に変えてよいことは違う。
この反例は [n1033 X1](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md) への反例ではない。

[開予想] 残すのは (4.2)–(4.4)、三部門での射影の損、交換の遅延である。
点の被覆だけでの関数の保存と、階数だけで全てを検出する説明を退ける。
次に判別するのは **固有方向を重み付きで同時に使えば、任意の重なりでも中間抽象に必要な登録数を抑えられるか** である。

### 4.8　圧縮と判定

[反証済み no-go] **第 3 サイクル。** 独立反証は (4.1) の確率反例と (4.2) の多重次数別の縮約、
$m$ 案の非延長を返した。重なりを作る最小の局所例と確率評価を §4.5 に残した。

| 査読 | 中心 | 部分結果 |
| --- | --- | --- |
| 厳密性 | Major finding。三部門で反証 | 検査 2 と反例の量称を修正後 No major findings。直接の共分散計算、到達値の閉包でも確認 |
| 新規性 | Major finding。X1 に使う有限不等式そのものが偽 | No major findings。中間空間からの逆算と有料欄の同時制限を残す |
| 工学 | Major finding。採用できる表を誤って落とす | 同じ承認で像と最少欄数を分離後 No major findings。剰余環四種、複製数三種で再計算 |

[開予想] **系譜。** 全点の承認 → 極大直積の欠落と部門別の名前の衝突 → 交わり (3.1) と案件の
組替え (3.2) → 局所で消える変更に注目 → (4.2) の貼り合わせと (4.4) の登録・欄数制限。
この経路に対して、(4.1) の射影と §4.6 の追加行が別々の反例になった。
(4.4) で極大な範囲だけを数えると §4.6 の追加行は見えない。そこで交換試験を省くことはできない。

| 七条件 | 第 3 サイクルの結論 |
| --- | --- |
| 1 | 中心は反証。有限環・異なる部門数・重複・非極大な承認で検査 |
| 2 | 部分結果で二辺、三直線、三部門、最初の失敗案数を特定 |
| 3 | 部分結果を証明。二つの射影の失敗は予想自体の反証 |
| 4 | 三説の判別後に残った第二説も強い形は偽 |
| 5 | C から B の表を逆算できた。奇環の下界は未達 |
| 6 | 同じ許可組・微分の像で有料編集 $p,p,1$。大規模な採用判断は未達 |
| 7 | 中心は全て差し戻し、部分結果は全て通過 |

<a id="weighted"></a>
## 5　承認の組を決める前に局所的な検査を選ぶ

### 5.1　何を重みにするか（検算前）

[開予想] §4.5 で失ったのは **同一の階数の中でも向きによって強さが異なること** である。
最初に各部門の有限集合、全台の積確率 $\mu$ と登録された空でない部分集合の族 $\mathcal S_i$ だけを固定する。
$M_i=|\mathcal S_i|\ge1$。各部門で $L^2$ の正半定値作用素 $Q_i$ を選ぶ。
その固有値の二乗和 $\operatorname{tr}Q_i^2$ は $M_i$ 以下とする。
以下の $(Q_i)_i$ の抽選は全部門共通の有限個のケースに確率を付けたものであり、各ケースで上限を守る。
**どの組を承認するかを知る前に**抽選規則を決めたい。

[開予想] **中心候補。** そのような抽選規則で、任意の承認部分表 $D\subseteq\prod_i\mathcal S_i$、
$U_D=\bigcup_{d\in D}\prod_i S_i(d)$、及びそこで値 1 を取る任意の実関数 $T$ について

$$
     \boxed{\quad \mu(U_D)\ \le\
         \mathbb E_Q\langle T,(\bigotimes_i Q_i)T\rangle.\quad}               \tag{5.1}
$$

規則は $D$ にも $T$ にも依存しない。外側では $T$ が大きな負値を取ってもよい。
これは積確率における面積を、重複を何度も数えることなく、部門別に決めた二次形式で検査できるという主張である。
一部門だけの承認も、任意の口数・制約・係数環に対する (4.4) の許可リストも対象となる。

[開予想] **三説を判別する。** 固有値をそろえる説は $Q_i=\sqrt{M_i/r_i}\,P_i$ に限り、
任意の部分空間を許す。辺の張る空間だけを使う説は固有値を自由にし、像を指示関数の張る空間に限る。
第三説は (5.1) そのままである。一部門だけで複数の $T$ を同じ規則に当てるため、
別の確率変数 $j$ ごとに承認を決めてよい。$W$ を $\sqrt{\mu(i)\Pr(j)}\,T_j(i)$ の行列とすると、
右辺の $j$ 平均は $\operatorname{tr}(\mathbb E Q\,WW^{\mathsf T})$ である。
どの説もこの平均が最適値でも足りなければ退ける。

| 事前固定する入力 | 固有値をそろえる | 辺の張る空間だけ | (5.1) |
| --- | --- | --- | --- |
| §4.5 の三値の $W$ | 不足 | 未決 | 十分 |
| 13 値一様で辺 $\{0,i\}$ が 12 本、全体を承認、$T=1$ | 十分 | 不足 | 十分 |
| 新規。三辺 $\{0,i\}$、0 に $1/12$、各 $i$ に $11/36$。$j$ も同じ分布、$T_j$ は $j=0$ なら 1、他は第 $j$ 辺の指示関数 | 不足 | 未決 | 十分 |

[開予想] 平均で十分でも全ての $D,T$ での同一規則の存在は別途調べる。
別に、三部門の三値で $222$ だけ禁止し、各 $M_i=2$、重み 1 のとき
各欄上限 1, 2, 3 に対して、表が存在しない、中央に最低七行、最低三行と予測する。
共用列の導入・保守を 5、直結の複製を三つとしたときの採用も比べる。
さらに交換の試験では一項制約と等号だけの型で、初めて失敗する案数が閉包を破る最小の入力集合の大きさに等しいかを試す。


### 5.2　重みの効き方と五点での破綻

[反証済み no-go] $\Sigma=WW^{\mathsf T}$ と書く。三説の平均での最良値は順に
$\max_r\sqrt{M/r}\sum_{j\le r}\lambda_j(\Sigma)$、
$\sqrt{M}\|P\Sigma P\|_{\rm HS}$、
$\sqrt{M}\|\Sigma\|_{\rm HS}$ である。ここで $P$ は辺の張る空間への射影、
$\lambda_j$ は降順の固有値である。最初は固有基底で対角成分を上から順に 1 にする。
残り二つは Cauchy–Schwarz の等号で、圧縮した作用素自体を正規化して使える。
必要な平均面積で割った比は次の通りである（表示は小数第三位に丸めた）。

| 入力 | 固有値をそろえる | 辺の張る空間だけ | (5.1) の平均 |
| --- | ---: | ---: | ---: |
| 三値 | 0.987 | 1.059 | 1.067 |
| 13 値 | 3.464 | 0.984 | 3.464 |
| 四値 | 0.976 | 1.071 | 1.088 |

[反証済み no-go] 13 値では全てを 1 にする関数の射影の二乗ノルムが $4\cdot12/13^2$。
他の二例では共通部の質量を $a$、各残部の質量を $b=(1-a)/M$ とすると、$W$ は残部間の差の方向で
$b$、残部の定数方向と共通部の基底で
$\left(\begin{smallmatrix} b&\sqrt{Mab}\\\sqrt{Mab}&a\end{smallmatrix}\right)$ になる。
最後の二次元での辺の方向は $(\sqrt b,\sqrt{Ma})$。これで全ての数値が出る。
三つの判別入力では第三説だけが残った。

[反証済み no-go] **一部門で (5.1) を破る。** 別の入力を独立反証が見つけた。
$X=\{0,1,2,3,4\}$ で質量の比 $1,16,16,16,16$、辺は $A_i=\{0,i\}$（$1\le i\le4$）。
一辺を承認したときそこで 1、外で $-1/20$ を取る試験をそれぞれ 25 回、
全体を承認し定数 1 を取る試験を 2 回使う。確率の分母 65 を外し、直交基底でのベクトルを
$v_i=(1,-1/5,\ldots,4,\ldots,-1/5)$、$v_*=(1,4,4,4,4)$ とする。
$R=25\sum_i v_iv_i^{\mathsf T}+2v_*v_*^{\mathsf T}$ は
$R_{00}=102,\ R_{0i}=93,\ R_{ii}=435,\ R_{ij}=-6$（正の異なる添字）となる。
ところが (5.1) を足すと
$$
     1830\ \le\ \operatorname{tr}((\mathbb E Q)R)
            \ \le\ 2\sqrt{836928},\qquad
     1830^2-4\cdot836928=1188>0.                                    \tag{5.2}
$$
各試験には個別に定数 1 を取る範囲の直線を使える。全てに共通な重みがない。
共通の重みを使う限り、自己共役と固有値の二乗和の上限を保って負の固有値も許す拡張でも救えない。

[紙上証明済み・査読通過] **小さい場合との比較。** 一部門で $|X|\le M$ なら恒等作用素で十分。
二辺 $A,B$ なら、その正規化指示関数への射影の和を $G$ とし $Q=\sqrt G$ を使う。
一辺の検査は平方根の作用素単調性から従う（正規化射影 $P_A$ に対し $\sqrt G\succeq P_A$）。
両辺では $\sqrt t\ge(3t-t^2)/2$（$t\ge0$）を使う。
$T=1$ が両辺で成立すれば $\langle T,GT\rangle=\mu A+\mu B$、
$\|GT\|^2=\mu A+\mu B+2\mu(A\cap B)$ なのでちょうど和集合の下界となる。
一辺ではその射影でよい。従って五点は四辺を用いるとき最小。
一般の三辺については有限探索の外を主張しない。

[反証済み no-go] **局所からの帰納も止まる。**
三点一様で $\{0,2\},\{1,2\}$ を使い、直交基底で
$$
 Q=\frac1{100}\begin{pmatrix}49&-14&35\\-14&49&35\\35&35&90\end{pmatrix}
$$
とする。正定値で $\operatorname{tr}Q^2<2$。
全体でエネルギー 1、一辺では他の一点での値を最適化しても $1-(.70)^2/(3\cdot.49)=2/3$。
三部門に複写して、辺の番号が全て一致する二組だけを除く。和集合は $000,111$ を除く 25 点。
外の二点で同じ値を選び二次式を最小化すると
$$
  1-\frac{2(.70)^6}{27((.49)^3-(.14)^3)}<25/27 .
$$
一部門の全不等式を満たす作用素がそのまま積に移る、という証明の一手への反例である。


### 5.3　表を見て選び直すと回復するか

[紙上証明済み・査読通過] **部分定理。** 全ての有限入力で (5.1) を要求することと、任意の部門数に対して、
各 $D,T$ を見た後でその一回だけに有効な $Q_i$ が存在することは同値である。
一部門で共通の重みがない例は、二部門追加すれば **その一回だけでも** 有効な重みがない例になる。
抽選の可否に量称順の違いが現れるのは部門数を固定したときである。

**導出。** 一方は平均以上の一例を選ぶ。逆を対偶で示す。
共通の重みがなければ、$\bigotimes_i Q_i$ のコンパクトな凸包上、既に有限個の条件を同時に満たせない。
実際、各不等式は閉集合を定める。有限個の差のベクトルの凸集合を非負象限から強分離し、
分離汎関数の非負の係数を和 1 にして、試験 $c=(D_c,T_c)$ の有限分布を得る。
元の入力を直交基底で表し $w_c$ を $T_c$ のベクトル、$S=\mathbb E_c w_c w_c^{\mathsf T}$ とする。
すると
$$
     \alpha=\max_{Q_i}\operatorname{tr}((\bigotimes_i Q_i)S)
                 < \beta=\mathbb E_c\mu(U_c).
$$

第一部門に独立な一様番号 $g\in[H]$ を足し、その辺の各々を $g$ ごとの別の辺にする。
新たに $y,z\in[N]$ を単点の辞書の部門として足す。$N=H^3$。
各 $(g,y,z)$ で独立に確率 $b$ で作動させて試験 $c$ を選び、対応する承認を置く。
作動時は $w_c$、停止時は $-b\,\mathbb E_c w_c/(1-b)$ を用いる。
全体で一つの表とそこで 1 を取る関数である。$0<b<1$ は $\alpha/(1-b)<\beta$ となるように選ぶ。

この独立ブロックの次元 $d$ と長さの上限 $K$ は $H$ に依存しない。
§4.5 と同じ $v_{yz}$ の共分散は $\Sigma\preceq b I_H\otimes S/(H(1-b))$。
新二部門を除く重みの積を $P=Q'_1\otimes Q_2\otimes\cdots$ とすると、
$Q'_1$ の $H$ 個の対角ブロックの平均は、二乗ノルムの凸性から許された元の $Q_1$ である。
従って
$$
 \operatorname{tr}(P\Sigma)\le b\alpha/(1-b),\qquad
 \|P\|_{\rm HS}^2\le H\prod_i M_i .
$$

$A_P$ の各ブロックを $\sqrt P v_{yz}$ とする。
任意の固定 $\epsilon>0$ で、全ての $P$ に対し同時に
$\|A_P\|_{\rm op}^2/N\le\operatorname{tr}(P\Sigma)+\epsilon$ が高確率で成り立つ。転置方向も同様である。
§4.5 の網の議論で変更する箇所を明記する。

- ブロックを $K$ で割り、必要なら $K\ge1$ とする。$C_0=\sqrt{\prod M_i}$ とおく。
  $B'=I_N\otimes P$ で $\|B'\|_{\rm op}\le C_0\sqrt H,\ \|B'\|_{\rm HS}^2\le C_0^2 NH$。
  対角項では $\sum w_a^2\le d\|B'\|_{\rm HS}^2,\ \max w_a\le d\|B'\|_{\rm op}$。
  非対角項では上記の二つのノルムをそのまま使う。
  元の大きさに戻すと、対数モーメントは $0\le u\le c_1/\sqrt H$ で $c_2 N H u^2$ 以下。
  正定数 $c_1,c_2$ は $d,K,C_0$ のみに依存する。
- 固定の許容誤差 $\eta>0$ で $Q-\mathbb EQ>\eta NH$ の確率は $u=c_1/\sqrt H$ により
  $\exp(-c_1\eta N\sqrt H+c_2c_1^2N)$ 以下。
  $P$ の半径 $N^{-2}$ の網の対数は $O(H^2\log N)$、単位球面の固定半径の網の対数は $O_\epsilon(N)$。
  $P$ を戻すと $N$ で割った誤差は $O(K^2/N)$、期待値についても消える。
  球面の網の半径と $\eta$ を十分小さくできるのは $\operatorname{tr}(P\Sigma)$ の上界が一様だからである。

追加二部門の重みを $L,R$ とする。$\xi$ をブロック $\sqrt P v_{yz}/N$ を並べたベクトルとして、
$L$ と $R$ を別々の側に作用させて Cauchy–Schwarz を使うと
$$
   \langle \xi,(L\otimes R\otimes I)\xi\rangle
    \le \|(L\otimes I\otimes I)\xi\|\,\|(I\otimes R\otimes I)\xi\|
    \le b\alpha/(1-b)+\epsilon .
$$
実際、最初の二乗ノルムは $\operatorname{tr}(L^2)\|A_P\|_{\rm op}^2/N^2$ 以下で
$\operatorname{tr}(L^2)\le N$。他方も同様である。面積は独立な平均なので $b\beta$ に確率収束する。
十分小さな $\epsilon$ で所望の反例を得る。

[反証済み no-go] **一定倍でも救えない。** (5.2) の試験を $l$ 個直積にし、第一部門の一つの集合を
$l$ 個の入力の直積とする。要求面積の平均は $\beta^l$、共分散は $S^{\otimes l}$、
辺は $4^l$ 個。従って最良値は $\alpha^l$ である。
各 $l$ に上の二部門追加を一度行い、例えば $b=1/2$ として $H$ を十分大きくすれば、
一回の評価で必要な補正係数も $(\beta/\alpha)^l/4$ 以上にできる。
三部門という固定数で発散する。もっとも、これは許可割合も減る族であり、群の積の表での下界を決めない。

[紙上証明済み・査読通過] さらに $H=\lceil e^{C l}\rceil$ で足りる。実際、$d=5^l,\ K=1,\ C_0=2^l$ で上の
$c_1$ は $1/(8dC_0)$、$c_2$ は $32(d+1)C_0^2$ と取れる。
$\epsilon$ と $\eta$、球面の網の半径を $\alpha^l$ の十分小さな定数倍にする。
ここで $\alpha=2\sqrt{836928}/(65\cdot102)$、$\beta=1830/(65\cdot102)$。
$P$ の網の対数は $O((dH)^2\log(NdC_0))$、球面の側は $O(lN)$。
従って $C$ を十分大きな固定値にすれば両方の対数の和を裾の指数が上回る。
面積も分散 $1/(HN^2)$ 以下なので $\beta^l/2$ の任意の固定相対精度で集中する。
総登録数の対数が $O(l)$ でも、必要な係数は $l$ に指数的となる。
部門数が固定の全ての表で登録数の対数に対し劣線形な対数損失に抑えることもできない。

### 5.4　どこまでなら重みを先に選べるか

[紙上証明済み・査読通過] **部分命題。** 各部門に線形作用素 $A_i$ があり、行の和は 1、
$A_i(x,y)$ が非零なら $x$ を含む登録辺が全て $y$ も含み、
$\|A_i^* A_i\|_{\rm HS}^2\le M_i$ とする。ここで行は関数の値に作用する表示、随伴は確率測度でとる。
$Q_i=A_i^* A_i$ とすれば (5.1) が成り立つ。
実際、入力がある行で承認されていれば、各値を上の $y$ に動かしても同じ行で承認される。
従って $(\bigotimes A_i)T$ は $U_D$ 上で 1 のままである。

一様な $M+1$ 値で $\{0,i\}$ を $M$ 個使う場合、$A$ は 0 を固定し、
他の各点ではその点の値を $1-t$、0 の値を $t$ だけ使う。
$\|A^*A\|_{\rm HS}^2=1+M(1-t)^4+2Mt^2((1-t)^2+1)+M^2t^4$。
$t=1/M$ でこれは $M-3+10/M-7/M^2+3/M^3$ となり、$M\ge3$ で $M$ 以下である。
例えば $M=12$ の場合、辺の張る空間だけでは失敗したのに、任意の部門数の全ての承認表で成功する。
直和の各部分でこの条件を満たすときには作用素も直和にできる。テンソル積でも二乗ノルムは掛け算になる。
全ての部門が共通の値を持ち、そこでの承認の重複が表の全行数になっても使える。

[反証済み no-go] ただしこの手順を万能にはできない。
所属する辺の集合が互いに包含不能な $n$ 個の異なる点だけからなると $A=I$ しかない。
例えば四つのラベルの二元部分集合全六個を点に取り、各ラベルを含むことを四辺とすれば $6>4$ である。
差はラベル数に対して指数的にもなる。各点に単一の行き先の集合を先に割り当てる証明が破綻する例である。

### 5.5　交換が初めて落ちる案数を公開条件から計算する

[紙上証明済み・査読通過] **部分定理。** 一つの共有型 $X$ の一項制約、等号、全ての値指定だけの二つの系を取る。
交換前の一項関係の族を $\mathcal A$、交換後を $\mathcal B$ とし、各単点は両方に入れる。
$c(L)=\bigcap\{A\in\mathcal A:L\subseteq A\}$ とし、空交叉は $X$。
未知の全接続先で交換に初めて失敗する案数は

$$
    \min\{\,|L|:\varnothing\ne L\subseteq S\in\mathcal B,\quad c(L)\not\subseteq S\,\}.               \tag{5.3}
$$

空なら無限大。小さい案数では、各入力の値の集合を $L$ とすれば、
交換前のどの保存演算の値も $c(L)$ にある。よって交換後の関係も全て保存する。
逆に最小の $L=\{a_1,\ldots,a_m\}, z\in c(L)\setminus S$ を取る。値指定から $m\ge2$。
$m$ 項演算で、$z$ が出現すれば $z$、他は $y_j\ne a_j$ となる最初の $j$ の入力値を返す。
そのような $j$ がなければ $z$ を返す。冪等で、入力にない値を返すのはちょうど
$(a_j)_j\mapsto z$ だけなので $\mathcal A$ を保つ。
この入力で許容木の出力が $a_j$ なら、根からその値を渡した子をたどる。
第 $j$ 枝を一度も通らず $x_j$ の葉に到達することになり矛盾。
従って根は必ず $z$ で、A1 により交換に失敗する。

[紙上証明済み・査読通過] $q=|X|\ge3$ なら、有限の最初の失敗は $q-1$ 以下。
$X=L\cup\{z\}$、交換後に $L$、交換前に $L\setminus\{a_j\}$ 全てを置けば等号が出る。
従って一般の A13 でも $B(1,q,2)\ge q-1$。一型でも案数上限は有界定数にはできない。
$n$ 件を扱うことと、$m$ 案で失敗することは違う。複数型の関係を自由に導入できる A13 の計算可能性は残る。

### 5.6　部門ごとの数が同じでも変わる設計

[紙上証明済み・査読通過] **三部門の API の例。** 保存、照合、配布を別々のチームが担当する。
各チームが扱えるモードは現行 0、併用 1、新方式 2 の三つ。三者とも新方式にすると
旧署名を検査する経路が消えるため、この期間は $222$ だけを禁じる。
独立のチームは中央の承認後は再照会しない。各値に独立な一つの変更値を持たせ、(4.3) の原点で
次回の変更を判断する。登録する束は各部門二種類までとし、全ての許可組を選べることが必須である。

$2$ を含まない辺と含む辺が各部門に一つずつ要る。実際、他の二部門がともに $2$ のときに
自部門の $0,1$ をともに受ける必要がある。従って前者は $\{0,1\}$。
有料欄が一つなら (4.4) で不可能。二つなら後者から欠ける $u_i\in\{0,1\}$ が各部門にあり、
$\prod_i\{u_i,2\}$ のうち許された七組は全て異なる行を必要とする。
$\{0,1\}$ と $\{2\}$ を使えば七行で足りる。三欄なら、各行で一部門だけを $\{0,1\}$ に、
残りを三値全体にする三行で足りる。$022,202,220$ のうち二つを同じ行に入れられないのでこれが最小である。

[紙上証明済み・査読通過] **判断を分ける費用。** まず許可表と欄上限を満たさない案は費用を無限大とする。
中央一行の固定費 1、部門一種類の固定費 1、有料欄の用意は上限内なら追加費用 0 とする。
生成を共通に使うと登録費は二欄で 13、三欄で 9。三欄を利用できるなら後者を採用する。
次に比較用に各部門九欄までとし、同じ三行で §4.4 の三つの実装を選ぶ。
一回に一つの候補の値を異なる値へ書き替え（例えば整数で $0,1,2,\ldots$）、三箇所に配る。
ラッパーの自由座標は凍結し、有料欄に数えない。共用列の導入保守は固定 5、
自由なラッパーの追加保守は固定 1。毎回この承認の範囲で行い、承認を替える移行費は含めない。
$n$ 回なら総費用は $9+3n,10+3n,14+n$。二回まで直結、三回目から共用列を採用する。
現在の可否と微分の像だけでは三者を選べない。大きな閉路族への一般化は、反証された (5.1) からは出ない。

<details>
<summary>表を選ぶ試験、固定欄の最適化、一項制約の閉包。標準ライブラリでの再現</summary>

[有限計算で支持された予想] 最初の三行だけ浮動小数の表示を使う。次は三部門の反例での最小値。
a は (5.2) の直接計算に続き、質量比 $1,n,\ldots,n$、外で $-1/p$、相対回数 $q$ の有理数探索。
b は辞書を重複込みの順序なし二項として全列挙し、使用行数を動的計画法で最小化する。
c は三値で全冪等二項演算、四値まで全ての一項関係族の対を調べる。
五、六値では乱数種 913、各 1500 対。検出した入力では葉までに通った枝の集合を添え、
有限集合の閉包で許容木を高さに上限なく調べる。全関係で全演算を列挙したのは三値二項だけである。

```python
from fractions import Fraction as F
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from random import Random
from math import sqrt

def spectra():
    for m,a in [(2,F(1,7)),(12,F(1,13)),(3,F(1,12))]:
        b=(1-a)/m
        if m==12:
            q=sqrt(m)
            y=m*(a+b)**2/(b+m*a)
            assert m*y*y<1
            vals=(q,q*y,q)
        else:
            d=sqrt((a-b)**2+4*m*a*b)
            e,f=[((a+b+x)/2)**2 for x in (d,-d)]
            s=1-(m-1)*m*b*b
            u=((b+m*a)**2*b+m*a*(b+a)**2)/(b+m*a)
            s4=((a*a+b*b+2*m*a*b)**2-2*(a*b-m*a*b)**2)
            vals=(max(sqrt(m)*e/s,(e+(m-1)*b*b)/s,sqrt(m/(m+1))),
                  sqrt(m*((m-1)*b**4+u**2))/s,
                  sqrt(m*((m-1)*b**4+s4))/s)
            assert vals[0]<1<min(vals[1:])
        print("levels",m,[round(x,3) for x in vals])
    a,c,t,d=F(49,100),-F(14,100),F(35,100),F(9,10)
    h=a+c+t
    assert (a+c)*d>2*t*t and 2*(a*a+c*c+2*t*t)+d*d<2
    assert 2*h+2*t+d==3 and h*h==a
    score=1-2*h**6/(27*(a**3+c**3))
    assert 27*score<25
    print("tensor",score)
    for m in range(3,3000):
        t=F(1,m)
        v=1+m*(1-t)**4+2*m*t*t*((1-t)**2+1)+m*m*t**4
        assert v==m-3+10*t-7*t**2+3*t**3<=m

def check_a():
    # All inner products use weights 1,16,16,16,16; normalize by dividing by 65.
    # The five test functions are fixed at one on the four petals and the whole union.
    for m in [4]:
        w=[1]+[16]*m
        sets=[{0,i} for i in range(1,m+1)]+[set(range(m+1))]
        tests=[[1 if j in S else -F(1,20) for j in range(m+1)] for S in sets]
        alphas=[25]*m+[2]
        vectors=[[v[0]]+[4*t for t in v[1:]] for v in tests]
        demand=sum(a*sum(w[i] for i in S) for S,a in zip(sets,alphas))
        R=[[sum(a*v[i]*v[j] for v,a in zip(vectors,alphas)) for j in range(m+1)] for i in range(m+1)]
        sqnorm=sum(z*z for row in R for z in row)
        print('a: weighted test matrix R, with 65 denominator dropped')
        for r in R:print([int(t) for t in r])
        print('a: demand, HS squared, strict gap',demand,sqnorm,demand*demand-m*sqnorm)
        assert demand==1830 and sqnorm==836928 and demand*demand-m*sqnorm==1188
    # Rational search for related sunflower certificates, for variable m.
    for m in [2,3,4,5,6,7,8,12,24]:
        hit=None
        total=0
        for n,p,q in product(range(1,35),range(1,61),range(1,35)):
            # unnormalized masses 1,n,...n ; opposite entries -1/p ; test weights q,..q,1.
            d=p*p+n*(p*p+m-1)
            o=p*p+n*(m-2-2*p)
            u=p+n*(p-m+1)
            w=1+m*n
            norm=m*d*d*q*q+m*(m-1)*o*o*q*q+2*q*m*u*u*p*p+w*w*p**4
            demand=(m*(1+n)*q+w)*p*p
            if demand*demand>m*norm:
                if not hit:hit=(n,p,q)
                total+=1
        print('a: m, first n/p/q, # hits/69360',m,hit,total)

def check_b():
    # Pairs are unordered; repetitions are allowed. Ordered pairs give identical optima.
    axes=range(3)
    allwords=list(product(axes,repeat=3))
    target=(1<<26)-1
    boxes={s:sum(1<<i for i,w in enumerate(allwords) if all(s[j]>>w[j]&1 for j in axes))
            for s in product(range(1,8),repeat=3)}
    for h in [1,2,3]:
        pairs=list(combinations_with_replacement([m for m in range(1,8) if m.bit_count()<=h],2))
        hist=Counter()
        for labels in product(pairs,repeat=3):
            best={0:0}
            for s in product(*labels):
                b=boxes[s]
                if b&~target:continue
                for k,r in list(best.items()):
                    best[k|b]=min(best.get(k|b,9),r+1)
            hist[best.get(target,None)]+=1
        print('b: h, worlds, optimum distribution',h,len(pairs)**3,hist)
        expected=[None,None,7,3][h]
        assert min((k for k in hist if k),default=None)==expected

def bits(mask):
    return [i for i in range(mask.bit_length()) if mask>>i&1]

def words(values,b):
    return product(values,repeat=b)

def subsets(n):
    return [k for k in range(1,(1<<n)-1) if k.bit_count()>=2]

def preserved(f,S,b):
    return all((1<<f[x])&S for x in words(bits(S),b))

def reach(f,assignment):
    # All possible outputs at that assignment for trees of arbitrary height.
    # P is the set of branches visited in the prefix. A leaf j is allowed iff j in P.
    b=len(assignment)
    R=[{assignment[j] for j in bits(P)} for P in range(1<<b)]
    changed=True
    while changed:
        changed=False
        for P in reversed(range(1<<b)):
            old=len(R[P])
            R[P].update({f[x] for x in product(*(R[P|(1<<j)] for j in range(b)))})
            changed|=old<len(R[P])
    return R[0]

@lru_cache(maxsize=None)
def witness(n,L,z):
    assignment=tuple(bits(L))
    b=len(assignment)
    def op(x):
        if z in x:return z
        return next((a for a,i in zip(x,assignment) if a!=i),z)
    f={x:op(x) for x in words(range(n),b)}
    assert all(f[(i,)*b]==i for i in range(n))
    assert reach(f,assignment)=={z}
    # validate exactly the unary sets this operation preserves
    if n<=5:
        for S in subsets(n):
            assert preserved(f,S,b)==bool(L&~S or S>>z&1)
    return True

def allfamilies(n):
    ss=subsets(n)
    return [tuple(ss[i] for i in bits(s)) for s in range(1<<len(ss))]

def predict(n,B,A):
    for b in range(2,n):
        for ll in combinations(range(n),b):
            L=sum(1<<j for j in ll)
            closure=(1<<n)-1
            for M in B:
                if not L&~M:closure&=M
            for S in A:
                if not L&~S and closure&~S:
                    z=bits(closure&~S)[0]
                    assert witness(n,L,z)
                    return b
    return None

def check_c():
    n=3
    pairs=subsets(n)
    families=allfamilies(n)
    bad=set()
    args=[w for w in words(range(n),2) if w[0]!=w[1]]
    total=0
    for vals in words(range(n),len(args)):
        f=dict(zip(args,vals))
        f.update({(j,j):j for j in range(n)})
        saved={S for S in pairs if preserved(f,S,2)}
        stopped={S for S in pairs if any(all(not S>>r&1 for r in reach(f,w)) for w in words(bits(S),2))}
        for B,A in product(families,repeat=2):
            if set(B)<=saved and set(A)&stopped:bad.add((B,A))
            # whenever predicted safe, the height-one term works
            if set(B)<=saved and not predict(n,B,A):assert set(A)<=saved
        total+=1
    assert bad=={(B,A) for B,A in product(families,repeat=2) if predict(n,B,A)}
    print('c: idempotent operations on three symbols, failures among 64 pairs',total,len(bad))
    for n in [2,3,4]:
        families=allfamilies(n)
        hist=Counter(predict(n,B,A) for B,A in product(families,repeat=2))
        print('c: n, exhaustive family pairs, first failure hist',n,len(families)**2,hist)
    rng=Random(913)
    for n in [5,6]:
        sub=subsets(n)
        def random_family():
            density=rng.choice([0,.03,.2,.7,.98,1])
            return tuple(k for k in sub if rng.random()<density)
        hist=Counter(predict(n,random_family(),random_family()) for _ in range(1500))
        print('c: n, 1500 seeded family pairs, first failure hist',n,hist)
    for n in [3,4,5,6,7]:
        S=(1<<(n-1))-1
        B=tuple(k for k in subsets(n) if k&~S==0 and k!=S)
        A=(S,)
        b=predict(n,B,A)
        print('c: strict threshold world n, arity',n,b)
        assert b==n-1
    print('c: witness cache',witness.cache_info())

spectra()
check_a()
check_b()
check_c()
```

```text
levels 2 [0.987, 1.059, 1.067]
levels 12 [3.464, 0.984, 3.464]
levels 3 [0.976, 1.071, 1.088]
tensor 8359/9045
a: weighted test matrix R, with 65 denominator dropped
[102, 93, 93, 93, 93]
[93, 435, -6, -6, -6]
[93, -6, 435, -6, -6]
[93, -6, -6, 435, -6]
[93, -6, -6, -6, 435]
a: demand, HS squared, strict gap 1830 836928 1188
a: m, first n/p/q, # hits/69360 2 None 0
a: m, first n/p/q, # hits/69360 3 None 0
a: m, first n/p/q, # hits/69360 4 (9, 14, 9) 4884
a: m, first n/p/q, # hits/69360 5 (8, 12, 8) 7781
a: m, first n/p/q, # hits/69360 6 (8, 13, 8) 9126
a: m, first n/p/q, # hits/69360 7 (9, 14, 9) 9728
a: m, first n/p/q, # hits/69360 8 (9, 15, 10) 9905
a: m, first n/p/q, # hits/69360 12 (13, 22, 14) 8539
a: m, first n/p/q, # hits/69360 24 (25, 43, 28) 1532
b: h, worlds, optimum distribution 1 216 Counter({None: 216})
b: h, worlds, optimum distribution 2 9261 Counter({None: 9234, 7: 27})
b: h, worlds, optimum distribution 3 21952 Counter({None: 21888, 7: 27, 4: 27, 3: 10})
c: idempotent operations on three symbols, failures among 64 pairs 729 37
c: n, exhaustive family pairs, first failure hist 2 1 Counter({None: 1})
c: n, exhaustive family pairs, first failure hist 3 64 Counter({2: 37, None: 27})
c: n, exhaustive family pairs, first failure hist 4 1048576 Counter({2: 854815, None: 150721, 3: 43040})
c: n, 1500 seeded family pairs, first failure hist 5 Counter({None: 785, 2: 607, 3: 81, 4: 27})
c: n, 1500 seeded family pairs, first failure hist 6 Counter({None: 722, 2: 639, 4: 73, 3: 52, 5: 14})
c: strict threshold world n, arity 3 2
c: strict threshold world n, arity 4 3
c: strict threshold world n, arity 5 4
c: strict threshold world n, arity 6 5
c: strict threshold world n, arity 7 6
c: witness cache CacheInfo(hits=911913, misses=177, maxsize=None, currsize=177)
```

</details>

### 5.7　次に判別するもの

[反証済み no-go] 事前の三例で第三説が残った後、独立の五点例で (5.1) も落ちた。
同じ演算子による全ての表の評価から一つの表だけの評価へ移っても、§5.3 の逆向きがある。
§5.3 の補正係数を発散させた直積族では、許可割合が $l$ に対し指数的に小さい。許されない組が一件当たりごく少ない閉路への含意は別に調べる。

[開予想] 残すのは表の選択時点を変換する構成、(5.3) の案数、実装の採用費である。
重みの選び方だけで任意の表の全ての重複を解消する説明を退ける。
次は **許可割合の損と、各部門の選択をどれだけ繰り返して使うかを分離すると、閉路の容量と変更欄の
必要量を一緒に決められるか** を判別する。

[反証済み no-go] **第 4 サイクルの判定。** 独立反証は五点の厳密な差と、全ての葉に効く
(5.3) の演算を得た。三つの予測は全て任意の表では通らない。
新規性査読から、許可割合を 1 へ近づけても同じ種類の破綻を起こせるという別案が出た。
これを次の検算で最初に試す。

| 査読 | 中心 | 部分結果 |
| --- | --- | --- |
| 厳密性 | Major finding。五点で (5.1) を反証 | No major findings。試験間の Gram 行列、二次形式の直接最小化、許容木の閉包も照合 |
| 新規性 | Major finding。一般の奇環では解決に至らない | No major findings。二部門を足す量称の変換と最小の閉包違反からの非交換を残す |
| 工学 | Major finding。承認できる表を落とす | No major findings。三値の全登録案と固定費を別計算で確認 |

[開予想] 七条件について、1 は反証、2 は一部門四辺の最小点数、3 は部分結果の証明、
4 は重みの三説を比較して全て差し戻し、5 は A の下界と C の構成に留まり、
6 は有限の採用判断のみ、7 は部分結果だけ通過。

</details>

<details>
<summary>§6　閉路上の独立承認と X1 への帰結、部分証明と検算</summary>

<a id="cycles"></a>
## 6　誰の手元でどの変更を組み合わせるか

### 6.1　次の仮説と判別例（検算前）

[開予想] 同じ公開状態で許される組が多いことと、多数の組に**同じ局所操作を再利用できる**ことは違う。
任意の点の集合で値 1 を取る関数から出発する代わりに、各部門の操作がどの合成で検査されるかを指定する。
操作の選択を各出現ごとに変えられることと、その全てを一部門の手順として登録できることを区別する。

[開予想] 有限個の巡回語 $w$ があり、長さは $k_w\ge2$。位置ごとに所有部門 $i(w,j)$ が決まり、
隣同士は末尾と先頭も含め異なる。各位置に群 $G_w$ の元を独立な入力欄として置く。
同一部門に何度でも現れてよく、値の複写は仮定しない。群は有限非自明で、非自明複素既約表現の最小次元を $D_w$ とする。
公開 Law は各語で順序積が単位元と異なること。各部門は自分の全ての欄をまとめた候補を選ぶ。
任意の二つの語が部門を共有してよい。語を繰り返してもよい。
辺 $e$ は隣り合う二位置で、同じ部門対にも複数本ある。重み $u_i\ge0$ に対し

$$
  c_w(u)=\min_{F\subseteq E_w,\,|F|=k_w-2}
             \sum_{e=ij\in F}(u_i+u_j).
$$

[開予想] **中心候補。** 積一様分布を $\mu$ とし、許可組 $X$ とそれを含む承認 $A$ の
**任意の同時分布**を選ぶ。$A_i$ は第 $i$ 部門の許可範囲そのもの。一部門内の全欄で相関してよい。
$X$ の分布を $\nu$ と書く。対数は 2 を底とする。

$$
 \boxed{\quad
    \sum_i u_i H(A_i)+2\max_i u_i\, D_{\rm KL}(\nu\Vert\mu)
      \ \ge\ \sum_w c_w(u)\log_2 D_w .\quad}                                  \tag{6.1}
$$

[開予想] この予想でいう独立性は承認後に保証する。承認の前に複数の部門を通じて選ぶ手順、
同じ値への複数の承認、入力ごとの無作為な使い分けを全て許す。
また、独立に呼び出す変更を多項式曲線で表す。複数の曲線が一点で接する場合、どの承認を残すと
公開関数が貼れるかを、一次の像だけを見る方法と全ての交わりを調べる方法で判別する。

| 説 | 許可割合を 1 に近づける試験 | 同じ接線の三曲線 | 三部門の三角形 |
| --- | --- | --- | --- |
| Ⅰ　公開上の割合と一次の方向で足りる | (5.1) の左辺を面積の二乗にすれば通る | 同じ一欄で済む | 割合を補正した重み付き射影で総和を検出 |
| Ⅱ　各変更を一つずつ区別して被覆すればよい | その射影は不足 | 一欄の承認を三つ用意すれば通る | 部門ごとの試験と真部分集合の下界を満たせば通る |
| Ⅲ　閉部分の貼り合わせと操作の担当が効く | その射影は不足 | 同じ一欄も三つの別承認も不足、二欄の承認二つは通る | (6.1) の総和が要る |

[開予想] 第一の入力は §5.2 の行と試験を $l$ 個ずつ取り、両側に公平な符号を一つずつ添え、
元の積が許可され符号がともに正のときに許可する。これを独立に繰り返して一つでも通れば許可する。
第二は有理数上で $y=0,t^m,2t^m$（$m\ge2$）。一欄は候補の名前を受け取らない固定の多項式手順であり、
同じパラメータ $t$ を公開する。第三は一件の $\mathrm{SL}_2(\mathbb F_{16})$ で各部門六種類。
一部門当たりの分数被覆と (I-b) の真部分集合ではこの案を排除できない。別に一件での必要数を検査する。
この例だけでは大規模での鋭さは決めない。

[開予想] この三例を作るのに使わなかった試験として、二種類の群を使う共有部門、同じ部門が再登場する語、
候補の積に高次の相違がある整数 Law、§5.6 の七行への二案交換を試す。特に
**中央番号一つでも二欄案は全て交換で落ちるが、三欄三行なら全案数の交換を保つ**と予測する。

### 6.2　ほとんど全ての点を承認しても、一般の重み付けでは足りない

[反証済み no-go] **説 Ⅰ の割合による修正。** §5.2 の五点の行確率と試験確率をそれぞれ両側に平方根で入れた行列を
$W$ とする。$s=\operatorname{tr}((WW^{\mathsf T})^2)=23248/1221025$、
平均面積 $\beta=61/221$、$\alpha=2\sqrt{s}<\beta$ である。第 4 サイクルの新規性査読で出た案を検査した。

1. 行も試験も独立に $l$ 回抽出した上で、それぞれ公平な符号 $a,b$ を一つずつ足す。
   $F=ab\,T^{\otimes l}$ とし、全ての元の試験が承認されかつ $a=b=+1$ の場合を承認する。
   辞書は $4^l$ 項、面積は $\beta^l/4$。行、列いずれを固定しても平均は 0 で、上記の四乗和は $s^l$ となる。
2. これを $t=\lceil4l\beta^{-l}\rceil$ 回独立に並べ、どこかで承認すればよいことにする。
   各回だけを読む円筒集合を登録すれば $t4^l$ 項。面積の平均は
   $1-(1-\beta^l/4)^t\ge1-e^{-l}$。試験 $1-\prod_j(1-F_j)$ はその上で 1 である。
3. 展開した各非空部分集合に対応する行列は、異なる集合の間では行空間も列空間も直交する。
   一方でだけ使われる座標で定数と平均零が対になるからである。従って全行列の特異値の四乗和は
   $(1+s^l)^t-1$。平均の上限は十分大きな $l$ で
   $$
       \sqrt{t4^l((1+s^l)^t-1)}\le\sqrt2\,t\alpha^l\ \longrightarrow 0 .
   $$
   ここで $ts^l\to0$ を使った。

[反証済み no-go] 左辺を個々の試験の許可割合の固定正冪にしても、$[0,1]$ 値で平均が 1 に収束するため、
その平均も 1 に収束する。§5.3 の作動確率を $1-1/l$ とし、各 $l$ を固定してから $H$ を大きく取れば、
一つの表の最適な右辺も高々 $l$ 倍と任意に小さな誤差であり、同じ反例になる。
重複が悪いというだけでなく、**承認とは無関係な試験を符号で直交化し、どれか一つが通ればよいとする**
操作がこの失敗を作った。各位置で操作を一つ受け持ち、全周の合成を全て検査する (6.1) には移らない。

<details>
<summary>符号の付いた試験の直交性を使わず、全成分で四乗和を再計算する</summary>

[反証済み no-go] $l=1$ で反復数 1 と 2。行と試験の両方に符号がある。

```python
from fractions import Fraction as F
from itertools import product
# Five symbols, five tests, two independent signs. The last test is the full union.
a = [F(i,65) for i in [1,16,16,16,16]]
b = [F(i,102) for i in [2,25,25,25,25]]
X = list(product(range(5),[-1,1]))
def probe(x,y):
    i,r=x
    j,t=y
    ok = not (i*j) or i==j
    return r*t*(1 if ok else -F(1,20)), ok and r==t==1
def check(copies):
    W=list(product(X,repeat=copies))
    def mass(weights,x):
        q=F(1)
        for j,s in x:q*=weights[j]/2
        return q
    A=[mass(a,x) for x in W]
    B=[mass(b,x) for x in W]
    T=[]
    total=F(0)
    for ix,x in enumerate(W):
        v=[]
        for iy,y in enumerate(W):
            missed,fail=1,True
            for i,j in zip(x,y):
                f,yes=probe(i,j)
                missed*=1-f
                fail=fail and not yes
            if not fail:
                assert missed==0
                total+=A[ix]*B[iy]
            v.append(1-missed)
        T.append(v)
    assert all(sum(v*p for v,p in zip(row,B))==0 for row in T)
    row=[tuple(t*B[j] for j,t in enumerate(v)) for v in T]
    def square(x,z):
        return sum(a*b for a,b in zip(row[x],T[z]))**2
    s=sum(A[x]*A[z]*square(x,z) for x in range(len(W)) for z in range(len(W)))
    print(copies,total,s)
    assert total==1-(1-F(61,221)/4)**copies
    assert s==(1+F(23248,1221025))**copies-1
check(1)
check(2)
```

```text
1 61/884 23248/1221025
2 104127/781456 57313247904/1490902050625
```

</details>

### 6.3　同じ主張の二つの測り方

[紙上証明済み・査読通過] **(6.1) と有限の体積による予想との同値性。** $\max u_i=1$ に規格化する。全部 0 なら自明である。
複数の巡回語に対して、**許可された全体を覆わなくても**安全な任意の承認表の和集合 $U$ で

$$
       \mu(U)^2 \prod_w D_w^{c_w(u)}
                 \ \le\ \prod_i M_i^{u_i} .                                    \tag{6.2}
$$

全ての有限入力についての (6.1) と (6.2) は同値である。
実際 $U$ 上一様にし、各点で一行を選べば $H(A_i)\le\log M_i$、
$D_{\rm KL}(\nu\Vert\mu)=\log(1/\mu(U))$ なので (6.2) が出る。
逆に $X,A$ の有理な結合分布の分母の倍数 $n$ を取り、同一の語族を $n$ 回複製して各部門はまとめて扱う。
各部門で、当該の周辺分布どおりの出現回数を持つ許可範囲列だけを登録すれば、その数は
$2^{nH(A_i)}$ 以下。結合分布どおりに並ぶ列で使われる行を全て承認する。
$X$ の出現回数が合う全ての列で、同じ値の位置を結合分布の分子どおりに割り振れる。
従って少なくとも $2^{nH(X)}/(n+1)^{|\operatorname{supp} X|}$ 個の入力を覆う（多項係数の標準評価）。
(6.2) の対数を $n$ で割って極限を取る。$D_{\rm KL}(\nu\Vert\mu)=\log|\prod_i X_i|-H(X)$ である。
元の有限台上の有理近似で一般の場合が従う。

[開予想] [n1033 X4](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md#aat33-x)
では固定した関係の全件被覆に必要な率を、部門ごとに異なってよい最悪分布と選択との最適化で表している。
ここでは、同じ一つの分布を外から与え、その偏りを支払っても残る下界を問う。
各部門ごとに最適化した値や、各語を別に符号化した結果の足し算とは異なる。

[紙上証明済み・査読通過] 一部門の手順 $A_i$ の使用範囲の広さと呼出し方を分けると、
一様な全許可組から選んで各 $X_i$ が一様になる場合に
$$
 H(A_i)=\mathbb E\log\frac{|X_i|}{|A_i|}
       +H(A_i\mid X_i)
       +\mathbb E_{A_i} D_{\rm KL}(P_{X_i\mid A_i}\Vert{\rm Unif}(A_i)).
$$
ここでは $X_i$ を局所候補集合とその上の入力の両方に用いた。
式は相互情報量を二通りに書いたもの。非自明な群の周回において全ての位置を所有する部門はなく、
他部門の一位置で積を自由に決められるため、全許可組一様なら各部門は一様になる。
同じ範囲の繰り返し使用は第一項だけでは見えず、第二項は同じ値で使い分ける手順を、
第三項は手順内の呼出しの偏りを測る。

### 6.4　複数の閉路で下界を足す

[紙上証明済み・査読通過] **部分定理。** $I$ は部門の任意の部分集合、$b_w(I)$ は語 $w$ で $I$ に接する辺数である。
$L=D_{\rm KL}(\nu\Vert\mu)$ とすると、(6.1) の結合分布に対し
$$
 H((A_i)_{i\in I})+L
       \ \ge\ \sum_w(b_w(I)-2)_+\log D_w.                                    \tag{6.3}
$$
同じ部門がいくつもの語に現れ、一つの手順がそれらの間で相関してよい。
全位置を $I$ が受け持つ語と、外に残る語が混在してもよい。

**導出。** $A_I$ の値を固定する。このときに使える入力全体は、指定した各部門の範囲と、
残りの全部門をまとめた一つの集合の直積に含まれ、その直積も安全である。
実際、残り側で使える承認の直積の和集合を取ればよい。これを $C$ とする。
$b_w(I)>2$ の各語で $N_w=|G_w|$ とし、関数
$T_w=1-N_w\mathbf1_{\prod g=1}$ を取る。他の語では定数 1。
$T=\prod_w T_w$ は $C$ 上で 1 なので、指定した各部門の指示関数の直線に射影し、
他を恒等とする積 $P$ について
$\mu(C)=\langle\mathbf1_C,PT\rangle\le\sqrt{\mu(C)}\|PT\|_2$ である。

[n1033 (I-c)](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md#aat33-first)
を一語ごとに展開する。次元 $d_\rho$ のユニタリ既約表現の行列係数を
$\sqrt{d_\rho}$ 倍したものを各位置の正規直交基底とすれば、
非定数の $T_w$ は非自明な $\rho$ ごとに
$-d_\rho^{1-k_w/2}$ を係数とし、各辺の添字を両端で一致させて和を取ったものになる。
$\langle T,PT\rangle$ で各語の両側の表現を $\rho,\sigma$ とする。

- 外に一位置でもあれば $\rho=\sigma$。両端が外の辺ごとに $d_\rho$ が出る。
  $I$ 内の部門で外へ向かう添字は、両側を一致させて和を取る。
  部門の正規化指示ベクトルの対応部分を両側で $v,v'$ とすれば、
  その部分跡は行列の積 $V(V')^*$ であり、Hilbert–Schmidt ノルムは $\|v\|\|v'\|$ 以下。
  定数の語の位置は定数基底に固定する。
- 全位置が $I$ にあれば異なる表現の対を残す。係数の積の絶対値は
  $(d_\rho d_\sigma)^{1-k_w/2}\le D_w^{2-k_w}$。
  外がある場合も先の自由な添字の数を合わせると $d_\rho^{2-b_w(I)}$ となる。
- 残った辺添字の縮約は部門ごとの二乗和ノルムの積以下である。各添字が相異なる二つの部門に
  現れるので、一添字ずつ Cauchy–Schwarz を使う。**最後に表現の組で和を取るとき**も同じ評価が要る。
  部門 $i$ で全部の語の表現を指定した部分のノルムを関数 $a_i$ とする。
  同じ語で同じ部門に複数の出現がある場合も一つの表現を指定する。
  異なる指定の部分は直交し、$\sum a_i^2\le1$。
  外のある語の表現変数は両側を合わせて少なくとも二因子、外のない語の各表現変数は
  それぞれ少なくとも二部門の因子に現れる。このような非負関数の積の和は、各変数に対して
  出現因子数 $p\ge2$ の Hölder と $\|\cdot\|_p\le\|\cdot\|_2$ を順に使えば、
  二乗和ノルムの積以下となる。従って最後の和は 1 以下である。

以上で $\mu(C)\le\prod_w D_w^{-(b_w(I)-2)_+}$ を得た。
任意の条件付き分布の $\mu$ に対する相対エントロピーはその台の逆確率の対数以上である。
$A_I$ について平均すると左辺は $L+I(X;A_I)\le L+H(A_I)$ なので (6.3) が従う。

[紙上証明済み・査読通過] **切り分けの同時実現。** $0\le u_i\le1$ とする。各語がその所有者のグラフで二部グラフになり、
語の順序を一つ選んで、各語がそれ以前の全ての語の和集合と共有する部門が高々一つなら、(6.1) が成立する。
一語の間でも同じ部門に何度も戻ってよい。部門が同一の手順を複数の語に使えることは変わらない。

語 $w$ ごとに辺の費用の二番目に大きな値を $t_w$ とする。各部門に二辺以上が接するので
その部門の重みは $t_w$ 以下。区間 $[0,2]$ から一様に一点を取り、一方の色では $[0,u_i)$、
もう一方では $[t_w-u_i,t_w)$ に入れば部門を選ぶ。
二つの最大費用の辺はともに $[0,t_w)$ 全体で選んだ部門に接する。
他の各辺はその費用に等しい長さだけ接する。よって
$2\mathbb E(b_w(I)-2)_+=c_w(u)$。$t_w=0$ でも成立する。
各部門が選ばれる確率は常に $u_i/2$。前の語と一部門を共有すれば、その部門を選んだか否かで
条件付けて今の語の残りを抽出すればよい。こうして全部門上の一つの分布になる。
(6.3) を平均して 2 倍し、エントロピーの劣加法性を使うと (6.1) が出る。

[紙上証明済み・査読通過] これは独立に計算した各語の下界を単に足したものではない。入力を独立な二ビット $x,y$、
記録を $x\oplus y$ としただけで、片方を固定した条件付きエントロピー二つの和は 2 だが、元の記録は 1 ビットである。
上の導出では全語に **同じ部門集合の切り分け** を一度だけ適用した。


### 6.5　奇環でどこが止まるか

[反証済み no-go] **第一の証明の壁。** (6.3) を全て取り、非負係数で足して等重みの (6.1) を出そうとする。
三角形で非零の右辺の係数は、二部門以上を同時に選んだときの 1 のみ。
各部門を合計 1 回まで使えるなら合計 $3/2$ が限界で、三つの対を各 $1/2$ 回使えば達する。
$H(A_I)$ の単なる劣加法評価を精密にしても、この不等式群だけでは足りない。
実際、各 $H(A_i)=\frac12\log D$ で情報が独立な形式的なエントロピー表は $L=0$ で全ての (6.3) を満たす。
これは群での実現例を与えるものではない。破れたのはこの不等式群からの含意である。

[紙上証明済み・査読通過] **もう一つの導出。** 全位置の積を検査する $T$ と、
全ての辞書の辺を各部門で張った空間への直交射影の積 $P$ を使う。
§6.4 の二つの表現を残す計算で、部門ごとの行列ブロックの二乗和は射影の階数以下である。
添字の並べ直しでその和は変わらない。表現の添字は各々少なくとも二部門に現れるから
$$
       \|PT\|_2^2\ \le\ \prod_w D_w^{2-k_w}\prod_i\sqrt{M_i}.                   \tag{6.4}
$$
各承認の指示関数は $P$ の像にある。承認行に任意の実係数を掛けた和 $F$ について
$(\mathbb E_\mu F)^2/\mathbb E_\mu F^2\le\|PT\|_2^2$（$F\ne0$）。
重複数を選ぶと n1033 の $\kappa^{-1}$ が出る。左辺を $\mu(U)$ に近づけるため、
入力を観測する前に選ぶ行の係数を最適化してみる。

[反証済み no-go] **第二の証明の壁。群の積そのものに対する例。**
三部門、位数 $N\ge5$ の任意の群とする。第一、第二部門は全て単点。
第三部門は二つの目印 $s,t$ を固定し、それらのどちらか一つと目印以外の一点を合わせた二元集合を全て使う。
一つの禁止値を避けながら他のどの値をも含められる。具体的には最初の二部門の積の逆元を避けて
このような辺を取ればよく、全許可組を覆う。冗長な行は全て取り除いてよい。

第三部門の各辺の指示関数は、目印の二点での和と残りの点での和が等しい。
この一つの超平面への定数 1 の射影の二乗ノルムは $8(N-2)/N^2$。
$n$ 件の直積を取れば、行の任意の実係数による和に対しても
$$
     \frac{(\mathbb E F)^2}{\mathbb E F^2}\le (8(N-2)/N^2)^n,
       \qquad \mu(U)=(1-1/N)^n .
$$
全ての行を使い毎回符号も絶対値も選び直す証明ですら、$\log N$ 単位で消えない損がある。
$N=5$ では比が 1 を超え得る上界なので、隔たりを使うのは $N\to\infty$ である。
これも (6.1) 自体への反例ではない。辞書には多くの項があり、異なる許可範囲への作り直しは許していない。

[反証済み no-go] §5.4 の各値から同じ承認の別の値へ移す方法にも固有の問題がある。
全件を覆う一部門一位置の群の積では、同じ部門の相異なる二語 $x,y$ のうち一方だけを許す相手入力を常に選べる。
異なる一列で $y$ だけを禁じ、他の列で $x$ を許せばよい。
従って $x$ を含む全辺の交わりは $\{x\}$ で、あの方法で使える作用素は恒等しかない。
この違いは、§6.2 の任意の符号付き試験を群に持ち込まなくても起こる。

[紙上証明済み・査読通過] **重複数の条件を替えて得る下界。** 部門ごとに、各辺を空でない部分に分割してよい。
現れる異なる部分の数を $m_i$ とし、それらを $\mathcal D_i$ とする。
各 $x$ に対して、$x$ を含む部分での $|f|$ の条件付き平均の最大値を $\mathcal M_i f(x)$ とする
（なければ 0）。その $L^2$ 作用素ノルムを $B_i$ とする。全ての巡回語について
$$
  \mu(U)\ \le\ \prod_i B_i^2\ \prod_w D_w^{2-k_w}\ \prod_i\sqrt{m_i}.           \tag{6.5}
$$
実際、(6.4) の $P$ を分割後の部分で作る。
$PT$ は各承認を分割した直積ごとに平均 1 なので、$U$ の各点で
$\mathcal M_1\cdots\mathcal M_k(PT)\ge1$。各変数に順に二乗ノルムの評価を適用すればよい。
例えば一部門で全ての部分を測度正のセルのどれかに収め、セル内での相対測度を少なくとも $p_i$ と
できるとき、$B_i^2\le1/p_i$ である（セルは一つの分割、セル内で二乗平均を使う）。
一つのセルにいくつの部分が重なってもこの評価は変わらない。
従って単一の奇環でも $\log(m_i/M_i)$ の正の部分と $\log B_i$ がそれぞれ $o(n\log q)$ なら
無制限の重複の下で X1 の総和が出る。この条件は全辞書について証明できてはいない。

<a id="withdraw"></a>
### 6.6　途中で一部の承認を撤回しても公開関数を保てるか

[紙上証明済み・査読通過] **部分定理（閉部分の任意の族）。** 今度は係数の特殊化や同時初期化を仮定しない。
任意の可換環 $A$ に対して有限個の承認 $d$ のまま実行できる閉部分を $V(I_d)$ とする。
$\bigcap_d I_d=0$ を要求し、$X=\operatorname{Spec}A$ と置く。公開上で何も扱わない部分は初めから除いている。
$L_J=\sum_{j\in J}I_j$ と書く。移行途中で、以前の $J$ のどれにも差し戻せる公開実現に保ち、
その上で次に選べる承認を空でない $E$ に制限するとき、保つべき公開空間は

$$
    X_{J,E}=\operatorname{Spec} A/\bigcap_{e\in E}(L_J+I_e).
$$

中間抽象は固有な $Y\to X$ と射影座標 $[z_d]$ への射を持ち、$I_d z_d=0$ を満たすものとする。
$Y$ は射影空間との積に埋め込まれている必要はない。
$L_J=0$ と $E$ 以外の座標を 0 にする式を通常の引き戻しで課した部分を $Y_{J,E}$ とする。
各チャートで $L_J+I_e$ が消えるので $X_{J,E}$ を経由する。
全ての互いに素な $J,E$ に対し
$\mathcal O_{X_{J,E}}\simeq\mathbf R\pi_{J,E*}\mathcal O_{Y_{J,E}}$ を同じ実装で満たすための必要十分条件は、
さらに一つの $d\notin J\cup E$ を加えたときに毎回

$$
   (L_J+I_d)+\bigcap_{e\in E}(L_J+I_e)
       =\bigcap_{e\in E}(L_J+I_d+I_e).                                     \tag{6.6}
$$

**必要性。** 右に入る $a$ を取り、$Y_{J,E\cup\{d\}}$ の $d$ が非零のチャートでは $a$、
他のチャートでは 0 を指定する。二つのチャートの重なりで一致する。正則関数は降りるので $A$ の元 $b$ で表せる。
一つの承認 $f$ だけに制限した $Y_{J,\{f\}}$ への引き戻しは $A/(L_J+I_f)$ 上単射だから、
$b-a\in L_J+I_d$ かつ $b\in\bigcap_e(L_J+I_e)$。これで左に入る。逆包含は常に成立する。
各部分に一つずつ切断があるとは仮定していない。

**十分性。** §4.2 の $Y_D$ を使う。その制限は $A/L_J$ の上で $E$ の承認だけに §4.2 を施したもの。
(4.2) の最初の $A$ はここでは $X_{J,E}$ の座標環に置き換える。
増大項を除く複体を $C(J,E)$ と書く。一行なら次数 0 のみ。
$E$ に $d$ を加えると、新しい複体は
$$
 C(J,E)\ \oplus\ A/(L_J+I_d)\ \longrightarrow\ C(J\cup\{d\},E)
$$
の制限の差の写像の錐を $[-1]$ だけずらしたものになる。実際、$d$ を含む添字と含まない添字に分ければよい。
右も左も帰納的に次数 0 に集中する。次数 0 の写像は全射である（$d$ の成分から既に全射）。
その核は $A$ の二つの商での値が共通の商で一致する対。
(6.6) によってこの共通の商は二つのイデアルの和による商である。
従って二イデアルの剰余の貼り合わせで、核は $X_{J,E\cup\{d\}}$ の座標環になる。これで帰納が閉じる。

[紙上証明済み・査読通過] この条件が特徴づけるのは **どの承認を次に残してもよい**という要求を加えた存在問題である。
最後まで全ての承認を残すだけの場合には (4.2) がこの構成を判定する。
以前の $J$ と次の $E$ 以外の任意の外部条件でも同じとはいえない（§4.2 の二軸）。
一つの表に対し (6.6) は有限個のイデアル演算であり、整数係数の有限表示であれば
イデアルの和・共通部分・所属を計算して判定できる。


### 6.7　同じ接線を持つ要求を登録する

[開予想] **メニューと手順を分けて入力する。** 部門ごとに、候補名 $v$ に対し公開変更
$$
           \gamma_{i,v}(t)=(t,p_{i,v,1}(t),\ldots,p_{i,v,a_i}(t))
$$
を与える。係数環は非零可換環 $B$、各多項式の定数項は 0。
ある一つの体への特殊化で各部門内の候補は互いに異なる多項式列になるとする。
最初の欄は実際に要求した変更量を読むために置く。
許可表 $R$ は各部門から一つずつ選ぶ任意の有限関係であり、全ての候補が現れるとする。
各部門が他の候補を選ぶ前に編集値を決める。複数部門を結合した仕様は、各 $x\in R$ の
$\prod_i\gamma_{i,x_i}$ のグラフのスキームとしての合併である。
すなわち全公開座標の多項式環で当該のグラフイデアルを $J_x$ とし
$A=B[\text{公開座標}]/\bigcap_{x\in R}J_x$ とする。
$R$ は合成 Law を解いた後に取り出してもよい。逆に $A$ から、許可されたグラフの組を復元できる。
許されない組では、上記の体の上で他のどのグラフにも入らない一般点があるからである。

[開予想] 一つの承認では各部門が相手を見ずに、表示されたリストの任意の候補を選べる。
部門別の手順は $h_i$ 個以下のスカラー欄から公開値を計算する固定の多項式で、入力の原点を公開原点に写す。
選択名は**どの欄を編集するか**には使えるが、計算時に別の無料の分岐入力にはしない。
各候補を一欄だけの編集で実現できることを求める。計算式は同じリストなら再利用する。
したがって、各欄に異なる候補を割り当てる際に必要な欄数も設計変数である。
行 $d$ が扱う公開範囲は、表示された組のグラフの合併である。構造層の保存は撤回時も §6.6 の意味で要求する。

[紙上証明済み・査読通過] **部分定理。** このような変更の実装が部門別 $m_i$ 種類、各 $h_i$ 欄で存在することと、
次の三検査を全て通る有限表の存在は同値である。

1. 安全な直積 $d=\prod_i S_i(d)$ で全ての $R$ を覆い、$M_i\le m_i$。
2. 各 $|S_i(d)|\le h_i$。
3. $I_d=(\bigcap_{x\in d}J_x)/(\bigcap_{x\in R}J_x)$ に対し (6.6) が成立する。

**必要性。** 安全性は独立な実行とグラフの復元から、被覆は全要求の受理から従う。
撤回試験の必要性は §6.6。二つの候補を同じスカラー欄で出せるとする。
その欄だけで変更量を返す多項式を $f$ とすれば、欄への書き込み $s_v(t)$ は
$s_v(0)=0,\ f(s_v(t))=t$ を満たす。形式冪級数での書き込みまで許しても、
$f'(0)$ が単元であるため $s_v$ は合成逆元として一意である（係数ごとに単元で割る）。
従って残りの応答も同一となる。一次の接線が一致しても、この議論は別の二曲線に別の欄を強制する。

**十分性。** §6.6 の $Y_D$ の行の座標点を使う。
一つのリスト内で候補ごとに一つずつスカラー欄 $s_v$ を割り当て、第一欄は和、
残りはそれぞれ $\sum_v p_{i,v,j}(s_v)$ とする。同じ部門内では一度に一欄だけを動かす。
各部門で選んだグラフの積は該当行に属し、$[z]$ をその座標点に保ったまま全ての係数環の変更後にも実行できる。
$J$ への退路を保つ期間には $L_J=0$ となる変更だけを実行する。
ここでは手順を選んだ直後の基準値からの編集を比べる。実行後に別候補に移るときの消去は別の編集となる。

[反証済み no-go] **接線による判別と、体積だけによる判別。**
有理数上で $y=0,t^m,2t^m$ は $m-1$ 次まで一致する。別の欄が必要なので $h=1$ とすると
各承認は一本の曲線だけを扱う。三つのイデアルのいずれの二つの和も $(y,t^m)$。
$y$ の零点のイデアルと他の二つの交わりとの和は $(y,t^{2m})$ である。
実際、他の二式は互いに共通因子を持たないため交わりは積であり、$y=0$ を代入すると $2t^{2m}$ になる。
よって (6.6) が落ちる。二欄で二本と一本に分ければ、二行では (6.6) が常に成立する。
三つの候補は、全て接線が同じで、なお一欄ごとの別承認で最初に貼り合わせが壊れる最小数である。
これで説 Ⅰ の二つ目と説 Ⅱ の二つ目を退ける。

[紙上証明済み・査読通過] **(6.1) と同じ最適化に戻る場合。** 各部門で $y_v=t^m$、他の $y_{v'}=0$ となる候補 $v$ を考える。
$m\ge2$ とすれば全候補が同じ接線を持つ。このままでは $t$ が全候補で共通のため、
初期化分解には注意が要る。次のように確認できる。

[紙上証明済み・査読通過] より一般に各部門 $i$ の候補を段階的に分割する。
各段階に相異なる正整数 $d$ を昇順に割り当て、最後は単点分割にする。
各段階の各部分 $C$ に対し $t_i^d\mathbf1_{v\in C}$ を一つの応答とする。
整数係数、異なる次数、複数の初期の一致、各部門で別の分割を許す。
任意の許可表とその任意の承認の選び方で (6.6) が自動的に成立する。

**導出。** $A$ を $R$ で添字付けた $B[t_1,\ldots,t_k]$ の直積内の像で読む。
単項式 $t^\alpha$ の係数として現れるのは、各部門で $d\le\alpha_i$ の最後の分割（なければ全体一つ）
を使い、その積で $R$ を分けた各部分上で一定な関数ちょうど全てである。
実際、同じ部門の二つの部分は包含関係にあるか交わらないから、任意の積の係数は一定になる。
逆に部分の指示関数は各部門一つの応答を掛け合わせて作れ、余った次数は $t_i$ の冪で補える。
各部分の指示関数に $t^\alpha$ を掛けたものが次数ごとに共通の基底となる。
行のイデアルはその行と交わらない部分の基底だけに台を持つ。
従ってイデアルの和と交わりは基底の部分集合の和と交わりであり、(6.6) が成り立つ。
これにより全ての $R$ と任意の係数環で、表の存在と実装の存在が 1、2 の検査だけで同値となる。

[反証済み no-go] 同じ三候補、同じ最初の相違次数 $m$、同じ接線であっても、応答をこの三つの別々の座標にすれば
一欄・三承認で成功する。$y=0,t^m,2t^m$ の一座標では失敗した。
候補の対ごとの接触次数を全部集めても、三つを同時に見たときの係数の独立性は分からない。

<a id="exchange"></a>
### 6.8　同じ部門が何度現れても、どの位置を組み替えられるか

[紙上証明済み・査読通過] **部分定理。** 語ごとに、群の位数は三以上とする。
一つの部門がその語に二回以上現れる場合は、さらに非単位元の各共役類の大きさが三以上とする。
共役類の大きさに関しては、以下の結論を得る十分条件を与える。
各部門の公開型は全ての担当位置の値をまとめた一型。公開関係は全ての語の同時検査一つであり、
等号と全ての値指定を使う。部門は少なくともどこかに現れるとする。
このとき、**全ての冪等保存演算は、語ごとに一つの入力案を選び、その語の全位置でその案を採る演算に限る**。
従ってどんな有限の交換先に対しても、交換前をこの系とする A1 の検査は二案で尽きる。
特に、案件ごとに所有関係の異なる多数の閉路の値を一つにまとめても、この上限は変わらない。

**導出その一。同じ語での部門の再登場。**
まず一語だけにする。注目する部門の $l$ 個の値を巡回順に $x_1,\ldots,x_l$ とする。
次の出現までの他部門の積を $h_j$ とすれば、各 $h_j$ は独立に群全体を動く。
同じ部門が間に何度も現れてよい。各位置を独立に変えられることをここで用いる。
禁止される相手は
$$
             x_1h_1\cdots x_lh_l=1                                         \tag{6.7}
$$
で定まる。相手を一様に取れば全ての $x$ で同じ正の割合である。
異なる $x,y$ について、$x$ の禁止相手のうち $y$ も禁じる割合は高々 $1/3$。
$l=1$ なら 0。$l\ge2$ では回転して $x_1\ne y_1$ とし、
(6.7) で $h_l$ を決める。残りの $h$ は独立一様である。
$h_2,\ldots,h_{l-1}$ を固定すると、両方の禁止は
$x_1h_1 U=y_1 h_1 V$、$U=x_2h_2\cdots h_{l-1}x_l$、$V=y_2h_2\cdots h_{l-1}y_l$
と書ける（$l=2$ では $U=x_2,V=y_2$）。
$h_1^{-1}y_1^{-1}x_1h_1=VU^{-1}$ の確率は高々 $1/3$ となる。
従って異なる局所値は必ず相手で区別できる。

二項演算では、相手全員を固定して使えば、出力の禁止相手の集合は二入力の禁止相手の和集合に含まれる。
そのため出力は二入力のどちらかである。これは位置ごとではなく、部門の全値をまとめての結論である。
異なる二部門で一位置ずつ動かし、それ以外を固定する。
この二位置の禁止対は全単射のグラフである。固定された位置は全値のどちらかを返す性質で動かない。
従って §3.5 の二項の議論から、この二位置の演算は共通の射影である。
一方の位置とその部門内の他の値を自由に選んでも、相手部門の演算は変わらない。
全ての相異なる二部門を使えるので、一位置だけ動かす全ての二項で番号が一致する。

**導出その二。任意の案数。**
$b$ 項の保存演算について、引数を二組にまとめると、いまの結論で一位置だけ動かす際の
共通の勝ち集合が定まる。二つの勝ちは交わる。実際、勝ちが互いに素なら異なる二部門の一位置ずつで、
各々の勝ちに禁止対の一方を置き、残りに第三値を使って全入力の禁止を避けられる（§3.5）。
任意の高々三分割で少なくとも一つは勝つ。これには出力が元の一位置だけを動かすと仮定してはならない。
一部門の入力を一位置だけで変化させ、分割の各部分に異なる値を置く。
その部門の出力全体を禁じる相手 $h$ を一つ取る。$h$ が禁じる入力添字集合 $J$ は
空または分割の一部分である。空なら全ての相手を $h$ に固定して保存に反する。
$J$ が負けるなら、$J$ 上だけ相手の一位置を別値に変更する。入力は全て許され、
補集合が勝つので出力の相手は $h$ のままで矛盾。従って $J$ は勝ちである。
§3.4 と同じく単点の勝ちがあり、全ての二分割がその案 $j$ を選ぶ。

一般の入力でも、ある部門の出力が第 $j$ 案の値と異なるなら、それを禁じて第 $j$ 案を許す相手を取れる。
この相手が禁じる入力の添字集合は $j$ を含まないから、同じ一位置の変更で矛盾する。
これで部門全体に対する共通射影となる。

**導出その三。複数の語を同じ型で扱う。**
一語 $w$ に注目し、他の語の入力を各案で許されたものに固定する。
部門 $i$ において、他の各語でこの部門の入力が案によって高々二種類なら、
各々の語で相手を全案同じにして許可できる。相手の一位置だけで高々二つの禁止値を避ければよい。
このとき $w$ での $i$ の入力を全て同じ値にすれば、その値が返る。
実際、$w$ の他部門の値も全案同じにして任意の許可相手を使うと、他部門は全型の冪等性で変化しない。
(6.7) の禁止相手による区別があるためである。

$i$ の他の語での入力が任意に動く場合は、各語で相手側の一位置だけを二つの値から選んで
案ごとの禁止を避ければよい。これで各相手部門について他の各語で高々二種類となる。
上で示した冪等性をその部門に使えば、再び $i$ も $w$ の入力が同じならそのまま返す。
従って他の語で任意の許可列を固定して得た演算は、$w$ の各部門で冪等である。
$w$ を保つから共通射影である。

最後に、$i$ の他の語での入力列を二通り比較すると、他の各語の各案で
相手側の一位置を選んで二つの禁止を同時に避けられる。従って二通りに共通の相手で試せる。
$w$ の別の所有者の演算はこの二通りで変化しないため、射影の番号も不変。
これで各語の番号が他の語から独立となる。逆に語ごとに選べば明らかに保存する。

[紙上証明済み・査読通過] **交換への適用。** 語ごとの選択はどの許容木でも不変で、二案の選択の合成で全てを作れる。
§3.3 の列を語に置き換えると、語に関与しない部門をその列だけ一値とみなせば同じ証明が通る。
中央の承認番号でも、部門別の名前と承認表でも、
二案での交換なら元の表に語ごとの極大な射影行の全ての組合せが入っている。
逆に各語で個別に作った被覆の直積は、どの案数でも交換できる。
この結論が重なる語で使える根拠は、他の語の入力を固定した射影番号の独立性にある。
一語で十分な A2 だけでは、他の語とまとめた入力型の演算の形は与えられない。

[反証済み no-go] 位数二では一位置ずつの二部門の不等式でも、片方で交わり、片方で結びが使える。
また中心を持つ群で一部門が二度現れると、片方の値に中心元を掛け、もう片方に逆元を掛けても
相手が区別できない。例えば三元巡回群で $ABAB$ とする。$A$ だけが異なる二入力を受け取ったとき
第一入力の二成分に $+1,-1$ し、それ以外で第一射影にすれば冪等保存演算だが共通射影ではない。
二部門、四位置は隣接を異なる所有者とする再登場の最小数である。
これは上の射影の形についての反例であり、二案打切り自体はこの例からは否定できない。
共役類が二元の場合の一般的な必要性も主張しない。

[紙上証明済み・査読通過] $\mathrm{SL}_2(\mathbb F_q)$、$q=2^r\ge4$ は再登場の十分条件を満たす。
中心はスカラー行列に限られ、行列式と標数から単位元だけである。
二元の共役類があると群から二元対称群への全射を生む。
しかし上三角の基本行列のパラメータを非自明な対角行列で共役すれば $a\mapsto c^2a$、
$c^2\ne1$ である。その交換子がパラメータ $(c^2-1)a$ の全てを実現する。
下三角も同様で、基本行列が群を生成するから全射はない。

[反証済み no-go] **§5.6 で七行でも失うもの。**
二欄で可能な全案で、各部門の辺は $H=\{0,1\}$ と $2$ を含む $B$。
一部門で $u\in H\setminus B$、$v\in H\setminus\{u\}$ とする。
第一射影の値を $(2,u)$ だけ $u$ に変え、他の部門は第一射影とする。
禁止組を出すには第一入力が禁止組でなければならず、公開は保存される。
$\{2,v\}$ で第一射影、$\{2,u\}$ で $u$ を底とする交わりだから許容木でも
$(2,v)\mapsto 2,\ (2,u)\mapsto u$ は不変。
辺 $B,H$ を持つ二行から、同じ出力辺に $2,u$ の両方が必要だが、その辺はない。
三欄で §5.6 の三行を使うと極大直積の全体なので、中央に一つの承認番号を置けば §2.2 で全案数を保証できる。
組合せの全件試験では七行も通る。接続先が不明なままの交換を調達条件に入れると、
二欄は中央の保管費をいくら支払っても二種類のままでは採用できない。


<a id="reach"></a>
### 6.9　(6.1) が真なら、どの設計を採用できるか

[紙上証明済み・査読通過] **予想からの帰結。** 有限個の語と担当を固定し、各語に
$G=\mathrm{SL}_2(\mathbb F_q)$、$q=2^r\ge4$ を使う。全ての語を $n$ 件扱う。
$q$ を固定して $n\to\infty$ を先に取り、次に $q\to\infty$ とし、
$\log M_i/(n\log q)$ の二重上極限を部門別の上限 $r_i$ に抑える。
(6.1) を仮定すると、次の四つの許容領域が一致する。

1. 組替えを課さずに全件を独立承認できる。
2. 上に加えて、未知接続先への A1 の交換で、中央の承認番号を隠れた一型とする置換ができる。
3. §6.7 の段階的分割の多項式 Law で、一欄の編集で各要求を実現し、承認の撤回に対しても構造層を保てる。
4. 3 の表を 2 の交換にも使える。交換で比較するのは各部門の公開候補名の関係であり、任意の環値点の試験と混ぜない。

欄数の上限を置かないとき、その領域は
$$
 \exists x_{w,e}\in[0,1],\qquad \sum_{e\in E_w}x_{w,e}=k_w-2,\qquad
                   r_i\ge d_i(x):=\sum_{w}\sum_{e\ni i}x_{w,e}.                 \tag{6.8}
$$
一部門が複数の位置にあれば接する辺を全て数える。同じ位置の値を二度読む条件はここには含めない。

[紙上証明済み・査読通過] **三角形で登録と欄数を同時に制限する。**
一件で部門 $i$ の担当数を $l_i$、$N=|G|$ とし
$$
 h_i=\max(1,\lfloor N^{nl_i}q^{-na_i}\rfloor),\qquad 0\le a_i\le 3l_i
$$
とする。1、2 では各許可範囲の要素数に、3、4 では局所手順の有料欄数にこの上限を課す。
語が全て三角形なら、次の外側と内側の評価を得る。

$$
 \begin{array}{rl}
 \text{必要} & r_i\ge\max\{a_i,d_i(x)\},\\
 \text{十分} & r_i\ge d_i(x)+(a_i-y_i)_+ .
 \end{array}                                                                \tag{6.9}
$$

いずれも (6.8) の $x$ が存在することを要求する。十分な側では各 $x_{w,e}$ を辺の両端に非負で
分配し、部門 $i$ が受け取る総量を $y_i$ とする。$y_i$ はその部門が点を**送る**割合の和である。
一語あたり高々一部門だけに欄の削減を課すなら、必要な側のどの $x$ にも、
削減を課した部門に接する辺の全量をその部門に配れるので両式は一致する。
一つの三角形なら、三部門全てを同時に制限しても $\sum_i a_i\le1$ の全域で一致する。
実際、各部門に $\min(a_i,d_i(x))$ 以上配れる。単独では接する量を超えず、
二部門以上なら接する量は 1、全要求も 1 以下だから、辺から端点への分数輸送が存在する。
余りは任意に配ればよい。一般の同時制限について必要側が十分かは未決である。

[紙上証明済み・査読通過] **必要性を (6.2) に帰着する。** 全件の場合は $\mu(U)=\prod_w(1-1/N)^n$。
$\log D_w/\log q$ の下極限が 1 以上であることは [n1033 §7.4](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md#aat33-first)
のユニポテント部分群の議論による。(6.2) を使えば、全ての $u\ge0$ について
$\sum_i u_i r_i\ge\sum_w c_w(u)$。各語で線形費用を最小化すれば $k_w-2$ 本の最小の辺を選ぶから、
閉凸な上閉集合の分離で (6.8) が出る。また $\max u_i=1$ の一方向で $\epsilon>0$ だけ不足すると、
十分大きい $q$ で十分大きい $n$ について、許可された中で扱える割合も
$q^{-n(\epsilon/2-o(1))}$ 以下になる。全件を要しないこの主張にも同じ (6.2) を使った。

[紙上証明済み・査読通過] **既に導ける必要性と達成。** 全部門の入力はどれもある許可組に現れる。
従って三角形の欄上限から $M_i h_i\ge N^{nl_i}$ が出て $r_i\ge a_i$。
この下界と §6.7 の実装から表への変換には (6.1) は要らない。

上界は n1033 §7.4 の二辺を消す構成を **一件ずつ** 固定する。
各語の二辺を選び、射影直線上の点と部分集合を共通の乱数とする試行で、許可組の成功確率は
$\eta\ge(q-1)/(4(q+1))$。非単位元は固定点が高々二つで、異なる二点の所属を指定できるからである。
$O_{k_w}(\log N)$ 個の試行を先に固定すれば合併評価で全ての組を扱える。
残る辺の両端で伝える点は $q+1$ 通り。各部門が複数位置を持つときは、それらの試験を一つの範囲に束ねる。
選んだ試行番号も各部門に記し、中央で一致を検査する。ゆえに $\log q$ 単位の費用は
残した辺の接続数に $O_{k_w}(\log\log q/\log q)$ を足したもの以下である。
二辺を除く選び方の凸包は (6.8) の $x$ の範囲そのもの。
これを件数による配分で実現する。一件ごと、語ごとの表の直積なので §6.8 の交換も通る。

三角形なら一件一語で一本だけが残る。
残す辺のどちらの端を送り手にするかも選べる。送り手では一つの点の像または逆像が指定され、
推移的作用により許される元は高々 $N/(q+1)$ 個。受け手は届いた点の像の集合への所属を検査する。
その端の範囲も $N/(q+1)$ に抑えられるという推測は成立しない。例えば集合が射影直線のほぼ半分なら、
この検査を通る元も約半分である。
有向辺の選び方を上の分配どおりの比率で使い、部門 $i$ の $nl_i$ 個の出現を別々に見て、
各回の削減指数を送り手なら 1、それ以外なら 0 とする。
その和を $Y_i'$ とすると $Y_i'/n\to y_i$。
$s=\log_q N$ として、各出現の指数 $b$ を $b\le c\le s$ の範囲で増やし、
和が $\max(Y_i',\min(na_i,nl_i s))$ となるよう配分する。
一出現での辺を $\lfloor Nq^{-c}\rfloor$ 個以下ずつに分ければ、種類の増加倍率は高々 $3q^{c-b}$。
各辺の大きさの積は整数で、$N^{nl_i}q^{-na_i}$ が 1 以上ならその床以下、1 未満なら 1 となる。
分割は一件一語ごとに完結しているので組替えを壊さない。
追加率は $(a_i-y_i)_+$ 以下であり、1–4 の全てを実現する。

[紙上証明済み・査読通過] **予想による差。** 単一の三角形で等重みの場合、
既知の真部分集合から一人平均 $1/2$、(6.9) なら $2/3$。
例えば各部門の上限 $r_i=3/5$、$a_i=1/3$ は既知の個別条件と対の条件を全て満たす。
(6.1) が真なら、どんな中間空間を探しても構造層を保ち全ての候補を一欄で処理するこの設計は実現せず、
処理できる割合も $q^{-n(1/10-o(1))}$ 以下になる。
$r_i=2/3$ に上げれば全組が通る表と実装を作れ、未知の接続先への交換も通る。
逆に $a_1=1$ として第一部門だけ欄を減らすと、全員共通上限は 1 以上が必要で、
$r=(1,1/2,1/2)$ も実現できる（この比較では他二部門の $a_i$ は 0）。
この欄数による逆転は (6.1) を待たずに決まる。

[紙上証明済み・査読通過] 単一の奇環に (6.8) を制限すれば未解決の X1 を含む。
複数の語では、各語を単独で最適化してから足すことの正当化も加わる。
(6.6) はさらに、点に付けた登録だけでは通っていた表を、別の高次応答をもつ同じ $R$ に移すと
失う場合を判別する。§6.7 の段階的分割では、実装があればその表を取り出せ、任意の表を実装に戻せる。
この族の任意の中間抽象に対する率下界が破れれば B の同じ率下界も破れ、その逆も成り立つ。

<a id="central"></a>
### 6.10　格上げの判別入力（追加検算前）

[開予想] 一部だけを扱えればよい場合、射影直線上で送る点をあらかじめ一つに固定すると、
その辺の両端で登録が不要になる。成功する割合の損は、値を受け渡す一端での一点指定一つ分である。
受け手にも同じ指定の費用を課してしまった §6.9 の見積りの失敗がここで効く。
この操作は、二辺を消すことと併用できる。すると登録費二つの和と一つの指定との小さい方が
辺の価格ではないか。$0\le u_i\le1$ とし、(6.1) を次へ強める。

$$
 \boxed{\displaystyle
 \sum_i u_i H(A_i)+D_{\rm KL}(\nu\Vert\mu)
 \ \ge\ \sum_w \log_2 D_w
     \min_{\substack{F\subseteq E_w\\ |F|=k_w-2}}
       \ \sum_{e=ij\in F}\min\{1,u_i+u_j\}.}                                  \tag{6.10}
$$

[開予想] $u/(2\max u_i)$ を代入すれば (6.1)、$u=\mathbf1_I$ で (6.3) の
$H(A_I)$ を各エントロピーの和に替えた式が出る。これらを同時に含む主張を本命にする。
対立する説明は、**整数の切り分けだけで必要な損が尽きる**という説と、
**それに (6.1) の全ての重みを足せば尽きる**という説。ここで損は、扱える最大割合の
負の対数を $n\log_2 q$ で割ったものである。

[開予想] 次の二つの入力を検算前に固定する。
語は巡回順に書き、群と極限は §6.9 のものとする。
各説の下界が候補になるだけで、上から一致しなければ値の予測は未決とする。

| 語と登録率上限 | 整数のみ | 整数と (6.1) | (6.10) |
| --- | ---: | ---: | ---: |
| $ABC$、各 $1/2$ | 0 | $1/4$ | $1/4$ |
| $ABCAZDZ$、$(r_A,r_B,r_C,r_D,r_Z)=(3,1,1,1,4)$ | 0 | $1/4$ | $1/2$ |

[開予想] さらに、反復担当のない二語以上でも、共有する部門が増えれば同じ差が出るかを独立に試す。
予想の下界を使わない入力件数の数え上げ、点の伝達の組合せ、最適化の双対、異なる群で照合する。

[開予想] **追加の判別入力。** 三つの偶環で二つの長さの異なる区間を使えば、
(6.10) 全体を仮定せずに勝敗が決められると予測する。別に、再登場なしで二部門を共有する例を置く。
列「整数と (6.1)」は同じ全入力への両不等式族の最大下界を指す。
異なる部分問題を選び、条件付きの情報を各部門に割り付け直す推論は含めない。

| 語と登録率上限 | 整数のみ | 整数と (6.1) | (6.10) |
| --- | ---: | ---: | ---: |
| $ABCD,ABAB,EBED$、$(r_A,r_B,r_C,r_D,r_E)=(3/2,3/2,4,4,1)$ | $3/2$ | $3/2$ | $2$ |
| $ABC,AZDYEXBT$、$r_A=r_B=5/2,\ r_C=r_D=r_E=1/2$、他は 2 | $1$ | $1$ | $5/4$ |

[開予想] 一行目で損が $3/2$ より真に大きいとの独立の証明が得られれば、二つの対立説を退ける。
$2$ 未満での構成なら本命を退ける。二行目は未解決の奇環を含むので、下界と実現例を別に記す。

<a id="many-cycles"></a>
### 6.11　異なる閉路に使った情報を二度数えない

[紙上証明済み・査読通過] **部分定理。** (6.10) の各語の最小値を $f_w(u)$ とする。
部門を全体で一度だけ左右に分ける。語 $w$ に対し
$$
   T_w=\min(1,\text{辺ごとの }u_i+u_j\text{ の二番目に大きい値}),\quad
   p_w=\sum_{\substack{e=ij\in E_w\\ i,j\ {\rm 同色}}}
         \big(\min(T_w,u_i+u_j)-\max(u_i,u_j)\big).
$$
このとき **(6.10) の $f_w(u)$ を $f_w(u)-p_w$ にすれば常に成立する**。
特に、正の重みの部門どうしを結ぶ全語の辺が一つの二部グラフをなせば、
(6.10) はそのまま成立する。零の部門を介する奇環、語間の任意個の共有、部門ごとの任意の相関を許す。
同色の辺をどこに残すかを最適化してもよい。

**導出。** $T_w$ の大きい順に語を並べ、先行する語の入力を $P_w$、当該語の入力を $X^w$ とする。
$N_w=|G_w|$ と置く。語当たりの偏り
$\delta_w=k_w\log N_w-H(X^w\mid P_w)$ は非負で、和が $D_{\rm KL}(\nu\Vert\mu)$ になる。
固定した部門集合 $S$ ごとに
$$
 \delta_w+I(A_S;X^w\mid P_w)
       \ \ge\ (b_w(S)-2)_+\log D_w.                                          \tag{6.11}
$$
実際、$A_S$ を固定して §6.4 の安全な直積 $C$ を作り、一語に射影する。
射影後も各指定部門と残りの全部門との直積である。一語の積の検査は全ての組で成立する。
そのため §6.4 の射影評価を一語だけに使えば、入力の台の大きさは
$N_w^{k_w} D_w^{-(b_w(S)-2)_+}$ 以下。$P_w$ をさらに固定しても台は広がらない。
左辺は $k_w\log N_w-H(X^w\mid A_S,P_w)$ だからよい。

左右の各部門で $u_i>t$ となるものをそれぞれ $L_t,R_t$ と書く。
単調な非負の劣モジュラ関数 $g$ に対して
$$
   F_g(T)=\int_0^T g(L_t\cup R_{T-t})\,dt
$$
は $T$ に関して単調非減少である。実際 $T$ を $T+h$ に増やすと、
$t\le T$ では $R_{T+h-t}\subseteq R_{T-t}$ なので、劣モジュラ性により
被積分関数の減少量は $g(R_{T-t})-g(R_{T+h-t})$ 以下。
追加される区間では $g(R_{T+h-t})$ 以上である。従って差は
$\int_T^{T+h}g(R_s)\,ds$ 以上になる。

$g_w(S)=H(A_S\mid P_w)$ はこの条件を満たす。最後の次には全入力で条件付ける。
(6.11) を $S=L_t\cup R_{T_w-t}$ で $0\le t\le T_w$ にわたり積分すると、
相互情報量の寄与は $F_{g_w}(T_w)-F_{g_{w+1}}(T_w)$。
語を通じた和は、今の単調性と $T_w$ の順序により
$F_{g_1}(T_1)\le\sum_i u_i H(A_i)$ 以下である。偏りは各 $T_w\le1$ なのでそのまま一度払えばよい。

各部門が語中で接する辺は少なくとも二本あるので、そこに出る全ての $u_i$ は $T_w$ 以下である。
異色の辺に $S$ が接する長さは $\min(T_w,u_i+u_j)$、同色なら $\max(u_i,u_j)$。
$(b-2)_+\ge b-2$ を使うと、積分した係数は
$$
  \sum_{e=ij\in E_w}\min(T_w,u_i+u_j)-2T_w-p_w=f_w(u)-p_w
$$
以上になる。右の等号は、最大の二本はいずれも $T_w$ に切られ、残りは
$\min(1,u_i+u_j)$ のままだからである。これで証明が閉じる。

[紙上証明済み・査読通過] (6.3) の一度の平均では、$ABCD$ で $u_A=u_B=1/2,u_C=u_D=0$ として
係数 $1/2$ を得るには $A,B$ を同時に半分の長さだけ選ぶ必要がある。
同じ重みの $ABAB$ で係数 2 を得るには少なくとも片方を常に選ばなければならない。
同一の抽出では両立しない。この難点は、入力のどの部分を既に知っているかで登録の情報を分けると解消する。
一方、三角形の等重み $1/2$ ではどの彩色でも $p_w\ge1/2$ が残る。
§6.5 の二通りの壁が、切り分けと射影の両方に残っている。

<a id="exponent"></a>
### 6.12　どれだけを低費用で引き受けられるか

[紙上証明済み・査読通過] **(6.10) を仮定した帰結。** §6.9 と同じ語族、群、極限、非負の率上限 $r$ とする。
ここでは全許可入力の中で承認できた割合 $\theta=\mu(U)/\mu(R^n)$ に対し
$-\log\theta/(n\log q)$ の二重上極限の下限を求める。
空の表の損は無限大。部門別の登録済みの範囲だけを使い、全ての承認が安全なことを要求する。
$B=\sum_w(k_w-2)$ と置く。最適な損は
$$
 \begin{aligned}
 E(r)&=B-\max\left\{\sum_{w,e}x_{w,e}:
     0\le x_{w,e}\le1,\ \sum_e x_{w,e}\le k_w-2,\ d_i(x)\le r_i\right\}\\
 &=\max_{0\le u_i\le1}
     \left(\sum_w f_w(u)-\sum_i u_i r_i\right).
 \end{aligned}                                                             \tag{6.12}
$$
ここで $d_i$ は (6.8) と同じ。上式では登録を使って点を渡す辺を数え、
下式では登録の代わりに入力の割合を失ってもよいときの各辺の価格を足す。
特に全員が $r$ の一つの $k$ 角形で各部門が異なるとき、損は $(k-2-kr/2)_+$。
上からは各辺に $\min(1-2/k,r/2)$ を置けばよく、逆は総和である。

[紙上証明済み・査読通過] **双対と、(6.10) を仮定した下界。** 最初の最大化で $d_i(x)\le r_i$ だけを双対化する。
語ごとに $1-u_i-u_j$ の正のものを大きい順に高々 $k_w-2$ 本取る。
1 より大きい価格を 1 にしても各正の部分は変わらない。
よって線形計画の強双対性により二式は等しい。
(6.10) で $\nu$ を $U$ 上一様に取ると
$$
       \mu(U)\prod_w D_w^{f_w(u)}\le\prod_i M_i^{u_i}.                       \tag{6.13}
$$
全語族での両式の同値は §6.3 の型の議論をそのまま使える。
(6.13) を $n$ 件に使うと右辺の率と
$\log\mu(R^n)/(n\log q)\to0,\ D_w\ge q-1$ から (6.12) の下界が出る。
具体的には下極限でも同じ下界になる。$E(r)=0$ の場合には、これだけでは全件を扱えるとはいえない。
全件用の構成は §6.9 で与えた。

[紙上証明済み・査読通過] **達成に予想は要らない。** 上の最大化を達成する $x$ を固定する。
語ごとに辺の上限と総和の上限だけを残した多面体の頂点は 0,1 である。
分数が二つあれば逆向きに動かせ、一つだけなら整数の総和の上限と等しくないからである。
従って各語で $k_w-2$ 本以下を取る選び方を、$n$ 件に件数の比で割り振り $x$ に近づけられる。
各回、選んだものを**伝達する辺**とし、残りから二辺を除き、さらに残る辺を**点を固定する辺**とする。

§6.9 の射影直線の試験を用いる。今度は始点に一つの点、比較する辺に大きさがほぼ半分の集合 $V$ を固定する。
点を固定する辺にはあらかじめ各一点を定める。両端はこの点を使って検査するので、登録数に倍率は掛からない。
伝達する辺だけ、両端が同じ点を選ぶ。積が単位元なら比較する二点が同じになるので安全である。
入力を独立一様に動かすと、二方向とも新しい一位置を通るたびに、新しい点は過去の全てを条件にしても一様である。
一部門が再登場しても異なる位置の入力は独立である。最後に比較する二点は別々の位置を最後に通る。
従って点を固定した本数が $j$ なら、この試験で承認できる割合は積一様分布の下でちょうど
$$
      (q+1)^{-j}\,\frac{|V|(q+1-|V|)}{(q+1)^2}.                             \tag{6.14}
$$
これには入力が既に許可されている確率を掛けない。試験を通った時点で許可されている。
登録は伝達する辺一つにつき両端で各 $q+1$ 倍以下、中央の表はこれらの点の全ての割当てを使う。
語ごと、件ごとに掛け算すると (6.12) の上界となる。
比較の定数因子は $\log q$ で割る極限にだけ依存して消える。

[紙上証明済み・査読通過] **下界が無条件になる範囲。** 双対の最大点で (6.13) が分かれば十分。
従って §6.11 により、全体が二部グラフなら無条件で、さらに最大点の一つで $p_w=0$ が全ての語で成立すれば
奇環があっても (6.12) は確定する。任意の固定された語族では、
(6.10) を待たずとも損の下界と上界の差は、選んだ最大点と最適彩色に対し $\sum_w p_w$ 以下である。
この評価は、同じ部門の登録が語間で相関し、同じ入力に指数個の承認が重なる場合にも使える。

[紙上証明済み・査読通過] **全件での交換・低費用の一部承認・撤回の共存。**
(6.10) の下で全件を扱う場合は §6.9 の四通りで同じ率領域となる。今度は、全許可入力を救済する別料金の手段を許し、
登録上限は安価な手順にだけ課す。一つの行が安価であるには全部門でその登録を使うことを要し、
どの行を安価に使えるかもあらかじめ表示する。全体での交換と §6.7 の撤回の両方を要求する。
(6.12) はこの意味で安価に扱える割合についても同じである。

実際、下界は安価な行だけを取り出せばよい。達成では各語各件の表に全許可組の単点の行を
救済用として追加し、表を直積にする。全部の成分で安価なものを使う行だけを安価とする。
中央の承認番号で区別すれば、同じ集合を二用途に使ってもよい。語ごとの組替えは中央の番号にも
同じ選択を行えば保てる。全許可組の単点だけを大きな表に足すのでは、他の行との組替えは保証されない。
§6.8 で未知の接続先への交換が通り、段階的分割の任意の係数環では §6.7 で全ての行を実装できる。
救済の保管は一件一語で高々 $N^{k_w}$ 行の追加に加え、他の語や案件との組合せに及ぶ。
救済の費用も登録に含めるときは、ここでの率の主張は使えない。
一部だけを承認した関係に A1 の全件の議論を当てはめてもいない。

[紙上証明済み・査読通過] **一つの三角形で、さらに三部門同時に欄数上限を課す。**
(6.9) の $a_i$ を使い $\sum_i a_i\le1$ とする。安価な手順の欄だけを制限する。
(6.10) の下で、安価にできないことによる損の最適値は
$$
        \max\left\{E(r),\ \sum_i(a_i-r_i)_+\right\}.                         \tag{6.15}
$$
各部門で扱える入力の割合は $\min(1,M_i h_i/N^n)$ 以下で、その積が $\mu(U)$ 以上であるから後者も必要。
達成を示す。この最大値を $e$ とする。$0\le e\le1$。
(6.12) の配分を必要に応じて減らし、伝達の総量 $1-e$、$d_i(x)\le r_i$ とする。
残りの $e$ の部分は点を固定する。各回に残す一本の辺は、伝達時は配分どおり、固定時は自由に選べる。
選んだ辺の送り手には §6.9 の一つ分の欄削減があり、固定時にもこの削減がある。

部門 $i$ を送り手にする割合を $s_i=(a_i+d_i(x)-r_i)_+$ 以上にできる。
実際 $s_i\le a_i$、また $s_i\le d_i(x)+e$ である。
二部門以上の集合ならどの伝達の辺も接し、固定の分も全て使えるので総量 1 が使える。
単独でも使える量は $d_i(x)+e$。従って辺から端点への分数輸送の条件を満たす。
固定の分はどの端点にも送れる一つの供給源とする。余りは任意の端点に配る。
こうして送り手の割合を $y_i\ge s_i$ とすれば、§6.9 と同じ分割によって
$d_i(x)+(a_i-y_i)_+\le r_i$。点を固定しても分割後に全ての小さな直積を残すので (6.14) を失わない。
これで (6.15) の上界が構成できた。固定により減らすのは登録であり、有料の書き込みを無料にはしていない。

<a id="support-tests"></a>
### 6.13　編集回数を固定して、同じ接線上に何通り実装できるか（追加検算前）

[開予想] **もう一つの独立計測。** §6.7 の最後の一段だけを使い、
候補名 $v$ の応答を $(t,t^m e_v)$ とする。$e_v$ は候補別の単位列。
今度は $h$ 個のスカラー欄のうち一度に $s$ 個までを編集してよい。
一度に扱える異なる候補の最大数を調べる。公開応答は同じままで、書き込みは
定数項 0 の形式冪級数でよく、局所手順も形式冪級数でよい。編集する欄の集合は候補ごとに違ってよい。

| 説 | 無限体で $h=3,s=2,m=3$ | $h=2,s=2,m=2$ の有理数体と二元体 |
| --- | ---: | --- |
| 応答の一次の方向だけで決まる | 上限なし | 両方上限なし |
| 編集欄の部分集合だけで区別する | 6 | 両方 3 |
| 使える次数 $m$ の単項式で上から測り、係数環で達成を調べる | 9 | 3 と 2 |

[開予想] 三説の判別には、異なる応答を同じ手順から作れる本数を使う。
最初の入力で七本目が作れれば第二説、十本目が作れれば第三説も退ける。
有限体の入力では高次の書き込みによる追加も含めて調べる。さらに $m=2$ と $m=3$ の間で
無限に増大する欄数に対する費用指数を逆転できるかを、別の入力で試す。

<a id="local-price"></a>
### 6.14　変更の費用を、用意した欄数から分けて測る

[紙上証明済み・査読通過] **部分定理。** $h,s,m\ge1$ とする。$K$ は任意の体。
手順 $F=(T,F_1,\ldots,F_N)$ は $K[[z_1,\ldots,z_h]]$ の定数項 0 の列。
候補 $v$ の書き込み $a_v\in(tK[[t]])^h$ は高々 $s$ 成分だけが非零である。
$F(a_v)=(t,t^m e_v)$ が $1\le v\le N$ の全てで成り立つとき
$$
         N\le H_m(h,s):=
           \sum_{j=1}^{\min(h,s,m)}\binom hj\binom{m-1}{j-1}.                 \tag{6.16}
$$
無限体では等号を達成できる。任意の非零可換環では上界は同じであり、
固定した $m,s$ に対し $N$ の最大値は係数環によらず $\Theta(h^{\min(s,m)})$ である。
局所手順の全ての入力を許す必要はない。合法な書き込みだけで応答を実現する。

**上界。** 各 $a_v$ が使う欄の集合を $J_v$ とする。
変数 $z$ の多項式環を、各 $J_v$ の座標部分空間への制限全体の核で割って $C$ と置く。
使える単項式は、台が少なくとも一つの $J_v$ に入るもの。
$T$ の一次部分 $L$ はどの座標部分空間でも非零である。さもなければ $T(a_v)=t$ とならない。
各制限先は整域で、$C$ はそれらの直積に入るから $L$ は零因子でない。

各次数 $d=0,\ldots,m$ で $C_d$ における $L C_{d-1}$ の補空間の基底を $B_d$ とする。
$C_{-1}=0$ とする。$\sum_d|B_d|=\dim C_m$。
次数 $m$ までで、任意の手順は
$T^a b,\ b\in B_d,\ 0\le a\le m-d$ の線形結合で表せる。
最低次数の成分をまず $L^a b$ で書き、それを $T^a b$ に替えて差し引くと、次の次数に進めるからである。
正式には $C$ で次数 $m+1$ 以上を落とした商を使う。

全書き込みで評価して $t^{m+1}$ 以上を落とす。像の $K[t]/(t^{m+1})$ 加群は
$b$ の評価列だけで生成される。実際、$T$ がどの列でも $t$ になる。
この有限次元空間上で $t$ 倍の核の次元は余核の次元と一致し、後者は生成元数 $\dim C_m$ 以下。
$t^m e_v$ の全てがこの核にあるから、$N\le\dim C_m$。
台の大きさが $j$ の次数 $m$ の単項式は、台を選んだ後に正の指数への分割が
$\binom{m-1}{j-1}$ 通りある。これが (6.16) を与える。
一般環での上界には剰余体への特殊化だけで十分である。

**達成。** 無限体では $T=\sum_i z_i$ とし、$s$ 欄以下で $T=1$ である全ての点を使う。
台が $s$ 以下の次数 $m$ の単項式の線形結合がこれらの点で全て消えるなら、斉次性から
各座標部分空間の $T\ne0$ で消える。無限体なのでその部分空間で零多項式である。
各単項式の台を使うと全係数が 0。従ってちょうど $H_m(h,s)$ 個の点で
正則な評価行列を選べる。逆行列で $F_v$ を作り、点の $t$ 倍を書けばよい。

任意の環では $\ell=\min(s,m)$ とし、$h\ge\ell$ のとき欄を $\ell$ 組に均等に分ける。
第一組の和を $T$ とする。各組の一欄ずつの選び方 $v$ に対し
$F_v=T^{m-\ell}\prod_{j\in v}z_j$ と置き、その $\ell$ 欄に $t$ を書けばよい。
従って少なくとも $\lfloor h/\ell\rfloor^\ell$ 個を扱える。
この構成は整数係数で、非被約な環にもそのまま移る。

[反証済み no-go] **§6.13 の判定。** $H_3(3,2)=9$。どこへ書くかが同じでも、書き込む値を替えて
異なる高次応答を作れる。$H_2(2,2)=3$ だが、二元体での最大は 2。
$T$ の一次部分が 1 を取る書き込みの接ベクトルは二本しかない。
両方を使えばその二本は一次独立で、全ての $F_v$ の一次部分は零となり、
二次の出力はその二本で決まる。一本なら二次の出力は共通の二次項の値と、
書き込みの二次係数への一次写像の和である。一次写像は共通の接ベクトルを殺すので階数は高々 1。
いずれも三つの単位列は出ない。単独の二欄で二本は出る。第一・第二説をともに退ける。
この例は二次の差、二欄、二欄同時編集で初めて無限体との差が出る。
$m=1$ または $s=1$ なら $h$、$h=1$ なら 1 に常に到達する。

[開予想] **承認番号を与えず、中間空間そのものを比較する。** §6.7 の $X=\operatorname{Spec} A$ を
一部門一パラメータ、応答 $(t_i,t_i^{m_i} e_v)$ で作る。ここで $m_i$ は次数である。
公開座標を $t_i,y_{i,v}$ と書く。一度の変更で一つの候補を選び、その枝に沿って値を動かす。
基準点は公開原点、係数環 $B$ の一つの剰余体を固定する。
$\mathcal O_X\simeq\mathbf R\pi_*\mathcal O_Y$ の単位をもつ任意の固有射を取る。
座標の表示や行番号を $Y$ に仮定しない。原点上の点 $y$ ごとに
$$
 S_i(y)=\{v:\pi^*y_{i,v}\ne0\text{ in }\mathcal O_{Y,y}\}
$$
を調べる。全ての部門で空でない点を使い、§4.3 の次の検査を課す。

- 相異なる部門の消えない座標を一つずつ選ぶと、その積も局所環で消えない。
- 全ての部門が、消えない候補をそれぞれ相手と独立に選んだとき、$y$ からその同時変更を実行できる。
  各部門の公開応答は同じ $h_i$ 欄の手順で出す。係数は点の剰余体でよく、各部門の書き換えは
  $s_i$ 欄以下。候補名を計算手順の別入力として渡さない。
- §4.3 と同じく、包含極大な範囲の部門別の種類を登録数とし、同じ範囲に同じ手順を使う。
  組織内でまとめて一つの候補を選ぶなら、それを一つの $v$ と数える。

[紙上証明済み・査読通過] **部分定理。** これらを満たす任意の中間空間から、同じ登録数で
$|S_i|\le H_{m_i}(h_i,s_i)$ の承認表を取り出せる。
無限体上で定義した手順では逆も成り立つ。
任意の非零可換環でも、逆向きに $\lfloor h_i/\ell_i\rfloor^{\ell_i}$ を用いればよい
（$\ell_i=\min(s_i,m_i)$）。一欄編集なら任意の環で正確である。

**証明。** 各許可組の全 $t_i$ に同じ不定元 $t$ を入れ、§4.3 と同様に一般点上の点の閉包を取る。
固有性と単位による全射性から、原点の上のある点で該当する $t^{m_i}$ は全て局所環で非零である。
従って全許可組を覆う。禁止組なら対応する $y_{i,v}$ の積は全ての枝の上で消える。
ゆえに積の検査を通る範囲は安全。各部門に (6.16) を用いれば上限が出る。

逆に表から §6.6 の $Y_D$ を作る。(6.6) は §6.7 の次数による分割で成立する。
点 $y$ で非零の印 $z_d$ の添字集合を $J$ とする。$S_i(y)$ はそれらの行の第 $i$ 範囲の交わりである。
外にある座標は式 $I_d z_d=0$ により消える。中にある候補は、他部門を原点に保ち、
その候補の枝を使って全ての $d\in J$ の上で同時に動かせる。
複数部門でも単独のパラメータを部門別の独立変数にすれば同じで、積の検査も通る。
$[z]$ を固定してこの動きを持ち上げ、各部門に上で作った手順を使う。
各行自体が座標点に現れ、余分な極大範囲はない。包含される行を除くと登録数は増えない。
同じ範囲には同じ符号を割り当てればよい。入力は合法な書き込みの合併に限定し、
その応答を $Y_D$ へ送る。係数環上の実行には行の座標点を使える。

[紙上証明済み・査読通過] **(6.10) との関係。** 例えば §6.9 の入力型で、部門 $i$ の $n$ 件全体での局所候補を一つの $v$ とし、
次数と編集回数を固定、$\log h_i/(n\log q)$ の上限を $b_i\ge0$ とする。
各候補は一つのパラメータで動かす。全件の値を独立に何箇所でも書き直す費用とは異なる。
(6.9) に入れる欄削減の指数は
$$
          a_i=\big(3l_i-\min(s_i,m_i)b_i\big)_+.                             \tag{6.17}
$$
実際に任意の実装から得る範囲は、大きさが $C_{m_i,s_i}h_i^{\ell_i}$ 以下。
逆に $q^{n\ell_i b_i}$ 個以下なら $h_i=\ell_i\lceil q^{n b_i}\rceil$ で足りる。
$\log_q N\to3$ なので定数倍率は率を変えず、§6.9 の分割で得た範囲にこの構成が使える。
従って (6.9) で両評価の合う全件の領域は、(6.10) の下でこの**番号も実装も未指定の逆設計**にも正確である。
任意の表からの構成では撤回を許す (6.6) まで満たす。
同じ計算は、§6.12 の安価な行を表示する手順で、各部門が高々 $s_i$ 欄で編集する場合の (6.15) にも使える。
そこでは全体の極大範囲と安価な範囲を同一視しない。

[紙上証明済み・査読通過] 例えば一つの三角形で $r_i=2/3,\ b_i=1$ とする。
全ての応答の最初の差が二次なら、どれだけ編集欄を増やしても **用意した欄が率 1 のまま**では
各部門 $a_i\ge1$ で全件を扱えない。三次なら三欄編集で $a_i=0$ にでき、実際に全件を扱える。
二欄編集では不可能である。この差は予想を待たずに出る。
一方、同じ三次で $r_i=3/5$ に下げると、個別の実装や真部分集合の検査はこの三欄案を排除しない。
(6.10) が真なら、使う欄を増やし続けても全件を扱えない。
逆に、この上限内で全件を扱う任意の固有な中間抽象を見つければ、(6.10) の反例になる。
作り方の側だけを指定して費用を比較した場合には、この反例の取り出しはできない。

<a id="price-compare"></a>
### 6.15　予測の勝敗と条件を落とす試験

[反証済み no-go] **§6.10 の切り分け二説。** $ABCD,ABAB,EBED$ の例は
$\{A,C,E\},\{B,D\}$ で二色にできる。従って (6.12) を無条件で使える。
最初の語で $CD$ は全て、$BC,DA$ は半分ずつ伝達する。
次の語で $AB$ 一本、最後の語で $ED$ 一本を伝達する。後二語で一点ずつを固定すれば損は 2。
逆には $u_A=u_B=1/2,\ u_E=1,\ u_C=u_D=0$ なら
$\sum_w f_w(u)=1/2+2+2$、登録で払えるのは $5/2$。従って損はちょうど 2 である。
整数の最良値と (6.1) だけの最良値はともに $3/2$。
例えば許容損を $7/4$ とした設計は、いずれの旧下界とも整合するが実現できない。
この事前予測で比べたのは最適値の説明であり、旧下界自体の正しさは否定していない。

[開予想] 残りの三入力でも各列の数値は予測どおりである。
最後の列は点を伝える構成の達成値であり、任意の承認表に対する最適性は未証明。
$ABC$ の例は対の制約を全て満たしても、どれだけの入力を低費用で扱えるかを問う。
$ABCAZDZ$ は一部門の再登場を含み、$ABC,AZDYEXBT$ は各語内では再登場がない。
どちらも (6.10) の予測が二つの旧下界の大きい方を真に超える。

<details>
<summary>四入力の証明書。整数の切り分けの全列挙と有理数による上下の検査</summary>

[開予想] 各語で左から次の文字への辺を並べ、最後は先頭に戻す。
sent は伝達する本数の四倍。価格を入れた下式との一致で (6.12) の最適化を検証する。
add はさらに伝達して全件用の (6.8) の等号にする分。
任意の $0\le u_i\le1$ で $\sum c_w(u)-u\cdot r$ は、そのときの部門別予算超過の正の部分の和以下になる。
実際、$c_w$ はその配分費用以下である。従って同じ上限に届く価格を一つ示せば、実数全体での
(6.1) の最良下界が決まる。

```python
from itertools import product
from fractions import Fraction as Q

def check(words, r2, u2, sent, add):
    # r2 = twice budget, u2 = twice price. Entries of sent,add are quarters.
    W = words.split()
    V = sorted(set(''.join(W)))
    assert len(V)==len(r2)==len(u2)
    r = {i: Q(x,2) for i,x in zip(V,r2)}
    def cost(u, cap):
        p = dict(zip(V,u))
        def f(w):
            c = [p[a]+p[b] for a,b in zip(w,w[1:]+w[:1])]
            return sum(min(cap,x) for x in sorted(c)[:-2])
        return sum(f(w) for w in W) - sum(p[i]*r[i] for i in V)
    def test(rows, full):
        d = dict.fromkeys(V,0)
        loss = 0
        for w,z in zip(W,rows):
            assert len(z)==len(w) and all(0<=x<=4 for x in z)
            gap = len(w)-2-Q(sum(z),4)
            assert gap==0 if full else gap>=0
            loss += gap
            for a,b,x in zip(w,w[1:]+w[:1],z):
                d[a] += Q(x,4)
                d[b] += Q(x,4)
        return loss,sum(max(0,d[i]-r[i]) for i in V)
    assert len(W)==len(sent)==len(add)
    loss,over = test(sent,False)
    assert over==0
    price = [Q(x,2) for x in u2]
    assert all(0<=u<=1 for u in price)
    assert loss==cost(price,1)
    full = [[x+y for x,y in zip(s,a)] for s,a in zip(sent,add)]
    _,over = test(full,True)
    old = max(cost(price,2), cost([int(u>0) for u in price],2))/2
    # Every real price in [0,1] has untruncated cost at most over.
    assert old==over/2
    integer = max(cost(p,1) for p in product((0,1),repeat=len(V)))
    print(words, 'owners',''.join(V),'cuts / raw / combined / capped',
          integer,old,max(integer,old),loss)

check('ABC', [1]*3, [1]*3, [[1,1,1]], [[0,1,0]])
check('ABCAZDZ', [6,2,2,2,8], [1,1,1,2,0],
      [[2,2,2,4,2,2,4]], [[0,0,0,0,2,0,0]])
check('ABCD ABAB EBED', [3,3,8,8,2], [1,1,0,0,2],
      [[0,2,4,2],[4,0,0,0],[0,0,4,0]],
      [[0]*4,[0,4,0,0],[0,0,0,4]])
check('ABC AZDYEXBT', [5,5,1,1,1,4,4,4,4], [1,1,1,2,2,0,0,0,0],
      [[1]*3,[4,1,1,1,1,4,4,4]], [[0,1,0],[0,2,0,2,0,0,0,0]])
```

```text
ABC owners ABC cuts / raw / combined / capped 0 1/4 1/4 1/4
ABCAZDZ owners ABCDZ cuts / raw / combined / capped 0 1/4 1/4 1/2
ABCD ABAB EBED owners ABCDE cuts / raw / combined / capped 3/2 3/2 3/2 2
ABC AZDYEXBT owners ABCDETXYZ cuts / raw / combined / capped 1 3/4 1 5/4
```

</details>

[反証済み no-go] **§6.1 の一件の入力。** $q=16$、$N=4080$、$D\ge15$ とする。
三角形で $M_i=6$ ずつなら、$6^2\ge15$ で対の下界は通る。
一部門対残りの分数被覆数は $4080\cdot4079/2040^2<4$。
(6.1) の予測では $6^3<15^2(1-1/4080)^2$ なので落ちる。
これを独立に決めると、§3.5 の包含不能性と Sperner の定理で
各部門に少なくとも 15 種類が要る。
$\binom{14}7=3432<4080\le\binom{15}7$ だからである。
ここでも個別の分数被覆と真部分集合だけで十分という説明は退けられる。
この一件の評価は極限の総和には届かず、(6.1) 全体の証明ではない。
§6.2 の割合の反例、§6.7 の接触の反例、§6.8 の二案の検査と合わせると、
§6.1 の Ⅰ・Ⅱ を退け、Ⅲ の判別できた部分を残せる。

[反証済み no-go] **位置について。** 一つの部門内の連続する二位置を二つの独立部門として課金すると
三位置 $AAB$ で既に破れる。$A$ は二つの積だけを扱い、$B$ の逆元との不等式になる。
$N$ 個の値を二進表現し、異なる一桁と向きだけを示すと、
各部門 $2\lceil\log_2 N\rceil$ 項以下で全件を覆える。
(6.13) の半分の重みでは $(1-1/N)D$ 以上が必要になり、大きい $q$ で矛盾。
二位置以下では $f_w=0$ だから三位置は最小。連続部分を各自で掛け合わせてから
どの部門間に辺が残るかを数え直せばよい。同一部門の非連続の出現を掛け合わせることはできない。

[反証済み no-go] **複写を一つ許す。** $ABAC$ で $x,y,x^{-1},z$ を使い、
三つの入力 $x,y,z$ は独立一様とする。群は $\mathrm{SL}_2(\mathbb F_q)$、$q=2^r\ge4$。
禁止は $xyx^{-1}=z^{-1}$ だから $y,z$ の跡が異なれば安全である。
体を等分して、前半の跡の $y$ と後半の跡の $z$、全ての $x$ を一つの直積に取る。
跡を固定し左上成分を決めれば右下も決まり、残り二成分は積が指定されるだけなので
少なくとも $q-1$ 通り。各半分の確率は $q/(2(q+1))$ 以上である。
従って $q=4$ から既に一行で確率 $4/25$ 以上を扱えるが、独立な四位置として
(6.13) の半分の重みを使うと $D^{-2}\le1/9$ 以下を要求してしまう。
隣接を別部門として同じ部門が再登場する最小の長さは四である。
この比較で測度を実際の独立入力 $x,y,z$ 一様に替えた。四位置の積測度に対する
(6.10) 自体は、複写に伴う偏りを左辺で既に課金している。

[反証済み no-go] **損の係数。** $k\ge3$ の一語で価格を全て $1/2$ とし、
(6.14) で伝達する辺を 0 本にする。各部門の登録は一種類、承認上の一様分布に対する偏りは
$(k-2)\log(q+1)+O(1)$。従って (6.10) の相対エントロピーの係数を定数で 1 より小さくすることはできない。
また、全ての価格を 1 にすると同じ例で価格の切り詰めを外した式も壊れる。
承認後に隣り合う二部門だけでも連携してよければ、三角形は上の $AAB$ と同じ不等式の試験で足りる。
これら三つも最小の正の指数を持つ三角形から始まる。

<a id="large-price"></a>
### 6.16　単独の閉路の価格だけで尽くせるか（追加検算前）

[有限計算で支持された予想] 後掲の独立反証で、四部門の重みの検査に最大値に達する区分の頂点の最小分母が 3 の例が出た。
これは一つの表に対する (6.13) の検査である。次は最適な設計**全体**でも分母が必要かを判別する。

[開予想] 一語の全件に対して [n1033 X8](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md#aat33-x)
の価格は $0,1/2,1$ で足りる。次の入力で三説を比較する。
整数 $d\ge2$ を取り、$A_j,B_j$（$0\le j<d$）を部門とする。
各 $1\le j<d$ で $A_j B_j A_0 B_0$、各 $1\le j<d-1$ で $A_j B_1 A_{j+1} B_0$ を使う。
語の順に左から次の辺へ、前者は $(0,1/2,1,1/2)$、後者は $(1/2,0,1/2,1)$ を伝達する。
この負荷を登録上限に取り、添字 0 の二部門だけ 1 ずつ余分に使えるとする。

- 全件ではこのまま。損の試験では最後に $A_{d-1}B_1 A_{d-1}B_1$ を加え、
  その一本だけ伝達する分を上限に加える。
- 説一は全件と損の両方で半整数までで足りる。説二は損だけで任意分母が要る。
  説三は両方で分母 $d-1$、$d$ がそれぞれ必要になると予測する。
  全件ではこの予算に接する非負の法線を最大成分 1 に規格化し、損では (6.12) の最大点を使う。
- $d=5$ の全件で分母 4、損で分母 5 が避けられなければ前二説を退ける。
  上限を変えずに分母の小さい別の最大点があれば第三説を退ける。
  この列の作成に使っていない、添字を二倍する結合でも調べる。

### 6.17　四角形だけで必要価格の分母は有界でない

[紙上証明済み・査読通過] **部分定理。** §6.16 で全件の可能領域の指定した点に接する非負価格は、
規格化すると一つしかなく $u_{A_j}=u_{B_j}=j/(d-1)$。
損の最小値は 1 で、(6.12) の最大点は $u_{A_j}=u_{B_j}=j/d$ だけである。
従って分母はどちらでも有界でない。これは **(6.10) 全体を仮定しない**。
部門が全ての語を通じて左右 $A,B$ に分かれるので、§6.11 の結果を使える。

**証明。** 全件で上限を $r$ とし、伝達の指定を $x$ とすると、任意の非負価格に対して
$$
       \sum_w c_w(u)\le \sum_{w,e=ij} x_{w,e}(u_i+u_j)\le u\cdot r .
$$
(6.8) の凸な領域の下からの支持には両方の等号が必要十分である。
後者では $u_{A_0}=u_{B_0}=0$ が必要。
前者では一語ごとに指定した配分が最小でなければならない。
半分使った二辺の間では両方向に量を移せるから、価格が等しい。
第一の語族では $u_{A_j}=u_{B_j}=v_j$、第二では $v_{j+1}=v_j+v_1$ が出る。
従って $v_j=jv_1$。逆にこの価格で、各語とも一本丸ごと使う辺が最も安く、
使わない辺が最も高く、半分ずつ使う辺が等しい。これで全件の主張を得る。

損を許す方では、(6.12) の双対の各語で
$$
 f_w(u)\le (k_w-2-\textstyle\sum_e x_{w,e})
                +\sum_{e=ij}x_{w,e}\min(1,u_i+u_j)
             \le (k_w-2-\textstyle\sum_e x_{w,e})
                +\sum_{e=ij}x_{w,e}(u_i+u_j).
$$
最初の不等式は伝達しない分を価格 1 以下で補えるためである。
従って最大値は 1 以下。最後に足した語では
$2\min(1,v_{d-1}+v_1)\le1+v_{d-1}+v_1$ の等号に和が 1 であることが必要。
ここで第一の語族の半分ずつ使う辺の等号で、既に $v_j$ が定まっている。
さらに第二の語族でも、使う辺では上の二番目の等号から切り詰めが起きないため、
前と同じ漸化式になる。よって $v_j=j/d$ だけが残り、この価格で全ての等号が成立する。

[紙上証明済み・査読通過] **一般の足し算。** 添字 1 から始め、既にある $p,q$ に対し $p+q$ を新たに作るたびに
$A_p B_q A_{p+q} B_0$ を一語使う。各添字に第一の語族を使う。配分は同じ。
二つの中間価格を等しくする式は $v_{p+q}=v_p+v_q$。
他の二辺は $v_p$ と $v_{p+q}+v_q$ だから、上の論証がそのまま通る。
作った添字の最大値を $D$ とすれば、全件では分母 $D$、最後に $A_D B_1 A_D B_1$ を追加する損の問題では
分母 $D+1$ になる。例えば二倍を $l$ 回用いれば、全件ではわずか $2l+1$ 個の四角形で分母 $2^l$ を強制する。
全件の例では同じ語の中に一部門が二度現れることさえない。
予算を整数にするには、最初の二つの語族を各二回ずつ使い、対応する配分も二回取ればよい。
添字 0 の予備と損を作る最後の一語はそのままにする。

[反証済み no-go] 有界な分母の規格化した価格だけを使えば、ある全件の入力で、
指定点においてその有限個の不等式は全て厳密な余裕を持つ。正の価格の一部門の予算を
十分小さく下げると、その検査を通ったまま真の支持不等式が破れる。
従って §6.16 の前二説を退ける。これは半整数の手法一般への反例ではない。
語ごとの補助変数を残す (6.8) は依然として小さな線形計画である。

<details>
<summary>二倍による別入力を含む分母の検査</summary>

[有限計算で支持された予想] 価格の分子を 0 から分母まで動かし、語の全辺価格を並べて、最小の二本で評価する。
等号に必要な漸化式はプログラムに使わず、部分和で等号を失った候補だけを途中で除く。


```python
from itertools import product

def gap(t,x,y,z,partial):
    # t is the denominator. Four prices x, y, z, 0.
    # z=0 gives a comparison word. Otherwise state which allocation was used.
    a,b,c,d=x+y,y+z,z,x
    data=(a,b,c,d)
    if partial:data=tuple(min(t,p) for p in data)
    val=2*sum(sorted(data)[:2])
    return (val,b+2*c+d,a+c+2*d)

def winners(k,steps,t,partial):
    # Each term minus its feasible allocation is <= 0. Prune by its sign.
    # Neither zero-index owner can be positive at equality (budget slack 1).
    pivot={z:(x,y) for x,y,z in steps}
    states=[{0:0}]
    for j in k:
        keep=[]
        for row in states:
            for a,b in product(range(t+1),repeat=2):
                v,alloc,_=gap(t,a,b,0,partial)
                if v!=alloc:continue
                if j in pivot:
                    x,y=pivot[j]
                    v,_,alloc=gap(t,row[x],row[-y],a,partial)
                    if v!=alloc:continue
                keep.append({**row,j:a,-j:b})
        states=keep
    if partial:
        states=[r for r in states if 2*min(t,r[k[-1]]+r[-1])==r[k[-1]]+r[-1]+t]
    else:
        states=[r for r in states if max(r.values())==t]
    return [tuple(r[i] for i in k for i in (i,-i)) for r in states]

def check(k,steps):
    results=[]
    for partial in (False,True):
        denom=k[-1]+int(partial)
        for t in range(1,denom+1):
            rows=winners(k,steps,t,partial)
            assert rows==([] if t<denom else [tuple(x for i in k for x in (i,i))])
        results.append(denom)
    print('indices',k,'first full / partial',*results)
for d in range(2,8):
    check(list(range(1,d)),[(j,1,j+1) for j in range(1,d-1)])
check([1,2,4,8,16],[(j,j,2*j) for j in [1,2,4,8]])
```

```text
indices [1] first full / partial 1 2
indices [1, 2] first full / partial 2 3
indices [1, 2, 3] first full / partial 3 4
indices [1, 2, 3, 4] first full / partial 4 5
indices [1, 2, 3, 4, 5] first full / partial 5 6
indices [1, 2, 3, 4, 5, 6] first full / partial 6 7
indices [1, 2, 4, 8, 16] first full / partial 16 17
```

</details>

<a id="tests"></a>
### 6.18　独立反証と有限検算

[有限計算で支持された予想] 本節では **(6.10) の一般形には反例を得なかった**という範囲だけを固定する。
最初の三つの独立反証では、順に (6.1) と貼り合わせ、格上げした (6.10) と保存演算、高次応答の実装について、
主張だけを渡し、証明案を渡さなかった。最初の検査もここでは強い方の式で再実行した。
独立に書いたものを単独実行できるようにまとめた。Python 3.11 以上の標準ライブラリを使い、
各折り畳みのコードを一つのファイルで、最適化を付けず引数なしで走らせる。
有限計算は探索した族の全体を越えての保証には使わない。

<details>
<summary>射影直線の点を一つ固定したときの実測と、同じ値を二度読む例</summary>

[有限計算で支持された予想] 二元体上 $u^2+u+1=0$ で四元体を作り、
行列式 1 の全 60 行列、三入力全 $60^3$ 組を数える。
(6.14) の一辺を固定する各点について $6/125$、複写の例で $6/25$。
末尾は六項の試験と隣り合う部門を合併する試験である。

```python
from itertools import product
from collections import Counter
from math import comb,ceil,log2
from fractions import Fraction as Q

def mul(a,b):
    t=(a if b&1 else 0)^((a<<1) if b&2 else 0)
    return t if t<4 else t^7 # u^2+u+1

def dot(a,b,c,d):
    return mul(a,b)^mul(c,d)

G=[(a,b,c,d) for a,b,c,d in product(range(4),repeat=4) if dot(a,d,b,c)==1]
assert len(G)==60
I=(1,0,0,1)
def mat(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (dot(a,e,b,g),dot(a,f,b,h),dot(c,e,d,g),dot(c,f,d,h))
def inv(x):
    a,b,c,d=x
    return d,b,c,a
def tr(x):return x[0]^x[3]
def act(x,u):
    a,b,c,d=x
    v,w=(a,c) if u==4 else (mul(a,u)^b,mul(c,u)^d)
    return 4 if w==0 else mul(v,mul(w,w))
assert all(act(mat(x,y),u)==act(x,act(y,u)) for x,y,u in product(G,G,range(5)))
V={0,1}
slots=Counter()
n=copies=0
for x,y,z in product(G,repeat=3):
    if (tr(y) in V) and tr(z) not in V:
        assert mat(mat(x,y),mat(inv(x),z))!=I
        copies+=1
    p=act(z,4)
    if act(x,p) in V and act(inv(y),4) not in V:
        # action in the cyclic order y x z
        assert mat(mat(y,x),z)!=I
        slots[p]+=1
    n+=int(mat(mat(y,x),z)!=I)
assert len(slots)==5 and set(slots.values())=={60**3*6//125}
print('SL2(4), allowed, tests with each point fixed',n,sorted(slots.items()))
print('copy',Q(copies,60**3),'versus',Q(1,9))
assert 9*copies>60**3
for q in (16,256):
    N=q*(q*q-1)
    k=next(j for j in range(1,99) if comb(j,j//2)>=N)
    bits=2*ceil(log2(N))
    print('q, antichain, merged labels',q,k,bits)
    if q==16:
        assert N==4080 and 6**2>=q-1
        assert 6**3*N*N < (N-1)**2*(q-1)**2
    else:
        assert bits*N < (N-1)*(q-1)
```

```text
SL2(4), allowed, tests with each point fixed 212400 [(0, 10368), (1, 10368), (2, 10368), (3, 10368), (4, 10368)]
copy 6/25 versus 1/9
q, antichain, merged labels 16 15 24
q, antichain, merged labels 256 27 48
```

</details>

<details>
<summary>同一部門の二つの位置の間に直積でない制限を置く</summary>

[有限計算で支持された予想] 交代群 $A_5$、語 $ABCABC$。$B,C$ に群の順序対の集合を与え、
$A$ に許される順序対を全て逆算する。各辺内の相関を壊さず、
所属する行のビット列を部門別に数え、三つの共通部分が空でないとき一回だけ数える。
重みは各 $0,1/2,1$。最大比の二乗は (6.13) の左辺を右辺で割ったものの二乗。
この族では大きな余裕があり、鋭さは §6.12 の構成で別に調べた。

```python
from collections import Counter
from itertools import product, permutations
from fractions import Fraction as Q
from math import prod
from random import Random
rng=Random(518144)
G=[g for g in permutations(range(5)) if sum(x>y for i,y in enumerate(g) for x in g[:i])%2==0]
p=[[G.index(tuple(g[v] for v in h)) for h in G] for g in G]
inv=[u.index(0) for u in p]
q=len(G)
assert q==60
joint=list(product(range(q),repeat=2))

def side():
    if rng.randrange(2):return tuple(sorted(rng.sample(joint,rng.randint(1,12))))
    a=rng.randrange(q)
    return tuple(sorted((u,p[a][inv[u]]) for u in rng.sample(range(q),rng.randint(3,20))))

def safe(B,C):
    # x b c y d e = 1 iff y = (b c)^(-1) x^(-1) (d e)^(-1)
    bad=set()
    for (b,d),(c,e) in product(B,C):
        i,j=inv[p[b][c]],inv[p[d][e]]
        bad.update((x,p[p[i][inv[x]]][j]) for x in range(q))
    return tuple(z for z in joint if z not in bad)

def nonproduct(P):
    return len(P)<prod(len(set(col)) for col in zip(*P))

def measure(rows):
    ways=Counter({(1<<len(rows))-1:1})
    for col in zip(*rows):
        mask=Counter()
        for j,S in enumerate(col):
            for z in S:mask[z]+=1<<j
        nxt=Counter()
        for h,m in Counter(mask.values()).items():
            for t,n in ways.items():
                if t&h:nxt[t&h]+=n*m
        ways=nxt
    return sum(ways.values()),any(t.bit_count()>=2 for t in ways)
tot=cor=over=checks=0
worst=Q()
for _ in range(240):
    rows=set()
    for B,C in product([side() for j in range(rng.randint(1,4))],
                       [side() for j in range(rng.randint(1,4))]):
        A=safe(B,C)
        if A:rows.add((A,B,C))
    if not rows:continue
    tot+=1
    cor+=any(all(map(nonproduct,row)) for row in rows)
    M=[len(set(S)) for S in zip(*rows)]
    v,o=measure(rows)
    over+=o
    for u in product(range(3),repeat=3):
        c=sum(sorted([min(2,u[i]+u[i-1]) for i in range(3)]*2)[:-2])
        t=Q(v*v*3**c,q**12*prod(m**x for m,x in zip(M,u)))
        assert t<=1
        worst=max(worst,t)
        checks+=1
print('nonempty / all sides correlated in a row / overlaps / checks',tot,cor,over,checks)
print('largest squared ratio',worst)
```

```text
nonempty / all sides correlated in a row / overlaps / checks 240 238 18 6480
largest squared ratio 21520321/530841600000000
```

</details>

<details>
<summary>一つから三つの語をまとめ、価格の全ての区分で検査する</summary>

[有限計算で支持された予想] 前半は語長 3–9、三・四部門、二行以上の表ができた 14,889 例。
群は $A_5,A_6,A_7,\mathrm{PSL}_2(7),\mathrm{PSL}_2(11),C_3$ から選ぶ。
用いる $D$ は順に $3,5,6,3,5,1$（標準的な複素既約指標次数）。
群はここでは作用させる順に積を書く。始点の集合の像を次の集合に入れ続け、
最後に元の集合と交わらないようにして安全性を保つ。途中の集合を少しだけ変更し重複を生む。
全ての入力のうちどの行に属するかを位置ごとに数え、各語を通じて共通の行が残るものを数える。

後半は $A_n$、$n=6,7,8,13,23,47,79,101$、$D=n-1$。
$i,j,k,j$ の順に $X,Y_1,Z,Y_2$ が働く。一行に
$X(b)=a,\ Y_1(a)=Y_2^{-1}(b)\in S$ と $Z$ が $S$ で固定点を持たないことを課す。
同じ部門の二つの値は対のまま扱う。恒等なら $Z$ がこの指定点を固定してしまう。
$a,b$ が二値のため交わりの中で異なる指定対が両立すれば高々二つで、
二重推移性と固定点の包除で数えられる。5,918 例中 5,457 例で複数行が同じ入力に重なった。

どちらも (6.13) の対数の差が線形となる領域を、各価格の上下端、
二価格の和が 1、二辺でそれぞれの端点価格の和が等しいという超平面で分ける。
頂点は三部門で 15、四部門で 73。各頂点で分母を払って有理数比較する。
最適価格が複数なら分母の小さい頂点を先に取る。浮動小数は表示と最大例の整理だけに使う。

```python
"""Independent finite-action attack on I. Run with Python >=3.10. No packages."""
from fractions import Fraction
from itertools import combinations,permutations,product
from functools import lru_cache
from math import prod,log,gcd,lcm
from random import Random
from collections import Counter
import sys
rng=Random(790314)
def basis(n):
    vs=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    es=[tuple(a+b for a,b in zip(x,y)) for x,y in combinations(vs,2)]
    rows={v+(k,) for v in vs for k in (0,1)}|{e+(1,) for e in es}
    rows.update(tuple(a-b for a,b in zip(x,y))+(0,) for x,y in combinations(es,2))
    def solve(s):
        s=list(s)
        for j in range(n):
            i=next((i for i in range(j,n) if s[i][j]),None)
            if i is None:return
            s[j],s[i]=s[i],s[j]
            v=s[j]
            for i in range(n):
                if i==j or not s[i][j]:continue
                w=s[i]
                s[i]=tuple(a*v[j]-b*w[j] for a,b in zip(w,v))
        u=tuple(Fraction(s[i][-1],s[i][i]) for i in range(n))
        if min(u)>=0 and max(u)<=1:
            d=lcm(*(v.denominator for v in u))
            return d,tuple(int(v*d) for v in u)
    return sorted({x for s in combinations(sorted(rows),n) if (x:=solve(s))})
V={n:basis(n) for n in (3,4)}
class Group:
    def __init__(self,name,D,els):
        self.name,self.D,self.els=name,D,sorted(set(els))
        self.n,self.g=len(self.els[0]),len(self.els)
        self.allmask=(1<<self.g)-1
        self.point=[[0]*self.n for _ in range(self.n)]
        for j,p in enumerate(self.els):
            for i,y in enumerate(p): self.point[i][y]|=1<<j
    @lru_cache(None)
    def mask(self,S,T):
        m=self.allmask
        for i in range(self.n):
            if S>>i&1:
                m&=sum(self.point[i][y] for y in range(self.n) if T>>y&1)
        return m
def even(p):return sum(x>y for i,y in enumerate(p) for x in p[:i])%2==0
def A(n):return Group('A'+str(n),n-1 if n>=6 else 3,(p for p in permutations(range(n)) if even(p)))
def C(n):return Group('C'+str(n),1,((tuple((x+j)%n for j in range(n))) for x in range(n)))
def L(p):
    def mob(a,b,c,d,x):
        y,z=(a,c) if x==p else (a*x+b,c*x+d)
        return (y*pow(z,-1,p))%p if z%p else p
    return Group('PSL2('+str(p)+')',(p-1)//2,(tuple(mob(a,b,c,d,x) for x in range(p+1)) for a,b,c,d in product(range(p),repeat=4) if (a*d-b*c)%p==1))
G=A(5),A(6),A(7),L(7),L(11),C(3)
assert [g.g for g in G]==[60,360,2520,168,660,3]
def trialpath(g,k):
    a,b=rng.randrange(g.n),rng.choice((1,1,1,1,2,2,g.n-1))
    sizes=sorted(rng.randint(1,b) for _ in range(k-1))
    return [1<<a]+[sum(1<<x for x in rng.sample(range(g.n),s)) for s in sizes]+[(1<<g.n)-1-(1<<a)]
def mutate(g,S):
    S=S[:]
    i=rng.randrange(len(S)-1)
    j=rng.randrange(g.n)
    while S[i]>>j&1:j=rng.randrange(g.n)
    b=rng.randrange(g.n)
    while not (S[i]>>b&1):b=rng.randrange(g.n)
    S[i]^=(1<<b)|(1<<j)
    if not i:S[-1]=(1<<g.n)-1-S[0]
    return S
def masks(g,S):return tuple(g.mask(x,y) for x,y in zip(S,S[1:]))
def randomword(n,k):
    while True:
        w=tuple(rng.randrange(n) for i in range(k))
        if len(set(w))>=min(n,k,3) and all(w[i-1]!=w[i] for i in range(k)):return w
def measure(rects,dims):
    # Every rectangle is a product of position constraints. Independent
    # position membership masks permit exact union counting.
    q=len(rects)
    f={(1<<q)-1:1}
    for g,col in zip(dims,zip(*rects)):
        t={}
        cells={(1<<q)-1:g.allmask}
        for i,m in enumerate(col):
            new={}
            for a,v in cells.items():
                if v&m:new[a]=v&m
                if a!=1<<i and v&~m:new[a^(1<<i)]=v&~m
            cells=new
        for s,bits in cells.items():
            c=bits.bit_count()
            for k,v in f.items():
                if s&k:t[s&k]=t.get(s&k,0)+v*c
        f=t
    return sum(f.values()),prod(g.g for g in dims)
def one(trial):
    n=rng.choice([3,4])
    m=rng.choice([1,1,2,2,2,3])
    groups=rng.sample(G,m)
    if m==1 and groups[0].D==1:groups=[G[0]]
    words=[]
    for i in range(m):
        k=rng.choice((3,3,4,4,5,6,7,8,9))
        words.append(randomword(n,k))
    rects=set()
    paths=[]
    q=rng.randint(2,11)
    if trial%3==0:q=2
    for _ in range(q):
        if paths and rng.random()<.92:
            p=rng.choice(paths)[:]
            for i in range(rng.choice((1,1,1,2,3))):
                j=rng.randrange(m)
                p[j]=mutate(groups[j],p[j])
        else:p=[trialpath(g,len(w)) for g,w in zip(groups,words)]
        r=tuple(x for g,s in zip(groups,p) for x in masks(g,s))
        if min(r):rects.add(r);paths.append(p)
    if len(rects)<2:return
    rects=sorted(rects)
    owners=sum(words,())
    dims=[g for g,w in zip(groups,words) for _ in w]
    M=tuple(len({tuple(x for x,j in zip(r,owners) if j==i) for r in rects}) for i in range(n))
    a,b=measure(rects,dims)
    assert a>0
    scale=lcm(*(d for d,u in V[n]))
    def score(vertex):
        d,u=vertex
        e=tuple(sum(sorted(min(d,u[i]+u[j]) for i,j in zip(w,w[1:]+w[:1]))[:-2]) for w in words)
        num=prod(g.D**v for g,v in zip(groups,e))**(scale//d)
        den=prod(m**v for m,v in zip(M,u))**(scale//d)
        return Fraction(num,den),-d,u,e
    f,s,u,e=max(map(score,V[n]))
    d=-s
    ratio=Fraction(a**d*prod(g.D**v for g,v in zip(groups,e)),b**d*prod(m**v for m,v in zip(M,u)))
    report=(trial,[(g.name,w) for g,w in zip(groups,words)],M,u,d,a,b,len(rects),float(ratio)**(1/d))
    assert ratio<=1,(report,paths)
    return log(float(ratio))/d,report,m,n,d,len(owners),len(set(owners)),any(s&t for i,r in enumerate(rects) for r2 in rects[:i] for s,t in zip(r,r2) if s!=t)
if __name__=='__main__':
    print('vertices',[(n,len(v),sorted({d for d,u in v})) for n,v in V.items()])
    counts=Counter()
    best={}
    for trial in range(15000):
        r=one(trial)
        if r is None:continue
        t,report,m,n,d,k,_,_=r
        for cat in ['all','words'+str(m),'owners'+str(n),'denominator'+str(d),'repeated' if any(len(set(w))<len(w) for g,w in report[1]) else 'distinct']:
            counts[cat]+=1
            if cat not in best or t>best[cat][0]:best[cat]=t,report
    print('verified',counts)
    print('maximum',best['all'][1])

"""Exact tests with genuinely joint local sides on repeated positions.
On each word (i,j,k,j), read the action from left to right. The parties use
  X(b)=a,  Y1(a)=Y2^{-1}(b) in S,  Z(s)!=s for each s in S.
An identity product would force Z to fix Y1(a).
"""
assert all(6%d==0 for verts in V.values() for d,u in verts)
from math import comb, factorial, prod, log
from functools import lru_cache
from fractions import Fraction
from collections import Counter
from itertools import permutations
from random import Random
import sys
rng=Random(992191)
@lru_cache(None)
def order(n):
    return factorial(n)//2 if n>1 else 1
@lru_cache(None)
def avoid(n,s):
    return sum((-1)**k*comb(s,k)*order(n-k) for k in range(s+1))
def counts(n,events):
    # Two-transitivity suffices because a,b are from a two-point alphabet.
    constraints={}
    force=0
    for a,b,S in events:
        constraints[a,b]=constraints.get((a,b),S)&S
        force|=S
    m=len(constraints)
    if m>len(set(a for a,b in constraints)) or m>len(set(b for a,b in constraints)):return 0
    if m==1:
        ways=next(iter(constraints.values())).bit_count()
        orbit=n
    elif m==2:
        p,q=constraints.values()
        ways=p.bit_count()*q.bit_count()-(p&q).bit_count()
        orbit=n*(n-1)
    else:raise ValueError(m)
    return ways*(order(n)//orbit)**3*avoid(n,force.bit_count())
def mutate(n,w):
    a,b,S=w
    j=rng.randrange(8)
    if j==0:a^=1
    elif j==1:b^=1
    elif j==2:a,b=a^1,b^1
    elif j==3:S=(1<<n)-1
    elif j==4:S=rng.randrange(1,1<<n)
    else:S=(S^(1<<rng.randrange(n))) or S
    return a,b,S
def test(trial):
    no=rng.choice([3,4])
    nw=rng.choice([1,2,2,3])
    N=rng.sample([6,7,8,13,23,47,79,101],nw)
    W=[tuple(rng.sample(range(no),3)) for _ in N]
    pats=[tuple((0,0,(1<<n)-1) for n in N)]
    for _ in range(rng.randrange(1,8)):
        p=list(rng.choice(pats))
        for step in range(rng.choice([1,1,2,3])):
            j=rng.randrange(nw)
            p[j]=mutate(N[j],p[j])
        pats.append(tuple(p))
    pats=list(dict.fromkeys(pats))
    if len(pats)==1:return
    masks=[]
    for pat in pats:
        sides=[[] for _ in range(no)]
        for (i,j,k),(a,b,S) in zip(W,pat):
            sides[i].append((a,b))
            sides[j].append((a,b,S))
            sides[k].append(S)
        masks.append(tuple(map(tuple,sides)))
    M=tuple(map(lambda x:len(set(x)),zip(*masks)))
    total=0
    overlap=False
    for z in range(1,1<<len(pats)):
        q=1
        for j,n in enumerate(N):
            q*=counts(n,[p[j] for r,p in enumerate(pats) if z>>r&1])
            if not q:break
        if q and z.bit_count()>1:overlap=True
        total+=q if z.bit_count()%2 else -q
    units=prod(order(n)**4 for n in N)
    assert 0<total<=units
    def score(v):
        d,u=v
        num=prod((n-1)**(2*min(d,u[i]+u[j],u[j]+u[k])) for n,(i,j,k) in zip(N,W))
        den=prod(m**t for m,t in zip(M,u))
        return Fraction(num,den)**(6//d),-d,u
    v,s,u=max(map(score,V[no]))
    ratio=v*Fraction(total,units)**6
    assert ratio<=1,(trial,N,W,pats,M,u)
    return (float(ratio)**(1/6),trial,N,W,len(pats),M,-s,u,overlap)
if __name__=='__main__':
    stats=Counter()
    best={}
    for trial in range(6000):
        r=test(trial)
        if r is None:continue
        for cat in ['all','words'+str(len(r[2])),'denominator'+str(r[-3]),'overlap'+str(r[-1])]:
            stats[cat]+=1
            if cat not in best or r>best[cat]:best[cat]=r
    print(stats)
    print('maximum',best['all'])
```

```text
vertices [(3, 15, [1, 2]), (4, 73, [1, 2, 3])]
verified Counter({'all': 14889, 'repeated': 13074, 'denominator1': 7828, 'owners4': 7455, 'owners3': 7434, 'words2': 7332, 'denominator2': 7060, 'words1': 5014, 'words3': 2543, 'distinct': 1815, 'denominator3': 1})
maximum (646, [('A5', (0, 2, 3))], (7, 1, 7, 9), (0, 1, 0, 0), 1, 89133, 216000, 11, 0.41265277777777776)
Counter({'all': 5918, 'overlapTrue': 5457, 'denominator1': 3640, 'words2': 2948, 'denominator2': 2278, 'words1': 1507, 'words3': 1463, 'overlapFalse': 461})
maximum (0.3606307628383907, 5586, [101], [(0, 1, 2)], 2, (2, 2, 1), 1, (1, 0, 1), False)
```

</details>

<details>
<summary>偏りと乱択を含む同時分布を、台の大きさに置き換えずに検査する</summary>

[有限計算で支持された予想] $A_5$、三部門、三・四位置、一行の内側でも偏らせる。
最初の点の像と最後の点の逆像だけに縮約した変数では、各値の中で一様に戻す。
これで相対エントロピーは縮約前と同じになる。
選択された行の各部門の範囲の周辺確率も集計し、各整数の対数を
$1/1024$ ビットの上下幅で挟む。検査は 1,200 表の価格 22,800 通り。
601 表で同一の入力に異なる承認を実際に割り当てた。

```python
from collections import Counter
from itertools import permutations,product
from math import gcd
from random import Random
from functools import lru_cache

group_rng=Random(101)
def even(p):return sum(x>y for j,x in enumerate(p) for y in p[j+1:])%2==0
groups={n:list(filter(even,permutations(range(n)))) for n in [5]}
dims={5:3,6:5}
def pattern(k,m):
    for _ in range(1000):
        t=tuple(group_rng.choice(range(m)) for i in range(k))
        if all(t[i-1]!=t[i] for i in range(k)):return t
    raise AssertionError
@lru_cache(None)
def lower(x):
    # Guaranteed lower bound to log2(x) in units of 1/1024 bit.
    return (x**1024).bit_length()-1
rng=Random(89125)

def box(n):
    # triple x,y,z safe when y(x(0)) != inv(z)(0).
    p=rng.randrange(1,n)
    q=rng.randrange(1,n-p+1)
    P=tuple(sorted(rng.sample(range(n),p)))
    Q=tuple(sorted(rng.sample(range(n),q)))
    Y=tuple(j for j,g in enumerate(groups[n]) if all(g[i] not in Q for i in P))
    assert Y
    return P,Y,Q

def make(n,m):
    choices=[box(n) for _ in range(rng.randint(2,6))]
    owners=pattern(3,m)
    if rng.randrange(2):
        # Add fourth factor g before the others, mapping 0 to a chosen singleton
        # by independent uniform image. Build product g;x;y;z, with x tested fully.
        owners=pattern(4,m)
        def enlarge(P,Y,Q):
            t=rng.randrange(n)
            return ((t,),tuple(j for j,g in enumerate(groups[n]) if g[t] in P),Y,Q)
        choices=[enlarge(*C) for C in choices]
    ambient=n*n*len(groups[n])**(len(owners)-2)
    return owners,choices,ambient

def check(n,m):
    global tests,nearest,joint,randomized,overlaps
    owners,choices,ambient=make(n,m)
    counts=Counter()
    local=[Counter() for i in range(m)]
    pairs=Counter()
    for B in choices:
        # Random conditional law need not factor over occurrences.
        labels=tuple(tuple(B[j] for j,a in enumerate(owners) if a==i) for i in range(m))
        c=0
        for X in product(*B):
            if sum(X)%5==0 and rng.randrange(2): continue
            k=rng.randrange(1,5)
            c+=k
            pairs[X,labels]+=k
            counts[X]+=k
        for i,a in enumerate(labels):
            if c: local[i][a]+=c
    if not counts:return
    if len(pairs)>len(counts): randomized+=1
    if len(owners)>len(set(owners)):joint+=1
    if any(any(set(B[i])&set(C[i]) and B[i]!=C[i] for i in range(len(B))) for B,C in product(choices,repeat=2)):overlaps+=1
    N=sum(counts.values())
    def stat(q):return sum(x*lower(x) for x in q.values())
    K=stat(counts)+N*lower(ambient)
    base=N*lower(N)
    H=list(map(stat,local))
    for u in product(range(3),repeat=m):
        if gcd(*u)!=1:continue
        t=max(u)
        c=sum(sorted(min(t,u[owners[i-1]]+u[owners[i]]) for i in range(len(owners)))[:-2])
        # Lower bound the left and upper bound the right to get a rigorous check.
        lhs=base*sum(u)+K*(t)
        rhs=(base+N)*(t)+sum((h+N)*w for h,w in zip(H,u))+N*c*(lower(dims[n])+1)
        assert lhs>=rhs,(owners,u,N,choices)
        tests+=1
        if c:
            score=(lhs-rhs)/(1024*N*t)
            if nearest is None or score<nearest[0]: nearest=score,(owners,u,n)
if __name__=='__main__':
    tests=joint=randomized=overlaps=0
    nearest=None
    for i in range(1200):
        check(5,3)
    print('checked, randomized conditional labels, repeated ownership, overlapping local sides:',tests,randomized,joint,overlaps)
    print('closest certified gap lower bound bits normalized by max u:',nearest)
```

```text
checked, randomized conditional labels, repeated ownership, overlapping local sides: 22800 601 611 1198
closest certified gap lower bound bits normalized by max u: (3.26633799199827, ((2, 1, 0), (1, 0, 1), 5))
```

</details>

<details>
<summary>交代群の二種類の合成、五部門までの小さい分母の価格を試す</summary>

[有限計算で支持された予想] 最初の反証で作った $A_5,A_6$ の一語または二語、長さ 3–8、二から五部門の 2,000 表。
非空の真部分集合を次第に広げながら運び、始点と終点を交わらなくする。
重みは最大成分で割り、四部門以下では分子を 0–4、それ以外では 0–2 とする。
420,290 比較で整数の不等式を検査する。出力末尾は比の自然対数による参考値。

```python
"""Exact tests of weighted safe unions from alternating-group actions.
All group positions are independent. States live in nonempty proper subsets
of n points, with a nondecreasing size sequence and disjoint endpoints.
Each transition requires that the image of the state is contained in the
next state. Hence the product (read in action order) cannot be identity.
Repeated ownership and coupled choices of state words are allowed.
"""
from collections import Counter
from itertools import combinations,permutations,product
from math import gcd,log,prod
from random import Random
from functools import lru_cache

rng=Random(705199)
def even(p):return sum(x>y for j,x in enumerate(p) for y in p[j+1:])%2==0
groups={n:list(filter(even,permutations(range(n)))) for n in [5,6]}
dims={5:3,6:5}
pointsets={(n,k):list(map(frozenset,combinations(range(n),k))) for n in groups for k in range(1,n)}
@lru_cache(None)
def transition(n,P,Q):
    return tuple(all(g[x] in Q for x in P) for g in groups[n])
def pattern(k,m):
    for _ in range(1000):
        t=tuple(rng.choice(range(m)) for i in range(k))
        if all(t[i-1]!=t[i] for i in range(k)):return t
    raise AssertionError
def makeword(n,k):
    start=rng.randrange(1,n//2+1)
    end=rng.randrange(start,n-start+1)
    sizes=[start]+sorted(rng.choices(range(start,end+1),k=k-1))+[end]
    candidates=[rng.sample(pointsets[n,s],min(len(pointsets[n,s]),rng.randint(1,4))) for s in sizes]
    if not any(P.isdisjoint(Q) for P,Q in product(candidates[0],candidates[-1])):
        candidates[-1].append(next(Q for Q in pointsets[n,end] if Q.isdisjoint(candidates[0][0])))
    def path():
        while True:
            states=list(map(rng.choice,candidates))
            if states[0].isdisjoint(states[-1]):
                return tuple(transition(n,P,Q) for P,Q in zip(states,states[1:]))
    return path

@lru_cache(None)
def weights(m):
    maxweight=4 if m<=4 else 2
    return [u for u in product(range(maxweight+1),repeat=m) if gcd(*u)==1]

def evaluate(words,N):
    global best,checked,maxboxes,overlap,max_factor,measures
    owners=sum((w for n,w in words),())
    m=1+max(owners)
    paths=[makeword(n,len(w)) for n,w in words]
    boxes=list(set(sum((f() for f in paths),()) for _ in range(N)))
    maxboxes=max(maxboxes,len(boxes))
    names=[len({tuple(B[i] for i,a in enumerate(owners) if a==j) for B in boxes}) for j in range(m)]
    sizes=[len(col[0]) for col in zip(*boxes)]
    events=[Counter(sum(int(v)<<j for j,v in enumerate(row)) for row in zip(*col)) for col in zip(*boxes)]
    dp=Counter({(1<<len(boxes))-1:1})
    for event in sorted(events,key=len):
        new=Counter()
        for t,f in dp.items():
            for h,g in event.items():
                if t&h:new[t&h]+=f*g
        dp=new
    vol=sum(dp.values())
    if any(mask.bit_count()>1 for mask in dp):overlap+=1
    ambient=prod(sizes)
    measures+=1
    for u in weights(m):
        k=max(u)
        lhs=vol**(k)
        exponent=[]
        for n,w in words:
            c=sum(sorted(min(k,u[w[i-1]]+u[w[i]]) for i in range(len(w)))[:-2])
            lhs*=dims[n]**c
            exponent.append(c)
        rhs=ambient**(k)*prod(r**q for r,q in zip(names,u))
        info=words,names,u,vol,ambient,len(boxes),exponent
        assert lhs<=rhs,(info,lhs,rhs)
        checked+=1
        score=(log(lhs)-log(rhs))/(k)
        if sum(exponent)>0 and (best is None or best[0]<score):best=score,info
        if sum(exponent)>0 and min(u)==0 and (max_factor is None or max_factor[0]<score):max_factor=score,info

if __name__=='__main__':
    checked=overlap=measures=maxboxes=0
    best=max_factor=None
    for i in range(2000):
        m=rng.randrange(2,6)
        k=rng.choice([3,3,4,4,5,6,7,8])
        if m==2 and k%2:k+=1
        w=pattern(k,m)
        words=[(rng.choice((5,6)),w)]
        if i%4==0:words.append((rng.choice((5,6)),w if i%8==0 else pattern(4,m)))
        evaluate(words,rng.randint(1,24))
    print('families, weights, overlapping unions, max boxes',measures,checked,overlap,maxboxes)
    print('nearest violation, log-ratio normalized by max(u), details:',best)
    print('nearest with zero weight:',max_factor)
```

```text
families, weights, overlapping unions, max boxes 2000 420290 354 24
nearest violation, log-ratio normalized by max(u), details: (-1.2262283324050571, ([(6, (1, 3, 2))], [1, 6, 8, 11], (4, 1, 1, 0), 24095232, 46656000, 16, [1]))
nearest with zero weight: (-1.2262283324050571, ([(6, (1, 3, 2))], [1, 6, 8, 11], (4, 1, 1, 0), 24095232, 46656000, 16, [1]))
```

</details>

<details>
<summary>二色での辺の寄与と、長さを変えたときの単調性</summary>

[有限計算で支持された予想] §6.4 の切り分けを二から十までの偶数長で、左右各二部門、価格の分子 0–3 で検査する。
さらに独立な三ビットの線形結合四本の全てから異なる 66 個のエントロピー関数を作り、
各価格で §6.11 の $F_g$ の単調性を検査した。これは劣モジュラ性の一般の証明とは独立の小例である。

```python
"""A cut-averaging certificate for a single word on any bipartite owner graph.
For each threshold choose a subset S of fixed sides. The complement is
merged into one owner and adjacent complement runs are contracted. Count
the number m of retained edges. Conditional entropy pays (m-2)_+ log D.
"""
from itertools import product
def check(w,p):
    # u_i=p_i are integers. Use 2 max(u) equiprobable threshold slots.
    # Even numbers designate left owners, odd numbers right owners.
    e=sorted(p[w[i-1]]+p[w[i]] for i in range(len(w)))
    T=e[-2]
    K=2*max(p)
    assert T>=max(p[i] for i in w)
    pay=0
    prices=[0]*len(p)
    for t in range(K):
        S={i for i in set(w) if (0<=t<p[i] if i%2==0 else T-p[i]<=t<T)}
        for i in S: prices[i]+=1
        m=sum(w[j-1] in S or w[j] in S for j in range(len(w)))
        pay+=max(0,m-2)
    assert pay==sum(e[:-2]) and all(prices[i]==p[i] for i in set(w))

if __name__=='__main__':
    count=0
    for k in (2,4,6,8,10):
        for w in product(*([j%2,2+j%2] for j in range(k))):
            for p in product(range(4),repeat=4):
                check(w,p)
                count+=1
    print('exact weighted bipartite certificates checked',count)

def threshold_cost(p,T,g):
    return sum(g(sum(1<<i for i,v in enumerate(p) if (t<v if i%2==0 else T-1-t<v))) for t in range(T))

def all_submodular_examples():
    # Rank functions for four registers over binary data of dimension three.
    # These are entropy functions, measured in bits.
    for a in product(range(8),repeat=4):
        values=[]
        for S in range(16):
            sums={0}
            for i in range(4):
                if S>>i&1:sums|={x^a[i] for x in sums}
            values.append(len(sums).bit_length()-1)
        yield tuple(values)
if __name__=='__main__':
    examples=set(all_submodular_examples())
    count=0
    for p in product(range(4),repeat=4):
        for values in examples:
            vals=[threshold_cost(p,T,values.__getitem__) for T in range(7)]
            assert vals==sorted(vals)
            count+=1
    print('monotonicity over varying T, examples and checks:',len(examples),count)
```

```text
exact weighted bipartite certificates checked 349184
monotonicity over varying T, examples and checks: 66 16896
```

</details>

<details>
<summary>二案の許容木、複数の語をまとめたときの射影、三種の係数環</summary>

[有限計算で支持された予想] 最初は §5.6 の全候補。二値の入力対で葉の左端と右端により許容性を判定し、
代入閉包を全て取る。ここで二値とは木の変数が二つの意味で、候補は三値である。
次に二部門で一方の二項出力が第一案なら必ず相手も第一案になる含意を伝播させる。
二入力で当該語が異なるときの二頂点の向きを替えて検査する。各語で二案のどちらかを取ることには
禁止相手の交わりの評価を使う。一語は $C_3$ の二位置、$A_4$ の交互四・六位置、
二語は $A_4$ 四位置と $C_3$ 二位置。全ての二項演算を列挙したものではない。
末尾は三値と二値の全部分関係、第一部門を次数 1 と 3、第二を次数 2 で分ける試験。
$\mathbb Z/4,\mathbb Z/6,\mathbb F_2[\epsilon]/(\epsilon^2)$ について
四行以下の関係では係数の値も全列挙する。使う係数の乗数は 0 と 1、制限への加法と台を検査する。

```python
"""Exhaust general side families for R and the obstruction on every binary term.
Duplicating an entire label never helps:
the failed output has no candidate even among all possible side names.
"""
from itertools import combinations, product

D = (0,1,2)
S = frozenset((0,1))
R = set(product(D,repeat=3))-{(2,2,2)}
subsets = [frozenset(c) for k in range(3) for c in combinations(D,k)]
systems = [names for names in combinations(subsets,2) if names[0]|names[1] == frozenset(D)]
def boxes(names):
    return {b:set(product(*b)) for b in product(*names) if (2,2,2) not in product(*b)}

def check_ops(q):
    # Private element s of S has priority. T contains 2 and may contain t.
    s=1-q
    def op(a,b): return s if (a,b)==(2,s) else a
    assert all(op(a,a)==a for a in D)
    assert all(tuple(op(a,b) for a,b in zip(x,y)) in R for x,y in product(R,repeat=2))
    # Enumerate binary terms modulo their functions and outermost leaves.
    terms = { (tuple(p[i] for p in product(D,repeat=2)),i,i) for i in range(2) }
    while True:
        more = { (tuple(map(op,a,b)),left,right) for (a,left,_),(b,_,right) in product(terms,repeat=2) }
        if more <= terms: break
        terms |= more
    admissible = [f for f,l,r in terms if (l,r)==(0,1)]
    assert admissible
    assert all(f[6+s]==s and f[6+q]==2 for f in admissible)
    return len(terms),len(admissible)

def main():
    print('Term closure sizes, valid counts:', [check_ops(i) for i in range(2)])
    viable = 0
    for N in product(systems,repeat=3):
        B=boxes(N)
        if set().union(*B.values()) != R: continue
        viable+=1
        assert len(B)==7
        assert all(set().union(*(v for k,v in B.items() if k!=b))!=R for b in B)
        assert all(S in names for names in N)
        T=next(v for v in N[0] if 2 in v)
        assert (T,S,S) in B and (S,S,S) in B
        s=min(S-T)
        assert all(not {2,s}<=b[0] for b in B)
    print('Systems per factor, viable triples:', len(systems),viable)
if __name__=='__main__': main()

"""Exact binary implication graph test and distributive lattice probes."""
from itertools import permutations, product, combinations
from collections import Counter

def indices(z):
    while z:
        a=z&-z
        yield a.bit_length()-1
        z^=a
def amult(n):
    ps=[p for p in permutations(range(n)) if sum(x>y for i,y in enumerate(p) for x in p[:i])%2==0]
    return [[ps.index(tuple(y[j] for j in x)) for y in ps] for x in ps]
def cmult(n):
    return [[(x+y)%n for y in range(n)] for x in range(n)]
def forbidden(T,m):
    # Alternating word (ij)^m, coordinates grouped by owner.
    q=len(T)
    X=list(product(range(q),repeat=m))
    F=[]
    for x in X:
        mask=0
        for j,y in enumerate(X):
            v=0
            for k in range(m):v=T[T[v][x[k]]][y[k]]
            if not v:mask|=1<<j
        F.append(mask)
    assert all(a.bit_count()==q**(m-1) for a in F)
    s=max((u&v).bit_count() for u,v in combinations(F,2))
    assert 3*s<=q**(m-1)
    print('gaps',q,m,'max intersection',s,'fiber',q**(m-1))
    return F
def check(Fs):
    # At each vertex a first choice is an implication toward all
    # choices whose crossing with it is forbidden. Compute every edge
    # implicitly by bitset distributivity. Row swap reverses all arrows.
    X=list(product(*(range(len(F)) for F in Fs)))
    n=len(X)
    allx=(1<<n)-1
    bad=[[sum(1<<j for j,y in enumerate(X) if F[x[w]]>>y[w]&1) for x in X] for w,F in enumerate(Fs)]
    allow=[allx^b for b in map(lambda cs: bit_or(cs),zip(*bad))]
    for w,forbid in enumerate(bad):
        expected=2*n*(n-n//len(Fs[w]))
        a,b=0,next(i for i,x in enumerate(X) if x[w]!=X[0][w])
        for (p,q) in [(a,b),(b,a)]:
            unseen=[[sum(1<<j for j,y in enumerate(X) if y[w]!=x[w]) for x in X] for i in range(2)]
            src=[0]*n
            src[p]=1<<q
            unseen[0][p]^=1<<q
            visited=1
            side=1
            rounds=0
            while any(src):
                dst=[0]*n
                for x,from_mask in enumerate(src):
                    if not from_mask:continue
                    possible=bit_or(allow[z] for z in indices(from_mask))&forbid[x]
                    if not possible:continue
                    for y in indices(allow[x]):
                        fresh=possible&unseen[side][y]
                        dst[y]|=fresh
                        unseen[side][y]^=fresh
                        visited+=fresh.bit_count()
                rounds+=1
                src=dst
                side^=1
            assert visited==expected,(n,w,a,b,visited,expected)
            print('joint domain',n,'word',w,'base',(p,q),'first-choice reachable',visited,'layers',rounds)
def bit_or(xs):
    z=0
    for x in xs:z|=x
    return z

def ringtests():
    # Full calculation with element-valued coefficients. Finite commutative
    # bases are Z/4, Z/6, F2[e]/e^2. There are 3 x 2 label pairs.
    allR=list(product(range(3),range(2)))
    # Coarse {0,1}, {2}, followed by discrete in degree 3 and singleton
    # markers in degree 2 for the second coordinate.
    profiles=[(a,b) for a in (0,1,3) for b in (0,2)]
    count=Counter()
    for modulus,dual in [(4,False),(6,False),(4,True)]:
        def add(x,y):return x^y if dual else (x+y)%modulus
        for R0 in range(1,1<<6):
            R=tuple(allR[j] for j in indices(R0))
            for d,e in profiles:
                parts={}
                for j,(x,y) in enumerate(R):
                    key=(0 if not d else x==2 if d==1 else x,0 if not e else y)
                    parts[key]=parts.get(key,0)|(1<<j)
                def masks(k):
                    vals=range(3 if not k else 2)
                    p=d if not k else e
                    return {sum(1<<j for j,v in enumerate(R) if v[k] in block) for block in ([list(vals)] + ([[0,1],[2]] if not k and p>=1 else []) + ([[i] for i in vals] if p>=(3 if not k else 2) else []))}
                gens={a&b for a in masks(0) for b in masks(1)}-{0}
                # Expand each generator's scalar multiples in the three
                # rings. Disjoint cell generators suffice once membership
                # of all remaining generators in their span is checked.
                bs=set(parts.values())
                assert bs<=gens
                assert all(all(m&b in (0,b) for b in bs) for m in gens)
                for x,y in product(range(modulus),repeat=2):assert add(x,y) in range(modulus)
                # Enumerate all vectors and vanishing conditions when
                # restricted R has <=4 entries.
                if len(R)<=4:
                    vectors={(0,)*len(R)}
                    for m in sorted(gens):
                        vectors={tuple(add(x,s) if m>>j&1 else x for j,x in enumerate(v)) for v in vectors for s in range(modulus)}
                    assert len(vectors)==modulus**len(bs)
                    nonzeros=Counter(sum(1<<j for j,x in enumerate(v) if x) for v in vectors)
                    for D in range(1<<len(R)):
                        assert sum(t for supp,t in nonzeros.items() if not supp&D)==modulus**sum(not m&D for m in bs)
                        count['element-ideal tests']+=1
                inds={bit_or(m for m in bs if not m&D) for D in range(1<<len(R))}
                assert len(inds)==1<<len(bs)
                for x,y,z in product(inds,repeat=3):
                    assert x&(y|z)==(x&y)|(x&z) and x|(y&z)==(x|y)&(x|z)
                    count['distributive triples']+=1
                count['profiles']+=1
    print('III',count)
if __name__=='__main__':
    A4=amult(4)
    c=forbidden(cmult(3),1)
    a2=forbidden(A4,2)
    a3=forbidden(A4,3)
    check([c])
    check([a2])
    check([a2,c])
    check([a3])
    ringtests()
```

```text
Term closure sizes, valid counts: [(6, 1), (6, 1)]
Systems per factor, viable triples: 6 27
gaps 3 1 max intersection 0 fiber 1
gaps 12 2 max intersection 4 fiber 12
gaps 12 3 max intersection 48 fiber 144
joint domain 3 word 0 base (0, 1) first-choice reachable 12 layers 5
joint domain 3 word 0 base (1, 0) first-choice reachable 12 layers 5
joint domain 144 word 0 base (0, 1) first-choice reachable 41184 layers 5
joint domain 144 word 0 base (1, 0) first-choice reachable 41184 layers 5
joint domain 432 word 0 base (0, 3) first-choice reachable 370656 layers 5
joint domain 432 word 0 base (3, 0) first-choice reachable 370656 layers 5
joint domain 432 word 1 base (0, 1) first-choice reachable 248832 layers 5
joint domain 432 word 1 base (1, 0) first-choice reachable 248832 layers 5
joint domain 1728 word 0 base (0, 1) first-choice reachable 5968512 layers 5
joint domain 1728 word 0 base (1, 0) first-choice reachable 5968512 layers 5
III Counter({'distributive triples': 1813392, 'element-ideal tests': 8496, 'profiles': 1134})
```

</details>

<details>
<summary>同時の初期化を仮定しない閉部分での撤回試験</summary>

[有限計算で支持された予想] 二乗零の拡大 $\mathbb F_2\oplus V$ で真のイデアルは $V$ の部分空間。
双対の消滅空間で和と交わりを入れ替える。制限後の合併を公開空間とし、定数の共通部分を除いた
(4.2) の双対の各写像の階数と (6.6) を独立に計算する。
次元 1,2 では二から五個、次元 3 では二から四個の全重複組合せ。
5,092 族のうち 1,274 族で撤回のどこかで両検査が落ち、不一致はなかった。

```python
"""Verify II on square-zero extensions F2 + V, dim(V) <= 3.
Each proper ideal is a subspace of V. Work with annihilators in V*:
sum <-> intersection, intersection <-> sum. The degree-zero Cech
complex is checked via its dual augmented chain complex in V*.
"""
from itertools import combinations, combinations_with_replacement

def span(vs):
    S={0}
    for v in vs:
        S |= {v^w for w in S}
    return frozenset(S)

def spaces(n):
    return sorted({span(vs) for vs in combinations_with_replacement(range(2**n),n)},key=lambda S:(len(S),sorted(S)))

def basis(S):
    B=[]
    for v in S:
        if v not in span(B): B.append(v)
    return B

def rank(vectors):
    M={}
    for v in vectors:
        while v:
            j=v.bit_length()
            if j not in M:
                M[j]=v
                break
            v ^= M[j]
    return len(M)

def distribution(U): # d as last element, others E
    return (U[-1]&span(w for V in U[:-1] for w in V)) == span(w for V in U[:-1] for w in V&U[-1])

def chain(U,n):
    # Dual augmented Cech complex, C_q direct sum of intersections of q dual subspaces.
    previous={():span(w for V in U for w in V)}
    target=len(basis(previous[()]))
    for q in range(1,len(U)+1):
        current={T:frozenset.intersection(*(U[i] for i in T)) for T in combinations(range(len(U)),q)}
        index={T:n*i for i,T in enumerate(previous)}
        columns=[sum(v<<index[T[:i]+T[i+1:]] for i in range(q)) for T,V in current.items() for v in basis(V)]
        r=rank(columns)
        if r!=target: return False
        target=len(columns)-r
        previous=current
    return target==0

def robust(U,n):
    # all nonempty E and every admissible ordinary base restriction J
    good=exact=True
    for k in range(1,len(U)+1):
        for E in combinations(range(len(U)),k):
            rest=set(range(len(U)))-set(E)
            for j in range(len(rest)+1):
                for J in combinations(rest,j):
                    B=frozenset.intersection(frozenset(range(1<<n)),*(U[i] for i in J))
                    V=tuple(U[e]&B for e in E)
                    exact &= chain(V,n)
                    if k>=2:
                        good &= all(distribution(V[i+1:]+V[:i+1]) for i in range(k))
    assert exact==good,(U,exact,good)
    return good

if __name__=='__main__':
    for n,maxk in [(1,5),(2,5),(3,4)]:
        for k in range(2,maxk+1):
            checked=valid=0
            for family in combinations_with_replacement(spaces(n),k):
                checked+=1
                valid+=robust(family,n)
            print('dim',n,'ideals',k,'tested',checked,'valid',valid,'invalid',checked-valid)
```

```text
dim 1 ideals 2 tested 3 valid 3 invalid 0
dim 1 ideals 3 tested 4 valid 4 invalid 0
dim 1 ideals 4 tested 5 valid 5 invalid 0
dim 1 ideals 5 tested 6 valid 6 invalid 0
dim 2 ideals 2 tested 15 valid 15 invalid 0
dim 2 ideals 3 tested 35 valid 34 invalid 1
dim 2 ideals 4 tested 70 valid 65 invalid 5
dim 2 ideals 5 tested 126 valid 111 invalid 15
dim 3 ideals 2 tested 136 valid 136 invalid 0
dim 3 ideals 3 tested 816 valid 718 invalid 98
dim 3 ideals 4 tested 3876 valid 2721 invalid 1155
```

</details>

<details>
<summary>編集する欄を替え、書き込みの高次係数まで動かす</summary>

[有限計算で支持された予想] §6.14 の $m$ 次までの書き込みを列挙し、それより低い次数を全て消す制約の下で、
$m$ 次を独立に出せる次元を階数差から求める。最初は全欄編集で $T$ を一変数とする座標に正規化する。
次は二元体で座標を替えず $T$ の有効な全係数を動かす。
後者で候補に共通の $T$ のジェットを検査するのは上界のためであり、全ての打切り入力の集合が
そのまま形式実装になることを仮定していない。
さらに素標数で 277 例、欄数 20、次数 32 までの別の組合せを調べる。
後半の補間では $p>m$ で総和 $m$ の整数ベクトルを評価点に使い、各成分の下降階乗の積で分離する。
整数の別構成では最初の組から一欄、他の全欄から $\ell-1$ 欄を取り、最初の組の和を $T$ とする。
各欄の選び方を実際に代入する。

```python
"""Independent falsification checks. Run with python3 ref5c_lane.py. No dependencies."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from random import Random

RNG = Random(144005)
def subsets(items, lo=0, hi=None):
    items=tuple(items)
    for r in range(lo,1+(len(items) if hi is None else min(hi,len(items)))):
        yield from combinations(items,r)

def bound(h,s,m):
    return sum(comb(h,j)*comb(m-1,j-1) for j in range(1,1+min(h,s,m)))

def rank(rows,p):
    pivots={}
    if p==2:
        for x in rows:
            while x:
                k=x.bit_length()
                if k not in pivots:
                    pivots[k]=x
                    break
                x^=pivots[k]
    else:
        for v in rows:
            x=dict(v)
            while x:
                k=min(x)
                c=x[k]
                if k not in pivots:
                    inv=pow(c,-1,p)
                    pivots[k]={i:d*inv%p for i,d in x.items()}
                    break
                for i,d in pivots[k].items():
                    y=(x.get(i,0)-c*d)%p
                    if y: x[i]=y
                    elif i in x: del x[i]
    return len(pivots)

def encode(entries,p):
    return sum(1<<i for i,c in entries.items() if c) if p==2 else entries

@lru_cache(None)
def mons(h,s,m):
    return tuple(a for d in range(1,m+1)
                 for a in combinations_with_replacement(range(h),d) if len(set(a))<=s)

def multiply(a,b,p):
    return tuple(sum(a[j]*b[d-j] for j in range(d+1))%p for d in range(len(a)))

def eval_rows(arc,p,mon):
    """Rows ordered t^1 through t^m. Columns are all possible map monomials."""
    m=len(arc[0])-1
    M={(): (1,)+(0,)*m}
    rows=[{} for _ in range(m)]
    for i,key in enumerate(mon):
        if len(key)==1:
            w=arc[key[0]]
        else:
            w=multiply(M[key[:-1]],arc[key[-1]],p)
        M[key]=w
        for d,c in enumerate(w[1:]):
            if c: rows[d][i]=c
    return tuple(encode(r,p) for r in rows)

def top_dimension(rows,p):
    """Rank of possible t^m outputs with every lower coefficient zero."""
    low=[u for row in rows for u in row[:-1]]
    return rank(low+[row[-1] for row in rows],p)-rank(low,p)

def enumerate_families(rows,p,B):
    """All nonempty sets of distinct jets, since repeated jets preclude separation."""
    best=0
    for family in subsets(rows,1):
        d=top_dimension(family,p)
        assert d<=B,(p,B,d,family)
        if d==len(family): best=max(best,d)
    return best,2**len(rows)-1

def exhaustive():
    # No sparsity. F_0 with nonzero derivative is a formal coordinate.
    for p,h,m,expected in [(2,2,1,2),(2,2,2,2),(2,2,3,3),(2,2,4,4),
                             (2,3,2,4),(3,2,2,3),(5,3,1,3)]:
        nonpivots=tuple((0,)+a for a in product(range(p),repeat=m))
        rows=[eval_rows(((0,1)+(0,)*(m-1),)+a,p,mons(h,h,m))
              for a in product(nonpivots,repeat=h-1)]
        # For m=1 any h+1 slopes are dependent. No need to enumerate larger sets.
        if m==1 and len(rows)>16:
            count=0
            best=0
            for family in subsets(rows,1,h+1):
                count+=1
                d=top_dimension(family,p)
                assert d<=h
                if d==len(family): best=max(best,d)
        else:
            best,count=enumerate_families(rows,p,bound(h,h,m))
        assert best==expected
        print('normalized p,h,s,m', (p,h,h,m), 'families', count, 'max',best)
    # Original coordinates. Exhaust ALL F_0 jets (zero linear part impossible).
    for h,s,m,expected in [(2,2,2,2),(2,2,3,3),(3,1,2,3),(3,2,2,4)]:
        M=mons(h,s,m)
        jets=tuple((0,)+a for a in product(range(2),repeat=m))
        rows=[eval_rows(a,2,M) for a in product(jets,repeat=h)
              if sum(any(x) for x in a)<=s]
        best=maps=families=0
        for f in range(1,1<<len(M)):
            if not (f & ((1<<h)-1)): continue
            maps+=1
            accepted=[r for r in rows if all((f&x).bit_count()%2==int(i==0)
                                              for i,x in enumerate(r))]
            local,count=enumerate_families(accepted,2,bound(h,s,m))
            best=max(best,local)
            families+=count
        assert best==expected,(h,s,m,best)
        print('direct F2 h,s,m',(h,s,m),'effective F0 jets',maps,'families',families,'max',best)

def random_worlds():
    worlds=[(p,h,s,m) for p in [2,3,5,11] for h in range(1,6)
            for s in sorted({1,max(1,h-1),h,h+3}) for m in range(1,5)]
    worlds.extend([(2,12,8,2),(3,3,2,9),(7,2,1,12),(2,1,19,32),(5,20,3,2)])
    sharp=stronger=arcs=0
    for p,h,s,m in worlds:
        M=mons(h,s,m)
        c=[RNG.randrange(p) for _ in range(h)]
        c[RNG.randrange(h)]=1
        rest=RNG.sample(M[h:],min(6,len(M)-h))
        higher=[(key,RNG.randrange(1,p)) for key in rest]
        rows=[]
        used=set()
        for _ in range(min(55,bound(h,s,m)+3)):
            pivot=RNG.choice([i for i in range(h) if c[i]])
            S=set(RNG.sample([i for i in range(h) if i!=pivot],RNG.randrange(min(s,h))))
            a=[[0]*(m+1) for i in range(h)]
            for j in S:
                a[j][1:]=[RNG.randrange(p) for _ in range(m)]
            for d in range(1,m+1):
                prev=sum(c[i]*a[i][d] for i in S)
                for key,b in higher:
                    if len(key)>d: continue
                    w=a[key[0]][:d+1]
                    for i in key[1:]: w=multiply(w,a[i],p)
                    prev+=b*w[d]
                a[pivot][d]=(int(d==1)-prev)*pow(c[pivot],-1,p)%p
            r=eval_rows(a,p,M)
            f={i:x for i,x in enumerate(c) if x}
            f.update({M.index(k):b for k,b in higher})
            for d,row in enumerate(r):
                val=((row & encode(f,2)).bit_count() if p==2
                     else sum(v*row.get(i,0) for i,v in f.items()))
                assert val%p==int(d==0)
            rows.append(r)
            used.add(tuple(i for i,x in enumerate(a) if any(x)))
        tight=len({key for S in used for key in combinations_with_replacement(S,m)})
        B=bound(h,s,m)
        D=top_dimension(rows,p)
        assert D<=tight<=B,(p,h,s,m,D,tight,B)
        stronger+=int(tight<B)
        sharp+=int(D==B)
        arcs+=len(rows)
    print('nonlinear, mixed supports',len(worlds),'worlds',arcs,'arcs, sharper support bound',
          stronger,'times, equality to universal bound',sharp,'times')

def interpolation():
    # For p>m take normalized arc slopes alpha/m for multi-indices alpha of weight m.
    count=pairs=largest=0
    for h,m,p in [(1,17,19),(2,8,11),(3,5,7),(4,5,7),(5,4,5),(7,3,5),
                  (8,5,7),(50,1,2)]:
        for s in sorted({1,2,3,min(h,m)}):
            keys=[key for key in combinations_with_replacement(range(h),m) if len(set(key))<=s]
            B=bound(h,s,m)
            assert len(keys)==B
            multi=[dict((i,key.count(i)) for i in set(key)) for key in keys]
            # Evaluate the explicit Lagrange numerators in distributed coordinates z_i=t*alpha_i.
            # F_0 = sum_i z_i/m is integral over F_p here.
            for i,alpha in enumerate(multi):
                assert sum(alpha.values())*pow(m,-1,p)%p==1
                for j,beta in enumerate(multi):
                    c=prod(beta.get(k,0)-q for k,n in alpha.items() for q in range(n))%p
                    assert bool(c)==(i==j)
            count+=1
            pairs+=B*B
            largest=max(largest,B)
    print('sharp interpolation',count,'worlds',pairs,'Kronecker tests, largest N',largest)
    count=pairs=0
    for h,m,s in [(1,7,6),(2,1,3),(3,4,7),(6,5,3),(9,2,6),(11,7,4),(11,4,4),(20,8,2)]:
        r=min(h,m,s)
        n=h//r
        families=[frozenset((i,)+J) for i in range(n) for J in combinations(range(n,h),r-1)]
        assert len(families)==n*comb(h-n,r-1)
        for A in families:
            assert sum(i<n for i in A)==1
            for C in families:
                # F_A = F_0^(m-r) product_{i in A} z_i. Verify over Z before base change.
                coeff=prod(int(i in C) for i in A)
                assert coeff==int(A==C)
                for mod in [2,4,6,9,25]: assert coeff%mod==int(A==C)
        count+=1
        pairs+=len(families)**2
    print('uniform integers, composite reductions',count,'worlds',pairs,'Kronecker tests')

if __name__=='__main__':
    exhaustive()
    random_worlds()
    interpolation()
```

```text
normalized p,h,s,m (2, 2, 2, 1) families 3 max 2
normalized p,h,s,m (2, 2, 2, 2) families 15 max 2
normalized p,h,s,m (2, 2, 2, 3) families 255 max 3
normalized p,h,s,m (2, 2, 2, 4) families 65535 max 4
normalized p,h,s,m (2, 3, 3, 2) families 65535 max 4
normalized p,h,s,m (3, 2, 2, 2) families 511 max 3
normalized p,h,s,m (5, 3, 3, 1) families 15275 max 3
direct F2 h,s,m (2, 2, 2) effective F0 jets 24 families 360 max 2
direct F2 h,s,m (2, 2, 3) effective F0 jets 384 families 97920 max 3
direct F2 h,s,m (3, 1, 2) effective F0 jets 56 families 152 max 3
direct F2 h,s,m (3, 2, 2) effective F0 jets 448 families 253504 max 4
nonlinear, mixed supports 277 worlds 3833 arcs, sharper support bound 60 times, equality to universal bound 120 times
sharp interpolation 27 worlds 884529 Kronecker tests, largest N 792
uniform integers, composite reductions 8 worlds 66998 Kronecker tests
```

</details>

<details>
<summary>任意の位置で印を重ねたときの有効な組と整数の複体</summary>

[有限計算で支持された予想] 二から四部門で出力に示す大きさまでの承認行の全部分族を取り、
その合併を $R$ にする。次数ごとの列を使い、印の非零部分で個別に残る候補と同時に残る候補、
および極大な範囲を照合する。合計 33,792 表、423,474 通りの非零部分。
三部門の二値では全関係と全次数の区分の係数空間を直接生成する。
最後に各次数の基底を残す行を 1–9 個とし、§4.2 の負の台を全て動かす。
整数で微分の二乗と縮約の式を検査する。

```python
"""Finite checks for marker fibers and integral Cech complexes. Python 3 stdlib."""
from itertools import combinations, product
from functools import reduce
from operator import and_, or_
from collections import defaultdict


def subsets(seq,k=None):
    seq=tuple(seq)
    for i in range(1,(k or len(seq))+1):
        yield from combinations(seq,i)


def box_checks(dims,limit):
    D=range(len(dims))
    U=tuple(product(*(range(n) for n in dims)))
    allJ=list(subsets(D))
    # The mask uses full tuples as a common encoding for projected cylinders.
    def mask(rows):
        return sum(1<<i for i,u in enumerate(U) if u in rows)
    def project(rows,J):
        keys={tuple(r[i] for i in J) for r in rows}
        return mask({u for u in U if tuple(u[i] for i in J) in keys})
    boxes=[set(product(*combo)) for combo in product(*(list(subsets(range(n))) for n in dims))]
    projected=[tuple(project(B,J) for J in allJ) for B in boxes]
    full=[row[-1] for row in projected]
    covers=points=inactive=0
    relations=set()
    for cover in subsets(range(len(boxes)),limit):
        R=reduce(or_,(full[i] for i in cover))
        covers+=1
        relations.add(R)
        observed=set()
        for S in subsets(cover):
            points+=1
            # A product indicator survives the sum of patch ideals precisely
            # when each marker in S admits some completion of its projection.
            surv=[reduce(and_,col) for col in zip(*(projected[d] for d in S))]
            active=surv[:len(dims)]
            for j,J in enumerate(allJ):
                chosen=reduce(and_,(active[i] for i in J))
                assert chosen==surv[j],(dims,cover,S,J)
            if all(active):
                B=reduce(and_,active)
                assert B and B & ~R==0
                observed.add(B)
            else:
                inactive+=1
        def maximal(fam):
            return {x for x in fam if not any(x!=y and x&y==x for y in fam)}
        assert reduce(or_,observed)==R
        assert maximal(observed)==maximal({full[i] for i in cover})
    print(dims,'#boxes <=',limit,'relations',len(relations),'covers',covers,
          'marker supports',points,'some inactive',inactive)


def grade_checks():
    # In a fixed multidegree, J = {i: degree_i >= m}. Test spans of
    # restricted ambient monomials directly over F2, for every nonempty R.
    universe=list(product(range(2),repeat=3))
    checks=0
    for R in subsets(universe):
        for J in [()]+list(subsets(range(3))):
            def projection(r,L): return tuple(r[i] for i in L)
            rows={sum(1<<i for i,r in enumerate(R) if projection(r,L)==q)
                  for L in [()]+list(subsets(J)) for q in product(range(2),repeat=len(L))}
            span={0}
            for row in rows:
                span|={x^row for x in span}
            blocks={projection(r,J) for r in R}
            assert len(span)==1<<len(blocks)
            for x in span:
                coeff={}
                for i,r in enumerate(R):
                    q=projection(r,J)
                    assert coeff.setdefault(q,x>>i & 1)==(x>>i & 1)
            checks+=1
    print('F2, 2x2x2, all nonempty relations and degree classes:',checks)


def cech_checks():
    # Fix a projected tuple and let C be the carrier (boxes containing it).
    # A nonzero character has negative support N and nonempty positive
    # support P. If N or P is not contained in C, all groups vanish.
    # Otherwise the terms use N <= U <= C. N=P=empty represents weight
    # zero, with U=empty the augmentation. Differential depends on N only.
    cells=cases=0
    for c in range(1,10):
        C=(1<<c)-1
        def sign(U,i): return -1 if (U&(i-1)).bit_count()%2 else 1
        def bits(U):
            while U:
                b=U&-U
                yield b
                U^=b
        def d(U):
            for i in bits(C^U):
                yield U|i,sign(U,i)
        def k(U):
            if U&pivot: yield U^pivot,sign(U,pivot)
        for N in range(C): # N never fills C, since P nonempty in nonzero weight
            cases+=1
            pivot=next(bits(C^N))
            for U in range(C+1):
                if U&N!=N: continue
                cells+=1
                comp=defaultdict(int)
                for f,g in [(k,d),(d,k)]:
                    for V,s in f(U):
                        assert V&N==N
                        for W,t in g(V):
                            comp[W]+=s*t
                comp[U]-=1
                assert not any(comp.values()),(C,N,U,dict(comp))
                comp=defaultdict(int)
                for V,s in d(U):
                    for W,t in d(V):
                        comp[W]+=s*t
                assert not any(comp.values())
    print('integral Cech d^2=0, dk+kd=1. Carrier sizes 1..9, complexes',cases,'cells',cells)


if __name__=='__main__':
    for dimensions,limit in [((2,2),9),((2,3),4),((2,2,2),4),((1,2,3),3),((2,2,2,2),2)]:
        box_checks(dimensions,limit)
    grade_checks()
    cech_checks()
```

```text
(2, 2) #boxes <= 9 relations 15 covers 511 marker supports 19171 some inactive 13155
(2, 3) #boxes <= 4 relations 63 covers 7546 marker supports 99736 some inactive 42525
(2, 2, 2) #boxes <= 4 relations 255 covers 20853 marker supports 284805 some inactive 143045
(1, 2, 3) #boxes <= 3 relations 63 covers 1561 marker supports 9961 some inactive 2850
(2, 2, 2, 2) #boxes <= 2 relations 1885 covers 3321 marker supports 9801 some inactive 2080
F2, 2x2x2, all nonempty relations and degree classes: 2040
integral Cech d^2=0, dk+kd=1. Carrier sizes 1..9, complexes 1013 cells 29514
```

</details>

<a id="release"></a>
### 6.19　採用判断を一件で試す

[開予想] **比較する料金と検査基準を先に固定する。** コンパイラの三つの変換段を別のチームが出荷する。
各段は二つの 8 ビット値に作用する可逆な行列を持ち、検証済みの候補を
$G=\mathrm{SL}_2(\mathbb F_{256})$ とする。
この試験用処理では、合成が恒等となり試験データを一件も変えない変更は禁止する。
承認前には中央で三候補を読める。承認後の変更は、他段のソースも候補名も読み直さずに行う。
処理先の一つが未知の接続先に替わっても、公開候補名について A1 の交換を要求する。
これは費用規則も含めた設計例であり、既存製品の測定値ではない。

| 先に選ぶ項目 | 選択肢と合否条件 |
| --- | --- |
| 部門ごとに差し替え可能な範囲の登録 | L は各 5 ビット、H は順に 14、14、6 ビット。各部門の上限はその長さの全符号数 |
| 中央の保管 | 全ての許可組を漏れなく覆う。中央は 32,768 行まで同一料金。使用できるのは登録された三範囲の直積だけ |
| 出力の編集 | 候補別の集計先三箇所に同じ $(t,t^2 e_v)$ を出す。整数の変更量 $t$ を各回の初期値 0 から非零へ一部門だけ変更する |
| 予算と料金 | 各部門 24,576 スカラー欄まで。予約した登録ビット一つを 1、編集した欄一つを 1。手順の機械実行は無料。ラッパー追加の固定費 1、共用生成の固定費 9。実装不能は無限大 |

[開予想] 比較するのは同じ手順を三箇所に別々に配る案、同案に自由な印だけを足した案、
一度の編集から三箇所を生成する案である。$K$ 回の独立したリリースについて総費用を最小にする。
初期化・実データの転送・他部門の再承認・支持する Law の変更は料金に含めていない。
新しい下界を使えば、L は全件どころか許可組の $3/4$ にも届かず、H では二回まで直結、三回目から共用を選ぶと予測する。

[紙上証明済み・査読通過] **L で全件を通せないことは無条件である。** $N=16\,776\,960$。
$32^2\ge255$、$\binom{32}{16}\ge N$ で、対の下界や §6.15 の一件の包含不能性だけでは排除できない。
そこで、ある入力を許す登録と、その入力だけを禁じる接続先とで使える登録を同時に調べる。
次の下界は一件の三角形で任意の群に使える。全件の安全な被覆があれば
$$
                \log_2 N\ \le\ 2M_A\sqrt{M_B/D}.                           \tag{6.25}
$$

第一部門の第 $i$ 範囲を $S_i$、その範囲を使う行で扱える他二部門の組全体を $E_i$ とする。
一様密度を $\alpha_i,\beta_i$ とし、未使用の登録は除く。
$S_i\times E_i$ は第二部門の登録ごとに第三部門をまとめて、高々 $M_B$ 個の安全な直積の和に書ける。
§6.4 の一語で全部門を固定した評価で各直積の密度は $1/D$ 以下。従って $\alpha_i\beta_i\le M_B/D$。

$y$ を固定し、$P_x=\{i:x\in S_i\},\ Q_x=\{i:(y,(xy)^{-1})\in E_i\}$ とする。
安全性から $P_x\cap Q_x=\varnothing$、全件被覆から $x'\ne x$ なら $P_{x'}\cap Q_x\ne\varnothing$。
各 $i$ を独立に確率 $p_i$ で選んだ集合が $P_x$ を含み $Q_x$ を避ける事象は、$x$ ごとに互いに素である。
これらの確率の幾何平均は算術平均以下、従って $1/N$ 以下。
負の対数を取り $y$ でも平均すると、$x,y$ と $y,(xy)^{-1}$ はどちらも独立一様なので
$$
 \log_2N\le\sum_i(-\alpha_i\log_2p_i-\beta_i\log_2(1-p_i)).
$$
$p_i=\alpha_i/(\alpha_i+\beta_i)$ とした各項は $2\sqrt{\alpha_i\beta_i}$ 以下である。
実際、自然対数に直した項は、$a=\alpha_i,b=\beta_i$ として
$\int_0^\infty(1-e^{-at})(1-e^{-bt})t^{-2}\,dt$。
この恒等式は積分を $\int_0^a\int_0^b (u+v)^{-1}\,dv\,du$ として得る。
Cauchy–Schwarz で $a=b$ の値 $2a\ln2$ と同様の $2b\ln2$ の幾何平均以下。
以上で (6.25) となる。L の右辺は $64\sqrt{32/255}<23<\log_2N$ で矛盾する。

[紙上証明済み・査読通過] **どれほどを諦めるか。** 全件を要しないと、異なる $x$ どうしの上の事象が重なり得る。
(6.13) を仮定して価格を全て $1/2$ とすれば、許可組のうち扱える割合は
$$
       \theta\le \frac{32^{3/2}}{255(1-1/N)}<0.71 .
$$
全件が条件なら H の選択にこの予想は要らない。別料金の救済を許し、
低料金で少なくとも $3/4$ を処理する条件にも不足すると判定するのが、予想に依存する箇所である。
$K$ は費用を累積する回数であり、符号長を $K$ 件まとめて圧縮する予算にはなっていない。
有限例は原理上、全ての表の列挙でも決められる。(6.25) は実装候補を列挙する前に全件の案を除外する。

[紙上証明済み・査読通過] **H の実装は無条件。** 射影直線の 257 点に、11 個の添字から五つを取る異なる集合 $C(z)$ を割り当てる。
$\binom{11}5=462$ で足りる。各行は始点 $z\in\{0,1,\infty\}$、伝達点 $p$、添字 $j$ で決める。
次の三検査だけをそれぞれの部門で行う。
$$
          j\in C(g_A p),\qquad g_B z=p,\qquad j\notin C(g_C^{-1} z).
$$
恒等積なら通らない。非恒等積なら $g_Cg_Ag_B$ も非恒等で、三つの始点の一つを動かす。
そこで左右の比較点が異なり、同じ大きさの異なる集合なので差に $j$ がある。
中央は $3\cdot257\cdot11=8481$ 行以下、部門別の登録はこの上限、第三部門はさらに $3\cdot11$ 以下である。
各チームにはこの所属検査と自部門の登録番号だけが要る。
初回には中央で許可組から行を決める。行を保つ限り、三チームは後から別々の候補に替えてよい。
この行を越える変更では中央の再検査が要る。
一語での §3.5 により全ての冪等な公開保存演算は共通の射影だから、承認番号への延長は同じ射影で足りる。
二案の試験を行う実装なら、公開候補型、等号と値指定、部門ごとの所属表を版とともに固定する必要がある。

[紙上証明済み・査読通過] **低減する費用の判定。** 各候補に $4096\times4096$ の異なる番地 $(a,b)$ を割り当てる。
局所手順の欄は $u_1,\ldots,u_{4096},v_1,\ldots,v_{4096}$。
$T=\sum u_a$、各番地への出力は $u_a v_b$。入力の Law は「出力が指定された公開枝にあること」と三先の出力一致とする。
空き番地と承認外番地には出力を設けない。
手順は選んだ候補の $u_a,v_b$ に同じ $t$ を書いて残りを 0 にする。
これは書き方であり、内部入力に別の一次方程式 $u_a=v_b$ を追加しない。
有料欄は基準点から変更を呼び出すパラメータであり、$Y$ に新たに付け足す自由なアフィン座標ではない。
§6.7 の射影座標を固定したまま実行でき、§6.6 で一部の承認を撤回しても公開関数を保てる。
出力は非零の番地と値でまばらに扱える。
三つの公開先の等値制約で同じグラフを三度表示しただけなので、公開空間自体は変えていない。

- 直結はこの手順を三つ置き、合法な編集では同じ番地と同じ値を使う。計 24,576 欄。
  各先で非零の積が要るので費用 6。自由な射影座標を一つの $\mathbb P^1$ として足しても、
  既存の出力を通る限り $\Delta E=0$、相対接次元は 1 増え、編集は同じ 6。
- 共用は 8,192 欄、一回 2。この上限を全件で 1 にするのは、どの手順を探しても不可能である。
  第三部門は 64 種類で全 $N$ 候補を扱う必要があり、$64\cdot24576<N$。
  (6.16) によれば、たとえこの部門が上限の全欄を使っても一欄編集では足りない。
- 体に移り一次の要求を三先への同じ変更量として測ると、原点で二次式の微分は 0 であり、各先で別に用いる $u$ の列は
  それぞれの先のみに効く。§4.4 と同じく個々の先を読む双対元で三本が要り、三本で足りる。
  共用は一本で済む。従ってこの一次の $\tau$ は $3,3,1$、原式での実編集は $6,6,2$ である。
  後者では二次の応答を出す必要がある。線形化だけで実編集数を決めてはいない。
  いずれの案も合法な変更方向の像は同じであり、$\Delta E$ の増分では選べない。

[紙上証明済み・査読通過] H での総費用は $34+6K,\ 35+6K,\ 43+2K$。二回までは直結、三回以上では共用である。
三つの既定の実装案の比較で、あらゆる価格の付け方で共用が最安という主張はしていない。
局所の型検査は行列や出力形式を調べ、結合試験は与えた行での不整合を探せる。
どの候補が将来の同じ承認で使えるか、未知の接続での交換、登録量に対する達成不能の証明、
導入後何回で費用差を回収できるかは別々に確認する。特に候補名を受け取って任意の出力先へ
無料で分岐できる実行環境では、(6.16) に基づく二欄の下界を使えない。
出荷先が実行中に別の Law を追加する場合も再判定が要る。

<details>
<summary>三段の検査、中央の行数と費用を同じ入力で比較する</summary>

[有限計算で支持された予想] 乗法は二元体上の次数 8 の多項式で計算し、
非零の全元について逆元を探索する。5,000 例のうち五回に一回は積を恒等にした。
行の存在の全件の保証は三始点の証明による。割合の比較には有理数を使い、
小数の表示は丸めた参考値である。

```python
from itertools import product, combinations, islice
from math import comb, prod
from fractions import Fraction as Q
from random import Random
rng=Random(144256)
q=256
N=q*(q*q-1)
def mul(a,b):
    r=0
    while b:
        if b&1:r^=a
        b>>=1
        a=(a<<1)^(285 if a&128 else 0)
    return r
iv={a:next(b for b in range(1,q) if mul(a,b)==1) for a in range(1,q)}
def mat():
    while True:
        a,b,c,d=[rng.randrange(q) for _ in range(4)]
        det=mul(a,d)^mul(b,c)
        if det:return a,b,mul(c,iv[det]),mul(d,iv[det])
def inv(x):
    a,b,c,d=x
    return d,b,c,a
def compose(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return mul(a,e)^mul(b,g),mul(a,f)^mul(b,h),mul(c,e)^mul(d,g),mul(c,f)^mul(d,h)
def act(x,p):
    a,b,c,d=x
    y,z=(a,c) if p==q else (mul(a,p)^b,mul(c,p)^d)
    return mul(y,iv[z]) if z else q
W=range(q+1)
code=[set(s) for s in islice(combinations(range(11),5),q+1)]
assert all(code[x]-code[y] for x in W for y in W if x!=y)
def approve(a,b,c):
    for z in (0,1,q):
        p=act(b,z)
        diff=code[act(a,p)]-code[act(inv(c),z)]
        if diff:return z,p,min(diff)
def contains(a,b,c,row):
    z,p,j=row
    return (j in code[act(a,p)],act(b,z)==p,j not in code[act(inv(c),z)])
passes=bad=0
for k in range(5000):
    a,b,c=mat(),mat(),mat()
    if k%5==0:c=inv(compose(a,b))
    ok=compose(compose(a,b),c)!=(1,0,0,1)
    row=approve(a,b,c)
    assert ok==(row is not None)
    if ok:
        assert all(contains(a,b,c,row))
        passes+=1
    else:bad+=1
rows=3*11*(q+1)
assert rows<=2**14 and 3*11<=2**6
cap=Q(32**3*N**2,(q-1)**2*(N-1)**2)
assert cap<Q(71**2,100**2)
assert 64**2*32<255*23**2 and 2**23<N
assert comb(32,16)>=N and 32**2>=q-1
assert 2**6*24576<N<=4096**2
print('tests ok / refused, H rows',passes,bad,rows)
print('conditional L coverage at most',round(float(cap)**.5,6))
for k in range(1,5):
    print('releases, H costs',k,[34+6*k,35+6*k,43+2*k])
```

```text
tests ok / refused, H rows 4000 1000 8481
conditional L coverage at most 0.70988
releases, H costs 1 [40, 41, 45]
releases, H costs 2 [46, 47, 47]
releases, H costs 3 [52, 53, 49]
releases, H costs 4 [58, 59, 51]
```

</details>

<a id="all-laws"></a>
### 6.20　任意の有限 Law の二つの測定（検算前）

[開予想] ここまでで一つ欠けていたのは、最初から群で与えられていない Law で
同じ予想をどう使うかである。有限の候補型 $X_i$、許可関係 $R$、全入力の上の任意の確率 $\rho$、
価格 $0\le u_i\le1$ を固定する。$\rho(R)>0$ とする。$R$ は整数係数の多項式などの Law を解いて得た表でもよい。
有料欄も登録も決まる前に調べられる量と、実際に組み立てて測る量を分ける。

[開予想] **実装する側。** $n$ 件を一緒に扱い、各部門の $n$ 件内の選び方に制限を加えない。
$\rho^n(U)>0$ となる任意の安全な表で
$$
 C_n=\min\left\{\sum_i u_i\log M_i-\log \rho^n(U)\right\}.                    \tag{6.18}
$$
入力のうち承認されないものが独立に再抽出されるなら、後者は成功一件までの平均試行数の対数である。

[開予想] **検査する側。** 各部門が自分の入力だけから、任意の有限個の巡回語の自分の位置に
群の元を入れる。語、担当、群は §6.1 の規則による。写像 $\phi_i$ は $X_i^n$ 上で定める。
全体を $\phi$ と書き、$R^n$ の各組で全ての積が非単位元となることだけを求める。
複写、担当内の複雑な計算、違う候補への同じ値の割当てを許す。
群の全位置の入力数を $V=\prod_w |G_w|^{k_w}$ として
$$
 \begin{aligned}
  b(\phi)&=V\max_z\rho^n\{x\in R^n:\phi(x)=z\},\\
  J_n&=\sup_\phi\left\{\sum_w f_w(u)\log D_w-\log b(\phi)\right\}.             \tag{6.19}
 \end{aligned}
$$
空の語族も許し、その値は $-n\log\rho(R)$。
同じ候補名を何度でも観測できるが、一つの出力に集中した確率を払う。
承認番号や実装の種類数を検査に与えていない。

[開予想] **本命の別形式。** 次の二つの極限がこの順に並ぶと予想する。
$$
       \sup_{n\ge1} J_n/n\ \le\ \inf_{n\ge1} C_n/n.                           \tag{6.20}
$$
判別のため、どの Law でも等号になる説、$b(\phi)$ の代わりに $V$ に出力の衝突確率を掛けても
十分な説、(6.20) で片側だけ保証する説を比較する。
前二説の判別には、二部門の二値等号で許可二組が等確率の入力と、
三角形の一つの安全な直積だけを一様より高頻度で呼ぶ入力を使う。
等号の例で左辺が右辺の半分以下、衝突確率の案で有限回の過大評価が出て、
(6.20) の両側が群以外の追加条件を持つ別入力で主要項まで一致すると予測する。
前二つがなければ対立説を改めて調べる。

### 6.21　どちらの測定にも戻せる範囲

[紙上証明済み・査読通過] **(6.20) と (6.10) の全称命題は同値である。**
各 $n$ で $J_n$ は有限の最大値である。実際、$p$ を $R$ 上の一番重い一点の確率とすると
$b(\phi)\ge Vp^n$。既約表現の次元の二乗和は群の位数なので
$D_w\le |G_w|^{1/2}$、従って (6.19) の中身は
$$
             -n\log p-\tfrac12\log V                                          \tag{6.21}
$$
以下である。空の語族以上を求めれば $V\le(\rho(R)/p)^{2n}\le |R|^{2n}$ で足りる。
各群の位数は二以上だから、語数、長さ、各群の位数が全て抑えられる。
群表は同型を重複してもよく、表現の次元も例えば複素群環の中心の原始冪等元を代数的数の上で求め、
対応する両側イデアルの次元の平方根を取れば計算できる。
有理な確率と価格なら、対数の比較は分母を払って整数比較にできる。
$n$ をどこまで試せばよいかはこの議論から出ない。

$C_n$ は劣加法的、$J_n$ は優加法的である。前者では表の直積、後者では
別々の入力を読む語族の合併を用いれば、質量と最大の質量もそれぞれ掛け算になる。
どちらも 0 以上で、$C_n\le -n\log p$ は単点から分かる。従って (6.20) の両辺は極限でもある。

任意の安全な表の各行を部門別に $\phi_i$ で写すと、安全な直積になる。
行の重複、写したときに同じになる局所範囲があっても種類は増えない。
$\mu$ を群入力の全体での一様確率とすると、
$$
    \rho^n(U)\le b(\phi)\mu(\phi(U))
          \ \le\ b(\phi)\,\frac{\prod_i M_i^{u_i}}{\prod_w D_w^{f_w(u)}} .
$$
二つ目だけに (6.13) を使った。よって $J_n\le C_n$、極限を取れば (6.20)。
逆に (6.20) なら $J_1\le C_1$ が出る。群の語族自体に $\rho=\mu$ を置き、
恒等写像を使えば $b=1$ だから (6.13) を得る。§6.12 の同値性により (6.10) に戻った。
全ての検査を二色で行えるものだけに絞った $J_n$ なら、この比較には予想が要らない。

[紙上証明済み・査読通過] **実装による測定を本当に回収できるか。**
$R^n$ の全ての候補の組に、§6.14 の高次応答をつける。
使われない局所候補は除く。$m_i\ge2$ は自由で、欄の上限はまず置かない。
任意の固有な中間空間から、全ての部門が残る原点上の運用点をいくつか選ぶ。
この点でのみ、検査済みで低費用の変更を提供する。各点で §6.14 の積と実行の検査を課し、
一つの候補を一欄で編集できることを要する。候補の公開値を $p_0\ge2$ 箇所へ等しく伝えるときには
§4.4 の共用列を使う。各運用点で得る直積のうち包含極大なものを取り、その第 $i$ 成分の種類数を $M_i$、
いずれかの運用点で低費用で扱える集合を $U$ として (6.18) の費用を払う。
高費用の運用点は $U$ に入れず、公開空間は全て保持する。

- この設計問題の最小値も **各有限 $n$ で $C_n$ そのもの**である。
  実際、運用点から消えない座標を読めば安全な表を取り出せる。
  逆に任意の表に、まだ覆われていない許可組の単点を加え、§6.14 の $Y_D$ を作る。
  最初の表の行の座標点だけを選ぶと同じ $U$ が得られ、極大化のために費用は増えない。
  低費用の点を選ばず全件に検査を課す問題では、§6.14 の閉包による全件の必要性を使う。
- 従って任意の設計で (6.19) が過大となれば、公開候補への射影と $\phi_i$ の合成で、
  群の積に対する **具体的な不等式違反** が得られる。
  逆に (6.10) に違反する分布があれば、(6.13) との同値性により、ある有限の語族と表が得られる。
  その表からは、任意の係数環で、最初の相違次数をいくら大きくしても、
  全ての撤回に耐えながら同じ下界を破る固有な実装が作れる。
- これに加え、どの点を選んでも構わない場合の編集欄の上限は (6.16)、
  未知接続での交換の要求は (3.2)、過去の承認を残す要求は (6.6) でそれぞれ独立に検査できる
  範囲がある。例えば組替えを課すと四値の二件の表は 12 項と 16 項に分かれ、
  同じ三本の曲線の一欄手順は三つの接触次数が同じでも貼れるものと貼れないものに分かれた。
  いずれも $J_n$ 単独で決めたものではない。

[反証済み no-go] **全ての Law での等号。**
二部門の等号、$\rho$ は許可二点上の一様分布、両価格 $1/2$。
$n$ 件で各行は単点だから、$a$ 点を扱う費用は $\log a-\log(a/2^n)=n$。
一方、$b\ge1$ と (6.21) から検査ごとの値は $\min(\tfrac12\log V,n-\tfrac12\log V)$ 以下である。
従って $J_n\le n/2$。実装の費用を言い換えただけなら起こらない差である。

[反証済み no-go] **最大確率の代わりに衝突確率。** §6.19 の三角形で一つの点だけを固定する。
比較先は射影直線上の 128 点と残り 129 点。
(6.14) の直積の質量は $\delta=128\cdot129/257^3$、全許可組の質量は $\gamma=1-1/N$。
この直積内に $p=1/32$、残りの許可組に $1-p$ をそれぞれ一様に配った確率を $\rho$ とする。
一行で $C_1\le-\log p=5$。恒等検査、全価格 $1/2$ で、衝突確率を使うと
$$
        b_2=V\sum_z\rho(z)^2=\frac{p^2}{\delta}
                     +\frac{(1-p)^2}{\gamma-\delta}<2<255p .
$$
そのため $\log(255/b_2)>5$。最大確率では $b=p/\delta$ でこの過大評価は起きない。
高頻度の一行を選んで測れることが差の原因である。

[紙上証明済み・査読通過] **大きさの異なる局所実装、追加の Law、観測の偏りを同時に許す。**
語と担当を固定し、$q$ は §6.9 のものとする。各部門が持つ局所候補から群の位置への写像を与える。
全許可組が群の検査に通る。さらに、各部門が自分の局所候補につける補助の名前を用意し、
名前の組がある関係 $P_q$ に入ることと群の検査の両方で元の Law が決まるとする。
$P_q$ を安全な直積 $q^{o(1)}$ 行で覆え、許可組に条件を付けて
$\log (b(\phi)/\rho(R))=o(\log q)$ とする。このとき (6.20) の下で
$$
 \lim_{q\to\infty}\frac{\lim_n J_n/n+\log\rho(R)}{\log q}
  =\lim_{q\to\infty}\frac{\lim_n C_n/n+\log\rho(R)}{\log q}
  =\sum_w f_w(u).                                                          \tag{6.22}
$$
条件付き確率を使うのは許可組自体の稀少さを分けるためである。
下からはこの検査を一つ使って $D_w\ge q-1$ を代入すればよい。

上からは $f_w(u)$ の最小値を与える $k_w-2$ 本を取り、両端の価格の和が 1 より小さければ伝達、
他は点を固定する。群の各許可入力について §6.9 の始点と比較先を無作為に選び、
さらに固定する各点も事前に独立一様に選ぶ。固定する辺が合計 $j$ 本なら
試験に通る確率は少なくとも $\prod_w\eta_w\,(q+1)^{-j}$ である。
比較に通る選択の下で、入力の決める全ての点に固定値が一致すればよい。
従って $\rho$ の下で少なくとも $\rho(R)$ 倍のこの質量を受け取る一つの決定的な試験がある。
伝達の登録を各局所写像で引き戻し、補助の表の全ての行と交わらせて空のものを捨てる。
この交わりは安全で、試験を通った許可組を失わない。追加の登録の対数は各部門 $o(\log q)$。
(6.18) は一件のこの表を繰り返せば十分で、以上で (6.22) を得る。
全体の担当が二色なら §6.11 だけでこの結論が出るのは、$J_n$ の上限においても
検査を二色に制限した場合である。$C_n$ 側の等式については与えた検査だけが二色なら足りる。

例えば三部門ごとに任意の実装識別子と旧・併用・新の三モードを足し、
三者の新モード同時採用だけを禁じる。行列が同じでもモードのために可否が分かれる。
条件付きで行列の組が許可されたものの上で一様なら
$b/\rho(R)=1/\mu(R_G)$ で、実装識別子の数や出力プログラムの重複数には関係しない。
さらに、モードで「2 の数がちょうど一つ」を要求する場合も三行で覆える。
この条件は成分ごとの通常順序に対して上にも下にも閉じない。
各モードの実装から任意の重みで選んでも、行列の条件付き分布に上の集中上限がある限り診断できる。
順位を決めるのに全ての局所候補を一度ずつ等確率にする必要はない。

[紙上証明済み・査読通過] **群の選び方に依存するのはどこか。**
(6.10)、(6.20)、§6.11 は全ての有限群を扱う。
達成値まで一致させる (6.8)、(6.12)、(6.22) には、次の十分条件が使える。
語ごとに別の群を取り、共通の尺度 $Q\to\infty$ と固定した $a_w>0$ に対し
$\log_Q D_w,\log_Q|\Omega_w|\to a_w$ となる推移的な作用を使う。
$|\Omega_w|$ は点の数。$\log |G_w|=O(\log Q)$ で、
各非単位元は少なくとも $Q^{-o(1)}$ の割合の点を動かすとする。
このとき $w$ の寄与を $a_w$ 倍する。すなわち、各 $x_{w,e}$ は引き続き割合で、
部門の負荷では $a_w x_{w,e}$ を加え、損の計算では $a_w(k_w-2-\sum_e x_{w,e})$、
双対では $a_w f_w$ を用いる。率の分母も $n\log Q$ に替える。
欄数の制限はここでは課さない。

下界では $D_w$ の置換だけ、達成では §6.12 の点の一様性と
§6.9 の試行数 $Q^{o(1)}$ があれば足りる。
後者は固定した各許可入力の成功確率が $Q^{-o(1)}/4$ 以上で、
合併評価に必要なのはそれの逆数に $1+k_w\ln |G_w|$ を掛けた本数であるためである。
補助の関係の大きさも $Q^{o(1)}$ で測る。
交換を課す場合は別途 §6.8 の条件を確認する。

例えば固定した $m\ge2$ に対する $\mathrm{PSL}_m(\mathbb F_Q)$ は奇標数でも使え、
$a_w=m-1$。射影点の個数は $(Q^m-1)/(Q-1)$。
非恒等な射影作用の固定点は、高々 $m$ 個の真の固有空間に由来し、その割合は $O_m(1/Q)$。
非定数の置換表現から $D_w\le|\Omega_w|-1$。
逆に既約表現を特殊線形群に引き戻し、[n1034 L7](../../docs/note/n1034_universal_limits_of_observation_and_change.md#n34-flags)
の上三角部分群の指標を用いると、$m\ge3$ で $D_w\ge Q^{m-1}-1$、
$m=2$ で $D_w\ge(Q-1)/2$。作用の推移性は、基底を移した後に一つの基底ベクトルの
倍率で行列式を直せることによる。中心に残るスカラーを許可したまま射影点だけを使うことはできない。
一方、十分大きい $Q$ の射影特殊線形群は非可換単純群なので §6.8 の十分条件も通る。
補助の名前を足した後の交換までこの事実からは出ない。

<a id="cross"></a>
### 6.22　AAT の他の問題から何を読み取れるか

[紙上証明済み・査読通過] **位置付き極小矛盾。**
[n1032 B1](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md#aat-b1) の
指定を部門と候補名の組とし、同一部門では同時に異なる候補を指定しない。
使われない候補を先に除く。$R$ の外の全指定は極小の禁止指定を含み、逆も成立する。
従って B1 の多重次数を残した表から $R$ を得て (6.18) と (6.19) を入力できる。
さらに、$R$ を §4.3 の単体複体にしたとき、異なる口からの指定で
消える最小の積は同じ禁止指定を与える。
単一の語で位置を全て異なる部門にすれば、極小の禁止指定はちょうど積が単位元の全指定になる。
件数だけにすると、§1.2 の巡回群と特殊線形群を識別できない。
分布 $\rho$ や有料欄の取り方は B1 からは回収できず、外から与える。

[紙上証明済み・査読通過] 交差する変更の検証では、検査後に各部門が相手を読まずに自由に替えられる範囲を
手元の文字列で一つ決める方式を考える。長さ $\ell_i$ ビットの固定長文字列なら
$M_i\le2^{\ell_i}$。受理した文字列の各組が安全で、その全体で全許可入力を覆うとする。
(6.10) を仮定する。§6.1 の語の検査なら、(6.13) で $U$ を全許可入力の集合とし、
$M_i$ を上の上限で置き換えて文字列長の下界を得る。一般の有限 Law に対しては、
§§6.20–6.21 の局所写像 $\phi_i$ と集中度 $b(\phi)$ の補正を使う。これは [n1027 §5.3](../../docs/note/n1027_shigure_v2_mathematical_foundations.md)
の非交差の合成と異なる前提である。変更そのものを中央が読み直す方式や、
比較の証明をやり取りする方式の全てにこの文字数を課せるわけではない。

[紙上証明済み・査読通過] **第 5 問。** §6.19 は固定した有料列の最小横断数を計算した上で、
その列を組み立てる側の登録費用にまで下界を出す。
直接編集と共用で $\tau$ は変わり、一方 $m\ge2$ の枝では一次で費用 1 の要求でも
(6.16) が編集を二欄以上にすることがある。
また §6.17 の同じ四位置の検査の繰り返しでも、全部門の必要費用を価格で測ると
分母に上限はない。この例で否定したのは価格の固定の粗さであり、
補助変数を使う近似手続きの存在や任意の精度保証を否定してはいない。

[紙上証明済み・査読通過] **第 6・8 問。** 公開変更を選んだ後に実現がどこかにあること、
同じ運用点から任意の部門の変更を合成できること、承認を替える間も退路があることを分ける。
§4.2 の二軸を対角へ引き戻した双対数の点は、非零の冪零成分があるためどちらの軸にも入らない。
射影座標のどれかが局所環で単元なら、その印の軸に入る必要があり、この点は持ち上がらない。
構造層の保存を、全ての点での切断や合成を保つ切断と取り違えるとここで失敗する。

一方、$Y_D$ で公開実現を固定して $d$ から $e$ へ移る場合、
二つのイデアルをともに消す実現なら $[1-t:t]$ をこの二座標に置いて移れる。
任意の係数環で二座標は単位イデアルを生成する。
途中の $t=t_0$ からも $(1-s)t_0$ により $d$ に戻れる。
一時資源を各幾何点で同時に非零な印の数とし、体上のアフィン直線による移行を要求すれば、
異なる座標点間では上限 2 が最小である。
上限 1 のとき像は有限個の離散な座標点に入るので、連結性から一定になる。
両方の行に留まったまま追加変更を許すには、§6.14 の共通部分の候補が必要である。
過去の全ての行への退路と次の行の撤回にも同じ実装を使うとき、
個々の行間の移行だけでは §6.7 の三曲線の失敗を検出できず、(6.6) が必要になる。
この資源は §6.19 の編集数や、一般の経路間の自己同型を記憶する費用とは別である。

[紙上証明済み・査読通過] **[G-143](G-143-aat-future-equivalence-and-preemptive-choice.md) との照合。**
§29.2 の $\mathcal E$ は先に値を固定しても全ての有限精度で残りを実現できるなら、
一つの実現を取れるという言語全体の性質。
§35.7 の $\lambda(\Delta)$ は線形補正の残せる桁に対し、
行列ごとに精度の重みを選んだ後の最悪の漸近的な桁損失を測る。
例えば $k=\overline{\mathbb Q}$、一変数、呼出しの換算 $\Delta=0$ とする。
同報告 §16.1、§35.7 により $\mathcal E$ が成立し $\lambda=1$ である。
この同じ言語で §6.7 の三本の枝を一本ずつ呼び出せる。
別々の座標で応答する場合と同じ平面で応答する場合とで、$m-1$ 次までの応答は一致する
（座標数をそろえるには零列を足す）。
それでも一欄ずつを残す三承認の公開関数の貼り合わせは分かれる。
どちらでも全精度で解ける正の式の延長性を失っていない。
同じ係数環の一つの手順で何種類の変更を出すか、複数の承認から得た関数が降りるかという量称が増えたためである。

<a id="odd"></a>
### 6.23　奇環で重なりを制限しない部分証明（追加検算前の判別）

[開予想] §6.20 の独立反証から、指定部門の許可範囲だけでなく **その補集合の大きさ** も
§6.4 の評価に入れる案が出た。三角形だけからなる任意の語族で、これを次の二通りに試す。
各価格が半分の部門を独立に確率半分で選ぶ場合、各三角形で偶数個を選ぶように合わせる場合である。
0、1 の価格はそれぞれ必ず除き、必ず選ぶ。二番目の試験で偶数個を課すのは、三部門全てが半分のときである。

[開予想] 予測する判別値は、第一の方法で $D=9$ まで、第二の方法で $D=18$ まで。
検査するのは、各三角形で得られる係数が $f_w\log D$ に届くかである。
全ての三つ組を使う四部門と、七部門の Fano 平面で、第二の方法を実行できるかも判別する。
どちらも各対がいずれかの三角形に含まれる。普通の三色塗分けはどちらでも不可能だが、
七部門だけは各三角形の偶数個をそろえられると予測する。

### 6.24　三角形をいくつ共有しても使える下界

[紙上証明済み・査読通過] **部分定理。** 全語が長さ三なら、次のそれぞれで (6.10) が成立する。
一つの部門の承認が語間で相関し、入力が偏り、同じ点が何度でも覆われてよい。

1. 全ての $D_w\le9$。
2. 全ての $D_w\le18$ で、各部門に二元体上のある共通のベクトル空間の非零ベクトルを割り当てられ、
   各三角形で三本の和が 0 になる。

特に同じ三部門を使う任意の件数では 2 の割当てがある。
二元体は検査の抽出にのみ使い、群の標数や実装の係数環に制限は置かない。
例えば $\mathrm{SL}_2(\mathbb F_{16})$ は射影直線の置換表現により $D\le16$ であり、
§6.15 の六項を退ける方の不等式は、この定理からも独立に出る。

**最初の一語の評価。** 部門の集合 $S$ の全ての範囲を固定し、§6.11 の台を一語に射影する。
一部門だけ選んだ語では、その部門の集合を $P$ とすると、残りの二入力の積は
$P$ の逆元を避ける。従って密度は $\alpha(1-\alpha)\le1/4$ 以下
（$\alpha=|P|/|G|$）。二部門以上選んだ語では三つの範囲の直積になり、その密度を
$\gamma=\prod_i\alpha_i$ とする。$T=1-|G|\mathbf1_{\prod g=1}$ の各位置での平均は 0 である。
従って指示関数との内積では、三つの指示関数それぞれから平均を引ける。
§6.4 と同じ行列係数の縮約を一語一回の内積に使うと
$$
       \gamma\le D^{-1/2}\prod_i\sqrt{\alpha_i(1-\alpha_i)}.
$$
すなわち各表現での係数が $d_\rho^{-1/2}$、三行列の積の跡が
各 Hilbert–Schmidt ノルムの積以下で、表現の和も二乗和で抑えられる。
二乗して $\gamma>0$ で割り、算術平均と幾何平均を二回比較すると
$$
       D\gamma\le\prod_i(1-\alpha_i)\le (1-\gamma^{1/3})^3,\qquad
       \gamma\le(1+D^{1/3})^{-3}.                                           \tag{6.23}
$$
$\gamma=0$ でも同じである。

**全部門で同時に使う。** 一つの $S$ を固定したまま、各語への射影の密度の積で
全体の台の密度を上から抑える。§6.4 と同じ相対エントロピーの評価により
$$
 H(A_S)+D_{\rm KL}(\nu\Vert\mu)\ge\sum_w c(D_w,|w\cap S|),\qquad
 c(D,j)=
 \begin{cases}
    0&j=0,\\
    2&j=1,\\
    3\log(1+D^{1/3})&j=2,3 .
 \end{cases}
$$
ここで $|w\cap S|$ は当該語で選んだ部門数である。
価格については各 $u_i=0,1/2,1$ を試せばよい。
実際、右辺の目標 $f_w$ は $1,u_i+u_j,u_j+u_k,u_k+u_i$ の最小値。
線形に分ける等式は、端点の指定のほか $u_i=u_j$ と $u_i+u_j=1$ だけである。
頂点では、等式の連結成分に端点の指定があれば各値が 0 か 1、
なければある $t$ または $1-t$ が伝わる。$t=1/2$ が強制されなければ動かせてしまう。
従って任意の連結の仕方で半整数までで十分になる。

価格 1 の部門は全て、0 の部門は一つも取らない。
価格 $1/2$ の部門では 1 の場合は独立な公平なビットを使う。
2 の場合はベクトルの張る有限空間で一様な線形汎関数を取り、値が 1 の部門だけを選ぶ。
同じ三角形の任意の二本は一次独立で、三本での値は偶数個の 1 を持つ四通りで等確率。
従っていずれでも $\mathbb E H(A_S)\le\sum u_i H(A_i)$。
各語で $\mathbb E c(D_w,|w\cap S|)\ge f_w(u)\log D_w$ となることは、
三価格の 27 通りで確認できる。例えば三つとも $1/2$ のとき、
$K=(1+D^{1/3})^3$ とすれば、必要なのは順に
$4^{3/8}K^{1/2}\ge D$、$K^{3/4}\ge D$ である。
下記で各三価格を全て確認する。これで定理が従う。

[反証済み no-go] この抽出と (6.23) をそのまま用いた一語ごとの比較は、
それぞれ 10、19 で届かない。これは証明の一手の限界で、群や承認を構成した反例ではない。
四部門の全三つ組で 2 の割当てがあれば、二式を引いて任意の二部門のベクトルが等しくなり、
どれも零となる。七部門の Fano 平面では各点を $\mathbb F_2^3$ の非零ベクトルで表せばよい。
後者は三色で塗れないが 2 が適用できる。

<details>
<summary>二通りの抽出の届く範囲、七部門と四部門、衝突確率の反例</summary>

[有限計算で支持された予想] 立方根を $10^{-8}$ 幅で挟み、下側で成立を、上側で不足を比較する。
両側とも指数の分母を払った有理数の比較だけで判定する。

```python
from itertools import combinations, product
from fractions import Fraction as Q
from collections import Counter
def root(d):
    a,b=0,10**9
    while b-a>1:
        m=(a+b)//2
        if m**3<=d*10**24:a=m
        else:b=m
    return Q(a,10**8),Q(b,10**8)
def compare(d,even):
    samples=[b for b in product(range(2),repeat=3) if not even or sum(b)%2==0]
    lower,upper=[(1+x)**3 for x in root(d)]
    misses=[]
    for u in product(range(3),repeat=3):
        t=min(2,sum(u)-max(u))
        hit=Counter(sum(int(c==2 or (c==1 and b)) for c,b in zip(u,B))
                    for B in samples)
        goal=d**(t*len(samples))
        def test(K):return (4**hit[1]*K**(hit[2]+hit[3]))**2
        if test(lower)<goal:
            assert test(upper)<goal
            misses.append(u)
    return misses
for even,D in [(False,9),(True,18)]:
    assert all(not compare(d,even) for d in range(1,D+1))
    print('even',even,'through',D,'first missed prices * 2',compare(D+1,even))
def assignments(n,W):
    good=[b for b in product(range(2),repeat=n)
          if all(sum(b[i] for i in T)%2==0 for T in W)]
    marginals=[Counter(tuple(b[i] for i in T) for b in good) for T in W]
    print('departments / triples / assignments / first distribution',
          n,len(W),len(good),sorted(marginals[0].items()))
    if n==7: assert all(len(m)==4 and set(m.values())=={2} for m in marginals)
    else: assert len(good)==1
assignments(4,list(combinations(range(4),3)))
assignments(7,[(a-1,b-1,c-1) for a,b,c in combinations(range(1,8),3) if a^b^c==0])

N=256*(256**2-1)
mass=Q(128*129,257**3)
p=Q(1,32)
rest=1-Q(1,N)-mass
b2=p*p/mass+(1-p)**2/rest
assert b2<2<255*p<p/mass
print('collision / target / peak',b2,255*p,p/mass)
```

```text
even False through 9 first missed prices * 2 [(1, 1, 1)]
even True through 18 first missed prices * 2 [(1, 1, 1)]
departments / triples / assignments / first distribution 4 4 1 [((0, 0, 0), 1)]
departments / triples / assignments / first distribution 7 7 8 [((0, 0, 0), 2), ((0, 1, 1), 2), ((1, 0, 1), 2), ((1, 1, 0), 2)]
collision / target / peak 36374661669625854463/18717871512013897728 255/32 16974593/528384
```

</details>

[紙上証明済み・査読通過] **異なる長さを混ぜる。** §6.20 の独立反証が出した一般の補正を、
一語への射影を使って導く。選んだ部門集合を $S$ とし、残りを一部門にまとめた後、
その連続区間を積に縮める。残る辺数を $t$、異なる部門数を $h$ とする。
全ての部門が選ばれなかった語、すなわち $S$ と所有部門の共通部分が空の語は飛ばす。
他では $t=b_w(S)\ge2$。積に縮める写像は一様分布を一様分布に写すので、
元の台の密度は像の密度以下。像は安全な直積に入る。
各部門で全出現位置をまとめて平均を引き、(6.23) の三つの関数を $h$ 個に替える。
表現の係数は $d_\rho^{1-t/2}$ となり、縮約は §6.4 の通り。従って
$$
       D^{t-2}\gamma\le(1-\gamma^{1/h})^h,\qquad
       -\log\gamma\ge h\log(1+D^{(t-2)/h}).                                 \tag{6.24}
$$
一語に射影した台の密度を全部掛ければ、§6.24 の三角形と同じ使い方ができる。

[開予想] $(ABC,3),(ABAC,5),(ABCBAC,3)$ の三語で、数字を $D$ とする。
この組を任意回反復しても (6.10) は成立する。
部門数が三なら同一語内のどの二辺も少なくとも一部門を共有し、
辺の順序が変わる等式は $u_i=u_j$ だけなので再び 27 通りに帰着する。
下記では半分の価格の部門を二組に分け、一方の組と他方の組を半々に使って
(6.24) の平均が目標に届く組合せを全 27 通りで示す。
一方、$ABCBAC$ だけの全て半分の価格では、同じ二組の使い方による下界に約 0.72 ビット不足する。
用いたのは根の下側の近似で、各下側の誤差は $2^{-64}$ 未満。
$\log_2(1+x)$ の導関数は非負の $x$ で 2 未満だから、示した不足は丸めでは消えない。

[反証済み no-go] 第四の独立反証は §6.21 の二つの強化を別の群・別の確率でも退けた。
二部門の $R=\{(0,a),(0,c),(1,b)\}$ で順に確率 $1/4,1/4,1/2$、価格 $1/4,1/2$ とする。
第一の列を $m$ 種類扱えば両部門とも少なくとも $m$ 種類が要り質量は $m/2^n$ 以下、
第二部門で各列の全相手を許せば両方達成。従って $C_n=3n/4$。
各語の辺価格は $3/4$ なので、検査の値は $\min((3/8)\log V,n-(5/8)\log V)$ 以下。
従って $J_n\le3n/8$。

三角形で $A_{100}$ を使い、価格を $1/3,2/3,1$ とすると $f=1$。
$H=\{1,\ldots,50\}$、三部門の条件を $a(1)=1,\ b^{-1}(1)\in H,\ c(1)\notin H$ とすれば
$abc$ は 1 を動かす。直積の質量は $1/400$。そこへ確率 $1/20$ を置くと、
§6.21 と同じ衝突確率の失敗が出る。実際、単純性から非自明な既約表現は忠実で、
互いに素な 50 個の互換の偶数個の積のなす階数 49 の基本可換二群に制限すれば
少なくとも 49 個の一次指標が要る。従って $D\ge49$、一方で $D\le99$ である。

<details>
<summary>部門の選び方の比較、足りなかった一語の部分表探索、別入力での過大評価</summary>

[有限計算で支持された予想] (6.24) の異なる三語とその一語だけの比較に続き、
$D=3$ に $A_5$ を使って後者の一語で三つの 16 行の表を作る。
一つの点を動かす条件で、途中の点や最初と最後の所属の取り方を変える。
各 65,535 通りの空でない部分表で和集合を包除法で数え、
同じ登録数の最大体積について 27 価格を検査する。比較は整数で行い、最後の二例では
対数の表示と $m$ が最大のときの費用の数値確認に浮動小数も使う。

```python
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from math import log2

ALL = frozenset('ABC')
PRICES = tuple(dict(zip('ABC', t)) for t in product(range(3),repeat=3)) # doubled prices
WORDS = (('ABC',3),('ABAC',5),('ABCBAC',3))

def edges(w):
    return tuple(zip(w,w[1:]+w[:1]))

def target_squared(words,p):
    # 2^(twice targeted score)
    result=1
    for w,d in words:
        prices=sorted(min(2,p[a]+p[b]) for a,b in edges(w))
        result*= d**sum(prices[:-2])
    return result

@lru_cache(None)
def lower_root(x,r):
    # Rigorous floor of 2^64*x^(1/r)
    scale=2**64
    N=x*scale**r
    lo,hi=0,N+1
    while hi-lo>1:
        m=(hi+lo)//2
        if m**r<=N:
            lo=m
        else:
            hi=m
    return Q(lo,scale)

@lru_cache(None)
def penalty(word,d,paid,strong):
    # Lower bound to reciprocal volume with all unpaid owners merged;
    # t is the #edges surviving cyclic contraction and h #owners after merging.
    t=sum(1 for a,b in edges(word) if a in paid or b in paid)
    if not t:
        return 1
    assert t>=2
    h=len(set(word)&paid)+int(bool(set(word)-paid))
    if not strong:
        return d**(t-2)
    return (1+lower_root(d**(t-2),h))**h

def reciprocal(words,paid,strong):
    r=1
    for w,d in words:
        r*=penalty(w,d,paid,strong)
    return r

def certificate(words,p,strong):
    ones=frozenset(i for i in ALL if p[i]==2)
    half=frozenset(i for i in ALL if p[i]==1)
    labels=sorted(half)
    candidates=[]
    target=target_squared(words,p)
    for bits in product(range(2),repeat=len(labels)):
        S=frozenset(i for i,b in zip(labels,bits) if b)
        H=ones|S
        K=ones|(half-S)
        r=Q(reciprocal(words,H,strong)*reciprocal(words,K,strong),target)
        candidates.append((r,''.join(sorted(H)) or '-', ''.join(sorted(K)) or '-'))
    return max(candidates)

def check(words):
    print('Family',words)
    for strong in [False,True]:
        results=[(certificate(words,p,strong),tuple(p.values())) for p in PRICES]
        failures=[(c,t) for c,t in results if c[0]<1]
        nontrivial=[(c,t) for c,t in results if target_squared(words,dict(zip('ABC',t)))>1]
        (r,H,K),t=min(nontrivial)
        print('strengthened' if strong else 'unstrengthened', 'certified',27-len(failures),'of 27',
              'worst positive-target gap',round(log2(r)/2,8),'bits',
              'at doubled prices',t,'via',H,K)
        if strong:
            print('uncertified',[(t,round(log2(c[0])/2,6)) for c,t in failures])
    return not failures

if __name__=='__main__':
    assert check(WORDS)
    check((('ABCBAC',3),))

"""Exhaust nonempty subfamilies of three fixed 16-row designs over A5.

Word ABCBAC, each owner's world A5 x A5; identity maps; D=3.  Check
|U|^2 D^(2 f) <= V^2 prod_i M_i^(2 u_i).  No sampling or floating-point
decisions.  This ambient test suffices for arbitrary rho with these images.
"""
from itertools import combinations, permutations, product
from math import log2, prod


G=tuple(p for p in permutations(range(5)) if sum(x>y for x,y in combinations(p,2))%2==0)
W='ABCBAC'
V=len(G)**len(W)
assert len(G)==60
def bits(predicate):
    return sum(1<<i for i,g in enumerate(G) if predicate(g))
def row(c,H,y2,y3,y4,y5):
    # Every ordered product moves c.  Products act right to left.
    return (bits(lambda g:g.index(c) in H),bits(lambda g:g[y2] not in H),
            bits(lambda g:g[y3]==y2),bits(lambda g:g[y4]==y3),
            bits(lambda g:g[y5]==y4),bits(lambda g:g[c]==y5))

def check(name,rows):
    m=len(rows)
    assert m==16 and len(set(rows))==16
    # Each owner sees a product of two nonempty factors. Equal local sets
    # are exactly equal pairs of bitmasks.
    labels=[]
    for owner in 'ABC':
        loc=[tuple(r[j] for j,a in enumerate(W) if a==owner) for r in rows]
        assert all(all(t) for t in loc)
        labels.append([1<<loc.index(t) for t in loc])
    signatures=list(zip(*labels))
    masks=[((1<<60)-1,)*6]
    proj=[(0,0,0)]
    counts=[0]
    for f in range(1,1<<m):
        b=f&-f
        j=b.bit_length()-1
        t=f^b
        masks.append(tuple(a&c for a,c in zip(masks[t],rows[j])))
        proj.append(tuple(a|c for a,c in zip(proj[t],signatures[j])))
        counts.append((-1)**(f.bit_count()+1)*prod(a.bit_count() for a in masks[-1]))
    # Subset zeta transform of signed intersection sizes gives union counts.
    for j in range(m):
        b=1<<j
        for f in range(1,1<<m):
            if f&b:
                counts[f]+=counts[f^b]
    assert max(counts)<=V and counts[-1]==max(counts)
    # Retain maximal mass for each cardinality triple (dominates at all prices).
    maxima={}
    for f in range(1,1<<m):
        sig=tuple(t.bit_count() for t in proj[f])
        maxima[sig]=max(maxima.get(sig,0),counts[f])
    worst=(1,10**200,None)
    for p in PRICES:
        target=target_squared(((W,3),),p)
        for sig,volume in maxima.items():
            lhs=target*volume**2
            rhs=V**2*prod(mi**ui for mi,ui in zip(sig,p.values()))
            assert lhs<=rhs
            if tuple(p.values())==(1,1,1) and lhs*worst[1]>rhs*worst[0]:
                worst=(lhs,rhs,sig)
    print(name, 'subfamilies',2**m-1, 'price vertices',len(PRICES),
          'distinct counts',len(maxima),'overlapping pairs',
          sum(prod(a.bit_count() for a in masks[f])>0 for f in range(1<<m) if f.bit_count()==2),
          'least half-price slack in bits',round(log2(worst[1]/worst[0])/2,8))
if __name__=='__main__':
    check('independent path states',[row(0,(0,1),*y) for y in product(range(2),repeat=4)])
    check('varying anchor and cut',[row(c,H,a,b,a,b) for c,H,a,b in
          product(range(2),((0,1),(1,2)),range(2),range(2))])
    check('overlapping endpoint cuts',[row(0,H,0,0,0,0) for H in
          list(combinations(range(5),2))+list(combinations(range(5),3))[:6]])

"""Exact finite checks for the two proposed strengthenings.  Run with Python 3."""
from fractions import Fraction as Q
from math import factorial, log2


def diagonal():
    # X={0,1}, Y={a,b,c}, R={(0,a),(0,c),(1,b)}, masses (1/4,1/4,1/2).
    # All safe rows fix x, and rows with distinct x have disjoint y sets.
    # For m distinct x, both counts >=m and mass <=m/2^n with joint equality.
    # Prices 1/4,1/2 cost n-log2(m)/4. Max atom 2^-n gives b>=V/2^n.
    # Thus J is bounded by min(3/8 log V,n-5/8 log V).
    for n in range(1, 16):
        count = 2**n
        min_cost, argmin = min((n - log2(m)/4,m) for m in range(1,count+1))
        assert (min_cost,argmin) == (3*n/4,count)
        assert 3*n/8 < min_cost
    print("Diagonal (2,3 types) C_n/n=3/4, J_n/n <= 3/8; finite check n=1..15")


def collision():
    # G=A_100. Let H={1,...,50}. Form B=F x L x T where
    # F fixes 1, L maps a point of H to 1, T maps 1 outside H.
    # Then a*b*c cannot fix 1. R=all nonidentity products.
    q=100
    N=factorial(q)//2
    V=N**3
    F=N//q
    L=T=N//2
    B=F*L*T
    R=V-N**2
    p=Q(1,20)
    rho_b = p/B
    rho_other = (1-p)/(R-B)
    assert 0 < B < R and B*rho_b+(R-B)*rho_other == 1
    assert Q(B,V)==Q(1,400)
    b_coll=V*(B*rho_b**2+(R-B)*rho_other**2)
    b_max=V*max(rho_b,rho_other)
    # A_100 simple, each nontrivial irrep faithful on its subgroup of even
    # products of 50 disjoint transpositions, an elementary 2-group of rank 49.
    D_lower=q//2-1
    D_upper=q-1
    assert b_coll<2 and b_max==20
    assert D_lower/b_coll > 1/p
    assert D_upper/b_max < 1/p
    print(f"A_{q} triangle, u=(1/3,2/3,1), b_collision={float(b_coll):.10f}, b_max={b_max}")
    print(f"C_1 <= {log2(1/p):.8f}; collision J_1 >= {log2(D_lower/b_coll):.8f}")
    print(f"Gap >= {log2(p*D_lower/b_coll):.8f} bits. Original witness score <= {log2(D_upper/b_max):.8f}.")


if __name__ == "__main__":
    diagonal()
    collision()
```

```text
Family (('ABC', 3), ('ABAC', 5), ('ABCBAC', 3))
unstrengthened certified 26 of 27 worst positive-target gap -2.37744375 bits at doubled prices (1, 1, 1) via BC A
strengthened certified 27 of 27 worst positive-target gap 1.52698994 bits at doubled prices (1, 1, 1) via BC A
uncertified []
Family (('ABCBAC', 3),)
unstrengthened certified 26 of 27 worst positive-target gap -1.5849625 bits at doubled prices (1, 1, 1) via C AB
strengthened certified 26 of 27 worst positive-target gap -0.71996717 bits at doubled prices (1, 1, 1) via C AB
uncertified [((1, 1, 1), -0.719967)]
independent path states subfamilies 65535 price vertices 27 distinct counts 97 overlapping pairs 0 least half-price slack in bits 5.00675607
varying anchor and cut subfamilies 65535 price vertices 27 distinct counts 128 overlapping pairs 24 least half-price slack in bits 5.00675607
overlapping endpoint cuts subfamilies 65535 price vertices 27 distinct counts 16 overlapping pairs 96 least half-price slack in bits 5.00675607
Diagonal (2,3 types) C_n/n=3/4, J_n/n <= 3/8; finite check n=1..15
A_100 triangle, u=(1/3,2/3,1), b_collision=1.9047619048, b_max=20
C_1 <= 4.32192809; collision J_1 >= 4.68509917
Gap >= 0.36317108 bits. Original witness score <= 2.30742853.
```

</details>

<a id="comparison"></a>
### 6.25　何が既知の道具で、どこを新しく問うか

[開予想] 本命は一つの不等式である。任意の有限 Law から作る合成試験の値 $J_n$ は、
その Law で独立に変更を承認するための費用 $C_n$ を、件数を別々に選んでも一件当たりで超えない。
検査では一つの承認を誰が使うかを入力にしない。実装ではどの群を使って表を調べるかを入力にしない。
(6.20) としてこれを問い、(6.10) という有限の一つの形に戻して反証する。
ある群族の率が線形計画に従うというだけの主張よりも、
一件の分布、許可組の一部の承認、複数の違う閉路の同時利用に関する分まで強い。

[開予想] **直接の比較対象。** 以下は原典のどの主張と区別したかの記録である。

| 比較したもの | 共通して使った道具 | それだけで残る問い |
| --- | --- | --- |
| [n1032 A1・A2、B1](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md) | 冪等保存演算、許容木、位置付きの指定 | 組替えが強制する元の表の全行 (3.2)、再登場を含む全ての保存演算の形 §6.8。射影性が分かった後の二案打切りは A2 でも出る |
| [n1033 X1–X10](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md#aat33-x) | 指示関数の射影、型の方法、点の伝達、線形計画 | X1 の全件の奇環のほか、同じ部門で相関している複数の語での偏りの負担と達成可能な割合。単一の偶環の全件を新たな達成とは数えない |
| [n1034 L1、L7–L9](../../docs/note/n1034_universal_limits_of_observation_and_change.md#n34-I) | 許可後の情報を分けること、行列係数の評価 | 中央の許可番号と各部門の旧値の組を数えるときには L8 の点の到達による最適性が破れる。ここでは再利用する部門別の許可範囲を数え、中央の番号を別料金とする |
| Gowers の *Quasirandom groups*、分数被覆、グラフエントロピー、零誤り通信 | 一つの直積の体積、敵対的分布と被覆、局所的な識別 | 部門が自分の入力から一意に符号を決める必要がない。承認を全入力で選び、後で局所変更する。特に同じ一つの直積の上限を足すと行数を数え、各部門の種類数の積の平方根は出ない |
| 形式概念分析の閉包、イデアルの剰余の貼り合わせ、Čech 複体、冪級数の合成逆元と斉次補間 | (3.1)、(4.2)、(6.6)、(6.16) の証明の部品 | 任意の撤回と差し戻しの下での存在の必要性、どの中間空間からも消えない候補を回収する下界、高次の書き込みを許す場合の編集上限と価格への変換 |
| [n1027 §3.5](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) の中間抽象、[第 11 章](../../docs/aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md) の横断数 | 構造層の保存、固定した有料欄での一次の費用 | 局所変更を保つまま**手順自体を選び直す**ときの最小登録量。§6.19 の同じ接空間の像で費用だけが下がる変更は $\Delta E$ だけで選べない |

[開予想] **調査の範囲。** リポジトリの目標・研究報告・上記の一次の記述と、
[n1034 §12.8](../../docs/note/n1034_universal_limits_of_observation_and_change.md) の先行研究との対応を照合した。
外部の論文データベースで新着論文を含め網羅的な調査はできていない。
特に多者非決定性通信の長方形被覆、重なりのある集合の極大作用素、
分配的なイデアル族のコホモロジーには別の記述がある可能性がある。
各道具の発明や外部文献での初出を主張するものではない。
比較の核心は (6.13) の任意の和集合での部門ごとの指数にあり、
§6.5 の二つの失敗は、それぞれ既存の切り分けの組合せと、承認の係数の最適化では埋まらない点を特定している。

[開予想] **射程。** A では未知の接続先への交換で、任意の語数と案数で使える構造条件を得た。
一般の A13 の計算可能性、非可換空間の全ての因果的な波及速度は残る。
B では (6.10) が真なら X1 の奇環の総和と (6.12) が決まる。
C では (6.6) の撤回、(6.16) の高次応答、(6.18) を任意の中間空間で測る同値性が、
同じ情報下界をどの実装にも課す根拠である。
任意の整数イデアルで最適な導来ブローアップの中心を求めたわけではない。
この二つの問題の接点は、**各部門が同じ運用点で独立に替えられる候補の範囲を保持しながら、
その範囲を別の実現でも何度使えるか**である。

<a id="fifth"></a>
### 6.26　五つ目の判定

[開予想] **分かったことと、もう一段必要なこと。** 重み付きの射影だけでは測れなかった登録の使い回しを、
どの部門が語のどの辺に接するかで測った。安価に扱える入力の割合を加えることで、
半分ずつの重みでは捉えられなかった三偶環の差も説明できた。
ところが §6.14 で正確に決められた全件の範囲では、必要な検査は
「並列承認できる」と「部門ごとに欄が足りる」の共通部分である。
二欄で実装できると分かった**同じ予算の下で**、一欄に減らせるかが
未証明の下界によって初めて決まる例が要る。

| 独立査読 | 中心予想 | 部分結果 |
| --- | --- | --- |
| 厳密性 | No major findings。台を条件付ける順序、価格の双対、型による逆向き、二つの証明の壁を確認 | Major finding。§6.19 の L の全件は所属情報と二部グラフの頂点被覆で排除できる。加法鎖の分母は作った最大添字で決まる |
| 新規性 | Major finding。X1 の解決と別に、同じ承認予算で修復費を下げる条件に何が加わるかが不足 | 部分定理は No major findings。採用判断の予想依存性には Major finding。禁止相手の対で全件を区別できる |
| 工学 | No major findings。扱えない割合、局所の編集、未知接続に渡す情報の区別を確認 | Major finding。全件の採否と一部の処理率の保証を分ける必要がある。独立に (6.25) を導出 |

[反証済み no-go] 全件の L に対し予想の解決を待つ必要があるという解釈を退ける。
§6.19 には後二者の一致した証明を (6.25) として記した。加法鎖は
$1,2,4,8,3$ で最後の 3 を最大の代わりに使えないので、§6.17 の添字を明記した。
部分結果のうち新たな証明を含む箇所の認定は次の査読に委ねる。

| 七条件 | 第 5 サイクルの結論 |
| --- | --- |
| 1 | 四つの独立反証で (6.10) は残った。二色・小さい表現次元の外でも試した |
| 2 | 再登場と複写、接触次数と複数の枝の同時実装を区別。任意の有限 Law の比較に到達 |
| 3 | 二色、三角形、撤回、編集、交換で部分証明。奇環の切り分けと符号付き行和には別々の損が残る |
| 4 | 三つの偶環の最適な損が 2 であるのに、二つの旧説はいずれも 3/2。一般の貼り合わせには (6.6) が必要 |
| 5 | 未達。X1 と、並列承認が既にできるときの修復障害に同じ下界を効かせたい |
| 6 | 全件用の料金の判定は無条件。部分処理の保証と分けて再査読が要る |
| 7 | 未達。中心は新規性で、部分の採用判断は三者で差し戻し |

[開予想] **次への引継ぎ。** 残すのは合成の試験 (6.10)、高次応答を含む実装の逆算、
全件の禁止相手を使う (6.25)。退けたのは、部門別の欄数だけ調べれば
修復障害と並列統合の両方への効果が分かるという説明である。
次は、同じ候補の中に複数の出力先があり、複数の部門で一緒に記録する場合に、
一欄に減らす費用は合成のための登録数とどう重なるかを判別する。

</details>

<details>
<summary>§7　共同記録、三つの集計先を持つ実装、条件付きの下界と検算</summary>

<a id="joint"></a>
## 7　同じ記録で、どこまで変更を安くできるか

### 7.1　三つの予測を分ける入力（検算前）

[開予想] **同じ承認でも、誰がどの組を記録するか。**
二つの部門で点を渡したとき、部門ごとにその名前を一つずつ保つ。
両部門の変更を一緒に監査する担当は、一つの点を保てばよい。
一方、同じ行列の変更でも、出力先が違うと一欄だけで直せる範囲が違う。
これまで部門の数で測っていた登録を、**任意の部門集合が同じ承認から読める範囲の組**で測る。
また、費用の高い変更を含めていた範囲を、低い費用で使い続けられる範囲へどこまで分ける必要があるかを調べる。

[開予想] **中心予想。** §6.1 の語族で、各部門の入力にさらに $K_i\ge1$ 個の出力先から選ぶ名前を
一つ加える。許可関係は群の検査だけで決まり、どの出力先でもよい。全位置と全出力先の積一様確率を $\mu$ とする。
各承認は安全な直積で、各部門の範囲 $A_i$ に現れる出力先は $d_i$ 種類以下（$1\le d_i\le K_i$）。
同じ範囲の中で群の入力と出力先に任意の相関を許す。入力とそれを含む承認の任意の同時分布を取り、
入力の周辺分布を $\nu$ とする。部門集合 $I$ が読むのは $A_I=(A_i)_{i\in I}$。
空でない $I$ に価格 $u_I\ge0$ を付ける。任意の部門集合 $P$ について
$$
  c(P)=\min\left(1,\sum_{I:\,I\cap P\ne\varnothing}u_I\right),\qquad
  F_w=\min_{\substack{B\subseteq E_w\\ |B|=k_w-2}}\sum_{ij\in B} c(\{i,j\}).
$$
次が成立すると予想する。部門集合どうしは好きなだけ重なってよい。
$$
 \boxed{\displaystyle
   D_{\rm KL}(\nu\Vert\mu)+\sum_I u_I H(A_I)
       \ \ge\ \sum_w F_w\log_2 D_w+\sum_i c(\{i\})\log_2(K_i/d_i).}           \tag{7.1}
$$
$K_i=d_i=1$ として単独の部門にだけ価格を付けると (6.10) に戻る。
全体に一つだけ価格を付ければ中央の行の種類を測る。入力を捨てる費用は、
同じ点を幾つもの監査先が読んでも一度でよい。

[開予想] **三つの説明。** §6.9 の群と極限を使い、$n$ 件の部門 $i$ 全体で
$K_i=\lceil q^{n\kappa_i}\rceil$、$d_i=\lceil q^{n\delta_i}\rceil$、$0\le\delta_i\le\kappa_i$ とする。
$\log M_I/(n\log q)$ の上限を $r_I$ とし、$M_I$ は $A_I$ の異なる値の個数である。
上限を課す $I$ だけ指定する。損の意味は §6.12 と同じ。次の三説を比較する。

1. **最大値。** 同じ記録で同時に賄えるとし、共同の予算を各構成員にそのまま与え、
   群の登録条件と出力先を区別する条件を別々に課す。損もそれぞれ単独で必要な損の最大値とする。
2. **合計。** 部門別に必要な登録費に出力先の区別を加え、共同記録には構成員の費用を全部足す。
   点を両端で渡すときも二人分を足す。
3. **同一の変更から読む組。** (7.1) を使う。辺に割り当てた点はどちらか一端でも読む集合で一回分。
   出力先の区別はその部門を読む集合で一回分。義務を一つ捨てれば、その分だけ割合を失う。

[開予想] **出力先の数を実装から測る。** 各部門の候補 $x=(g,a)$ のうち、
$g$ はその部門の全ての群入力をまとめたもので、二進表示の長さを $l$ とする。
各桁の値 $b$ は公開変更 $(t,t^2e_b)$ に現れる。別に $L$ 個の変更量 $r_j$ を公開し、
集計先には $(\sum_j r_j)e_a$ を出す。全ての変更量は独立に選べる。
実装は §6.14 と同様に公開原点上の同じ点で、他部門と相手候補を見ずに変更を合成でき、
構造層を保つ固有な射と局所手順とする。一度に一つの $r_j$ または一つの $t$ を動かす要求で
最悪の編集欄数を測る。全変数を同時に動かす実行も要求するが、そこでの編集数は制限しない。
$L>2l+K$ とし、用意する有料欄の上限を $h=dL+2l$ とする。
一欄なら同一の手順が含められる出力先は $d$ 個まで、二欄なら全てと予想する。
これにより**同じ公開関係、同じ登録上限、同じ有料欄数**で、どの変更費用を選べるかを問える。

| 判別に使う入力 | 最大値 | 合計 | 同一の変更から読む組 |
| --- | ---: | ---: | ---: |
| 四角形 $ABCD$、隣の二者ごとに共同上限 1、出力先一つ。最小の損 | 0 | 1 | $2/3$ |
| 同じ四角形、各部門の $\kappa=1/4,\delta=0$。全件を一欄で通す共同上限の最小値 | $1$ | $5/2$ | $2$ |
| 三角形 $ABC$、各部門の単独上限だけ、$\kappa=1/5,\delta=0$。全件の共通上限の最小値、二欄から一欄へ | $2/3\to 2/3$ | $2/3\to13/15$ | $2/3\to13/15$ |
| この三角形で単独上限 $4/5$、一欄で引き受ける最小の損 | 0 | $1/10$ | $1/10$ |

[開予想] 一行目が $2/3$ と無条件に決まれば前二説を退ける。次の行では同じ二つの部門が
同じ点を読み、異なる集計先を選ぶ。ここでも上下から決定を試みる。
三角形では二欄の達成と、一欄で $4/5$ が不可能という新しい下界の要否を別々に調べる。
高次の応答の式、出力先と群入力の相関、登録の重複を検査に含める。

[開予想] **未知の接続先への別の試験。** 出力先を独立の公開型として渡す方法と、
群入力と一組の公開型として渡す方法で、同じ全件の関係について中央の承認番号への交換を比べる。
三角形で $\kappa=1/3,\delta=1/6$ のとき、一欄で全件に必要な単独の共通率を、
交換なし $5/6$、型を分けた交換 1、一組の型での交換 $10/3$ と予測する。
最後の値は、同じ出力先を使う別の候補まで二案で区別する必要があれば出る。
この発想に使わなかった入力として、群によらない三値の許可表と、出力先だけを照合する二値の型、
重なった三つ以上の共同記録も試す。

<a id="repair-inspection"></a>
### 7.2　公開された変更から、記録する前の下界を読む（追加検算前）

[開予想] **どの部門にも使える試験。** 任意の非空な有限許可関係 $R\subseteq\prod_i X_i$ と
$\rho(R)>0$ の全入力分布 $\rho$ を取る。各部門には一手順で扱える非空な範囲の族 $\mathcal S_i$ がある。
これは候補のどれを一緒に実行できるかという**局所**の条件だけで決まり、どの組を承認するかには依存しない。
全単点が許され、非空な部分集合に閉じているとする。
使われない候補は除く。許される範囲で作る空でない安全な承認表の和集合を $U$ とする。

[開予想] $X_i$ の任意の読み方 $z_i=\psi_i(x_i)$ に、有限な出力集合上の正の確率 $\lambda_i$ を与える。
出力集合には実際には使わない値も入れてよい。
この読み方で一つの手順が含められる最大の質量は
$$
                 \alpha_i=\max_{S\in\mathcal S_i}\lambda_i(\psi_i(S)).
$$
さらに §6.20 と同じく、各部門が同じ $x_i$ から群の位置へ $\phi_i$ で値を入れ、
$R$ の全ての元が各語の検査を通ることを確認する。$V$ は群入力の総数である。
組での集中度を
$$
 b=\max_{g,z}\frac{V\,\rho\{x\in R:\phi(x)=g,\ \psi(x)=z\}}
                              {\prod_i\lambda_i(z_i)}
$$
と置く。分子では同じ読み方を**同時に**用いる。
局所の $\alpha_i$ と、実装を選ぶ前の $b$ によって次を予想する。
$$
 \boxed{\displaystyle
  -\log_2\rho(U)+\sum_I u_I\log_2 M_I
    \ \ge\ \sum_w F_w\log_2 D_w+\sum_i c(\{i\})\log_2(1/\alpha_i)-\log_2 b.}   \tag{7.2}
$$
この主張は一件ごとに使える。複数件では任意の扱いたい案件群を一つの $R$ としてよい。

[開予想] 対立候補は、$b$ を群だけと出力先だけで別々に測った二つの最大密度比の積で済ませる説と、
出力先の項自体を加えられないとする説である。前者は、群入力を局所の出力先としても読むときに
過大評価を生むと予測する。三角形の全件で各群元と同じ添字を別の集計先に取り、一手順に一つの集計先を課し、
各価格 $1/2$ とする。後者では §7.1 の四角形の二行目の値が第一の行の全件用の値を超えない。
これらに加えて、ある部門の各群元に許す出力先を互いに異なる集合に絞り、
同じ公開 Law のままで低い編集費を要求したときだけ下界が強くなるかを調べる。

<a id="equivalence"></a>
### 7.3　新たに証明すべきところを切り分ける

[紙上証明済み・査読通過] **三つの予想の同値性。** 次の全称命題は同値である。

- 群の入力だけで、任意の共同記録について (7.1) が成立する。
- 出力先も持たせて (7.1) が成立する。
- 任意の有限 Law と任意の局所条件で (7.2) が成立する。

とくに、出力先の数の条件を (7.1) の仮定として追加することで、難しい群の例を排除することはない。
逆に、部門ごとにしか情報量を測れない (6.10) からは、共同記録で測る場合の証明が要る。

**第一から第三へ。** まず、群入力 $G$ と出力先 $Z$ の同時分布 $P$ に関し、
基準を群入力上の一様分布 $\mu_G$ と各 $\lambda_i$ の積とする。
行の変数を $A$ とし、各行の群への射影は安全で、$A_i$ が決まれば $Z_i$ は質量 $\alpha_i$ 以下の集合に入るとする。
$Z$ を固定して第一を使う。各行の群への射影を部門ごとに読めばよく、
射影後の共同記録のエントロピーは射影前以下である。よって
$$
 \mathbb E_Z D_{\rm KL}(P_{G\mid Z}\Vert\mu_G)+\sum_I u_I H(A_I\mid Z)
                       \ge\sum_w F_w\log_2D_w.
$$
ここで $G$ と $Z$ の間の独立性は使わない。

部門の順を固定し $Z_{<i}$ をそれまでの出力先とする。
$L_i=\mathbb E D_{\rm KL}(P_{Z_i\mid Z_{<i}}\Vert\lambda_i)$、
$J_{I,i}=I(A_I;Z_i\mid Z_{<i})$ と置く。$i\in I$ なら
$$
       L_i+J_{I,i}
          =\mathbb E D_{\rm KL}(P_{Z_i\mid Z_{<i},A_I}\Vert\lambda_i)
          \ge\log_2(1/\alpha_i).
$$
最後の評価は、その集合に制限して正規化した $\lambda_i$ との相対エントロピーの非負性である。
$i$ を読む各 $I$ について、$u_I$ 以下で和が $c(\{i\})$ になるよう係数を選んで足す。
非負性から $L_i+\sum_I u_I J_{I,i}\ge c(\{i\})\log_2(1/\alpha_i)$。
$i$ を動かすと $L_i$ の和は $Z$ の相対エントロピー、$J_{I,i}$ の和は $I(A_I;Z)$ である。
先の条件付きの式に足して連鎖律を使うと、出力先の項が加わった形を得る。

$U$ で条件付けた $\rho$ から一点を引き、その点を含む一行を選ぶ。
$G=\phi(X),Z=\psi(X)$ とすると、基準の積分布との密度比はどこでも $b/\rho(U)$ 以下。
従って相対エントロピーはその対数以下で、$H(A_I)\le\log_2 M_I$。これが (7.2) である。
$U$ の確率が零なら左辺を無限大とする。

**第三から第二へ。** 群と出力先そのものを候補とし $\phi,\psi$ は各成分を読む。
$\rho$ は積一様、$\mathcal S_i$ は出力先が $d_i$ 個以下の全範囲とすれば $b=1,\alpha_i=d_i/K_i$。
すると (7.2) は (7.1) の体積による形になる。§6.3 と同様に、任意の有理な同時分布に対し
出現数をそろえた $m$ 件の行列を使う。各部門の範囲は各件の範囲の直積、
出力先は $K_i^m$ 通りのうち高々 $d_i^m$ 通り。共同記録についても
そのタプルの出現数が決まっているので種類数は $2^{mH(A_I)}$ 以下である。
$X$ の同じ型の列を全て覆える。対数を $m$ で割った極限と有理近似で第二を得る。
第二から第一へは $K_i=d_i=1$ とすればよい。

[反証済み no-go] **群と出力先を別々に測る説。** §7.2 の三角形では $G=\mathrm{SL}_2(\mathbb F_q)$、
$N=|G|$ とし、各部門の候補はその群元だけ、$\rho$ は全入力一様である。
各出力先も $N$ 個の一様確率で測る。同じ元を二回読めば二つの最大密度比はともに 1。
出力先のため一手順は単点とし、全許可組を各一行で覆う。
登録の費用は $\frac32\log_2N$、失う割合の補正は $-\log_2(1-1/N)$。
別々に測った右辺は $\frac32\log_2N+\log_2D$ となり $q=4$ でも破綻する。
同時に測ると $b=N^3$。二つの検査が同じ区別を再利用することに費用を二度課してはいけない。
同じ検査でも出力先が独立に選べる場合は $b=1$ である。

<a id="color-edit"></a>
### 7.4　一欄で直せる範囲を公開応答から計算する

[開予想] **複数の変更量と出力先。** 各部門で候補 $x$ を判別する有限個の読み方
$c:X_i\to B_c$ を与える。例えば行列の識別番号を二進で読む各桁、部品の種類、集計先を読む。
部門の添字は必要なときだけ書く。各 $c$ に対し $L_c,m_c\ge1$、公開する変更量を
$r_{c,1},\ldots,r_{c,L_c}$ とする。候補 $x$ に沿う公開応答は、全変更量に加え
$$
     y_{c,b}=\mathbf1_{b=c(x)}\,s_c^{m_c},\qquad
                 s_c=\sum_{j=1}^{L_c} r_{c,j}\quad (b\in B_c).                \tag{7.3}
$$
読み方の組が候補を分離する。同じ値を異なる読み方に用いてよく、$R$ は任意の非空な有限許可関係とする。
各許可組について (7.3) のグラフを取り、全てのグラフのスキームとしての合併を $X$ とする。
係数は任意の非零可換環。変更量は全て独立で、基準は原点とする。

[紙上証明済み・査読通過] **局所の部分定理。** 固定された手順が同じ範囲 $S$ のどの候補にも応じて
全量を同時に実現し、かつ変更量を一つだけ動かす要求では一欄で済むための最小の有料欄数は
$$
                            h(S)=\sum_c L_c\,|c(S)| .                       \tag{7.4}
$$
手順と書き込みは形式冪級数でよく定数項は 0。書き込みはどの候補かを知って選ぶ。
手順には候補を別入力として渡さない。二欄編集を許せば $\sum_c(L_c+|c(S)|)$ 欄で十分である。

**証明。** 一欄の書き込みで異なる変更量の単位方向を出すには別の欄が要る。
剰余体で微分すれば一次独立だからである。一つの $r_{c,j}$ を動かす場合でも、
同じ欄を用いれば §6.7 の逆元の一意性により書き込みが同じになる。
$b\ne b'$ での $t^{m_c}e_b,t^{m_c}e_{b'}$ は異なるので、$|c(S)|$ 欄が必要である。
逆に $(c,j,b)$ ごとに欄 $z_{c,j,b}$ を一つ用意し、$r_{c,j}$ は $b$ についての和、
$y_{c,b}$ は $j$ についての和の $m_c$ 乗で出す。
書くのは $b=c(x)$ の欄だけでよく、全量を同時に動かせる。
二欄の構成では、変更量をそのまま書く欄と、$c$ ごとに各 $b$ で一欄ずつを置く。
後者の $c(x)$ の欄に $s_c$ を書き、各欄の $m_c$ 乗を出力する。他の欄は 0 でよい。
これは編集数の上界である。変更量を二つ以上変えたときに二欄で足りるとは限らない。

[開予想] **どんな中間空間からも同じ数を読む。**
$\mathcal O_X\to\mathbf R\pi_*\mathcal O_Y$ が同型となる固有な中間空間を探す。
基準とする一つの剰余体で、公開原点上の点 $y\in Y$ ごとに
$$
        S_i(y)=\left\{x\in X_i:
                \prod_{c\text{ は }i\text{ の読み方}}\pi^*y_{c,c(x)}
                              \ne 0\ \text{in }\mathcal O_{Y,y}\right\} .    \tag{7.5}
$$
局所環での非消滅を使い、点での値を使うのではない。全部門が残る点で
§6.14 の積の検査と実行の検査を行う。すなわち、異なる部門が選んだ候補の式の積も消えず、
同じ点からそれぞれの変更を相手の選択によらず実行できる。
同じ部門の同じ範囲には同じ手順を用い、他の部門と承認は凍結する。
登録ではそのような点での直積 $\prod_i S_i(y)$ のうち包含極大なものを取り、
その $I$ 成分のタプルの種類数を数える。上限は任意の複数の $I$ に同時に課す。

[紙上証明済み・査読通過] **部分定理。** この一欄編集の設計問題は、任意の個数の共同記録で上限を保ったまま、
$R$ の全件を覆う安全な表で各行の各 $S_i$ が (7.4) の有料欄の上限を守る問題と同値である。
低費用の変更を提供する運用点だけを指定する場合には、その点だけで測った任意の達成確率の下限でも同値である。
逆向きではさらに、§6.6 の全ての撤回と差し戻しに同じ実装を使える。

**中間空間から表へ。** 全件については、許可組ごとに各 $c$ の第一の変更量だけを $t$ とし、
$X$ への形式曲線を取る。一般点の上にも点があり、その閉包は原点上の点に到達する（§4.3）。
そこでは各候補の (7.5) の積が非零である。よって全件を覆う。
禁止された組では部門間の積が全てのグラフ上で消える。
一つの部門で候補が違えばどこかの $c$ が違うからである。従って積の検査から表は安全。
(7.4) から各行の費用が出る。指定された点だけで測る場合はその点から読んだ表を使う。
同じ手順を他の候補に流用できても、範囲の組が異なるときは別の組と数える。

**表から中間空間へ。** 必要ならまだ覆われていない許可組を単点で追加し、§6.6 の $Y_D$ を使う。
各行の閉部分はその行内のグラフの合併。各 $c$ で第一の変更量を $s_c$ に替える整数の座標変換を行う。
各許可組での多項式環の直積内で、任意の単項式の係数を考える。
その単項式で $s_c$ の次数が $m_c$ 以上となる読み方だけを取り出すと、
それらの読み取り値が等しい許可組で係数は一定である。
逆にその分割の各部分の指示関数に単項式を掛けたものは、
必要な $y_{c,b}$ の積に残りの単項式を掛けて作れる。
従って §6.7 と同じく、全ての行のイデアルを同時に基底の部分集合で表せ、(6.6) が成立する。
同じ部門での読み方どうしが包含関係になくてもよい。

$Y_D$ の点で残る候補は、非零の射影座標に対応する全ての行で共通の候補ちょうど全てである。
一つでも外れていれば (7.5) の積はその行のイデアルに入る。
共通なら他部門を原点にして当該候補を動かせる。他部門でも共通の候補を選んで同時に動かせば、
積の検査と同時実行の両方を満たす。(7.4) の構成をこの点の射影座標を保って行えばよい。
非極大な範囲にも、部門とその局所範囲だけで (7.4) の手順を決める。
従って同じ範囲なら、それを含む極大な行が複数あっても手順は一つでよい。
行の座標点ではその行をそのまま回収できる。従って共同記録でも種類数は増えない。
低費用の運用点を指定する場合、追加した単点の費用は別に数え、元の各行の座標点を指定する。

<a id="slack"></a>
### 7.5　二欄の編集にも要る準備を数える（追加検算前）

[反証済み no-go] **§7.1 の有料欄の指定には不足がある。** $d=1$ のとき、
$h=L+2l$ で出力先を無制限に使えるという予測は誤りである。
実際、$p$ 個の集計先を一つの手順に含めるとき、集計先 $a$ と変更量 $j$ ごとの
要求の接ベクトルは $e_j+e_a$。これらの張る空間の次元は $L+p-1$ である。
基準の集計先に対する $L$ 本に加え、他の各先と基準との差が独立であるためで、標数によらない。
さらに $l$ 桁の各変更の接ベクトルが一次独立に加わる。そこで
$$
                        p\le h-L-l+1.                                      \tag{7.6}
$$
一欄編集を二欄に緩めてもこの階数は減らない。群入力が一種類で $l=0$、
出力先二つ、$L=3$ が $L>2l+K$ の下での最小の失敗で、実際 $3+2-1>3$。
三角形で $K$ が指数的に増える場合も $p\le l+1$ のままである。
破れたのは §7.1 の二欄の実装の予測であり、(7.1) の反例ではない。

[開予想] **追加で用意する欄を連続的に動かす。** $0\le B\le K-1$ として
$$
             L>2l+K,\qquad h=dL+2l+B .                                     \tag{7.7}
$$
一欄の判定はどの $B$ でも不変である。$d=1$ で $B+1=\lceil q^{n\beta}\rceil$ としたとき、
二欄で選べる出力先の指数がどこまで増えるかを調べる。
$\kappa=1/5$ の三角形で、全件の最小共通率を比較する。交換はここでは課さない。

| 二欄の予測 | $B=0$ | $\beta=1/10$ | $B=K-1$ |
| --- | ---: | ---: | ---: |
| 編集数を増やせば全ての出力先を扱える | $2/3$ | $2/3$ | $2/3$ |
| 一欄の各出力先の費用が二欄でも残る | $13/15$ | $13/15$ | $13/15$ |
| 使える出力先の指数は追加欄の指数で決まる | $13/15$ | $23/30$ | $2/3$ |

[開予想] 同時に、群を使わない $L=5$、集計先四つ、$l=0$ で
$h=5,6,7,8$ を試す。二欄で一手順に収まる数が $1,2,3,4$ と増え、一欄では全て 1 なら
前二説を退ける。§7.1 の二欄との費用差は $B=K-1$ で改めて試し、
一欄の全件と損の比較、出力先一つの比較は元のままとする。
同じ $h$ の下で集計先を決める情報を減らせるかを、一つの集計先を残りの差で出す構成でも確認する。

[紙上証明済み・査読通過] **導出。** 一つの集計先 $a_0$ を決める。$p$ 種類を使うときは
$L$ 個の $r_j$ と他の各集計先に一欄ずつ、合計 $L+p-1$ 欄を用意する。
他の先の欄を $v_a$ とし、そこはそのまま出力し、$a_0$ には $\sum r_j-\sum_{a\ne a_0}v_a$ を出す。
選んだ先が $a_0$ なら全ての $v_a$ を零、そうでなければ当該の一欄に $\sum r_j$ を書く。
従って (7.6) は $l=0$ なら厳密である。群入力を加えても各桁に二欄ずつ使えば、
$d=1$ で二欄編集の範囲の最大の出力先数は
$$
                   B+1\ \le\ p_{\max}\ \le\ \min(K,B+l+1).                  \tag{7.8}
$$
左は全群入力を含む範囲でも、右はその一部だけを使う範囲でも成立する。
$l=O(n\log q)$ なのでこの上下は $n\log q$ 単位の対数では一致する。
$d\ge2$ なら $L+2l+K-1\le h$ なので二欄で全出力先が使える。
一欄では (7.4) から $pL\le h<(d+1)L$、逆に $p\le d$ なら $pL+2l\le h$。
従って最初の二説を退ける。三角形での率は下の全件の下界を要する。

<details>
<summary>編集する欄数の試験。有限体での階数と、全ての書き込みの代入</summary>

[有限計算で支持された予想] 変更量は 1–8、出力先は 1–6、桁数は 0–3、標数は 2、3、5、7 で
(7.6) の階数を計算した。次に五つの剰余環の全変更量で集計先の式を検査する。
最後に表示する率は第三説の係数の算術だけである。

```python
from itertools import product
from math import ceil, log2
from fractions import Fraction as Q

def rank(rows, p):
    a = [list(x) for x in rows]
    r = 0
    for j in range(len(a[0])):
        k = next((k for k in range(r,len(a)) if a[k][j]%p),None)
        if k is None:continue
        a[k],a[r] = a[r],a[k]
        w = pow(a[r][j], -1, p)
        a[r] = [v*w%p for v in a[r]]
        for k in range(r+1,len(a)):
            a[k]=[(v-a[k][j]*t)%p for v,t in zip(a[k],a[r])]
        r+=1
    return r

def independent_tests(L, K, ell, p):
    rows=[]
    for a,j in product(range(K),range(L)):
        rows.append([int(k==j or k==L+a) for k in range(L+K+ell)])
    for j in range(ell):
        rows.append([int(k==j+L+K) for k in range(L+K+ell)])
    return rank(rows,p)

def read(z,K,m):
    L=len(z)-K+1
    t=z[:L]
    y=[(sum(t)-sum(z[L:]))%m]+list(z[L:])
    return list(t),y

cases=0
for L,K,ell,p in product(range(1,9),range(1,7),range(4),(2,3,5,7)):
    assert independent_tests(L,K,ell,p)==L+K-1+ell
    cases+=1
print("field rank checks",cases,"minimal failure",independent_tests(3,2,0,2),">",3)
for h in range(5,9):
    L=5
    cap=max(a for a in range(1,5) if independent_tests(L,a,0,2)<=h)
    assert cap==h-L+1
    direct=max(a for a in range(1,5) if L*a<=h)
    tests=0
    for m in (2,3,4,6,8):
        for t in product(range(m),repeat=L):
            for a in range(cap):
                z=list(t)+[sum(t)%m if a==b else 0 for b in range(1,cap)]
                assert len(z)<=h
                assert read(z,cap,m)==(list(t),[sum(t)%m if a==b else 0 for b in range(cap)])
                if sum(bool(x) for x in t)==1:
                    assert sum(bool(x) for x in z) in (1,2)
                tests+=1
    print("slots, one edit, two edits, checked",h,direct,cap,tests)
N=256*(256**2-1)
ell=(N-1).bit_length()
K=2
L=2*ell+K+1
assert L+2*ell+K-1<2*L
print("one matrix, tags, bits, controls, slots",N,K,ell,L,L+2*ell+K-1)
for beta in (0,Q(1,10),Q(1,5)):
    print("beta, predicted common rate",beta,Q(2,3)+Q(1,5)-beta)
```

```text
field rank checks 768 minimal failure 4 > 3
slots, one edit, two edits, checked 5 1 1 41843
slots, one edit, two edits, checked 6 1 2 83686
slots, one edit, two edits, checked 7 1 3 125529
slots, one edit, two edits, checked 8 1 4 167372
one matrix, tags, bits, controls, slots 16776960 2 24 51 100
beta, predicted common rate 0 13/15
beta, predicted common rate 1/10 23/30
beta, predicted common rate 1/5 2/3
```

</details>

<a id="choice-test"></a>
### 7.6　部品の出荷と集計先の変更を同じ申請で扱う（検算前）

[開予想] §6.19 の同じ三つの処理段で、各部門は実装した行列のほかに、
自分の利用者のどの集計先に検査データの変更を反映するかを決める。
登録した範囲内で直前に選び直してよい。毎回、基準値から出荷量一つを変え、同じ量を選択先に反映する。
候補の記録と集計量は (7.3) に従い、行列の識別番号は二次応答の 24 桁、集計先は一次応答とする。
同時に全量を動かす試験も課す。集計先は行列とは別の公開型にし、承認番号を一つ置いて
未知の接続先への交換も要求する。

| 先に決める条件 | 第一・第二・第三部門 |
| --- | --- |
| 集計先数 $K_i$ | 128、32、2 |
| 変更量と有料欄の上限 | $L_i=49+K_i,\ h_i=L_i+48+K_i-1$ 。(7.7) で $d_i=1,B_i=K_i-1$ |
| 通常の登録 | 12、10、6 ビット |
| 追加の登録 | 19、15、7 ビット |
| 共同記録 | 全部門の範囲の組が $2^{27}$ 行以内、同一料金 |
| 費用 | 予約した登録ビット数の和に、導入費と出荷ごとの最悪の編集費を足す |

[開予想] 比べるのは通常の登録で (7.8) の差を出す案、同案に自由な射影座標を一つ足す案、
追加登録で集計先ごとに集計を共用する案。導入費を順に $0,1,5$、編集一欄を 1 とする。
全件必須のとき、通常枠ではどんな手順でも一欄にできず、追加枠で可能と予測する。
出荷 $T$ 回での三費用の予測は $28+2T,29+2T,46+T$。
同額なら導入費の低い方を採る。通常枠の任意の実装で一欄の処理割合を $3/4$ 以上にできるかも別に試す。
割合は許可組一様で、残りには別料金で二欄の実行を認める。
最後に集計先を行列と対にした一つの型へ替え、同じ変更での追加枠の採否を調べる。
いずれも設計用の数値である。

<a id="joint-proofs"></a>
### 7.7　共同記録の不等式のうち無条件に使える範囲

[紙上証明済み・査読通過] **二色とその内部の重なり。** まず群だけの (7.1) を考える。
全部の語が同時に左右に塗り分けられ、正の価格の付く $I$ は片側に収まるとする。
同じ側での包含・交わり方に制限はない。このとき (7.1) が成立する。

**証明。** $v_i=\sum_{I\ni i}u_I$ として 1 で切る。各辺の価格は
$\min(1,v_i+v_j)$。§6.11 の積分で $u_i$ をこの $v_i$ に替え、初めの
$F_{g_1}(T_1)$ まではそのまま使う。ここで $g_1(S)=H(A_S)$ である。
劣加法性でこの積分は
$$
         \int_0^1 H(A_{L_t})\,dt+\int_0^1 H(A_{R_t})\,dt
$$
以下。左側の部門を $v_i$ の大きい順に並べ、その順での
$a_i=H(A_i\mid A_{\text{先行する左の部門}})$ を使う。
第一の積分は $\sum_{i\text{ は左}}v_i a_i$ である。
任意の左の集合 $I$ について $\sum_{i\in I}a_i\le H(A_I)$。
実際 $I$ の中の先行部門だけで条件付けると各項が減らない。
従って第一の積分は左の $\sum_I u_I H(A_I)$ 以下。右も同様である。
$A_i$ どうしが相関していても、各部門を単独で数えた費用に戻す必要がない。

[紙上証明済み・査読通過] **全辺に触れる監査先を混ぜてよい。** 上の条件を満たすものに限らず、
どの語のどの辺にも触れる集合 $I$ は価格を別に切り離せる。
そのような集合の価格の和を $v$ とする。$v\ge1$ なら (6.3) をこれらについて
和が 1 になるように減らした価格で足せば (7.1) を得る。
$v<1$ なら、残りの価格を $1-v$ で割って計算した $F'_w$ について
$F_w=v(k_w-2)+(1-v)F'_w$。従って残りの価格での (7.1) と (6.3) の凸結合でよい。
中央での全件の行の記録はいつでもこの扱いができる。
三部門だけなら二人以上の共同記録がこれに当たるので、残りは (6.10) そのものになる。
特に §6.24 の小さい表現次元の三部門の三角形では共同記録も無条件となる。
いずれの部分証明にも §7.3 で出力先と任意の局所条件を加えられる。

[紙上証明済み・査読通過] **四角形の隣り合う二者を全て使う場合。**
部門を $A,B,C,D$、語を $ABCD$ の任意個の繰り返しとし、語によって群が違ってよい。
辺に対応する四つの共同記録の価格をそれぞれ $1/3$ とする。
これは前の二つの規則のどちらにも入らない。
$\Lambda=\sum_w\log_2 D_w$、$L=D_{\rm KL}(\nu\Vert\mu)$ とすると、
向かい合う二組のそれぞれに (6.3) を適用して
$$
                 H(A_{AC}),\ H(A_{BD})\ge 2\Lambda-L.
$$
一方、劣モジュラ性で
$H(A_{AB})+H(A_{BC})\ge H(A_B)+H(A_{AC})$。
これと巡回させた三式の和を取り、単独の四項の和も向かい合う二組の和以上であることを使うと
$$
  2\sum_{ij\ \text{隣接}}H(A_{ij})\ \ge\
  3\big(H(A_{AC})+H(A_{BD})\big)\ \ge\ 12\Lambda-6L .
$$
従って (7.1) はこの価格でも成立する。一つの辺は四つの共同記録のうち三つで見えるので
辺価格は全て 1 である。出力先の項は各部門に $2/3$ ずつ加わる。

<a id="threshold"></a>
### 7.8　登録、修復、引き受ける割合の同時限界

[紙上証明済み・査読通過] **(7.1) を仮定した帰結。** §7.1 の極限と群、有限個の語、指定した記録先の族
$\mathcal I$ と非負の率上限 $r_I$ を取る。空の上限指定も許す。一手順の出力先数の
上限が $\log_q d_i/n\to\delta_i$、総数が $\log_q K_i/n\to\kappa_i$ であるとする。
ここでの収束は $n$、$q$ の順で、上極限・下極限がともにこの値になる意味である。
$a_i=\kappa_i-\delta_i\ge0$ と置く。(7.7) の一欄編集ではこれがそのまま使える。
二欄編集では $d_i=1$ の場合に (7.8) により $\delta_i$ を $B_i+1$ の指数に替え、
$d_i\ge2$ で全先を扱える場合に $\delta_i=\kappa_i$ とする。

伝達する辺の割合を $x_{w,e}$、出力先のために使う登録率を $y_i$ とし
$$
 \begin{aligned}
       b_I(x,y)&=\sum_{w}\sum_{e:\,e\cap I\ne\varnothing}x_{w,e}
                        +\sum_{i\in I}y_i,\\
       0\le x_{w,e}&\le1,\quad \sum_e x_{w,e}\le k_w-2,\quad 0\le y_i\le a_i,\\
       b_I(x,y)&\le r_I\qquad (I\in\mathcal I)
 \end{aligned}                                                               \tag{7.9}
$$
を条件とする。$e\cap I$ は辺の両端の所有者集合と $I$ の交わりをいう。
安価にできる割合の損の最小値は
$$
 \begin{aligned}
  E_{\rm joint}(r)
      &=\min_{(7.9)}
       \left(\sum_w(k_w-2-\sum_e x_{w,e})+\sum_i(a_i-y_i)\right)\\
      &=\max_{0\le u_I\le1,\ I\in\mathcal I}
          \left(\sum_w F_w+\sum_i c(\{i\})a_i-\sum_I u_I r_I\right).
 \end{aligned}                                                               \tag{7.10}
$$
価格が指定されない集合は 0 とする。全件を扱えるのはこの値が 0 のとき、かつそのときに限る。
部分の達成率は許可組の中の割合で測る。全件のうち扱えない組があれば、別費用の手段を加えてよい。
上限を課すのは安価な組を扱う表である。ここでは未知接続への交換は課していない。

**同じ値を異なる側から導く。** $b_I\le r_I$ だけを双対化する。
伝達を選ぶと 1 の損を免れ、その辺が見える集合の価格の合計を払う。
各語で利益の正な辺から高々 $k_w-2$ 本選べばよい。出力先の方は一単位当たり
同じ計算で、伝達に相当するものを $a_i$ まで使える。
どの価格を 1 で切っても正の利益は変わらず、$r_I\ge0$。これで線形計画の強双対性から二式は一致する。
下界は (7.2) で群と出力先をそのまま使い、$\alpha_i\le d_i/K_i$ として得る。
全許可組は群上の質量 $\prod_w(1-1/|G|)^n$ を持ち、出力先に制約はない。
§6.12 と同じく、その対数を $n\log q$ で割ると消える。
一つの最大価格で (7.1) が分かれば足りる。

**上界は無条件。** §6.12 の点を伝える構成で、各語で伝達したい $k_w-2$ 本以下の辺を件数で配分する。
各件各語で残りの必要な点を固定すれば、(6.14) により第一の和が損になる。
$I$ に見える伝達点は、両端が $I$ に入っても一つの値である。
従って $I$ が読める範囲の組の個数は、$I$ に触れる伝達辺ごとに高々 $q+1$ 倍。
全件を扱うときには §6.9 の試行番号を全員が知る費用を入れても、率では消える。

出力先については $d_i$ 個ずつ最後の余りも含めて分け、
$\min(\lceil K_i/d_i\rceil,\lceil q^{ny_i}\rceil)$ 区画を使う。
大きい方から使えば、選べる出力先の割合は $\min(1,d_i\lceil q^{ny_i}\rceil/K_i)$。
$y_i=a_i$ では全区画を使ってよく、同じ漸近率になる。
群の表の各行に区画の全組合せを掛ける。$I$ に対する追加率は $\sum_{i\in I}y_i$ 以下、
割合の損は第二の和である。これで (7.9) の全ての上限を同時に満たす。
損が 0 なら各語でちょうど $k_w-2$ 本の伝達と全ての区画を使う構成となり、
指数として損が 0 というだけの結論を全件の達成へ強められる。
(7.8) の上下の出力先数が異なるときは上界の構成には小さい方、必要性には大きい方を使う。
同じ指数だから (7.10) は変わらない。

[紙上証明済み・査読通過] **従来の制約を両方満たしていても起きる不足。**
(7.1) の下で、単独の登録上限だけなら全件の条件は (6.8) の $r_i$ を $r_i-a_i$ に置き換えたものである。
$\max(a_i,d_i(x))$ を要求する §6.9 の個別条件とは異なる。
ここで $d_i(x)$ は当該部門に接する伝達量である。
一つの許可範囲に入れられる**候補総数**だけを決めた §6.9 から、
同じ候補総数でもどの出力を一緒に届けられるかが決まった場合へ移ったためである。

実際、$d_i=1$ では、全件を扱う任意の表から別の導出もできる。
各部門で登録が最少の出力先を一つ選ぶ。全体でそれらの出力先を同時に固定しても、
全群入力の許可組を漏れなく覆う必要がある。
従って部門ごとに $M_i/K_i$ 項以下の群用の承認表が得られる。
逆に群用の表の各範囲に一つずつ出力先を付け、全ての組合せを使えばよい。
これは**有限の全件で、単独の登録上限なら整数の丸めも含めて正確**である。
共同記録ごとに別々に最小の出力先を選ぶことはできないので、
共同記録の下界と損の下界にはこの議論を使わない。

[紙上証明済み・査読通過] **同じ仕様で編集費だけを動かす。** 三角形の共通上限を $r$、
全部門で $a_i=a$ とすれば、(7.1) の下で全件に必要な最小値は $r=2/3+a$。
三辺を各 $1/3$ 伝達すれば上から達成し、単独価格を全て $1/2$ とすれば下から出る。
$r\ge a$ のとき損は $(1-3(r-a)/2)_+$。出力先を全て扱い、
各辺を $\min(1/3,(r-a)/2)$ ずつ伝達する構成で一致する。

§7.5 の入力では二欄の三つの閾値は第三説の値になる。
特に $B=K-1,\kappa=1/5,r=4/5$ とする。
二欄では $a=0$、従って **全件の独立承認、全変更の実行、撤回時の公開関数の保存は既に可能**である。
一欄では $a=1/5$。出力先を選んだ後に使える単独率 $3/5$ は一部門の条件も
既知の二部門の条件も全て満たす。ところが (7.1) の下では
**同じ公開空間の上でどの固有な中間空間を探しても**一欄に下げられる割合は
$q^{-n(1/10-o(1))}$ 以下である。上限 $13/15$ なら一欄で全件に届く。

この差は (7.4) による個別の編集費の検査だけでは出ない。
逆にも、一欄への低減を可能にする全件の閾値から $1/5$ を引けば X1 の共通率が分かる。
異なる単独上限と出力先数を使えば、各部門で引いた後の全ての率領域が分かる。
向きを逆にしても公開空間、係数環、欄上限と要求は固定したままである。

[紙上証明済み・査読通過] **出力先を付加した直積でない場合。** 各部門で群入力と出力先の組の任意の部分集合だけを
実装候補に残す。さらに複数部門にまたがる任意の追加条件を課し、
その条件の許可組を $q^{o(n)}$ 個の直積で覆えるとする。
ここで $o(n)$ は $n\log q$ を単位にした対数の二重極限が 0 という意味で使う。
全ての制約を満たす組を $R'$、変更前の一様積確率を $\mu$ とし、
$\mu(R')=q^{-o(n)}$ とする。このときも (7.1) の下で許可組一様での (7.10) の結論は変わらない。

下界は、(7.2) で各候補から群入力と出力先を読み、$\rho$ を $R'$ 上一様にすれば
$b=1/\mu(R')$ だからである。上界は全件なら、各行を局所で残った候補の集合と交わらせ、
さらに追加条件の直積の各行と交わらせればよい。
一部だけを扱うときには §6.21 と同様に、始点、比較先の所属、固定する点を無作為に選ぶ。
出力先の区画に含める名前も無作為な順で取る。固定した許可入力が選ばれる確率は、
点を固定した総本数 $j$ に対し $(q+1)^{-j}$、各語各件の $\eta_w$、
選んだ出力先の割合の積以上である。
従って許可入力の中で少なくとも同比率を扱える固定の選び方がある。
この選び方の表に先ほどの交わりを施しても、それらの入力を失わない。
各 $M_I$ の追加倍率は追加条件の行数以下で、二重極限に効かない。
同じ議論で、出力先の読み方が任意の非線形な候補識別の結果であっても、上の二条件なら扱える。

例として、各部門の群入力の全ての $l$ 桁に二つずつの異なる集計先を割り振る。
各桁について、その値が指す一方だけを許し、残りの $K-2l$ 個はいつでも許す。
$K\ge2l$ とする。どの二つの群入力も許される集計先が違う。
各入力で $K-l$ 個が残り、全許可組の割合は各部門で少なくとも半分を掛けるだけである。
$\kappa=1/5$ なら十分大きな件数でこの例が使え、
一欄と二欄の閾値は同じ $13/15$ と $2/3$ である。
一方、集計先が群元そのものである §7.3 の例では二つの検査の費用は重なる。
この違いを分けるのは、候補や出力先の個数でなく、同じ候補を読んだ組の集中度である。

[反証済み no-go] **§7.1 の共同記録の二説。** 四角形の辺ごとに共同上限が 1 なら、
各辺で $1/3$ ずつ伝達する。隣り合う二者は三辺分でちょうど 1、損は $2-4/3=2/3$。
逆は §7.7 の四価格で $2-4/3$ だから **無条件で一致**する。
各部門で測った場合は率 1 で全件を扱える一方、二人分を足して 1 以下にすれば
各辺の両端の費用を数えて全体で伝達 1 以下となる。
出力先の追加率が各 $1/4$ なら、全件のため各辺で $1/2$ を伝達して各二者で
$3/2+2/4=2$。逆には同じ価格で $\frac43 r\ge 2+\frac23$、すなわち $r\ge2$。
予測の最初の二入力で前二説をともに退ける。
出力先の項を落とすと全件で $3/2$ しか出ない。

<a id="typing"></a>
### 7.9　未知接続への交換を課すと、一欄の費用はもう一度変わる

[開予想] **二種類の公開型。** 一つの部門 $i$ は候補 $(g,a)$ を持つ。
$g$ は任意の有限型 $P_i$ の値、$a$ は $K_i$ 種類の集計先。公開関係は $g$ だけに依存し、
使われない $g$ は除く。ここでは全件を要求する。
**別型**では $g,a$ を別々の型として等号と値指定を使い、各行でもその部門の許可範囲を
二者の直積にする。**対の型**では一組を一つの型で渡すので、範囲内での相関も許す。
どちらも $M_i$ は、その部門の異なる範囲全体の数である。
別型で二つの選択肢を組にして渡す費用は組の数で測る。
部門の組 $I$ で読む場合も同様である。いずれも中央に一つの行番号の型を持ち、
各公開型の所属関係との組で元の関係を置換し、§2.1 の A1 で交換を比較する。

[紙上証明済み・査読通過] **部分定理。** 一部門で $K_i\ge2$、どの行にも全集計先は入らないとする。
二案の交換が通るなら、別型ではその部門の全ての行は集計先一つだけを含む。
対の型ではその部門の範囲はどれも **候補一つだけ** である。
$g$ の組に関する許可表には他の仮定が要らない。

**証明。** ある行が集計先 $a,b$ を含み、$c$ を含まないとする。
$c$ を底とし残りを互いに比較不能とする半束の交わりをこの部門の集計先で使い、
$g$ と他の部門では第一射影を使う。これは公開を保つ冪等演算である。
許容木では左右端の葉が異なるので交わりは変わらない。
同じ行を二度入れたとき出力の番号は冪等性から同じ行だが、集計先は $c$ となる。従って単点である。
二値なら全てを含まないだけでこの結論を得る。

対の型で、同じ行に $(p,a),(q,a)$ があり $p\ne q$ とする。
全件性により他の $b\ne a$ に対して $(q,b)$ の入る行がある。
当該部門だけで次の演算を用い、他部門は第一射影とする。
$$
       ((g,z),(h,w))\longmapsto
            \begin{cases}(g,z)&g=p,\\ (g,w)&g\ne p.\end{cases}              \tag{7.11}
$$
$g$ は第一射影なので公開を保つ。この二行に対し、第一の値を $(p,a)$ とすれば
どの許容木でも左端に沿って $(p,a)$ が返る。$(q,a)$ に替えれば全ての中間値で
第一成分が $q$ だから集計先は右端の $b$ になる。
同じ二行の出力が入る行には $a,b$ が必要で、先の結論に反する。
別型では、どの $g$ が来たかで集計先の演算を切り替える (7.11) を使えない。
この差は二候補、二集計先、一部門で初めて現れる。

[紙上証明済み・査読通過] **この下界に届く領域。** §6.8 の語族で、各部門に $K_i\ge2$、
一欄編集で全ての $d_i<K_i$、(7.7) を用いる。
一つの部門で全 $n$ 件の群入力の組を $g$ とする。
一件でその部門が受け持つ位置数を $l_i'$ とし、群と極限は §6.9 と同じとする。
比較するのは全件の表の**全行**で安価な手順を約束する場合である。
登録する行そのものを未知接続先にも用い、共同記録には実際の全行を含める。
包含される余分な行で交換を通す可能性があるため、ここでは先にそれを除かない。

| 要件 | 全件に必要十分な登録上限の形 | 根拠 |
| --- | --- | --- |
| 一欄、交換なし | (7.9) の全件、$y_i=\kappa_i-\delta_i$ | (7.1) の下で一致 |
| 一欄、別型で交換 | (7.9) の全件、$y_i=\kappa_i$ | (7.1) の下で一致 |
| 一欄、対の型で交換 | 全 $I$ で $r_I\ge\sum_{i\in I}(3l_i'+\kappa_i)$ | 無条件 |
| 二欄、全集計先を同じ範囲に入れられる (7.7) でどちらの交換も可 | (7.9) の全件、$y_i=0$ | (7.1) の下で一致 |

一行目は §7.8、二行目の必要性は先の部分定理によって $d_i$ を 1 にした §7.8。
十分性では各語各件の表を直積にし、各部門の集計先も単点ごとに全ての組を付ける。
§6.8 で語ごとの選択、集計先ごとには元の公開演算そのものを行番号の各成分に施せば延長できる。
上の構成を用いるときは、群の各語に対する行の直積を保つ。任意の被覆でこの交換ができるとは限らない。
三行目は各部門の値も指定した単点の表に限られる。任意の公開演算を全候補の組にも使えば延びる。
$I$ の値の組の個数は全入力でのその数以下であり、
許可割合 $\prod_w(1-1/N)^n$ を掛けた数以上である。各固定射影の繊維は全入力では同じ大きさだからである。
従って率は表示どおりである。

最後の行の必要性は制限を外せば従う。十分性では群の各語の表の直積を用い、
各範囲に全集計先を許す。別型では直ちに延長できる。
対の型では、任意の案数での公開演算の $g$ 成分が集計先の入力に依存しないことを確認する必要がある。
集計先の入力列を部門ごとに固定して、誘導される $g$ の演算を考える。
ある部門に同じ $g$ ばかりを入れれば、その $g$ が返る。実際、他部門を対の型で定数列とし、
$g$ に許される相手の全てを試せばよい。違う $g'$ が返れば、違いがある語の禁止相手で
$g$ だけを許すものを選べる（§6.8）。この検査中に他部門の集計先を替えても当該部門の出力は変わらない。
従って固定された各集計先列で冪等であり、群の関係を保つので §6.8 の語ごとの射影である。
一部門の集計先列だけを動かしても、どの語にも別の所有者がおり、その演算が不変なので
射影番号を変えられない。一部門ずつ替えれば全ての集計先列で同じ番号になる。
よって行番号にもこの射影を使える。

[紙上証明済み・査読通過] とくに §7.1 の $\kappa=1/3,\delta=1/6$ の三角形で
(7.1) を仮定した一欄の最小の共通率は順に $2/3+1/6=5/6,\ 2/3+1/3=1,\ 3+1/3=10/3$。
最後の値に予想は要らない。
二案での失敗に関する部分定理は、**どんな接続先を仮定するかによって、同じ一欄の修復が消える**
ことを示す。最初の二つの値を与えるために、全ての許可関係で二案が十分とは仮定していない。

<a id="choice"></a>
### 7.10　同じ公開機能でどちらの設計を買うか

[紙上証明済み・査読通過] **§7.6 の結果。** 全件必須なら、18 回までは通常枠で二欄を使い、
19 回目から追加枠で一欄に下げる。これは (7.1) を待たずに決められる。
許可組の $3/4$ だけでも通常枠で一欄にする案を、登録数から一律に落とすところで (7.1) を使う。

| 同じ変更を受ける設計 | 通常 | 通常と自由な印 | 追加と集計の共用 |
| --- | ---: | ---: | ---: |
| 予約ビット | 28 | 28 | 41 |
| 導入費 | 0 | 1 | 5 |
| 集計先全体での一次の横断数の最大値 | 2 | 2 | 1 |
| 出荷一回で実際に編集する最大欄数 | 2 | 2 | 1 |
| $T=18$ の総費用 | 64 | 65 | 64 |
| $T=19$ の総費用 | 66 | 67 | 65 |

**確認手順。** §6.19 の三始点の表で、第一部門の範囲は伝達点と添字だけ、
第二は始点と伝達点だけ、第三は始点と添字だけで決まる。
従って高々 $(257\cdot11,3\cdot257,3\cdot11)=(2827,771,33)$ 種類で通常枠に収まる。
通常枠では各部門の範囲に全集計先を入れ、追加枠では一つずつ入れて全組を使う。
追加枠でも $8481\cdot128\cdot32\cdot2=69\,476\,352$ 行以下。
どちらも別型の交換を通る。各回に中央は行を一度決める。
各部門が確認するのは自分の所属式、集計先と有料欄の割当て、承認版の一致だけでよい。
表を越えて候補を替えるときには再承認する。
二次の応答を出すための 48 欄を確保した上で、
通常は §7.5 の集計先一つを差から出す構成、追加では許された一つの先に自動で和を送る構成にする。

**欄の比較。** 通常の構成で基準以外の集計先に正の単位変更を送るには、
$r_j$ と当該の $v_a$ がともに必要である。この二出力を個別に読む双対元が両欄を強制し、
二欄で足りる。基準の先では一欄。追加枠では同じ要求が一つの列として現れ、一次の横断数も一つである。
選んだ集計先を固定したときの変更可能な方向の像は三案で等しい。
一つの承認で選び直せる集計先は追加枠では狭まるので、初回の中央での選択にその名前も必要になる。
自由な印は §4.4 の $\mathbb P^1$ を掛ける。$\Delta E=0$、相対接次元は一つ増え、費用の横断数は変わらない。
追加枠で変えるのは登録する範囲と有料列である。承認ごとに全ての許可された変更を同じ点から実行でき、
(7.3) のグラフの合併と構造層を保つことは §7.4 が保証する。

**通常枠で別の一欄実装を探し直した場合。** $h_i<2L_i$ なのでどの組立てでも集計先は一範囲一つ。
§7.8 の最少登録の集計先を同時に固定すると、全部門で高々 32 範囲ずつの群の全件表が出る。
これは (6.25) に反する。このため通常枠での最悪二欄は、提案した方式の中だけの最適値にとどまらない。
$28+2T,29+2T,46+T$ の料金比較そのものは §7.6 の三案に対する結論である。
対の型にすると、§7.9 により一欄の各行は単点となり、追加枠のビット数も行数も足りない。
同じ三案で全件に使える最安のものは通常のままになる。

[紙上証明済み・査読通過] **救済を使う場合の条件付き上限と無条件の構成。** 通常枠を一欄で扱える行だけに課し、
残りを別料金とする。各部門の単独価格 $1/2$ を使えば、(7.2) により
$$
 \theta\le
 \frac{1}{255(1-1/N)}\sqrt{\frac{2^{12+10+6}}{128\cdot32\cdot2}}<0.71 .
$$
これは $3/4$ の要件を満たす設計を探す前に出せる条件付きの上限である。
全件の議論のように、各部門で登録が最少の集計先に限っても、それらの組に処理を約束したとはいえない。
下からは、§6.19 の始点を一つとし、比較する二点を 128 点と残り 129 点の側に分け、
伝達点は 32 点だけを使う。各集計先を単点にして全て付ける。
§6.12 の一様性で $\theta=32\cdot128\cdot129/(257^3(1-1/N))>0.03$。
従って少なくとも 3％ でよい条件ならこの構成がある。
全件の救済には通常の表と、この 32 行それぞれに全集計先を付けた行を加える。
別型での交換では、行の入力が全て同じときはそのまま、他の場合は群の射影で選んだ行に対応する
全集計先の行を返せば、どの集計先演算も使える。行数は全体でも上限内である。

[開予想] 型検査、結合試験、有限の表のモデル検査で、与えた設計の所属や出力を調べられる。
予算内の**全ての**固有な実装にかかる下界は、公開応答から得た (7.4) と
(6.25) または (7.2) から出る。実際の製品への適用では、候補を網羅したか、
指示されなかった変更をコードが行わないかを別途確かめる必要がある。
集計先を未課金の入力として演算中に切り替えたり、変更後に中央で自動補正したりする方式には
この欄数の比較を適用できない。料金には通常時の通信時間や緊急時の救済費用を含めていない。

<details>
<summary>三案の費用、共同記録の上界と下界、出力先の違いを固定する有限検算</summary>

[有限計算で支持された予想] §6.19 の三始点の試験と独立に、予約数、行数、整数値 $-3,1$ の
各一箇所の変更、達成した割合を検査する。各価格の計算では (7.9) の実行案と
(7.10) の双対の値を有理数で突き合わせた。予想を要する下界の箇所では
線形計画の値の一致を確認したものである。

```python
from fractions import Fraction as F
from itertools import product
from math import prod

N=256*(256**2-1)
tags=(128,32,2)
bits=(12,10,6)
extra=(19,15,7)
rowcount=3*257*11
group=(257*11,3*257,3*11)
assert all(n<=2**b and n*k<=2**e and 2**b==32*k
           for n,k,b,e in zip(group,tags,bits,extra))
assert rowcount*prod(tags)<=2**27 < N*N*(N-1)*prod(tags)
assert 64**2*32<23**2*255 and 2**23<N
ratio=F(32*128*129*N,257**3*(N-1))
cap2=F(32**3*N**2,255**2*(N-1)**2)
assert F(3,100)<ratio and ratio**2<cap2<F(71,100)**2
assert 32*prod(tags)+rowcount+32<=2**27
print("ranges, rows",group,rowcount,rowcount*prod(tags))
print("one-edit fraction, achieved and conditional upper",float(ratio), float(cap2)**.5)
for k in tags:
    L=49+k
    h=L+48+k-1
    assert L+48<=h<2*L
    n=0
    for a,j,t in product(range(k),range(L),(-3,1)):
        r=[0]*L
        r[j]=t
        v=[t*int(b==a) for b in range(1,k)]
        out=[sum(r)-sum(v)]+v
        assert out==[t*int(a==b) for b in range(k)]
        assert sum(x!=0 for x in r+v)==1+(a!=0)
        total=sum(r)
        one=[total*int(b==a) for b in range(k)]
        assert one==out and sum(x!=0 for x in r)==1
        n+=1
    print("targets, controls, slots, edits",k,L,h,n)
for T in (1,17,18,19,20):
    cost=[sum(bits)+2*T, sum(bits)+1+2*T, sum(extra)+5+T]
    print("releases, cost, choice",T,cost,min(range(3),key=cost.__getitem__)+1)

def cycle(s):
    return [set((s[i],s[(i+1)%len(s)])) for i in range(len(s))]
def certify(s,record,x,y,a,r,u):
    e=cycle(s)
    visits=[[int(bool(I & edge)) for edge in e] for I in record]
    assert sum(x)<=len(e)-2 and all(0<=v<=1 for v in x) and 0<=y<=a
    assert all(sum(count*v for count,v in zip(row,x))+len(I)*y<=r
               for I,row in zip(record,visits))
    primal=len(e)-2-sum(x)+len(s)*(a-y)
    edge_prices=[min(1,u*sum(col)) for col in zip(*visits)]
    tag_prices=[min(1,u*sum(i in I for I in record)) for i in s]
    dual=sum(sorted(edge_prices)[:-2])+a*sum(tag_prices)-len(record)*u*r
    assert primal==dual
    print("upper / lower via price",s,a,r,primal,dual)
C4=cycle("ABCD")
T=[set(i) for i in "ABC"]
certify("ABCD",C4,[F(1,3)]*4,0,0,1,F(1,3))
certify("ABCD",C4,[F(1,2)]*4,F(1,4),F(1,4),2,F(1,3))
certify("ABC",T,[F(3,10)]*3,F(1,5),F(1,5),F(4,5),F(1,2))
for a in (0,F(1,5),F(1,10),F(1,6),F(1,3)):
    certify("ABC",T,[F(1,3)]*3,a,a,F(2,3)+a,F(1,2))

# Each allowed tag set omits one name from each pair of bit positions.
for N in (3,5,16,60,97):
    l=(N-1).bit_length()
    K=3*l
    good=[frozenset(range(K))-{2*j+((g>>j)&1) for j in range(l)} for g in range(N)]
    assert len(set(good))==N and all(len(S)==K-l for S in good)
    print("different group inputs, labels, allowed per input",N,K,K-l)
```

```text
ranges, rows (2827, 771, 33) 8481 69476352
one-edit fraction, achieved and conditional upper 0.031127935232062594 0.709879791268685
targets, controls, slots, edits 128 177 352 45312
targets, controls, slots, edits 32 81 160 5184
targets, controls, slots, edits 2 51 100 204
releases, cost, choice 1 [30, 31, 47] 1
releases, cost, choice 17 [62, 63, 63] 1
releases, cost, choice 18 [64, 65, 64] 1
releases, cost, choice 19 [66, 67, 65] 3
releases, cost, choice 20 [68, 69, 66] 3
upper / lower via price ABCD 0 1 2/3 2/3
upper / lower via price ABCD 1/4 2 0 0
upper / lower via price ABC 1/5 4/5 1/10 1/10
upper / lower via price ABC 0 2/3 0 0
upper / lower via price ABC 1/5 13/15 0 0
upper / lower via price ABC 1/10 23/30 0 0
upper / lower via price ABC 1/6 5/6 0 0
upper / lower via price ABC 1/3 1 0 0
different group inputs, labels, allowed per input 3 6 4
different group inputs, labels, allowed per input 5 9 6
different group inputs, labels, allowed per input 16 12 8
different group inputs, labels, allowed per input 60 18 12
different group inputs, labels, allowed per input 97 21 14
```

</details>

<a id="walls"></a>
### 7.11　どの情報を残せば証明できるか（追加検算前）

[開予想] **共同記録から一つずつ剥がす方法。**
第一の試みでは §6.11 の方法をできるだけ強め、同じ側の任意の重複、
全ての部門集合に対する (6.3)、単独記録に対する全価格の (6.10) と、
記録の全エントロピー不等式から (7.1) を出したい。
六角形を $ABCDEF$ とし、三つの向かい合う対 $AD,BE,CF$ だけに各 $1/2$ を付ける。
各対の二変数は同じ値で、三つの値は互いに独立とした形式的なエントロピー表を使う。
$\log D$ 単位で各値の情報量を 2、偏りを 0 とする。
この入力では第一の方法は目標 4 に対して 3 までしか出ないと予測する。
別に、部門を一つの分割でまとめる方法でも届かない価格があるかを調べる。

[開予想] **分布を条件付きにして各記録の利得を足す方法。**
第二は (7.1) で $H(A_I)$ を $I(X;A_I)$ に下げ、台の密度だけから直接示す方法。
独立反証で出た、交代群の三角形で毎回異なる始点と二つの部分集合を使う分布を調べる。
$A_{64}$、部分集合の大きさ 8 ずつ、単独の価格 $1/2$ ずつなら、
相互情報量の案は失敗し、元のエントロピーの案は通ると予測する。
加えて、中央で一つの承認を無作為に選ぶことをやめた場合に第二の方法の反例が残るかを試す。

<a id="decorated"></a>
### 7.12　安価な手順と救済を同じ表に入れたときの交換（追加検算前）

[開予想] §7.9 はどの行でも集計先が限られるとした。この制限を外す。
各部門で別型と対の型も個別に選んでよい。群の値を束ねるのは §6.8 の語族とする。
各語と各部門の集計先を別々の因子と呼ぶ。つまり一つの語の位置は、
担当者が違っても組替えの際には一緒に動く。

[開予想] 予測する必要十分条件は次の三つの同時成立である。

1. 各行が各因子への射影の直積である。
2. 因子ごとに行の射影のうち包含極大なものを取る。その全ての組合せが元の表に現れる。
3. 各行各部門で、別型なら集計先は単点または全体。対の型なら範囲は候補一つ、
   または集計先を全て許す範囲である。

これら、二案での交換、全案数での交換が同値と予想する。
対立説は、包含極大な行だけで交換が決まる説と、1、3 の行ごとの検査だけで決まる説である。
隠す型は中央の一つだけである。

| 三元の不等式 $x\ne y$（二位置の群の検査で実現）、第一部門だけ集計先二つ | 極大行だけ | 1 と 3 だけ | 三条件 |
| --- | --- | --- | --- |
| $y$ ごとに残りの $x$ と全集計先を許す三行。さらに $y=0$ で集計先一つに絞った行を足す。対の型 | 交換可 | 不可 | 不可 |
| 同じ四行、別型 | 可 | 可 | 可 |
| 許可された全候補を単点で入れ、$(x,y)=(1,0)$ にだけ全集計先の一行も入れる。別型 | 未決 | 可 | 不可 |

[開予想] 最初の入力で一行の有無によって交換が分かれ、最後の入力でも落ちれば前二説を退ける。
さらに同じ一語で $K=3$ の場合、二語をまとめる場合、集計先が部門ごとに違う場合にも
二案の交換の失敗がどこで決まるかを試す。

[開予想] この判別に合わせて、§7.9 で**部門ごとに別の型を使う**ときの
単独の登録上限も調べる。三角形で $\kappa=1/3,\delta=1/6$ のまま第一部門だけを対の型とする。
上限を $(10/3,5/6,5/6)$ とすれば一欄での全件と交換が通り、
第一部門をさらに増やしても残りをそれぞれ $4/5$ に下げると通らないと予測する。
残る二者の必要条件なら (7.1) 全体を使わずに決まるかを試す。

<a id="cutoff"></a>
### 7.13　集計先を含む全件被覆での二案打切り

[紙上証明済み・査読通過] **部分定理。** §7.9 と同じく、公開関係の全許可組を覆う表を取る。
各部門には少なくとも一つの位置があるものとし、群への仮定は §6.8 のものとする。
一件で幾つの語が重なっても、救済の行がいくらあってもよい。承認は空でない直積に限る。
このとき §7.12 の三条件、二案の交換、全案数の交換は同値である。

**必要性。** 因子ごとに第一案か第二案を採る操作は、別型にも対の型にも許される。
許容木で不変である。§3.3 で各列を各因子に置き換える。
ある語を持たない部門ではその因子を一値とすればよい。これで条件 1 と 2 を得る。
対の型に対し、独立反証から得た次の二項演算を使う。
部門を一つ、集計先 $b$ を任意に選び
$$
       (g,a)*(g',a')=
       \begin{cases}
        (g,a)& (g,a)=(g',a'),\\
        (g,b)& (g,a)\ne(g',a')
       \end{cases}                                                         \tag{7.12}
$$
とする。他部門を第一射影とすると公開を保つ。異なる二入力をともに含む木では、
どこかで初めて両者が出会い、以後集計先は $b$ のままである。
第一成分は左端の値である。従って許容木でこの演算は不変。
同じ行に異なる二入力があれば、その行の各 $g$ に対し、当該の値を第一に、
他方を異なる値として二入力を取る。番号の冪等性により元の行に $(g,b)$ がなければならない。
$b$ は任意なので条件 3 が出た。別型では集計先だけで異なる二値を $b$ に送れば同じことがいえる。
この論証では別の行に全集計先を許しても逃れられない。

**十分性。** 任意案数の公開保存演算を取る。§7.9 の最後の議論で $g$ は語ごとの共通射影である。
同じ番号の行だけが入力なら、その行を返す。条件 1 で語の成分は入る。
集計先については全て許されるか、別型の同じ集計先の入力、または対の型の同じ候補の入力なので、
条件 3 と冪等性により同じ行に収まる。

異なる行があるときは、語ごとに射影元の行の当該因子を含む極大な射影を選ぶ。
各集計先の型で、表全体に全集計先を使う行が一つでもあれば、その因子では全体を選ぶ。
表全体にそのような行がなければ、条件 3 で別型なら全入力の集計先が行番号から分かり、
対の型なら全入力の候補自体が行番号から分かる。
従って公開演算の出す集計先が分かり、その単点を選べる。
全件性により各単点がこの場合の極大な射影の一つである。
条件 2 により選んだ組が表に存在する。一つを番号の出力とすれば、全所属関係を保つ。
こうして二案である許容木を使って延長できるという前提から、
全案数で与えられた演算をそのまま延長できるという結論まで得た。

[反証済み no-go] **§7.12 の予測。** 第一の入力の追加行は対の型で (7.12) に反する。
追加前後で極大な行は同じである。別型なら三条件が成立する。
第三の入力では、どの行も 1、3 を通るが、全集計先を他の許可対に付けた行がないので 2 を落とす。
これで両対立説を退ける。語の射影だけを保ったまま行を足した結果、未知接続で許される操作が変わった。
§7.10 で救済に 32 行の対応する全集計先を別に用意した理由もここにある。

[紙上証明済み・査読通過] **部門ごとの型の選択が率に及ぼす効果。**
一欄の編集、§7.7–7.9 の語と極限、単独の登録上限だけとする。
$T$ は $d_i<K_i$ で対の型を渡す部門の集合、$S$ は $d_i<K_i$ で別型を渡す集合とする。
区分は極限の間固定する。$T$ の各部門は $r_i\ge 3l_i'+\kappa_i$。
残りは (6.8) の $x$ を使って
$$
       r_i\ge\sum_{w,e\ni i}x_{w,e}+\mathbf1_{i\in S}\kappa_i
                      \qquad (i\notin T)                                   \tag{7.13}
$$
が同時に成り立つことが、(7.1) の下で必要十分である。
$T$ 以外の部門どうしを結ぶ辺が二色に塗り分けられるなら無条件である。

実際、$T$ の単点の必要性は §7.9。残りについては集計先の上限を $S$ だけで 1 とし、
$T$ の価格を 0 とした全件の下界を適用する。部門別の単独価格は任意の方向を十分小さく縮められるから、
全ての辺の切り詰めを外し、§6.9 の分離を残りの部門の座標だけに適用できる。
二色の主張は §6.11 の正の重みの部門だけに対する証明である。
逆は全件用の語ごとの構成で、$T$ では各語での自分の許可範囲を単点に分け、
集計先は $S\cup T$ で一つずつに分け、それ以外では全体を使う。
分割の全ての組を残しても、$T$ の外で群の登録数は増えない。
語と集計先の表の直積なので三条件を満たす。
各部門で残す集計先の数から §7.5 の一欄の手順も作れる。

[紙上証明済み・査読通過] §7.12 最後の三角形では第一部門を $T$ とすると、他の二者の間には一辺しか残らない。
他の二者で群に使える率の和は少なくとも 1。各 $5/6$ なら $1/3$ を引いた残りが $1/2$ ずつで、
第一部門に接する二辺を半分ずつ使えばよい。各 $4/5$ なら和は $14/15$ で足りない。
三者全て別型のときは奇環の下界が要るが、一つの型を替えた後の二者の判定は無条件である。

<a id="pair-tests"></a>
### 7.14　全部の二人組を一度に監査する必要があるか（追加検算前）

[有限計算で支持された予想] §7.11 の第一の方法に対し、独立反証から五部門で
**十通りの二人組全てに $1/7$** の価格を付けるときだけ最強となる表が出た。
ここで最強とは、群だけの入力で (7.2) を恒等の検査で使い、
右辺から登録の費用を引いた値を最大にすることである。

[開予想] この現象が一般にどこまで及ぶかを判別する。部門数を $m\ge4$ とすると、
一つの分割の部分または入れ子で交差しないものだけでよい説、交差は必要だが高々 $m$ 組でよい説、
全ての $\binom m2$ 組が必要な場合がありこれが最良の上限である説を比べる。
出力先は一つとし、価格のない集合は数えない。
$m$ が奇数なら各部門対に一本、偶数なら各対に二本の辺を置き、
全辺を一度ずつ通る巡回から独立反証の例を作り直す。
同一部門の全ての伝達点が 0 の場合だけその範囲を三つに分ける。
さらに全ての辺に共通の別の点を一つ使う行を加える。

[開予想] 判別するのは $m=4,5,6$、さらに $m=9,12$ で、価格を付ける組数の最小値が
$6,10,15,36,66$、各価格が $1/(2m-3)$ になるとの予測である。
三つのうち第一、第二を退けるには、少なくとも一例で全ての組が必要であることを示す。
五部門の元の例で起こる $\log M_I$ の劣モジュラ性は、別に調べる。

<a id="all-pairs"></a>
### 7.15　同時に価格を付ける集合の数は二人組の総数まで必要になる

[紙上証明済み・査読通過] **部分定理。** 出力先は一つとし、固定した表について
$$
       W=\max_{u_I\ge0}\left(\sum_w F_w\log_2D_w-\sum_I u_I\log_2M_I\right)  \tag{7.14}
$$
を考える。$m$ 部門のとき、正の価格を高々 $\binom m2$ 個用いればよい。
$m\ge4$ なら、全ての二人組に $1/(2m-3)$ を付け、他を 0 としたものだけが
最大になる安全な表がある。これは検査の右辺の最適化についての定理で、
(7.1) の成立は仮定しない。

**上限。** 価格を 1 で切っても各辺の価格は変わらず費用は増えないので、最大値が存在する。
各部門対 $e$ に対して $t_e=\sum_{I:I\cap e\ne\varnothing}u_I$ を固定すれば、
残りは非負変数についての線形費用の最小化である。
正の価格の列が一次従属なら、その従属方向に微小に両側へ動けるので最適点では費用の変化は 0。
少なくとも一列を 0 にできる。従って等式の数まで減らせる。

**下限を達成する表。** $r$ は $m$ が奇数のとき 1、偶数のとき 2。
各部門対を $r$ 本で結んだ多重グラフは全ての頂点が偶数次数で連結である。
全ての辺を一度ずつ通る巡回を $v_0,\ldots,v_p=v_0$ と書き、$p=r\binom m2$。
$v_0$ と異なる部門 $b$ を選び、語を $b,v_0,\ldots,v_p$ とする。
大きい整数 $z$ を使って $N=4z+8$、群は $N$ 点の交代群。
§6.24 と同じ基本可換二群で $D\ge N/2-1$、置換表現から $D\le N-1$ である。

点を右から作用させる記法 $xg$ を使う。$N$ 点の半分からなる固定の集合 $H$ を取る。
巡回の各辺に点を一つ指定し、順に $x_1,\ldots,x_p$ とする。
語の各位置に独立に次の制限を課す。

| 位置 | その位置の群元 $g$ の許可条件 |
| --- | --- |
| $b$ | $0g\in H$ |
| $v_0$ | $x_1g^{-1}\notin H$ |
| $v_j$、$0<j<p$ | $x_jg=x_{j+1}$ |
| $v_p$ | $x_pg=0$ |

積が単位元なら、0 から末尾を逆にたどると最初の二条件が矛盾する。
またこの逆順で全ての指定点が一意に定まるので、異なる指定は交わらない。
一指定の確率は二つの半分と $p$ 個の指定から $1/(4N^p)$。
各部門の範囲から、それに触れる全ての指定点も一意に読める。
交代群は相異なる二点の順序対に推移的なので、ある一点の像を固定しても
別の一点の像は一つに定まらず、半分への所属条件を課す点を替えても異なる範囲になるからである。
同じ部門の異なる位置は独立である。

指定点を全て $0,\ldots,z-1$ から自由に選んだ $z^p$ 行と、全てを $z$ とした一行を使う。
自分に触れる指定点が全て 0 の部門はその範囲を空でない三部分に分割する。
同じ範囲には同じ分割を使い、分割の全ての組を採る。元の範囲の大きさは部門ごとに一定で、
十分大きく、分割片は分割しなかったどの範囲よりも小さい。
従って $s$ 部門に触れる指定点の個数を $h_s$ とすれば、空でない $s$ 部門の登録数は
$$
 h_s=p-r\binom{m-s}2,\qquad
 M_s=1+\sum_{j=0}^s\binom sj2^j z^{h_s-h_j}.                                \tag{7.15}
$$
各部門について $1+2\mathbf1_{\text{自分に触れる点が全て 0}}$ を掛けて展開すると、
$j$ 部門の条件を課すごとに $h_j$ 個の指定点を 0 に固定するからである。

**二人組だけが効く理由。** $m$ を固定して $z$ を大きくすると
$$
     M_s/z^{h_s}=1+(2s+\mathbf1_{s=1})z^{-h_1}+o(z^{-h_1}).
$$
従って $(\log_2 M_s)/h_s$ は $s=2$ でのみ最小になる。
最初の補正の係数は共通因子を除き $s=1$ で $3/(r(m-1))$、
$s\ge2$ なら $4/(r(2m-s-1))$ で、$m\ge4$ なら後者の $s=2$ が最小だからである。
$\beta=(\log_2 M_2)/h_2$ とすれば $\log_2 z\le\beta<\log_2 D$。

$F$ の計算では $b$ を挟む二辺を外した $p$ 辺を使って上から押さえる。
$\ell=\log_2 D$ として、各辺で
$$
      \ell\min(1,t_e)\le \ell-\beta+\beta t_e
$$
は $t_e=1$ のときだけ等号。巡回の辺で重複を含めて足すと、
$\beta\sum_e t_e=\beta\sum_I u_Ih_{|I|}\le\sum_I u_I\log_2M_I$。
従って $W\le p(\ell-\beta)$。等号には正の価格は二人組だけで、各対で $t_e=1$ が必要となる。
$s_i=\sum_{j\ne i}u_{\{i,j\}}$ と置くと
$$
  s_i+s_j-u_{\{i,j\}}=1,\qquad (m-3)s_i+\sum_j s_j=m-1 .
$$
全ての $s_i$ が等しく、全ての価格は $1/(2m-3)$ に決まる。
これなら余分の二辺を含めて価格 1 なので実際に等号となる。
この表での (7.2) 自体は $D<N$ と $\beta\ge\log_2 z$ から
$2^W\mu(U)\le(1+z^{-p})/4$ と確かめられる。

[反証済み no-go] 交差しない価格で足りる説と高々 $m$ 組で足りる説はともに破れる。
**一つの分割を決め、各部分に一つずつ価格を付ける方法**に限ると、最強の検査を得られない。
この方法で一部の価格について証明できることや、複数の検査と別の不等式を組み合わせる方法は否定しない。

[紙上証明済み・査読通過] **元の五部門の例。** $A_8$、$z=2$、$r=1$ とし、三分割の代わりに二つの等しい部分に分ける。
各部門に二値の出力先を付け、両方を許し、分割のときだけその値を一つに絞ってよい。
二部門以上が分かれるときだけ、分けた各部門の値の和が偶数となる行を残す。
部門の置換に関して指定点と分割番号の表は対称である。
直接数えると $M_1,\ldots,M_5=18,146,616,1274,1315$、$4N^{10}\mu(U)=1999/2$ である。
$M_0=1$ として $M_s^2>M_{s-1}M_{s+1}$（$1\le s<5$）なので、
$\log M_I$ は包含関係にない全ての組で厳密な劣モジュラ性を持つ。
それでも $146^{h_s}\le M_s^7$ の等号は $s=2$ だけ、$146<3^7\le D^7$ だから
同じ証明で十組全てが必要になる。この例で出力先は $K_i=d_i=2$ なので追加価格は 0 である。

<details>
<summary>多重グラフから語を作り、最適価格の一意性に使う整数不等式と射影の個数を調べる</summary>

[有限計算で支持された予想] 五つの部門数を $z=16$ で、さらに四・五部門を $z=2$ で調べた。
後二つは全指定と全分割を走査して (7.15) と照合する。偶数条件のある例は §7.18 の別の検算による。

```python
from itertools import combinations, product
from collections import Counter
from math import comb
from fractions import Fraction as Q

def walk(m,r):
    e=Counter({(i,j):r for i,j in combinations(range(m),2)})
    path,stack=[],[0]
    while stack:
        i=stack[-1]
        for j in range(m):
            key=tuple(sorted((i,j)))
            if e[key]>0:
                e[key]-=1
                stack.append(j)
                break
        else:
            path.append(stack.pop())
    assert path[0]==path[-1]==0
    used=Counter(tuple(sorted((i,j))) for i,j in zip(path,path[1:]))
    assert len(used)==comb(m,2) and set(used.values())=={r}
    return [1]+path

def check(m,r,z):
    w=walk(m,r)
    p=r*comb(m,2)
    h=[p-r*comb(m-j,2) for j in range(m+1)]
    M=[1]+[1+sum(comb(j,i)*2**i*z**(h[j]-h[i]) for i in range(j+1))
           for j in range(1,m+1)]
    N=4*z+8
    assert (N//2-1)**h[2]>M[2]
    assert all(M[i]**h[2]>M[2]**h[i] for i in range(1,m+1) if i!=2)
    # Every price variable represents a pair. Check exact equal raw loads.
    cycles=list(zip(w,w[1:]+w[:1]))
    assert all(sum(bool(set(e)&set(t)) for t in combinations(range(m),2))==2*m-3
               for e in cycles)
    print("offices, length, pairs, price, max digits",m,len(w),comb(m,2),
          Q(1,2*m-3),len(str(M[-1])))
    return M

def direct(m,r,z):
    es=list(combinations(range(m),2))*r
    projections=[set() for _ in range(1<<m)]
    for vals in (range(z),(z,)):
        for x in product(vals,repeat=len(es)):
            tags=[tuple(v for v,e in zip(x,es) if i in e) for i in range(m)]
            for y in product(*(range(3 if not any(t) else 1) for t in tags)):
                row=tuple(zip(tags,y))
                for mask in range(1,1<<m):
                    projections[mask].add(tuple(row[i] for i in range(m) if mask>>i&1))
    return [len(f) for f in projections]

for m in (4,5,6,9,12):
    check(m,2 if m%2==0 else 1,16)
for m,r in ((4,2),(5,1)):
    M=check(m,r,2)
    sizes=direct(m,r,2)
    assert all(sizes[s]==M[s.bit_count()] for s in range(1,1<<m))
    print("exhaustive counts",m,M[1:])
```

```text
offices, length, pairs, price, max digits 4 14 6 1/5 15
offices, length, pairs, price, max digits 5 12 10 1/7 13
offices, length, pairs, price, max digits 6 32 15 1/9 37
offices, length, pairs, price, max digits 9 38 36 1/15 44
offices, length, pairs, price, max digits 12 134 66 1/21 159
offices, length, pairs, price, max digits 4 14 6 1/5 4
exhaustive counts 4 [67, 1093, 4537, 4753]
offices, length, pairs, price, max digits 5 12 10 1/7 4
exhaustive counts 5 [19, 165, 761, 1809, 2257]
```

</details>


<a id="proof-failures"></a>
### 7.16　共同記録の予想を証明しようとして破れた二つの命題

[反証済み no-go] **第一は証明の一手の失敗。** §7.11 の六角形で
$D\ge2$ とし、形式的な表で $A_A=A_D,A_B=A_E,A_C=A_F$ の三値を独立な
$D^2$ 通りの一様変数で与える。$L=0$ とする。以下の三つの制約は全て通る。

- 実際の確率変数なので記録どうしの全てのエントロピー不等式を満たす。
- (6.3) で一つの対だけに含まれる部分は高々四辺に触れ、右辺は高々 $2\log_2 D$。
  二つの対に触れれば左辺は既に $4\log_2 D$ 以上である。空集合も通る。
- 単独の価格なら各部門の値 $2\log_2 D$ は隣接二辺の上限を両方払える。
  同じ側だけでまとめても、向かい合う対が異なる側にいるのでエントロピーは単独の和と同じである。
  全辺に触れる集合を混ぜても §7.7 の凸結合は通る。

ところが $u_{AD}=u_{BE}=u_{CF}=1/2$ なら六辺の価格が全て 1 で、
(7.1) の左辺は $3\log_2 D$、右辺は $4\log_2 D$ になる。
従って最初の方法には、例えば**同じ情報を再使用する二部門が、順に積を取る語のどこにいるか**
についての追加の評価が要る。これは記録だけのエントロピー表の例である。
実現可能な入力の偏りだけを追加しても障害が残る。例えば $A_5$ で許可組一様の値
$L=\log_2(60/59)<\log_2 D$ に替えても、三制約は通り目標は通らない。
記録と入力が対応する安全な表でこのエントロピー表を実現したとはいえない。
向かい合う二部門を初めから一部門にまとめた語 $ABCABC$ に (6.10) を許せば、
この例での三つの対は同時に扱える。分割の選び方を変えられる場合にも残る不足は §7.21 で調べる。

[反証済み no-go] **第二は真に強い式の失敗。** ここでは実際に安全な行を使う。
群 $A_n$ が左から作用する記法に替え、積を $zbx$ とする。
$n=64,s=8$ とし、一点 $r$ と $s$ 点集合 $U,V$ を独立一様に引く。
その後、次を満たす三元を行内で独立一様に選ぶ。
$$
           x(r)\in U,\qquad b(U)\cap V=\varnothing,\qquad z^{-1}(r)\in V .
$$
積は $r$ を動かす。$X=(x,b,z)$ とし、$\mu$ を群の積一様分布、
$L=D_{\rm KL}(P_X\Vert\mu)$、
$L(T)=\mathbb E_T D_{\rm KL}(P_{X\mid T}\Vert\mu)$ と書く。
相互情報量で置き換えた左辺は
$$
           L+\tfrac12\sum_i I(X;A_i)=\tfrac12\left(\sum_i L(A_i)-L\right).
$$
各範囲を決める情報 $(r,U),(U,V),(r,V)$ を使えば条件付けは細かくなり、
$L(A_i)$ を上から押さえられる。

$(r,U)$ を固定すると $b$ は一様、$z^{-1}(r)$ は $b(U)$ の外で一様である。
実際、積の中央を選ぶ順を入れ替えれば、$b$ を引いた後、$V$ をその外で一様に選ぶことになる。
他の位置の分布もその制限内で一様なので条件付き密度の最大値は $n^2/(s(n-s))$。
$(r,V)$ も同じ値である。
$(U,V)$ では中央の条件が起きる確率を
$p_0=\binom{n-s}s/\binom ns$ とすると、全体の条件付き密度は
$$
 \frac{\mathbf1_{b(U)\cap V=\varnothing}}{p_0}
       \frac{nM}{s^2},\qquad M=|x^{-1}(U)\cap z(V)|.
$$
実際に条件を満たす $r$ がちょうど $M$ 個ある。
$\mu$ の下で $M$ は超幾何分布で、平均 $s^2/n$、分散は平均以下。
この分布を用いる箇所では交代群が $s$ 点部分集合に推移的であることを使う。
対数の凹性から、相対エントロピーは密度の二乗平均の対数以下なので、
$L(U,V)\le\log_2((1+n/s^2)/p_0)$。従って
$$
 2^{\sum_i L(A_i)}\ \le\
       \left(\frac{n^2}{s(n-s)}\right)^2\frac{1+n/s^2}{p_0}
           <31^2\le D^2.
$$
相互情報量への置換は目標 $\log_2 D$ に届かない。
一方、$x$ の範囲だけでも $(r,U)$ を回収できる。
二重推移性により、$r$ と異なる点の像は全点を動くためである。
従って $H(A_x)=\log_2(n\binom ns)>2\log_2 D$、元の (7.1) は通る。

[紙上証明済み・査読通過] 入力ごとに行を一つ固定した分布に限ると、相互情報量と記録のエントロピーは一致する。
しかもこの決定的な選択での (7.1) だけから、§7.3 の体積版と出現数による逆向きを経て
任意の選択での (7.1) が得られる。従って**決定的な選択での第二の方法は本命と同値**である。
乱択の反例を排除すれば解けるという結論は出ない。

<details>
<summary>六角形の各集合の検査と、交代群での有理数の上界</summary>

[有限計算で支持された予想] 六角形では全部分集合、単独と三対の価格 0、1/2、1 を調べる。
別に二乗平均を超幾何分布から直接計算する。

```python
from fractions import Fraction as Q
from itertools import product
from math import comb

edges=[(1<<i)|(1<<((i+1)%6)) for i in range(6)]
paired=[9,18,36]
H=lambda m: 2*sum(bool(m&x) for x in paired)
for m in range(64):
    assert H(m)>=max(0,sum(bool(m&e) for e in edges)-2)
    if m & 0b010101==0 or m & 0b101010==0:
        assert H(m)==2*m.bit_count()

def test(family,den=2):
    worst=0
    for prices in product(range(den+1),repeat=len(family)):
        cost=sum(H(m)*p for m,p in zip(family,prices))
        touched=[min(den,sum(p for m,p in zip(family,prices) if m&e)) for e in edges]
        worst=max(worst,sum(sorted(touched)[:4])-cost)
    return Q(worst,den)

print('six singletons, three opposite pairs, deficits',
      test([1<<i for i in range(6)]),test(paired))
n,s=64,8
p=Q(comb(n-s,s),comb(n,s))
mom=[Q(comb(s,i)*comb(n-s,s-i),comb(n,s)) for i in range(s+1)]
assert sum(mom)==1 and sum(i*q for i,q in enumerate(mom))==Q(s*s,n)
second=sum(q*Q(n*i,s*s)**2 for i,q in enumerate(mom))
assert second<=1+Q(n,s*s)
bound=Q(n*n,s*(n-s))**2*(1+Q(n,s*s))/p
assert bound<(n//2-1)**2
assert n*comb(n,s)>(n-1)**2
print("second moment, product bound, D squared at least",
      second,bound,(n//2-1)**2)
```

```text
six singletons, three opposite pairs, deficits 0 1
second moment, product bound, D squared at least 16/9 4028794077184/7733801075 961
```

</details>

<a id="pointwise"></a>
### 7.17　点での入出力だけから撤回の可否を判定できるか

[反証済み no-go] **形式的な式を、有限環の全点での関数に替えると破れる。**
§7.4 では各グラフへの制限を多項式として計算した。
有限環の元を変更量とし、**公開座標の多項式が誘導する関数**だけを取る。
全ての候補と全ての変更量で値の一致する多項式を同一視して得る環で、指定したグラフの上で常に 0 となる関数のイデアルを $I,J,K$ とする。
$F=B+C\in I$、$B\in J,C\in K$ だが
$$
                    F\notin (I\cap J)+(I\cap K)
$$
となる例を二つ挙げる。これで (6.6) に直接反する。実際 $B\in(I+J)\cap(I+K)$ で、
$B=A+T,\ A\in I,\ T\in J\cap K$ なら $A\in I\cap J,\ C+T\in I\cap K$ となる。
以下では三つの消滅条件で全ての枝を覆い、$I\cap J\cap K=0$ である。

**二つの変更量。** 係数を $\mathbb Z/16$、候補は $00,01,10,11$ の順、
二つの桁を別々に読む。各桁の応答は変更量 $x,y$ の二乗をその値の先に送る。
$I,J,K$ はそれぞれ $\{10,11\},\{01,11\},\{00,11\}$ 上で消える条件とする。
$w=(1-x^4)(1-y^4)$ とすると $p=wx^2y=wxy^2$ が関数として成立する。
どちらか奇数なら $w=0$、ともに偶数なら
$x/2,y/2,(x-y)/2$ の一つが偶数で、$xy(x-y)$ は 16 の倍数になる。
そこで
$$
           F=(p,p,0,0),\quad B=(p,0,p,0),\quad C=F-B .
$$
いずれも公開応答から作れる。$x=y=2$ では各桁の応答が 4 の倍数なので、
二桁にまたがる積の項は消え、どの多項式関数の四成分も交代和が 0 となる。
$I\cap J$ と $I\cap K$ はこの評価でそれぞれ三成分が 0 だから全て 0。
一方 $p=8$ である。

**三つの枝。** $A=\mathbb F_2[u,v]/(u^4,v^2)$ とし、枝は $1,2,3$、
読み方は $c_i(a)=\mathbf1_{i=a}$、変更量は各 $x_i$ 一つで応答は二乗とする。
$I,J,K$ は順に各一枝で消える条件。$w=\prod_i(1+x_i^8)$、
$p_i=w x_1x_2x_3x_i$ とする。関数では $p_1+p_2+p_3=0$。
単元があれば $w=0$。全て非単元なら五次以上は消えるので一次部分だけでよい。
$x_i$ の一次部分を $a_i u+b_i v$ とすれば、$p_i$ の $u^3v$ 係数は
$a_i(a_jb_k+b_ja_k)$（$\{i,j,k\}=\{1,2,3\}$）であり、和で消える。
$$
                 F=(0,p_1,p_1),\qquad B=(p_2,0,p_2+p_3),\qquad C=F+B .
$$
全部公開応答から作れ、第三成分も指定の条件を満たす。

各枝で、0 と $(u,u,v)$、0 と $(u,v,u)$ を対角とする二つの箱の各八頂点で和を取り、
$u^3v$ の係数を二ビットで読む。$p_1,p_2,p_3$ は順に $11,01,10$ に写る。
いずれかの変数の欠ける項は消える。枝によって異なり得る項は二乗の応答を含み、
次数が四以下だから応答一つに他の二変数を一度ずつ掛けたものだけである。
従って三枝の像は共通の二ビットに、各枝 $i$ だけで $p_i$ の像を加える組に含まれる。
この空間で $I\cap J$ の像は第三成分だけに $10$ を、$I\cap K$ の像は第二成分だけに $01$ を
加えられるにすぎない。第一成分を含む二成分を同時に消すには共通の二ビットが 0 だからである。
$F$ の像 $(00,11,11)$ はその和に入らない。

二枝以下では枝の部分集合から作る消滅イデアルは 0、全体、二つの一枝のイデアルだけで、
和と共通部分を取っても分配的である。従って**枝数**について三つが最小。
二例とも形式座標環では §7.4 により (6.6) を満たす。有限環の全点で値を比べて
多項式を同一視した後では、(6.6) が破れる。

<details>
<summary>二つの関数環で、関数の恒等式と分解不可能性を別に検算する</summary>

[有限計算で支持された予想] 前者は 256 入力、後者は単元の場合を別に検査して残る
$128^3$ 入力を全て走査する。出力の三数は評価像を含む空間の大きさ、
その中での $I\cap(J+K)$ と $(I\cap J)+(I\cap K)$ の大きさである。

```python
from itertools import product


def vanish(v, subset):
    return all(v[i] == 0 for i in subset)


def check_failure(domain, add, ideals, witness):
    a, b, c = [{v for v in domain if vanish(v, subset)}
               for subset in ideals]
    lhs = a & {add(x, y) for x in b for y in c}
    rhs = {add(x, y) for x in a & b for y in a & c}
    assert witness in lhs - rhs
    return len(domain), len(lhs), len(rhs)


def square():
    # X = (00,01,10,11); two binary colors, one variable and power 2 each.
    # y_(1,0)=x^2[bit_1=0], y_(2,0)=y^2[bit_2=0].
    # Three ideals vanish on (10,11), (01,11), (00,11), respectively.
    # F = w y y_(1,0), B = w x y_(2,0), C=F-B.
    ideals = ((2, 3), (1, 3), (0, 3))
    for x, y in product(range(16), repeat=2):
        w = (1 - x**4) * (1 - y**4) % 16
        p, q = w*x*x*y % 16, w*x*y*y % 16
        assert p == q
        f, b, c = (p, p, 0, 0), (q, 0, q, 0), (p-q, p, -q % 16, 0)
        assert all(vanish(z, t) for z, t in zip((f, b, c), ideals))
        if x == y == 2:
            assert p == 8
    # At (2,2) any evaluated polynomial is a sum of a constant and two
    # indicator functions weighted by 4. Products of the weights vanish.
    def add(a, b):
        return tuple((x+y) % 16 for x, y in zip(a, b))

    domain = {tuple((d + 4*i*(k < 2) + 4*j*(k % 2 == 0)) % 16
                    for k in range(4))
              for d, i, j in product(range(16), range(4), range(4))}
    assert all((a - b - c + d) % 16 == 0 for a, b, c, d in domain)
    print("square Z/16, 256 input points, evaluation at (2,2) |V,L,R|",
          check_failure(domain, add, ideals, (8, 8, 0, 0)))


def mul(a, b):
    # D=F_2[u,v]/(u^4,v^2).  Bit i+4j represents u^i v^j.
    result = 0
    for k in range(8):
        if a >> k & 1:
            i = k % 4
            result ^= (b & (0x11 * (0x0f >> i))) << k
    return result & 255


def three_points():
    # X = (1,2,3), colors c_i(s)=[i=s].  y_(i,j)=x_i^2[c_i(s)=j].
    # Put w=product_i(1+x_i^8), p_i=w*x_1*x_2*x_3*x_i.
    # F=w*x_2*x_3*y_(1,0)=(0,p_1,p_1).
    # B=w*(x_1*x_3*y_(2,0)+x_1*x_2*y_(3,1))=(p_2,0,p_1).
    # C=F+B=(p_2,p_1,0).  Thus F is in I_1 intersect (I_2+I_3).
    tab = [bytes(mul(a, b) for b in range(256)) for a in range(256)]
    assert all(tab[a][b] == tab[b][a] for a, b in product(range(256), repeat=2))
    for i, j in product(range(8), repeat=2):
        allowed = i % 4 + j % 4 < 4 and i // 4 + j // 4 < 2
        assert tab[1 << i][1 << j] == ((1 << (i+j)) if allowed else 0)
    nonunits = range(0, 256, 2)
    for a in range(256):
        b = tab[a][a]
        c = tab[b][b]
        assert tab[c][c] == a % 2
    # Unit coordinates force w=0.  Exhaust all 128^3 remaining triples.
    counts = {}
    for x, y in product(nonunits, repeat=2):
        xy = tab[tab[x][y]]
        for z in nonunits:
            xyz = tab[xy[z]]
            p, q, r = xyz[x], xyz[y], xyz[z]
            assert p ^ q ^ r == 0
            assert (p | q | r) in (0, 128)
            key = (p, q, r)
            counts[key] = counts.get(key, 0) + 1
    assert len(counts) == 4

    # For each branch take the sum over the 8 vertices of the box from
    # zero to (u,u,v), and also the box to (u,v,u). Extract the u^3v bit.
    # Missing a variable kills the sum. Degree >=5 on the box is zero.
    # A nonscalar monomial must therefore contain exactly one y_(i,j)
    # and one copy of each other x_k. Scalars give diagonal signatures.
    u, v = 2, 16
    boxes = ((u, u, v), (u, v, u))

    def signature(i):
        value = 0
        for bit, box in enumerate(boxes):
            for x in product(*[(0, t) for t in box]):
                prod = tab[tab[x[0]][x[1]]][x[2]]
                value ^= (tab[prod][x[i]] >> 7) << bit
        return value

    p, q, r = map(signature, range(3))
    assert (p, q, r) == (3, 1, 2)
    domain = {(d ^ a, d ^ b, d ^ c)
              for d, a, b, c in product(range(4), (0, p), (0, q), (0, r))}
    # Test the obstruction even in the full ambient signature subspace.
    def add(a, b):
        return tuple(x ^ y for x, y in zip(a, b))

    print("three points F2[u,v]/(u^4,v^2), nonunit triple counts", counts)
    print("two-box signatures |V,L,R|",
          check_failure(domain, add, ((0,), (1,), (2,)), (0, p, p)))


if __name__ == "__main__":
    square()
    three_points()
```

```text
square Z/16, 256 input points, evaluation at (2,2) |V,L,R| (256, 4, 1)
three points F2[u,v]/(u^4,v^2), nonunit triple counts {(0, 0, 0): 1507328, (128, 128, 0): 196608, (128, 0, 128): 196608, (0, 128, 128): 196608}
two-box signatures |V,L,R| (32, 8, 4)
```

</details>


<a id="joint-tests"></a>
### 7.18　独立反証でどの仮説をどこまで試したか

[有限計算で支持された予想] 五つの独立反証に、順に体積、任意の分布、公開応答と交換、
一般の局所条件、救済を含む交換の命題を渡した。下記は実行単位をまとめ、表示を短くして再検算したもの。
全て Python 3.12 の標準ライブラリだけを使い、各欄を独立に実行する。
密度の検査では大きい方が危険になるよう、(7.2) の右辺から左辺を引いて 2 の冪にした数を「比」とする。
(7.1) の数値探索では自然対数にそろえて右辺から左辺を引いた「差」を使う。

| 攻めた箇所 | 変えたもの | 検算での判定 |
| --- | --- | --- |
| 体積と共同記録 | 同じ部門の再登場、異なる語の連動、交差する監査先 | 全実価格の上界を整数で確認。最適価格を一つの分割だけで探す方法を反証 |
| 任意の分布 | 各入力に対する行の選び方と入力の偏りを同時に変更 | 調べた点で (7.1) の破綻なし。相互情報量に下げると §7.16 で破綻 |
| 公開変更 | 合成数の剰余環、直積、冪零、同じ一次応答の異なる高次項 | 形式的な手順を支持。点での関数に替えると §7.17 で破綻 |
| 一般の局所条件 | 群入力と局所出力の一致、偏り、排他的論理和、共役類 | (7.2) に違反なし。周辺だけの密度比と、辺を一つしか外さない強化に反例 |
| 交換 | 二案以上での全ての木、繰り返す部門、公開する型の選択 | (7.12) の演算で余分な行も検出。§6.8 の群条件を満たす全件被覆では二案と三条件が一致。条件を外した $C_3$ の $ABAB$ で反例 |

[紙上証明済み・査読通過] **価格を丸めても全価格に効く検算。** 一つの語の各辺に
$0\le v_e\le\log_2 D_w$ を割り当て、和は $C_w=(k_w-2)\log_2 D_w$ 以下とする。
同じ部門対の辺は合算してよい。出力先はその部門一つだけに触れる辺とし、
語の代わりに上限 $\log_2(K_i/d_i)$ を持たせる。各 $I$ で、触れる辺の $v_e$ の和が
$\log_2 M_I$ 以下なら、どの価格にも
$$
    \log_2(\text{比})\le\log_2\mu(U)+
              \sum_w C_w+\sum_i\log_2(K_i/d_i)-\sum_e v_e .                 \tag{7.16}
$$
実際、価格が 1 未満の辺で安くなる分は、最大で $k_w-2$ 本に満額を載せて測る。
これは $\sum_{e\in w}v_e(1-c(e))$ 以上。残る $\sum_e v_e c(e)$ は登録の費用以下である。
下のコードでは、浮動小数点で得た割当てを $1/256$ ビット単位に丸め、
各制約と右辺の非正性を 256 乗後の整数演算で確かめる。
全ての $v_e$ を同じ価格で検査した結果に限られない。

[紙上証明済み・査読通過] **割当てを直接作れる範囲。** §7.15 の巡回で任意の指定の集合 $P$ を選び、
分割する前の指定点が各範囲から読めるとする。$P$ 上一様で、指定点に一つの順序を付け、
先行する点を条件とした各点のエントロピーを取る。総和は $\log_2|P|$ で、
$I$ が読めるものの和は $\log_2M_I$ 以下。各点の値は $\log_2 N$ 以下である。
(7.16) で $D_w$ をその上界 $N$ としてこの割当てを使えば、
$\mu(U)\le |P|/(4N^p)$ なので比は $1/4$ 以下。
従ってこの方式だけで反例を探し続ける動機は弱い。
そこで一つの行でも、どの点の移動で積の不一致を保証するかを行内で切り替える。
次の $ABAC$ の例では $D$ の代わりに置換表現からの上界 $N-1$ を用いた比が
$4(N-1)^3(2N+1)/(27N^4)$ であり、$1/4$ を越え $8/27$ に近づく。


<details>
<summary>交代群で同じ部門の各位置を連動させ、違う語との間も含めて体積を正確に数える</summary>

[有限計算で支持された予想] $A_5$ の一・二語で範囲を剰余条件でも絞る 2,000 件、
$A_{11}$ の三・四重直積で全員に共通の通過因子があるよう組み合わせる 5,204 件、
点を動かす位置を変える 1,000 件、§7.15 の対称な表 360 件と偶数等の条件を付けた四例で実施。
$A_5$ では $D=3$、他は $D$ の上界 $N-1$ を用いる。各行の安全性は順に次のように保つ。

- 点の行先の集合を順に広げ、最初の点に戻れなくする。範囲をさらに絞ってもよい。
- 各因子で、最初の操作の像と次の操作の逆像を異なる側に置き、残りは点を固定する。
  各部門がこれらの条件を満たす因子の集合に上方閉な制約を課す。
  どの組合せにも共通する因子で積は単位元にならない。
- 動かす位置は一つか、隣り合う二つに限る。二つなら前者の像と後者の逆像の区画が異なる。
  語を回転すれば積の不一致が分かる。動かす位置の像と逆像は、
  0 を動かすと条件付ければ独立一様であり、重み付きの和集合を正確に数えられる。
- 最後は §7.15 の各分割を同数の出力先で作る。全指定を走査しない大きさでは
  包除で、ちょうど何部門が分割されたかを数える。

```python
from math import floor,log,prod
from fractions import Fraction
from functools import lru_cache

@lru_cache(maxsize=32768)
def cap(x,q):
    x=Fraction(x)
    return ((x.numerator**q)//(x.denominator**q)).bit_length()-1

def verify(mu,W,E,P,edges,g,q=256):
    assert isinstance(mu,Fraction)
    v=[max(0,floor(x*q/log(2))) for x in g]
    for i,(w,e,_) in enumerate(edges):
        v[i]=min(v[i],cap(E[w,e],q))
    def trim(ix,limit):
        over=sum(v[i] for i in ix)-cap(limit,q)
        for i in ix:
            if over<=0:
                break
            d=min(over,v[i])
            over-=d
            v[i]-=d
        assert over<=0
    for j,x in enumerate(W):
        trim([i for i,(w,e,_) in enumerate(edges) if w==j],x)
    for s,m in P.items():
        trim([i for i,(w,e,_) in enumerate(edges) if s&e],m)
    assert min(v)>=0
    x=mu*prod(W)
    assert x.numerator**q <= (x.denominator**q)<<sum(v)
    return v

from math import log
from fractions import Fraction
from itertools import combinations

def solve_lp(caps, edges, costs, n, cert=None):
    # max sum(g) subject to edge, word, and projection capacities
    # dictionary tableau. start from feasible origin using slacks.
    wlen = len(caps)
    m = len(edges)
    subsets = list(range(1, 1 << n))
    maskrows = [[int(bool(s & e)) for w,e,cap in edges] for s in subsets]
    rows = maskrows + [[int(w == j) for w,e,cap in edges] for j in range(wlen)]
    rows += [[int(a == b) for b in range(m)] for a in range(m)]
    bound = [costs[s] for s in subsets] + caps + [cp for w,e,cp in edges]
    l = len(rows)
    # nonbasic variable dictionary
    basic, free = list(range(m,m+l)), list(range(m))
    tab = [a + [b] for a,b in zip(rows,bound)] + [[-1.] * m + [0.]]
    for _ in range(20000):
        j = min((j for j in range(m) if tab[l][j] < -1e-9), key=free.__getitem__,default=None)
        if j is None:
            break
        v,idx,i = min((round(tab[i][m]/tab[i][j],11),basic[i],i) for i in range(l) if tab[i][j] > 1e-9)
        piv = tab[i][j]
        tab[i][j] = 1.
        t = tab[i] = [x/piv for x in tab[i]]
        for p,r in enumerate(tab):
            if i!=p and abs(r[j])>1e-12:
                z=r[j]
                r[j]=0.
                tab[p]=[x-u*z for x,u in zip(r,t)]
        basic[i],free[j]=free[j],basic[i]
    else:
        raise ArithmeticError("pivot limit")
    g = [0.] * m
    u = [0.] * len(subsets)
    for i,b in enumerate(basic):
        if b<m:
            g[b]=tab[i][-1]
    for j,f in enumerate(free):
        if m<=f<m+len(u):
            u[f-m]=tab[l][j]
    assert min(g+u)>-1e-8
    assert all(sum(x*y for x,y in zip(rr,g))<=bb+1e-7 for rr,bb in zip(rows,bound))
    # Recover original F_w, replacing arbitrary LP auxiliaries by true sat. costs
    if cert is not None:
        verify(*cert,edges,g)
    def orig(prices):
        ans = 0.
        for w,cap_w in enumerate(caps):
            # cost of cheapest cap_w units of capacity.
            q=cap_w
            for c,cp in sorted((min(1.,sum(p for s,p in prices if s&e)),cp) for v,e,cp in edges if w==v):
                val=min(q,cp)
                q-=val
                ans+=c*val
        return ans-sum(p*costs[s] for s,p in prices)
    prices = [(i+1,x) for i,x in enumerate(u) if x>1e-8]
    score = orig(prices)
    assert abs(score-(sum(caps)-sum(g)))<1e-7
    single = max([0.] + [orig([(s,1.)]) for s in subsets])
    overlap = any((i&j) and (i&~j) and (j&~i) for (i,_),(j,_) in combinations(prices,2))
    return score,single,overlap,prices

def inspect(words,labels,prob,dest=None):
    n = len(labels[0])
    edges,caps=[],[]
    lookup=[{} for _ in range(n)]
    labels=[tuple(d.setdefault(x,len(d)) for d,x in zip(lookup,row)) for row in labels]
    E,P,W={},{},[]
    for w,(owners,D) in enumerate(words):
        caps.append((len(owners)-2)*log(D))
        W.append(D**(len(owners)-2))
        for i,j in zip(owners,owners[1:]+owners[:1]):
            e=(1<<i)|(1<<j)
            E[w,e]=E.get((w,e),1)*D
        edges.extend((w, (1<<i)|(1<<j),log(D)) for i,j in zip(owners,owners[1:]+owners[:1]))
    for i,(k,d) in enumerate(dest or []):
        if k>d:
            edges.append((len(caps),1<<i,log(k/d)))
            E[len(W),1<<i]=Fraction(k,d)
            W.append(Fraction(k,d))
            caps.append(log(k/d))
    # combine repeated edges within word
    reduced={}
    for w,e,cp in edges:
        reduced[w,e]=reduced.get((w,e),0.)+cp
    edges=[(w,e,cp) for (w,e),cp in reduced.items()]
    costs={}
    for s in range(1,1<<n):
        indices=[i for i in range(n) if (s>>i)&1]
        P[s]=len({tuple(r[i] for i in indices) for r in labels})
        costs[s]=log(P[s])
    score,single,overlap,prices=solve_lp(caps,edges,costs,n,(prob,W,E,P))
    return log(prob)+score,score-single,overlap,prices

class Stats:
    def __init__(self,name):
        self.name=name
        self.n=0
    def run(self,words,labels,prob,dest=None,tag=None):
        self.n+=1
        q,gap,overlap,prices=inspect(words,labels,prob,dest)
        assert q<1e-7
    def report(self):
        print(self.name,self.n)

from random import Random
from itertools import permutations, product
from functools import lru_cache
from math import prod
from fractions import Fraction

G=[p for p in permutations(range(5)) if sum(a>b for j,b in enumerate(p) for a in p[:j])%2==0]
assert len(G)==60
@lru_cache(None)
def allowed(left,right):
    # p maps "left" into "right" (right actions).
    return sum(1<<j for j,p in enumerate(G) if all(right>>p[i]&1 for i in range(5) if left>>i&1))
def cycle(n,k,rng):
    while True:
        a=[rng.randrange(n)]
        for _ in range(k-1):
            a.append((a[-1]+rng.randrange(1,n))%n)
        if a[0]!=a[-1]:
            return tuple(a)
def support(k,rng,mode):
    # 1-> ... ->4 with 2 jumps. Every such constraint forces nonidentity.
    a=rng.choice((1,1,1,1,2,4,8,16))
    p,q=sorted(rng.sample(range(1,k+1),2))
    s=rng.choice((2,3))
    def pick(size):
        options=[x for x in range(1,31) if x.bit_count()==size]
        if mode==0:
            return rng.choice(options[:2])
        if mode==1:
            return options[0]
        return rng.choice(options)
    return [a]+[pick(1 if i<p else s if i<q else 4) for i in range(1,k)]+[31^a]
@lru_cache(maxsize=8192)
def bundle(masks):
    res=1
    # compress active restrictions to bitsets on actual group tuples
    size=1
    for mask in masks:
        res=sum(res<<(j*size) for j in range(60) if mask>>j&1)
        size*=60
    return res,size
def couple(ms,k,d,rng):
    # Thin an exact product subset by a non-product residue test, optionally
    # coupling it to destinations. At least one point retained.
    a,v=bundle(ms)
    pool=rng.sample(range(k),d)
    b=0
    for j in pool:
        x=a
        if len(ms)>1 and rng.randrange(3)==0:
            # correlated test on indices in G, nonseparable
            pattern=(1<<(v+v%7+7))//127
            y=x & (pattern << rng.randrange(5))
            if y:
                x=y
        b |= x<<(j*v)
    return b
def count_union(rows,sizes):
    # owner points compressed by incidence pattern, then exact recursive union
    groups=[]
    for j,size in enumerate(sizes):
        atoms={(1<<size)-1:0}
        for m,r in enumerate(rows):
            a=r[j]
            out={}
            for b,l in atoms.items():
                if b&a:
                    out[b&a]=l|(1<<m)
                if b&~a:
                    out[b&~a]=l
            atoms=out
        groups.append([(l,b.bit_count()) for b,l in atoms.items() if l])
    groups.sort(key=len)
    @lru_cache(None)
    def rec(j,active):
        if not active:return 0
        if j==len(sizes):return 1
        return sum(num*rec(j+1,l&active) for l,num in groups[j])
    return Fraction(rec(0,(1<<len(rows))-1),prod(sizes))

def run(ncases,seed):
    rng=Random(seed)
    stats=Stats("A5 coupled")
    for case in range(ncases):
        n=rng.randrange(3,7)
        while True:
            w1=cycle(n,rng.randrange(n,n+4),rng)
            wds=[w1]
            if rng.random()<.5:
                wds+=[cycle(n,rng.randrange(3,6),rng)]
            occ=[sum(w.count(i) for w in wds) for i in range(n)]
            if max(occ)<=3 and min(occ)>=1:
                break
        dest=[rng.choice([(1,1),(2,2),(3,2),(4,1),(5,3),(2,1)]) for i in range(n)]
        sizes=[60**z*k for z,(k,d) in zip(occ,dest)]
        m=rng.randrange(3,20)
        mode=rng.randrange(3)
        rows=[]
        cache=[{} for i in range(n)]
        for t in range(m):
            local=[[] for i in range(n)]
            for w in wds:
                b=support(len(w),rng,mode)
                for i,a,c in zip(w,b,b[1:]):
                    local[i].append(allowed(a,c))
            row=[]
            for i,ms in enumerate(local):
                key=tuple(ms)
                if key not in cache[i] or rng.randrange(6)==0:
                    cache[i][key]=couple(key,*dest[i],rng)
                row.append(cache[i][key])
            rows.append(tuple(row))
        rows=list(dict.fromkeys(rows))
        stats.run([(w,3) for w in wds],rows,count_union(rows,sizes),dest,(seed,case,wds,dest))
    stats.report()
if __name__=='__main__':
    run(2000,6611)

from itertools import product
from functools import lru_cache
from random import Random
from math import prod
from fractions import Fraction

def maximal_rows(t,n):
    top=(1<<t)-1
    supports=list(range(1<<t))
    # A local family encoded by all of its minimal supports (an antichain).
    def extend(pos,chosen):
        if pos==len(supports):
            if chosen and 0 not in chosen:
                yield tuple(chosen)
            return
        yield from extend(pos+1,chosen)
        if all((pos&x)!=x for x in chosen):
            yield from extend(pos+1,chosen+[pos])
    fam=list(extend(0,[]))
    def reduce(seq):
        out=[]
        for x in sorted(set(seq)):
            if all(x&q!=q for q in out):
                out.append(x)
        return tuple(out)
    @lru_cache(None)
    def meet(a,b):
        return reduce(x&y for x in a for y in b)
    @lru_cache(None)
    def dual(a):
        return reduce(x for x in supports if all(x&z for z in a))
    def visit(prefix,acc):
        if len(prefix)==n-1:
            row=prefix+(dual(acc),)
            for j in range(n-1):
                rem=(top,)
                for k,a in enumerate(row):
                    if k!=j:
                        rem=meet(rem,a)
                if dual(rem)!=row[j]:
                    return
            yield row
            return
        for a in fam:
            nxt=meet(acc,a)
            if 0 not in nxt:
                yield from visit(prefix+(a,),nxt)
    rows=list(visit((),(top,)))
    print("maximal witness tuples",t,n,len(rows),flush=True)
    return rows

def witnesses(t,rows,w,N):
    n=len(rows[0])
    # first sends 0 into first half. second sends a point in complement
    # to 0. remaining positions fix 0.
    a=N//2
    p=[Fraction(1,N**w.count(i)) for i in range(n)]
    p[w[0]]*=a
    p[w[1]]*=N-a
    grams=[]
    for i,q in enumerate(p):
        tab={}
        for x in range(1<<t):
            m=sum(1<<r for r,row in enumerate(rows) if any(y&x==y for y in row[i]))
            if m:
                tab[m]=tab.get(m,0)+q.numerator**x.bit_count()*(q.denominator-q.numerator)**(t-x.bit_count())
        grams.append(list(tab.items()))
    @lru_cache(None)
    def union(mask,j=0):
        if not mask:
            return 0
        if j==len(grams):
            return 1
        return sum(v*union(mask&m,j+1) for m,v in grams[j])
    den=prod(q.denominator**t for q in p)
    return lambda mask:Fraction(union(mask),den)

def run():
    stats=Stats("A_N^t witness OR")
    rng=Random(61403)
    for n,t in ((3,3),(4,3),(5,3),(3,4)):
        rows=maximal_rows(t,n)
        r=len(rows)
        N=11
        w={3:(0,1,2,0,1,2),4:(0,1,2,3,0,2,1,3),5:(0,1,2,3,4,0,2,4,1,3)}[n]
        cap=witnesses(t,rows,w,N)
        if r<13:
            masks=range(1,1<<r)
        else:
            masks=[(1<<r)-1]
            for _ in range(1300):
                sample=rng.sample(range(r),rng.randint(1,min(80,r)))
                masks.append(sum(1<<j for j in sample))
        for m in masks:
            ids=[]
            a=m
            while a:
                b=a&-a
                ids.append(b.bit_length()-1)
                a-=b
            stats.run([(w,N-1)],[rows[j] for j in ids],cap(m),tag=(n,t,len(ids),ids[:5]))
    stats.report()
if __name__=="__main__":
    run()

from random import Random
from fractions import Fraction
from itertools import product,combinations
from functools import lru_cache

def states(w,q):
    return [[None]+[(p,a,b) for p,t in enumerate(w) if t==i for a in range(q) for b in range(q)] for i in range(max(w)+1)]
def bitsets(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def bicliques(w,T):
    k=len(w)
    n=len(T)
    def good(x,y):
        i,a,b=x
        j,c,d=y
        return ((i+1)%k==j and a!=d) or ((j+1)%k==i and c!=b)
    for i,t in enumerate(T):
        out=[1]*n
        out[i]=(1<<len(t))-2
        yield tuple(out)
    for i,j in combinations(range(n),2):
        adj=[0]+[sum(1<<v for v,y in enumerate(T[j]) if v and good(x,y)) for x in T[i][1:]]
        ys=set()
        for a in adj[1:]:
            ys |= {a} | {a&b for b in ys}
        for y in sorted(ys-{0}):
            x=sum(1<<p for p,t in enumerate(adj) if t&y==y)
            assert x
            for mandatory in (0,1):
                out=[1]*n
                out[i]=x|mandatory
                out[j]=y|(1-mandatory)
                yield tuple(out)

def specialize(rows,T,branch,rng):
    n=len(T)
    if not branch:
        return rows
    # Each original support split by destinations. Hypergraph of lifted rows
    # can depend arbitrarily on the original row. Include correlated XOR stars.
    out=[]
    for r in rows:
        mode=rng.randrange(6)
        for d in product((0,1),repeat=n):
            if mode==0 and sum(d)%2:continue
            if mode==1 and len(set(d))>1:continue
            if mode==2 and d[0]!=(d[-1]^d[1]):continue
            if mode==3 and sum(d)>1:continue
            if mode==4 and rng.random()<.4:continue
            out.append(tuple(x<<(len(t)*z) for x,t,z in zip(r,T,d)))
    return out or [rows[0]]

def probability(N,w,q,T,rows,m):
    # State 0 has probability N^-occ(i). For each (j,a,b), x_j does not
    # fix 0 with probability (N-1)/N and the two bucket choices are iid.
    assert (N-1)%q==0
    groups=[]
    for i,t in enumerate(T):
        freq={}
        for z in range(len(t)*m):
            mask=sum(1<<j for j,r in enumerate(rows) if r[i]>>z&1)
            if mask:
                freq[mask]=freq.get(mask,0)+(q*q if z%len(t)==0 else N-1)
        groups.append(sorted(freq.items()))
    @lru_cache(None)
    def rec(j,active):
        if not active:
            return 0
        if j==len(T):
            return 1
        return sum(cnt*rec(j+1,active&mask) for mask,cnt in groups[j])
    return Fraction(rec(0,(1<<len(rows))-1),N**len(w)*(q*q*m)**len(T))

def run(cases=1000):
    stats=Stats("variable anchors and buckets")
    rng=Random(61404)
    words=[(0,1,2),(0,1,0,2,1,2),(0,1,2,3,0,2,1,3),(0,1,0,2,0,3,1,2,1,3,2,3),(0,1,2,3,4,0,2,4,1,3)]
    bank={}
    for w,q in product(words,(2,3,4)):
        t=states(w,q)
        r=list(dict.fromkeys(bicliques(w,t)))
        assert len(r)>len(t)
        bank[w,q]=(t,r)
        print("k,n,q,rectangles",len(w),len(t),q,len(r))
    for j in range(cases):
        w,q=rng.choice(list(bank))
        N=1+q*rng.choice((4,8,120,12000))
        T,allrows=bank[w,q]
        branch=j%3>0
        m=2 if branch else 1
        base=rng.sample(allrows,rng.randint(1,8 if branch else min(45,len(allrows))))
        rows=specialize(base,T,branch,rng)
        dest=[(m,rng.choice((1,m))) for _ in T]
        p=probability(N,w,q,T,rows,m)
        stats.run([(w,N-1)],rows,p,dest,(j,w,N,q,dest))
    stats.report()
if __name__=="__main__":
    run()

def two_cuts(N=30001):
    """One nonlinear row strictly beats the fixed-pin 1/4 barrier.
    Word A,B,A,C. B moves 0 and both its forward and backward values
    lie in the last two buckets. C fixes 0. A may fix 0 at both occurrences,
    or move at the first with forward value in the first bucket, or at
    the second with backward value in that bucket, always fixing the other.
    Thus the safety witness can switch sides of B within a single row.
    The ratio tends to 8/27 as N tends to infinity through 1 mod 3.
    """
    w=(0,1,0,2)
    T=states(w,3)
    A=sum(1<<i for i,s in enumerate(T[0]) if s is None or (s[0]==0 and s[1]==0) or (s[0]==2 and s[2]==0))
    B=sum(1<<i for i,s in enumerate(T[1]) if s and s[1]!=0 and s[2]!=0)
    row=(A,B,1)
    assert row in set(bicliques(w,T))
    mu=probability(N,w,3,T,[row],1)
    ratio=mu*(N-1)**2
    assert ratio==Fraction(4*(N-1)**3*(2*N+1),27*N**4)
    assert Fraction(1,4)<ratio<Fraction(8,27)
    print("two-cut row",N,ratio)
if __name__=="__main__":
    two_cuts()

from math import comb,log,log1p
from itertools import product
from fractions import Fraction

def count(n,r,m,b,t,s,correlated):
    # Touched pin count. A j-subset of s owners having all-zero pins
    # fixes exactly touched(j) pins. Inclusion-exclusion gives histogram.
    p=r*comb(n,2)
    def touched(i):
        return p-r*comb(n-i,2)
    h=touched(s)
    cnt=b**h
    for a in range(s+1):
        exact=comb(s,a)*sum((-1)**j*comb(s-a,j)*m**(h-touched(a+j)) for j in range(s-a+1))
        # if s<n, extra split labels outside s may lift the correlation
        # only when all their crossing pins vanish. We only use correlated
        # counts through the explicit enumeration below.
        assert not correlated
        cnt+=exact*t**a
    return cnt

def direct(n,r,m,b,t,corr):
    assert n==5 and r==1 and m<=2 and b<=2
    inc=[(i,j) for i in range(n) for j in range(i)]
    rows=[]
    total=Fraction(0)
    for alpha in (range(m),range(m,m+b)):
        for pins in product(alpha,repeat=len(inc)):
            ranges=[tuple(x for x,e in zip(pins,inc) if i in e) for i in range(n)]
            choices=[range(t) if not any(xs) else (0,) for xs in ranges]
            z=sum(len(a)>1 for a in choices)
            for lab in product(*choices):
                if corr and z>=2 and sum(lab)%t:
                    continue
                rows.append(tuple(zip(ranges,lab)))
                total+=Fraction(1,t**z)
    result=[None]
    for i in range(1,n+1):
        result.append(len({x[:i] for x in rows}))
    return result,total

def pin_case(n,r,m,b,t,N,corr=False):
    assert r*(n-1)%2==0 and N%2==0 and N>=max(m+b,8)
    p=r*comb(n,2)
    E=[(0,(1<<i)|(1<<j),log(N-1)*(r+2*int(i==1 and j==0))) for i in range(n) for j in range(i)]
    if corr or n==5 and m<=2 and r==1 and t<=3 and b<=2:
        vals,union=direct(n,r,m,b,t,corr)
        if not corr:
            assert vals[1:]==[count(n,r,m,b,t,s,False) for s in range(1,n+1)]
            assert union==m**p+b**p
    else:
        vals=[None]+[count(n,r,m,b,t,s,False) for s in range(1,n+1)]
        union=m**p+b**p
    # Bias toward the complete-graph pair cover with every pair weight 1/(2n-3).
    denom=(2*n-3)
    row_cost=comb(n,2)/denom*log(vals[2])
    logprob=log(union)-log(4)-p*log(N)
    pair=logprob+p*log(N-1)-row_cost
    C={(0,(1<<i)|(1<<j)):(N-1)**(r+2*int(i==1 and j==0)) for i in range(n) for j in range(i)}
    P={mask:vals[mask.bit_count()] for mask in range(1,2**n)}
    cert=(Fraction(union,4*N**p),[(N-1)**p],C,P)
    score,single,overlap,prices=solve_lp([p*log(N-1)],E,{mask:log(x) for mask,x in P.items()},n,cert)
    assert score+logprob>=pair-1e-7 and score+logprob<1e-7
    # exact integer proof for this candidate cover, independent of simplex
    assert Fraction(union,4*N**p)**denom*(N-1)**(p*denom) <= vals[2]**comb(n,2)
    return (score+logprob,score-single,overlap,prices,vals,pair)

def sweep():
    num=hit=0
    best=(-1e5,None)
    for n,r in ((4,2),(5,1),(5,2),(6,2),(4,4),(4,1)):
        if (n-1)*r%2:
            continue
        for m,b,t in product((2,3,5,8,16,32,64,100),(1,2,3),(2,3,4)):
            q,g,o,u,vals,pair=pin_case(n,r,m,b,t,10**10)
            num+=1
            if o and g>1e-7 and abs(q-pair)<1e-7:
                hit+=1
                if q>best[0]:
                    best=q,(n,r,m,b,t,g,u,vals)
    for b,t in product((1,2),(2,3)):
        q,g,o,u,vals,pair=pin_case(5,1,2,b,t,10**10,True)
        print("parity",b,t,vals)
    print("Symmetric branch tests",num)
if __name__=="__main__":
    sweep()

def certify_crossing():
    # Verify uniqueness by the proof in Sec. 7.15.
    # A single length-12 word over A_8 suffices. Keeping N arbitrary even
    # >=8 preserves the projection counts and uniqueness certificate.
    word=(1,0,1,2,3,4,0,2,4,1,3,0)
    assert len({frozenset(e) for e in zip(word[1:],word[2:])})==10
    N=8
    vals,union=direct(5,1,2,1,2,True)
    assert vals[1:]==[18,146,616,1274,1315] and union==Fraction(1999,2)
    for i in range(1,6):
        h=10-comb(5-i,2)
        assert vals[i]**7>=146**h
        assert (vals[i]**7==146**h)==(i==2)
    a=[1]+vals[1:]
    # log M is in fact strictly submodular for incomparable subsets here.
    assert all(a[j]**2>a[j-1]*a[j+1] for j in range(1,5))
    assert (N-1)**7>146
    assert Fraction(1999,8*N**10)**7*(N-1)**70<146**10
    print("exact unique crossing optimum: 10 pairs, u=1/7, M=",vals[1:],"4*N^10*mu=",union)
if __name__=="__main__":
    certify_crossing()
```

```text
A5 coupled 2000
maximal witness tuples 3 3 36
maximal witness tuples 3 4 61
maximal witness tuples 3 5 93
maximal witness tuples 4 3 578
A_N^t witness OR 5204
k,n,q,rectangles 3 3 2 15
k,n,q,rectangles 3 3 3 39
k,n,q,rectangles 3 3 4 87
k,n,q,rectangles 6 3 2 43
k,n,q,rectangles 6 3 3 219
k,n,q,rectangles 6 3 4 955
k,n,q,rectangles 8 4 2 36
k,n,q,rectangles 8 4 3 100
k,n,q,rectangles 8 4 4 228
k,n,q,rectangles 12 4 2 84
k,n,q,rectangles 12 4 3 436
k,n,q,rectangles 12 4 4 1908
k,n,q,rectangles 10 5 2 45
k,n,q,rectangles 10 5 3 125
k,n,q,rectangles 10 5 4 285
variable anchors and buckets 1000
two-cut row 30001 240012000000000000/810108005400120001
parity 1 2 [None, 18, 146, 616, 1274, 1315]
parity 1 3 [None, 19, 165, 743, 1593, 1675]
parity 2 2 [None, 33, 273, 1127, 2297, 2338]
parity 2 3 [None, 34, 292, 1254, 2616, 2698]
Symmetric branch tests 360
exact unique crossing optimum: 10 pairs, u=1/7, M= [18, 146, 616, 1274, 1315] 4*N^10*mu= 1999/2
```

</details>


[紙上証明済み・査読通過] **分布を直接変える試験。** 行 $a$ と入力 $x$ の間に $x\in a$ のときだけ関連を置く。
各共同記録に補助分布 $Q_I$ を置くと、価格固定での最小費用は
$$
 \inf_{\nu,A}\left(D_{\rm KL}(\nu\Vert\mu)+\sum_I u_IH(A_I)\right)
 =-\log_2\max_Q\sum_x\mu(x)
       \max_{a:\,x\in a}\prod_{I:u_I>0}Q_I(a_I)^{u_I}.                       \tag{7.17}
$$
行のない点の最大値は 0。実際、各 $H$ を交差エントロピーの最小値と書き、
最小化の順を入れ替える。$Q$ を固定すれば一点ごとに積の最大の行を選べる。
残った密度を総和で割った分布との相対エントロピーの非負性と等号条件から式を得る。
これにより記録の情報量を変える分布と価格の両方を動かした。
この交互最適化で最大値が取れるとの保証はない。


<details>
<summary>分布と価格を交互に動かす。三部門、再登場、出力先、二つの語の結合</summary>

[有限計算で支持された予想] 小さい交代群で入力の全セルを同じ確率になるようにまとめる。
初期価格を単独、共同、無作為に替え、各回 14 段階で、うち四段階において二つの線形計画を解く。
表示の差は順に全価格、全辺への接触を強制、試した非整数価格、単独の半額からの試験の最大値である。
価格を直したときの目的値を再計算して照合する。近似計算での反例探索に限る。

```python
from itertools import combinations, permutations, product
from math import log, exp, fsum
from random import Random
from collections import defaultdict, Counter

R = Random(910142)
def lp(A, b, c, dual=False):
    # max c*x, A*x<=b, x>=0. All b>=0. Bland entering and leaving.
    m,n=len(A),len(c)
    T = [list(map(float,r))+[float(i==j) for j in range(m)]+[float(t)]
         for i,(r,t) in enumerate(zip(A,b))]
    T.append([-v for v in c]+[0.]*(m+1))
    base = list(range(n,n+m))
    for _ in range(5000):
        j = next((j for j,v in enumerate(T[-1][:-1]) if v < -1e-9),None)
        if j is None:
            x = [0.]*(n+m)
            for k, row in zip(base,T): x[k]=max(0.,row[-1])
            return T[-1][-1],T[-1][n:n+m] if dual else x[:n]
        i=min((i for i in range(m) if T[i][j]>1e-10),
              key=lambda i:(round(T[i][-1]/T[i][j],11),base[i]))
        pivot=T[i][j]
        T[i]=p=[v/pivot for v in T[i]]
        base[i]=j
        for k,row in enumerate(T):
            if i!=k and abs(row[j])>1e-12:
                d=row[j]
                T[k]=[v-d*w for v,w in zip(row,p)]
    raise ArithmeticError("too many simplex pivots")

class Search:
    def __init__(self, name, words, rows, size, out=()):
        self.name=name
        assert all(len(w)>=2 and all(i!=j for i,j in zip(w,w[1:]+w[:1])) for w,D in words)
        self.words=[([1<<i | 1<<j for i,j in zip(w,w[1:]+w[:1])],log(D)) for w,D in words]
        self.rows=list(dict.fromkeys((tuple(a),m) for a,m in rows if m))
        self.N=size
        n=len(self.rows[0][0])
        self.n=n
        self.ids=list(range(1,1<<n))
        self.cost={1<<i:log(K/d) for i,(K,d) in enumerate(out) if K>d}
        self.parts={}
        self.counts={}
        for I in self.ids:
            tag={}
            self.parts[I]=[tag.setdefault(tuple(a[i] for i in range(n) if I>>i&1),len(tag))
                           for a,m in self.rows]
            self.counts[I]=len(tag)
        edges=sorted(set(self.cost).union(*(set(e) for e,D in self.words)))
        self.edges=edges
        p=len(self.ids)
        self.A=[]; self.b=[]
        self.dim=p+len(edges)+len(words)
        for j,e in enumerate(edges):
            r=[0]*self.dim; r[p+j]=1
            self.A.append(r[:]);self.b.append(1)
            for i,I in enumerate(self.ids):r[i]=-int(bool(I&e))
            self.A.append(r);self.b.append(0)
        for j,(w,D) in enumerate(self.words):
            for sub in set(combinations(w,len(w)-2)):
                r=[0]*self.dim;r[p+len(edges)+j]=1
                for e in sub:r[p+edges.index(e)]-=1
                self.A.append(r);self.b.append(0)
        self.obj=[self.cost.get(e,0.) for e in edges]+[D for _,D in self.words]
    def rhs(self,u):
        c=lambda e:min(1.,sum(v for I,v in u.items() if I&e))
        return sum(D*sum(sorted(map(c,w))[:-2]) for w,D in self.words)+sum(v*c(e) for e,v in self.cost.items())
    def margins(self,p,I):
        q=[0.]*self.counts[I]
        for j,v in p.items():q[self.parts[I][j]]+=v
        return q
    def bestprice(self,p,full=False):
        H=[-fsum(x*log(x) for x in self.margins(p,I) if x) for I in self.ids]
        if full:
            # Force every edge fully covered, and optimize over fractional prices
            # by duality, so the search cannot retreat to zero prices.
            T=[[int(bool(I&e)) for e in self.edges] for I in self.ids]
            cost,z=lp(T,H,[1.]*len(self.edges),dual=True)
            u={I:min(1.,v) for I,v in zip(self.ids,z) if v>1.e-8}
            assert min(sum(v for I,v in u.items() if I&e) for e in self.edges)>=1.-1.e-6
            assert abs(cost-sum(u.get(I,0.)*v for I,v in zip(self.ids,H)))<1.e-6
            return self.rhs(u)-cost,u
        val,z=lp(self.A,self.b,[-v for v in H]+self.obj)
        u={I:min(1.,v) for I,v in zip(self.ids,z) if v>1e-8}
        check=self.rhs(u)-sum(u.get(I,0.)*v for I,v in zip(self.ids,H))
        assert abs(val-check)<1.e-6,(val,check)
        return check,u
    def sweep(self,q,u):
        L=[0.]*len(self.rows)
        for I,v in u.items():
            r=[v*log(max(x,1.e-90)) for x in q[I]]
            for j,t in enumerate(self.parts[I]):L[j]+=r[t]
        shift=max(L); covered=0
        cnt={};mass={}
        for j in sorted(range(len(L)),key=L.__getitem__,reverse=True):
            S=self.rows[j][1]
            c=S.bit_count() if not covered else (S & ~covered).bit_count()
            if c:
                cnt[j]=c;mass[j]=exp(L[j]-shift)*c
                covered|=S
        Z=fsum(mass.values())
        p={j:x/Z for j,x in mass.items() if x/Z>0.}
        KL=fsum(x*(log(x)+log(self.N/cnt[j])) for j,x in p.items())
        assert abs(sum(p.values())-1.)<1.e-7 and KL>=-1e-8
        return p,KL
    def run(self,starts=22):
        n=self.n
        unit={1<<i:0.5 for i in range(n)}
        pairs={I:1./(2*n-3) for I in self.ids if I.bit_count()==2}
        us=[unit,pairs,{I:1. for I in [self.ids[-1]]}]
        us += [{I:1.} for I in self.ids[:-1]]
        for _ in range(starts):
            u={I:R.choice([1/3,1/2,2/3,1.]) for I in R.sample(self.ids,R.randint(2,min(n+2,len(self.ids))))}
            us.append(u)
        best=(-1.e20,);coveredbest=(-1.e20,);fraction=(-1.e20,);fixed=(-1.e20,);nlp=0;num=0
        for t,u in enumerate(us):
            q={I:[1./self.counts[I]]*self.counts[I] for I in u}
            if t>=3:
                for I in u:
                    q[I]=[R.gammavariate(0.75,1.) for _ in q[I]]
                    z=sum(q[I]);q[I]=[x/z for x in q[I]]
            for step in range(14):
                p,KL=self.sweep(q,u);num+=1
                q={I:self.margins(p,I) for I in u}
                val=self.rhs(u)-KL+sum(u[I]*sum(x*log(x) for x in q[I] if x) for I in u)
                if t==0 and val>fixed[0]:fixed=(val,KL,len(p))
                if any(abs(v-round(v))>1e-5 for v in u.values()) and val>fraction[0]:
                    fraction=(val,KL,len(p),u)
                if step in (0,4,10,13):
                    val,uu=self.bestprice(p);nlp+=1
                    if val-KL>best[0]:best=(val-KL,KL,len(p),uu)
                    full,pu=self.bestprice(p,full=True);nlp+=1
                    if full-KL>coveredbest[0]:coveredbest=(full-KL,KL,len(p),pu)
                    if step==4 and t%2==0:
                        u=pu;q={I:self.margins(p,I) for I in u}
                    if step==10 and uu:
                        u=uu;q={I:self.margins(p,I) for I in u}
        assert best[0] < 1e-7 and coveredbest[0] < 1e-7 and fraction[0] < 1e-7
        print(self.name,"cells",self.N,"rows",len(self.rows),"laws",num,"LP",nlp,
              "gaps",*[round(a[0],5) for a in (best,coveredbest,fraction,fixed)])
        return best

def alternating(n):
    return [p for p in permutations(range(n)) if sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))%2==0]
def mask(s):
    return sum(1<<i for i in s)
def randomset(n,k):
    return mask(R.sample(range(n),k))
def compose(rect,dims):
    # little-endian product of bitsets
    acc=1; size=1
    for m,N in zip(rect,dims):
        assert 0<m<(1<<N)
        if size==1:acc=m;size=N;continue
        full=(1<<N)-1
        if m==full:acc=acc*((1<<(size*N))-1)//((1<<size)-1)
        else:
            b=0
            while m:
                t=m&-m;b|=acc<<(size*(t.bit_length()-1));m-=t
            acc=b
        size*=N
    return acc

def incidence(n,multi=True,thin=0):
    # Variables p=x(0), q=z^-1(0) and middle permutation b; b(p)!=q
    # implies the true word in application order x,b,z avoids identity.
    # Safe middle supports are complements of unions of incidence cells.
    perm=alternating(n)
    cells=[[mask(j for j,p in enumerate(perm) if p[i]==k) for k in range(n)] for i in range(n)]
    groups=[]
    if not thin:
        sizes=range(1,n) if n==5 else [1,2]
        groups+=[[(U,V)] for i in sizes for j in sizes if i+j<=n
                 for U in map(mask,combinations(range(n),i))
                 for V in map(mask,combinations(range(n),j))]
    for _ in range(160 if not thin else thin):
        groups.append([(randomset(n,R.randint(1,2)),randomset(n,R.randint(1,2))) for _ in range(R.randint(1,5))])
    # Allow middle label to have more than one safe endpoint pair.
    rows=[];full=(1<<len(perm))-1
    for group in groups:
        bad=0
        for U,V in group:
            for i in range(n):
                if U>>i&1:
                    for j in range(n):
                        if V>>j&1:bad|=cells[i][j]
        B=full^bad
        if B:
            for U,V in group:
                if multi:rows.append(((U,B,V),compose([B,V,U],[len(perm),n,n])))
    return rows,n*n*len(perm)
def moving_anchor():
    # Each row has its own anchor r; middle labels may arise from many
    # different anchors, or certify several unrelated forbidden subrectangles.
    G=alternating(5)
    group=[]
    rectangles=[[(1<<i,1<<j)] for i in range(5) for j in range(5)]
    for _ in range(33):
        rectangles.append([(randomset(5,R.choice((1,2))),randomset(5,R.choice((1,2))))
                           for _ in range(R.choice([1,2,3]))])
    for pairs in rectangles:
        B=mask(k for k,b in enumerate(G) if all(all(not (U>>i&1 and V>>b[i]&1)
                 for i in range(5)) for U,V in pairs))
        if B:
            for U,V in pairs:
                for r in range(5):
                    X=mask(k for k,x in enumerate(G) if U>>x[r]&1)
                    Z=mask(k for k,z in enumerate(G) if V>>z.index(r)&1)
                    a=(X,B,Z)
                    group.append((a,compose(a,[60]*3)))
    return group,60**3

def noncommuting():
    G=alternating(5);index={p:i for i,p in enumerate(G)}
    inv=[index[tuple(p.index(i) for i in range(5))] for p in G]
    forbidden=[[inv[index[tuple(a[b[i]] for i in range(5))]] for b in G] for a in G]
    S=[R.sample(range(60),R.choice([2,3,5,7,10])) for _ in range(25)]
    rows=[]
    for _ in range(230):
        A,B=R.sample(S,2)
        bad={forbidden[i][j] for i in A for j in B}
        C=((1<<60)-1)^mask(bad)
        if C:
            a=mask(A),mask(B),C
            rows.append((a,compose(a,[60]*3)))
    return rows,60**3

def repeated():
    # Word x,b,c,z. A owns (x,c). It restricts the *pair* (x(0),c).
    # B owns b and C owns z. Choose an arbitrary relation T[p] for b(p).
    # Every perm c in the p-slice sends T[p] away from Q.
    G=alternating(5)
    Tset=[]
    for _ in range(28):
        Tset.append([randomset(5,R.choice([2,3,4,5,5])) for _ in range(5)])
    rows=[]
    for T in Tset:
        B=mask(j for j,b in enumerate(G) if all(T[p]>>b[p]&1 for p in range(5)))
        for Q in range(1,32):
            if not B:continue
            A=mask(p*60+j for j,c in enumerate(G) for p in range(5)
                   if all(not (T[p]>>i&1 and Q>>c[i]&1) for i in range(5)))
            if A:rows.append(((A,B,Q),compose([A,B,Q],[300,60,5])))
    return rows,300*60*5

def outputs():
    rows,N=incidence(5,thin=52); ans=[]
    patterns=[(3,1,3),(6,2,5),(5,2,6),(3,2,3),(5,1,6),(6,1,5)]
    for a,m in rows:
        for b in R.sample(patterns,2):
            ans.append((tuple(zip(a,b)),compose([m,*b],[N,3,2,3])))
    return ans,N*18

def two():
    rows,N=incidence(5,thin=42)
    ans=[]
    # The same owners appear in opposite roles on two independent words.
    for _ in range(73):
        (a,m),(b,t)=R.sample(rows,2)
        names=((a[0],b[1]),(a[1],b[2]),a[2],b[0])
        ans.append((names,compose([m,t],[N,N])))
    return ans,N*N

def run():
    tri=[((0,1,2),3)]
    for n,D in [(5,3),(6,5),(7,6)]:
        rows,N=incidence(n,thin=175 if n==7 else 0)
        Search('A%d-action'%n,[((0,1,2),D)],rows,N).run()
    Search('full-A5',tri,*noncommuting()).run(14)
    Search('A5-ABAC',[((0,1,0,2),3)],*repeated()).run(15)
    Search('A5-cap',tri,*outputs(),out=[(3,2),(2,1),(3,2)]).run(14)
    Search('A5-crossed',tri+[((3,0,1),3)],*two()).run(8)
    Search('A5-moving',tri,*moving_anchor()).run(15)
if __name__=='__main__':run()
```

```text
A5-action cells 1500 rows 998 laws 434 LP 248 gaps -0.22314 -1.93794 -1.90711 -2.34341
A6-action cells 12960 rows 851 laws 434 LP 248 gaps -0.18232 -1.50408 -1.31455 -2.1564
A7-action cells 123480 rows 520 laws 434 LP 248 gaps -0.1554 -1.4557 -1.4557 -1.59867
full-A5 cells 216000 rows 190 laws 322 LP 184 gaps -0.76064 -3.76121 -3.82284 -3.78507
A5-ABAC cells 90000 rows 540 laws 336 LP 192 gaps -0.47267 -2.22562 -2.22562 -2.25419
A5-cap cells 27000 rows 287 laws 322 LP 184 gaps -0.7023 -1.93794 -1.93794 -1.94301
A5-crossed cells 2250000 rows 72 laws 350 LP 200 gaps -3.70133 -4.28135 -4.28135 -4.2839
A5-moving cells 216000 rows 430 laws 336 LP 192 gaps -0.01681 -1.93794 -1.93794 -2.34341
```

</details>


<details>
<summary>大きい交代群で行内でも始点を替える。固定始点を持たない行だけでも試す</summary>

[有限計算で支持された予想] 単独の価格を各 $1/2$ とし、$n$ 点の交代群の三角形で
三つの始点を試す。両端の像と逆像を各 $s$ 点の二色と残りで記録する。
中央が送らない色の組が少なくとも一つの始点で現れるようにする。
両端のこの関係の極大直積を列挙し、全行、共通の始点のない行だけの二回を調べる。
$20\le n\le1001$ の八組で各七初期値、各 22 回。$D$ に上界 $n-1$ を使う。数値探索である。

```python
from itertools import product
from collections import defaultdict
from random import Random
from math import comb, log, sqrt, fsum
from functools import lru_cache
R=Random(87422)
def bits(x):
    while x:
        t=x&-x;yield t.bit_length()-1;x-=t
def mask(s):
    return sum(1<<j for j in s)
def endpoint(n,s,m):
    # x(0..m-1) or z^-1(0..m-1), projected to two s-point colors + residual
    ans=[]
    for w in product(range(3),repeat=m):
        N=[s,s,n-2*s]; p=1.
        for i,k in enumerate(w):
            p*=N[k]/(n-i);N[k]-=1
        ans.append(p)
    assert abs(sum(ans)-1)<1.e-10
    return ans
def middle(n,s):
    # bit i*2+j is set if b maps *no* point of color i to color j.
    # Expose the two disjoint images, each size s; uniform also for A_n.
    d={(s,s,0):1.}
    for j in range(2):
        nx=defaultdict(float)
        N=n-s*j
        for (u,v,t),p in d.items():
            for a in range(min(u,s)+1):
                for b in range(min(v,s-a)+1):
                    mass=comb(u,a)*comb(v,b)*comb(N-u-v,s-a-b)/comb(N,s)
                    if mass:nx[u-a,v-b,t|(((a==0)+2*(b==0))<<(j*2))]+=p*mass
        d=nx
    probs=[0.]*16
    for (u,v,t),p in d.items():probs[t]+=p
    assert abs(sum(probs)-1.)<1.e-10
    return probs

def construct(m):
    # For each family of forbidden color pairs T, graph on endpoint signatures:
    # legal iff there EXISTS an anchor with the forbidden colors. A rectangle
    # can use different anchors at different points, even in one fixed row.
    # Enumerate intersections of graph neighborhoods and complete bicliques.
    W=list(product(range(3),repeat=m)); allv=(1<<len(W))-1
    incidences=[[sum(1<<(2*i+j) for i,j in set(zip(x,z)) if i<2 and j<2)
                 for z in W] for x in W]
    rows=[];noanchor=[]
    for T in range(1,16):
        neigh=[mask(j for j,t in enumerate(a) if t&T) for a in incidences]
        common={allv}
        for b in neigh:common.update([x&b for x in common])
        for V in sorted(common):
            if not V:continue
            U=mask(j for j,b in enumerate(neigh) if b&V==V)
            if not U:continue
            # Test whether some marker alone certifies every endpoint pair.
            rigid=any(all(i<2 and j<2 and T>>(2*i+j)&1
                      for i in {W[t][k] for t in bits(U)} for j in {W[t][k] for t in bits(V)})
                      for k in range(m))
            rows.append((U,T,V))
            if not rigid:noanchor.append((U,T,V))
    return rows,noanchor
def prepare(rows,m):
    # Rows with identical local labels are charged jointly per owner.
    tags=[{} for i in range(3)]
    names=[tuple(t.setdefault(a,len(t)) for t,a in zip(tags,row)) for row in rows]
    p=[mask(k for k,(u,t,v) in enumerate(rows) if u>>j&1) for j in range(3**m)]
    q=[mask(k for k,(u,t,v) in enumerate(rows) if v>>j&1) for j in range(3**m)]
    b=[mask(k for k,(u,t,v) in enumerate(rows) if t&j==t) for j in range(16)]
    return names,list(map(len,tags)),p,q,b
def measure(data,n,s,m):
    names,sizes,p,q,b=data
    w=endpoint(n,s,m); y=middle(n,s)
    endpoints=defaultdict(float); omega=defaultdict(float)
    for a,x in zip(p,w):
        for c,z in zip(q,w):
            if a&c:endpoints[a&c]+=x*z
    for ac,xz in endpoints.items():
        for t,r in zip(b,y):
            if t&ac and r:omega[t&ac]+=xz*r
    return tuple(omega),tuple(omega.values())

@lru_cache(maxsize=2)
def transpose(signatures,rows):
    # transpose cell->eligible rows once so an entire selected row can
    # claim its cells with one bitwise operation, regardless of overlaps.
    rectangles=[0]*rows
    for j,k in enumerate(signatures):
        tag=1<<j
        for i in bits(k):rectangles[i]|=tag
    return rectangles
def run(data,m,n,s,starts):
    names,sizes,*_=data
    cells,p0=measure(data,n,s,m)
    rectangles=transpose(cells,len(names))
    best=(-1.e50,);nl=0
    for seed in range(starts):
        laws=[[1./d]*d for d in sizes]
        if seed:
            for l in range(3):
                a=[R.gammavariate(.35+seed/5,1.) for i in laws[l]]
                norm=sum(a);laws[l]=[x/norm for x in a]
        for epoch in range(22):
            nl+=1
            V=[sqrt(laws[0][i]*laws[1][j]*laws[2][k]) for i,j,k in names]
            mass={}
            unseen=(1<<len(cells))-1
            for i in sorted(range(len(names)),key=V.__getitem__,reverse=True):
                if not V[i] or not unseen:break
                new=rectangles[i]&unseen
                if new:
                    unseen^=new
                    mass[i]=fsum(p0[j] for j in bits(new))
            z=fsum(V[j]*v for j,v in mass.items())
            KL=fsum(v*V[j]/z*log(V[j]/z) for j,v in mass.items())
            assert KL>=-1.e-8
            laws=[[0.]*d for d in sizes]
            for j,v in mass.items():
                for l,a in enumerate(names[j]):laws[l][a]+=v*V[j]/z
            H=[-fsum(x*log(x) for x in w if x) for w in laws]
            gap=log(n-1)-KL-.5*sum(H)
            assert gap>=log(n-1)+log(z)-1.e-7
            if gap>best[0]:best=gap,KL,H,len(mass)
    assert best[0] < 1e-7
    print('A%d s=%d cells=%d laws=%d sampled gap %.6f'%
          (n,s,len(cells),nl,best[0]))
    return best
def main():
    m=3
    rows,switch=construct(m)
    print('maximal endpoint bicliques',len(rows),'without a common anchor',len(switch),flush=True)
    for family in [rows,switch]:
        data=prepare(family,m)
        print('local labels',data[1],flush=True)
        for n,s in [(20,3),(25,5),(51,4),(83,7),(101,10),(257,10),(503,16),(1001,23)]:
            run(data,m,n,s,7)
if __name__=='__main__':main()
```

```text
maximal endpoint bicliques 4582 without a common anchor 4519
local labels [2156, 15, 2156]
A20 s=3 cells=4184 laws=154 sampled gap -1.299736
A25 s=5 cells=4184 laws=154 sampled gap -1.283274
A51 s=4 cells=4184 laws=154 sampled gap -1.195890
A83 s=7 cells=4184 laws=154 sampled gap -1.183059
A101 s=10 cells=4184 laws=154 sampled gap -1.119734
A257 s=10 cells=4184 laws=154 sampled gap -1.081198
A503 s=16 cells=4184 laws=154 sampled gap -1.053352
A1001 s=23 cells=4184 laws=154 sampled gap -1.041000
local labels [2147, 15, 2147]
A20 s=3 cells=4064 laws=154 sampled gap -2.020162
A25 s=5 cells=4064 laws=154 sampled gap -2.303759
A51 s=4 cells=4064 laws=154 sampled gap -2.020313
A83 s=7 cells=4064 laws=154 sampled gap -2.362648
A101 s=10 cells=4064 laws=154 sampled gap -2.640726
A257 s=10 cells=4064 laws=154 sampled gap -2.071823
A503 s=16 cells=4064 laws=154 sampled gap -2.188520
A1001 s=23 cells=4064 laws=154 sampled gap -2.212005
```

</details>


<details>
<summary>公開変更の有限次数での代入を総当たりし、許可関係の係数加群も基底の議論と独立に作る</summary>

[有限計算で支持された予想] 八つの環で、一欄の書き込みと公開の変更量を返す関数の 804,672 組を調べる。
さらに 1–9 乗の座標変換と、位数 4 の三環で六枝の係数を直接生成し消滅条件を全て比較する。

```python
from itertools import product


def tables(n, add, mul):
    def table(op):
        return [bytes(op(a, b) for b in range(n)) for a in range(n)]
    return table(add), table(mul)


def rings():
    for n, d in ((2, 7), (4, 4), (6, 3), (8, 3), (12, 2)):
        yield f"Z/{n}", n, 1, d, tables(n, lambda x, y: (x+y) % n,
                                         lambda x, y: (x*y) % n)
    yield "F2 x F2", 4, 3, 4, tables(4, int.__xor__, int.__and__)
    # F2 + V with V^2 = 0 and dim V = 1, 2.
    def square_zero(a, b):
        return (a * (b & 1)) ^ (b * (a & 1)) ^ (a & b & 1)
    for n, d in ((4, 4), (8, 3)):
        yield f"square-zero-{n}", n, 1, d, tables(n, int.__xor__, square_zero)


def test_jets(name, n, one, d, ops):
    add, mul = ops
    jets = list(product(range(n), repeat=d))
    t = (one,) + (0,)*(d-1)
    units = {a for a in range(n) if one in mul[a]}
    inverse = {}
    for q in jets:
        # q[0] is the coefficient of t.  Build q,q^2,...,q^d.
        powers = [q]
        for exponent in range(2, d+1):
            row = [0] * d
            for i in range(exponent-2, d-1):
                for j in range(d-i-1):
                    row[i+j+1] = add[row[i+j+1]][mul[powers[-1][i]][q[j]]]
            powers.append(row)
        if q[0] in units:
            assert all(p[k] in units for k, p in enumerate(powers))
        # Try EVERY pair of input write q and output series f.
        count = 0
        for f in jets:
            for k in range(d):
                coeff = 0
                for j in range(k+1):
                    coeff = add[coeff][mul[f[j]][powers[j][k]]]
                if coeff != t[k]:
                    break
            else:
                # A given public coordinate f cannot encode two writes.
                assert f not in inverse and f[0] in units and q[0] in units
                inverse[f] = q
                count += 1
        assert count == int(q[0] in units)
    assert all(inverse[q] == f for f, q in inverse.items())
    print(f"{name:15s} order={d} pairs={len(jets)**2:6d} sections={len(inverse)}")


def test_module(name, add):
    # Variables z_i are the independent sums of changes; m=(2,3,1).
    # Extra unmarked variables do not affect any color mask.
    relation = ((0, 0, 0), (0, 0, 1), (0, 1, 1),
                (1, 0, 1), (1, 1, 0), (1, 2, 1))
    n, size = len(relation), len(add)
    total = (1 << n) - 1
    results = []
    for active in range(8):
        # Enumerate all possible nonzero indicator products at the degree
        # that uses the threshold m_i on active colors and zero elsewhere.
        choices = [([-1] + list(range(k))) if active >> i & 1 else [-1]
                   for i, k in enumerate((2, 3, 2))]
        generators = set()
        atoms = set()
        for pattern in product(*choices):
            mask = sum(1 << k for k, x in enumerate(relation)
                       if all(c < 0 or c == x[i] for i, c in enumerate(pattern)))
            if mask:
                generators.add(mask)
                if sum((c >= 0) << i for i, c in enumerate(pattern)) == active:
                    atoms.add(mask)
        assert sum(atoms) == total
        # Directly generate the additive coefficient group.
        domain = {(0,) * n}
        for mask in sorted(generators):
            domain = {tuple(add[t][a] if mask >> i & 1 else t
                            for i, t in enumerate(row))
                      for row in domain for a in range(size)}
        assert len(domain) == size**len(atoms)
        supports = [sum((v != 0) << i for i, v in enumerate(row)) for row in domain]
        # Compute actual kernels.  Index by the largest possible support.
        kernel = {}
        for t in range(1 << n):
            allowed = sum(b for b in atoms if not b & t)
            bits = sum(1 << j for j, s in enumerate(supports) if not s & t)
            assert kernel.setdefault(allowed, bits) == bits
        assert len(kernel) == 2**len(atoms)
        for s, a in kernel.items():
            for t, b in kernel.items():
                assert a & b == kernel[s & t]
                # The sum is contained in the union-support kernel.
                # Check equality via the finite additive group formula.
                assert (a.bit_count() * b.bit_count() ==
                        (a & b).bit_count() * kernel[s | t].bit_count())
                for u in kernel:
                    assert kernel[s & (t | u)] == kernel[(s & t) | (s & u)]
        results.append((len(domain), len(kernel)))
    print(name, "active masks 0..7, (coefficients, kernels)", results)


def test_change_of_variables(name, n, one, _d, ops):
    # Keep every coefficient in the original r coordinates, including
    # cross terms annihilated by the characteristic. Then substitute
    # r_1=z-r_2-r_3; the output should reduce to the single monomial z^m.
    add, mul = ops
    minus_one = next(a for a in range(n) if add[a][one] == 0)
    base = {(0, 0, 0): one}
    r = [{tuple(int(i == j) for j in range(3)): one} for i in range(3)]
    sigma = {e: one for t in r for e in t}
    trans = {e: (one if e[0] else minus_one) for e in sigma}

    def multiply(p, q):
        out = {}
        for i, a in p.items():
            for j, b in q.items():
                e = tuple(x+y for x, y in zip(i, j))
                out[e] = add[out.get(e, 0)][mul[a][b]]
        return {e: a for e, a in out.items() if a}

    raw = base
    counts = []
    for m in range(1, 10):
        raw = multiply(raw, sigma)
        counts.append(len(raw))
        final = {}
        for e, a in raw.items():
            term = {(0, e[1], e[2]): a}
            for _ in range(e[0]):
                term = multiply(term, trans)
            for i, c in term.items():
                final[i] = add[final.get(i, 0)][c]
        assert {i: a for i, a in final.items() if a} == {(m, 0, 0): one}
    print(name, "raw monomial counts for m=1..9", counts)


if __name__ == "__main__":
    for args in rings():
        test_jets(*args)
        test_change_of_variables(*args)
        if args[1] == 4:
            test_module(args[0], args[-1][0])
```

```text
Z/2             order=7 pairs= 16384 sections=64
Z/2 raw monomial counts for m=1..9 [3, 3, 9, 3, 9, 9, 27, 3, 9]
Z/4             order=4 pairs= 65536 sections=128
Z/4 raw monomial counts for m=1..9 [3, 6, 10, 6, 18, 19, 33, 6, 18]
Z/4 active masks 0..7, (coefficients, kernels) [(4, 2), (16, 4), (64, 8), (1024, 32), (16, 4), (256, 16), (1024, 32), (4096, 64)]
Z/6             order=3 pairs= 46656 sections=72
Z/6 raw monomial counts for m=1..9 [3, 6, 9, 9, 18, 12, 30, 36, 9]
Z/8             order=3 pairs=262144 sections=256
Z/8 raw monomial counts for m=1..9 [3, 6, 10, 15, 21, 28, 36, 15, 45]
Z/12            order=2 pairs= 20736 sections=48
Z/12 raw monomial counts for m=1..9 [3, 6, 10, 12, 21, 22, 36, 36, 18]
F2 x F2         order=4 pairs= 65536 sections=64
F2 x F2 raw monomial counts for m=1..9 [3, 3, 9, 3, 9, 9, 27, 3, 9]
F2 x F2 active masks 0..7, (coefficients, kernels) [(4, 2), (16, 4), (64, 8), (1024, 32), (16, 4), (256, 16), (1024, 32), (4096, 64)]
square-zero-4   order=4 pairs= 65536 sections=128
square-zero-4 raw monomial counts for m=1..9 [3, 3, 9, 3, 9, 9, 27, 3, 9]
square-zero-4 active masks 0..7, (coefficients, kernels) [(4, 2), (16, 4), (64, 8), (1024, 32), (16, 4), (256, 16), (1024, 32), (4096, 64)]
square-zero-8   order=3 pairs=262144 sections=256
square-zero-8 raw monomial counts for m=1..9 [3, 3, 9, 3, 9, 9, 27, 3, 9]
```

</details>


<details>
<summary>集計先の演算だけを変えて二案の未知接続を調べる</summary>

[有限計算で支持された予想] 集計先 2–4 種類で全体を使わない射影の全被覆、
3–8 種類で包含関係にない二つの極大候補を調べる。
対の型で一先ずつに分かれた後の被覆数は各先での独立な選択を使って数えた。
(7.11) の二入力で木の両端を追跡し、(7.12) は各行の閉性と照合する。

```python
from itertools import permutations, product


def bits(mask):
    return [j for j in range(mask.bit_length()) if mask >> j & 1]


def covers(n, proper):
    full = (1 << n) - 1
    rows = tuple(range(1, full + (not proper)))
    for subset in range(1 << len(rows)):
        family = [rows[i] for i in bits(subset)]
        union = 0
        for row in family:
            union |= row
        if union == full:
            yield family


def max_image(s, t, order):
    rank = {a: i for i, a in enumerate(order)}
    out = 0
    for a, b in product(bits(s), bits(t)):
        out |= 1 << (a if rank[a] > rank[b] else b)
    return out


def all_projected_covers(n):
    full = (1 << n) - 1
    rows = range(1, full)
    needed = {(s, t): {max_image(s, t, order)
                       for order in permutations(range(n))}
              for s, t in product(rows, repeat=2)}
    total, passed = 0, 0
    for family in covers(n, True):
        total += 1
        down = {m for m in rows if any(m & ~s == 0 for s in family)}
        ok = all(needed[s, t] <= down for s, t in product(family, repeat=2))
        assert ok == all(s.bit_count() == 1 for s in family)
        passed += ok
    print(f"K={n} projected nonempty proper covers={total} max survivors={passed}")


def maximal_pair_witnesses(n):
    # Distinct maximal sets in a cover are incomparable.  If one has
    # at least two elements, force a strict superset of the other.
    full = (1 << n) - 1
    counts = [0, 0]
    for s, t in product(range(1, full), repeat=2):
        if s.bit_count() < 2 or not s & ~t or not t & ~s:
            continue
        common = s & t
        if common:
            first = [bits(common)[0]]
        else:
            first = [bits(s)[0], bits(t)[0]]
        order = first + [i for i in range(n) if i not in first]
        image = max_image(s, t, order)
        assert not t & ~image and image & ~t
        counts[bool(common)] += 1
    print(f"K={n} maximal pair obstructions (disjoint, overlapping)={counts}")


def switch_closure(g, h, a, b):
    # Start with a row containing (g,a) and (h,a). Pair it with any
    # row containing (h,b), using the same second input twice.
    def op(x, y):
        return (x[0], x[1] if x[0] == g else y[1])

    states = {(0, 0, (g, a), (h, a)), (1, 1, (h, b), (h, b))}
    while True:
        more = {(l, r, op(x1, y1), op(x2, y2))
                for (l, _, x1, x2), (_, r, y1, y2) in product(states, repeat=2)}
        if more <= states:
            break
        states |= more
    admissible = {(x, y) for l, r, x, y in states if (l, r) == (0, 1)}
    assert admissible == {((g, a), (h, b))}
    return len(states)


def local_flat_test(g_size, k, paired_mode):
    # A stronger obstruction uses only the extension condition on (row,row).
    # In paired mode compare whole input pairs, in split mode only a.
    # A discrepancy sets the a coordinate to a chosen missing value.
    carrier = list(product(range(g_size), range(k)))
    counts = [0, 0]
    all_closed = set(range(1, 1 << len(carrier)))
    for missing in range(k):
        def op(x, y):
            same = x == y if paired_mode else x[1] == y[1]
            return (x[0], x[1] if same else missing)

        # Associative idempotent, both projections on equal inputs.
        # Any term using both leaves gives the missing label on a discrepancy.
        for x in carrier:
            assert op(x, x) == x
        for x, y, z in product(carrier, repeat=3):
            assert op(op(x, y), z) == op(x, op(y, z))
        for x, y in product(carrier, repeat=2):
            if missing in (x[1], y[1]):
                assert op(x, y)[1] == missing

        for mask in range(1, 1 << len(carrier)):
            row = [carrier[i] for i in bits(mask)]
            labels = {x[1] for x in row}
            closed = all(op(x, y) in row for x, y in product(row, repeat=2))
            if not closed:
                all_closed.discard(mask)
            if len(labels) == k or min(set(range(k))-labels) != missing:
                continue
            if not paired_mode and len(row) != len({x[0] for x in row}) * len(labels):
                continue
            singleton = len(row if paired_mode else labels) == 1
            assert singleton == closed
            counts[closed] += 1
    print(f"flat test paired={paired_mode} |G|={g_size},K={k}, "
          f"proper nonempty rows (rejected, accepted)={counts}")
    if paired_mode:
        # Stronger conclusion: if a pair row is not a singleton, it is a
        # union of entire g-fibers. Missing only (g,b) for a single g is
        # already enough: supply that g on the left and choose top b.
        full_fibers = {sum(1 << i for i, (g, a) in enumerate(carrier)
                           if subset >> g & 1)
                       for subset in range(1, 1 << g_size)}
        singletons = {1 << i for i in range(len(carrier))}
        assert all_closed == full_fibers | singletons
        print(f"pair rows closed under every flat test={len(all_closed)} "
              f"of {(1 << len(carrier))-1}")


def paired(g_size, k):
    # Max survivors have a unique a per row.  For each a the g sets
    # form an arbitrary cover. All k covers can be chosen independently.
    n = passed = 0
    states = set()
    for family in covers(g_size, False):
        n += 1
        bad = next((s for s in family if s.bit_count() > 1), None)
        if bad is None:
            passed += 1
        else:
            # For any other a-cover, h belongs to at least one row.
            g, h = bits(bad)[:2]
            states.add(switch_closure(g, h, 0, 1))
    assert passed == 1
    print(f"paired |G|={g_size},K={k}, covers={n**k}, "
          f"switch survivors={passed**k}, tree state counts={sorted(states)}")


if __name__ == "__main__":
    for n in range(2, 5):
        all_projected_covers(n)
    for n in range(3, 9):
        maximal_pair_witnesses(n)
    for g, k in ((2, 2), (3, 3), (4, 2)):
        paired(g, k)
    for paired_mode in (False, True):
        local_flat_test(3, 4, paired_mode)
```

```text
K=2 projected nonempty proper covers=1 max survivors=1
K=3 projected nonempty proper covers=45 max survivors=1
K=4 projected nonempty proper covers=15913 max survivors=1
K=3 maximal pair obstructions (disjoint, overlapping)=[3, 6]
K=4 maximal pair obstructions (disjoint, overlapping)=[22, 60]
K=5 maximal pair obstructions (disjoint, overlapping)=[105, 390]
K=6 maximal pair obstructions (disjoint, overlapping)=[416, 2100]
K=7 maximal pair obstructions (disjoint, overlapping)=[1491, 10206]
K=8 maximal pair obstructions (disjoint, overlapping)=[5034, 46620]
paired |G|=2,K=2, covers=25, switch survivors=1, tree state counts=[5]
paired |G|=3,K=3, covers=1295029, switch survivors=1, tree state counts=[5]
paired |G|=4,K=2, covers=1043096209, switch survivors=1, tree state counts=[5]
flat test paired=False |G|=3,K=4, proper nonempty rows (rejected, accepted)=[70, 28]
flat test paired=True |G|=3,K=4, proper nonempty rows (rejected, accepted)=[1682, 12]
pair rows closed under every flat test=19 of 4095
```

</details>


[反証済み no-go] **辺の残し方。** (7.1) で $k_w-2$ の代わりに $k_w-1$ 本を残す強化は、
三部門一語一行で既に偽である。$A_{32}$ で一点を半分の集合に送り、次の操作の逆で
別の一点をその外に送り、最後の操作でその別の一点を始点に戻す。
積は単位元でない。この行の確率は $1/(4\cdot32)$。全体に価格 1 を付け、
$D\ge15$ を使うと二辺の式は $225/128>1$ を与える。
長さ 2 まで許せば、二位置で原点の像と逆像を二つの半分に分けるだけでも
$15/4>1$ で破れる。出力先の係数は、語の検査なしで $K$ 個中ちょうど $d$ 個を含む一行を使い、
価格 1 とすれば等号なので増やせない。

[紙上証明済み・査読通過] **非一様な候補。** §7.2 で未使用候補を除く操作は省略しても、
$\alpha_i$ の最大値を全候補で測れば同じ証明である。次の二値の試験ではこの形を使う。
三値の出力先を付けた試験と線形形式の試験では、許可関係を群の検査の全通過組とし、
一手順で使う範囲の族は、試験の各範囲と単点から空でない部分集合を全て取って定める。


<details>
<summary>同じ入力の二重計上と、二値の全ての安全な行族</summary>

[有限計算で支持された予想] §7.3 の反例を $A_5$ の全 216,000 入力、価格は全部門の共同記録に 1 でも検査。
二値では群への全ての局所写像、与えた重み、1,090 行族、価格 0、1/2、1 で 29,430 件を調べる。

```python
from collections import Counter
from fractions import Fraction as Q
from itertools import product, permutations, combinations
from math import prod
from random import Random


def compose(g,h):
    return tuple(g[i] for i in h)


def alternating_five():
    return tuple(g for g in permutations(range(5))
                 if sum(x>y for i,y in enumerate(g) for x in g[:i])%2 == 0)


def split_test():
    # Reference A5 has irreducible complex character degrees 1,3,3,4,5.
    # For this strict violation even D>1 suffices, certified by perfectness.
    G = alternating_five()
    n = len(G)
    assert n == 60
    identity = tuple(range(5))
    inv = {g:tuple(g.index(i) for i in range(5)) for g in G}
    comm = {compose(compose(g,h), inv[compose(h,g)]) for g,h in product(G,repeat=2)}
    assert comm == set(G)
    # X_i=G, phi_i=psi_i=id, rho and lambda_i uniform. S_i=singletons.
    # Each safe input is one row, all audited at price 1. g and z each
    # identify the full input; hence positive marginal masses are 1/n^3.
    rows = sum(compose(compose(a,b),c) != identity for a,b,c in product(G,repeat=3))
    v = n**3
    mass = Q(rows,v)
    bG, bZ, b = v*Q(1,v), Q(1,v)/Q(1,v), v*Q(1,v)/Q(1,v)
    lhs = mass*3*n**3
    assert bG*bZ*rows < lhs <= b*rows
    print('A5 marginal failure', dict(rows=rows, bG=bG,bZ=bZ,b=b,lhs=lhs,
                                       separated=bG*bZ*rows,joint=b*rows))
def subsets(n):
    return [tuple(i for i in range(n) if b>>i&1) for b in range(1,1<<n)]


def check_ratio(mass,b,alpha,words,Ms,prices,denom):
    # prices[I] is denom*u_I, labels for I are sorted tuples.
    def c(P):
        return min(denom,sum(t for I,t in prices.items() if any(j in P for j in I)))
    a=Q(mass,b)**denom
    for w,D in words:
        costs=sorted(c({w[i-1],w[i]}) for i in range(len(w)))
        a*=D**sum(costs[:-2])
    for i,z in enumerate(alpha):
        a/=z**c({i})
    for I,t in prices.items():
        a/=Ms[I]**t
    return a


def projection_counts(rows,n):
    return {I:len({tuple(r[i] for i in I) for r in rows}) for I in subsets(n)}


def exhaustive_binary():
    # X0=X1={0,1}. For every pair of binary phi maps, take R maximal
    # nonidentity-word domain. Every nonempty family of safe boxes is tested.
    # S_i generated by the row components, plus singletons. Minimizes alpha.
    # psi_i=id, lambda_0=(1/5,4/5), lambda_1=(2/3,1/3).
    X=tuple(product(range(2),repeat=2))
    L=((1,4),(2,1)); W={x:(1,2,5,3)[i] for i,x in enumerate(X)}
    # W unnormalized is fine: rho and b have the same normalization.
    count=fam=0
    best=0
    masks=subsets(2)
    tests=[{I:t for I,t in zip(masks,vec) if t} for vec in product(range(3),repeat=3)]
    for phi in product(product(range(2),repeat=2),repeat=2):
        R={x for x in X if phi[0][x[0]]!=phi[1][x[1]]}
        if not R: continue
        b=max(Q(4*W[x]*15,L[0][x[0]]*L[1][x[1]]) for x in R)
        boxes=[r for r in product(masks,repeat=2) if set(product(*r))<=R]
        for idx in subsets(len(boxes)):
            fam+=1
            rows=[boxes[i] for i in idx]
            U=set().union(*(set(product(*r)) for r in rows))
            m=sum(W[x] for x in U)
            alpha=[Q(max([max(L[i])]+[sum(L[i][j] for j in r[i]) for r in rows]),sum(L[i]))
                   for i in range(2)]
            Ms=projection_counts(rows,2)
            for t in tests:
                s=check_ratio(m,b,alpha,[((0,1),1)],Ms,t,2)
                assert s<=1,(phi,rows,t,s)
                best=max(best,s); count+=1
    print('binary all safe families',fam,'checks',count,'max squared ratio',best)


if __name__=='__main__':
    split_test()
    exhaustive_binary()
```

```text
A5 marginal failure {'rows': 212400, 'bG': Fraction(1, 1), 'bZ': Fraction(1, 1), 'b': Fraction(216000, 1), 'lhs': Fraction(637200, 1), 'separated': Fraction(212400, 1), 'joint': Fraction(45878400000, 1)}
binary all safe families 1090 checks 29430 max squared ratio 1/16
```

</details>


<details>
<summary>三つの補助値の偏りと、同じ部門が別の位置で受け持つ群元の連動</summary>

[有限計算で支持された予想] 七種類の語族を各 110 回。全入力に群の一様分布と各出力先の所定の分布の積を使う。
各部門での価格の合計が分母単位で上限を越える部門だけを含む項は一単位下げても
全ての辺と出力先の価格が変わらない。この重複を除いて分母 2、3、4 の格子を検査。
1,505,790 件を整数で比較し、表示の比だけ小数に直す。

```python
from itertools import permutations, product
from functools import cache
from fractions import Fraction as Q
from random import Random
from math import prod

rng=Random(6061944)
G=[p for p in permutations(range(5)) if sum(x>y for i,y in enumerate(p) for x in p[:i])%2==0]
N=len(G)
assert N==60
idx={g:i for i,g in enumerate(G)}
mul=[[idx[tuple(g[j] for j in h)] for h in G] for g in G]
inv=[r.index(0) for r in mul]
full=(1<<N)-1
allpair=(1<<(N*N))-1
def bits(mask):
    while mask:
        k=mask&-mask
        yield k.bit_length()-1
        mask^=k
def mask(items):
    return sum(1<<i for i in items)
@cache
def pair(x,y):
    return sum(y<<(i*N) for i in bits(x))
@cache
def trans(i,j):
    return mask(t for t,g in enumerate(G) if g[i]==j)
@cache
def join_masks(m):
    return (1,m[0],pair(*m))[len(m)] if len(m)==2 else m[0] if m else 1

def path_box(w,parties,gap,cut,pts):
    # Missing p_gap is replaced by two incompatible subsets of [5].
    # g_j maps p_j to p_{j-1}; a product equal to identity would force
    # g_{gap+1}(p_{gap+1})=g_gap^{-1}(p_{gap-1}).
    ms=[]
    for j in range(len(w)):
        if j==gap:
            s=sum(trans(v,pts[j-1]) for v in bits(cut))
        elif j==(gap+1)%len(w):
            s=full^sum(trans(pts[j],v) for v in bits(cut))
        else: s=trans(pts[j],pts[j-1])
        ms.append(s)
    return tuple(join_masks(tuple(ms[j] for j,i in enumerate(w) if i==a)) for a in range(parties))

def xor_box(w,parties,P):
    # g b h d. With b(t)=s and d(v)=u, product=1 would imply
    # [g(s)=v] iff [h(u)=t]. The repeated party enforces XOR.
    t,s,v,u=P
    Y,Z=trans(s,v),trans(u,t)
    A=pair(Y,full^Z)|pair(full^Y,Z)
    B,C=trans(t,s),trans(v,u)
    return ((A,pair(B,C)) if w[-1]==1 else (A,B,C))+(1,)*(parties-1-max(w))

@cache
def class_box(left,right,parties):
    # g b h d, d=L b^{-1} R. If product=1 then Rg and (hL)^{-1}
    # are conjugate. Neither party's support need be a product over its slots.
    conjug=[{mul[mul[b][j]][inv[b]] for b in range(N)} for j in range(N)]
    A=mask(g*N+h for g in range(N) for h in range(N)
           if mul[right][g] not in conjug[inv[mul[h][left]]])
    B=mask(b*N+mul[mul[left][inv[b]]][right] for b in range(N))
    return (A,B)+(1,)*(parties-2)

def verify(w,a):
    # Check every potential product-one tuple by solving for the last slot.
    if w==(0,1,2):
        for g in bits(a[0]):
            for h in bits(a[1]): assert not (a[2]>>inv[mul[g][h]]&1)
    if w in ((0,1,0,2),(0,1,0,1)):
        if w[-1]==1:
            possible=[(a[1]>>(b*N))&full for b in range(N)]
        else:
            possible=[a[2] if a[1]>>b&1 else 0 for b in range(N)]
        maps=[(b,x) for b,x in enumerate(possible) if x]
        for t in bits(a[0]):
            g,h=divmod(t,N)
            for b,x in maps:
                assert not (x>>inv[mul[mul[g][b]][h]]&1)

@cache
def prices(n,d):
    I=tuple(range(1,1<<n))
    candidates=[]
    for u in product(range(d+1),repeat=len(I)):
        loads=tuple(sum(t for j,t in zip(I,u) if j>>i&1) for i in range(n))
        good=mask(i for i,x in enumerate(loads) if x<=d)
        if any(t and not j&good for j,t in zip(I,u)): continue
        c=(0,)+tuple(min(d,sum(t for j,t in zip(I,u) if j&m)) for m in I)
        candidates.append((u,c))
    return candidates

@cache
def exponents(W,n,d):
    out=[]
    for u,c in prices(n,d):
        f=sum(sum(sorted(c[(1<<w[i-1])|(1<<w[i])] for i in range(len(w)))[:-2]) for w in W)
        out.append((u,tuple(c[1<<i] for i in range(n)),3**f))
    return out

def intersect(a,b):
    return tuple(tuple(x&y for x,y in zip(u,v)) for u,v in zip(a,b))
def union_mass(rows,L,V):
    # Exact inclusion-exclusion over row intersections compressed by party.
    # Each local component is a tuple over z of tuples of position masks per word.
    @cache
    def wt(i,v):
        return sum(l*prod(x.bit_count() for x in part) for l,part in zip(L[i],v))
    def recur(start,T):
        count=0
        for j in range(start,len(rows)):
            r=rows[j] if T is None else tuple(intersect(x,y) for x,y in zip(rows[j],T))
            a=prod(wt(i,x) for i,x in enumerate(r))
            if a: count+=a-recur(j+1,r)
        return count
    return Q(recur(0,None),V*prod(map(sum,L)))

def world(W,case):
    n=1+max(max(w) for w in W)
    L=tuple(rng.choice(((1,1,1),(3,2,1),(1,7,1))) for _ in range(n))
    V=N**sum(map(len,W))
    base=[]
    for w in W:
        params=[]
        gap=rng.randrange(len(w))
        cut=rng.choice((3,5,10,15))
        anchors=tuple(rng.randrange(5) for j in w)
        for h in range(5):
            pp=tuple(rng.randrange(5) if rng.randrange(4)==1 else a for a in anchors)
            if w==(0,1,0,1) and case%4==0:
                a=class_box(h%3,case%5,n)
            elif w in ((0,1,0,1),(0,1,0,2)) and case%4==1:
                a=xor_box(w,n,pp)
            else:
                a=path_box(w,n,gap,cut if case%3 else rng.choice((3,5,10,15)),pp)
            if case<9: verify(w,a)
            params.append(a)
        base.append(params)
    rows=set()
    patterns=rng.choice(((1,2,4),(3,5,6),(1,3,6,7),(7,)))
    for r in range(rng.randint(2,8)):
        col=[rng.choice(params) for params in base]
        row=[]
        for i in range(n):
            subset=rng.choice(patterns)
            local=[]
            for z in range(3):
                fibre=tuple(a[i] for a in col) if subset>>z&1 else (0,)*len(W)
                if subset>>z&1 and case%5==2:
                    # Restrict within a z fibre to correlate the auxiliary
                    # variable with group slots, without losing safety.
                    k=rng.randrange(len(W))
                    if W[k].count(i):
                        x=fibre[k]
                        y=x & (allpair//3 << (z%2))
                        if y: fibre=fibre[:k]+(y,)+fibre[k+1:]
                local.append(fibre)
            row.append(tuple(local))
        rows.add(tuple(row))
    rows=tuple(rows)
    m=union_mass(rows,L,V)
    assert m>0
    alpha=tuple(Q(max([max(l)]+[sum(b for b,s in zip(l,row[i]) if all(s)) for row in rows]),sum(l))
                for i,l in enumerate(L))
    M=tuple(len({tuple(r[i] for i in bits(j)) for r in rows}) for j in range(1,1<<n))
    return m,alpha,M

def run(W,trials=110):
    n=max(max(w) for w in W)+1
    count=0; best=0.; fractional=0.
    for trial in range(trials):
        m,al,M=world(W,trial)
        for d in (2,3,4):
            A=[[a.denominator**j for j in range(d+1)] for a in al]
            B=[[a.numerator**j for j in range(d+1)] for a in al]
            P=[[v**j for j in range(d+1)] for v in M]
            num=m.numerator**d; den=m.denominator**d
            for u,c,p in exponents(W,n,d):
                lhs=num*p*prod(a[i] for a,i in zip(A,c))
                rhs=den*prod(a[i] for a,i in zip(B,c))*prod(a[i] for a,i in zip(P,u))
                assert lhs<=rhs,(W,trial,u,d,m,al,M,lhs,rhs)
                ratio=(lhs/rhs)**(1/d)
                if any(0<t<d for t in u): fractional=max(fractional,ratio)
                best=max(best,ratio); count+=1
    print(''.join(str(x) for x in W),trials,'worlds,',count,'exact checks; maximum, fractional',
          round(best,9),round(fractional,9),flush=True)
if __name__=='__main__':
    for W in [((0,1,2),),((0,1,0,1),),((0,1,0,2),),((0,1,2,0,1),),
              ((0,1,2,0,1,2),),((0,1,2),(0,1,0,2)),((0,1,0,1),(1,2,1,0),(2,0,2,1))]:
        run(W)
```

```text
(0, 1, 2) 110 worlds, 249150 exact checks; maximum, fractional 0.154875 0.144127428
(0, 1, 0, 1) 110 worlds, 10890 exact checks; maximum, fractional 0.1152 0.1152
(0, 1, 0, 2) 110 worlds, 249150 exact checks; maximum, fractional 0.1152 0.1152
(0, 1, 2, 0, 1) 110 worlds, 249150 exact checks; maximum, fractional 0.05184 0.05184
(0, 1, 2, 0, 1, 2) 110 worlds, 249150 exact checks; maximum, fractional 0.031104 0.031104
(0, 1, 2)(0, 1, 0, 2) 110 worlds, 249150 exact checks; maximum, fractional 0.0165888 0.0165888
(0, 1, 0, 1)(1, 2, 1, 0)(2, 0, 2, 1) 110 worlds, 249150 exact checks; maximum, fractional 0.000859963 0.000859963
```

</details>


<details>
<summary>巨大な群で出力先と伝達点を同じ線形形式から読む</summary>

[有限計算で支持された予想] 素数 $p$ に対して $A_p$ を使い、一語で一箇所だけ点の代わりに
相容れない所属条件を課す。他の各辺の点と各出力先の座標を同じベクトルの線形形式で与える。
各範囲から担当する点を読めるので射影数は $p$ の階数乗となる。
語ごとにもう一点を固定すると残りを両方向へ復元でき、異なる指定の行は交わらない。
この場合 4,000 件で比を厳密に比較した。固定点なしの 1,400 件は
任意の語・出力先ごとのブロックへの射影で、射影行数と一行当たりの確率の積を上界とする。
各語の確率を $p^{-(k-2)}$、各出力先を次元 $a$ ごとに $p^{-a}$ で押さえ、
$D\le p-1<p$ とした指数を検査する。後者は和集合の正確な体積までは計算しない。

```python
from random import Random
from fractions import Fraction as Q
from itertools import product
from math import prod
rng=Random(19936606)

def rank(vec,p):
    basis={}
    for row in vec:
        while any(row):
            i=next(j for j,a in enumerate(row) if a)
            if i not in basis:
                w=pow(row[i],-1,p)
                basis[i]=tuple(a*w%p for a in row)
                break
            row=tuple((a-row[i]*b)%p for a,b in zip(row,basis[i]))
    return len(basis)

def trial(free,seq):
    n=rng.randint(2,7)
    p=rng.choice((7,11,97,1009,1000003))
    m=rng.randint(1,6)
    zero=(0,)*m
    pool=[tuple(rng.randrange(p) for _ in range(m)) for i in range(m)]
    def form():
        return rng.choice(pool) if rng.randrange(3) else tuple(rng.randrange(3) for _ in range(m))
    d=rng.choice((2,3,5,7,11))
    prices=[(rng.randint(1,2**n-1),rng.randint(1,d)) for _ in range(rng.randint(1,2*n))]
    if seq%20==0: prices=[((1<<n)-1,d)]
    if seq%20==1: prices=[(1<<i,d//2) for i in range(n)]
    def cost(mask):
        return min(d,sum(t for I,t in prices if I&mask))
    blocks=[]
    F=Z=0
    words=rng.randint(1,4)
    for _ in range(words):
        k=rng.randint(3,10)
        if n==2 and k%2: k+=1
        w=[rng.randrange(n)]
        for j in range(1,k):
            w.append(rng.choice([x for x in range(n) if x!=w[-1] and (j!=k-1 or x!=w[0])]))
        edges=[(1<<w[j-1])|(1<<w[j]) for j in range(k)]
        gap,root=rng.sample(range(k),2)
        labels=[(e,zero if not free and j==root else form()) for j,e in enumerate(edges) if j!=gap]
        blocks.append((k-2,labels))
        F+=sum(sorted(map(cost,edges))[:-2])
    for i in range(n):
        a=rng.randint(0,2)
        if a: blocks.append((a,[(1<<i,form()) for _ in range(a)]))
        Z+=a*cost(1<<i)
    allforms=[v for _,b in blocks for v in b]
    M=sum(t*rank((f for e,f in allforms if I&e),p) for I,t in prices)
    cap=sum(x for x,_ in blocks)
    if not free:
        delta=rank((v for _,v in allforms),p)-cap
    else:
        # Recursive projection enumeration with incremental linear bases
        # (basis is immutable along a parent branch).
        def extend(basis,bl):
            B=basis.copy()
            for _,row in bl:
                while any(row):
                    i=next(j for j,a in enumerate(row) if a)
                    if i not in B:
                        w=pow(row[i],-1,p)
                        B[i]=tuple(a*w%p for a in row); break
                    row=tuple((a-row[i]*b)%p for a,b in zip(row,B[i]))
            return B
        def best(j,basis,sz):
            if j==len(blocks): return len(basis)-sz
            k,b=blocks[j]
            return min(best(j+1,basis,sz),best(j+1,extend(basis,b),sz+k))
        delta=best(0,{},0)
    # exact p-degree after multiplying by denominator d
    E=d*delta+F+Z-M
    assert E<=0,(seq,p,prices,blocks,E)
    if not free:
        a=(p-1)//2
        # Also check exact ratio, including D=p-1 and the gap coefficients.
        x=Q(p)**(d*delta+Z-M)*(p-1)**F*Q(a*(p-a),p*p)**(d*words)
        assert x<=1
        return E==0, float(x)**(1/d), cap
    return E==0,0,cap

def sharpness():
    # A_32, 15 <= D <= 31. A single row tests the missing edge.
    m=Q(1,4*32)
    assert m*31 < 1 < m*15**2
    print("A32 k=3, upper F=1, lower F=2",m*31,m*15**2)
if __name__=='__main__':
    sharpness()
    for free,reps in ((False,4000),(True,1400)):
        a=[trial(free,i) for i in range(reps)]
        print('free roots',free,'trials',reps,'max total capacity',max(r[2] for r in a),
              'zero leading exponent',sum(r[0] for r in a),
              'max exact ratio' if not free else 'degree only',
              max(r[1] for r in a) if not free else 'n/a',flush=True)
```

```text
A32 k=3, upper F=1, lower F=2 31/128 225/128
free roots False trials 4000 max total capacity 38 zero leading exponent 259 max exact ratio 0.2499995000015
free roots True trials 1400 max total capacity 38 zero leading exponent 85 degree only n/a
```

</details>


[反証済み no-go] **再登場を無条件に許したとき。** 位数 3 の巡回群の語 $ABAB$ で両部門が
二値ずつ持ち、各々の和 $s,t$ が $s+t\ne0$ を満たすとする。
$B$ の各二値を一つに固定し、許される $A$ の候補を全て入れた行を使う。
一つの行で $s=0$ の三候補のうち一つだけを外した小さい行を追加する
（$t=1$ の行を選ぶ）。集計先は一種類。この表は §7.12 の三条件を満たす。
ところが $A$ で和が異なるときは第一入力、同じ和の異なる二値ならその和の所定の候補、
対角ではそのままを返す操作がある。和が 0 のときの所定の候補は外したものとする。
$B$ で第一射影を使えば公開を保つ。小さい行に残る和 0 の二候補を与えると、
どの許容木でも外した候補が出る。行番号の冪等性に反する。
語に再登場しない $C_3$ ではこの反例は出ない。従って §6.8 の共役類の条件を
単に消して同じ三条件を使うことはできない。大きさ 2 の共役類全てで失敗するとはいえない。


<details>
<summary>禁止された補完の集合と、演算の値から他の値への含意を使う</summary>

[有限計算で支持された予想] 二入力以外を出す候補を、他の入力を固定して除く。
二項の値を第一入力に決めると、その出力と禁止対になる他部門の第二入力は返せない。
この含意グラフの順・逆の到達数を計算し、全てがつながるかを確かめる。
$A_4$ での $ABACBC$ では他部門を固定した二つの断面だけを使う。
二値化による勝ち集合の全列挙は六案まで行った。
末尾は任意の深さの許容木を有限集合上で閉じ、二語と三つの集計先の範囲、
および別型の五つの集計先での範囲を総当たりする。

```python
from collections import Counter, deque
from itertools import combinations, permutations, product


def multiplication(elements, multiply):
    index = {x: i for i, x in enumerate(elements)}
    result = [[index[multiply(x, y)] for y in elements] for x in elements]
    assert result[0] == list(range(len(elements)))
    return result


def alternating_four():
    permutations4 = [
        p for p in permutations(range(4))
        if sum(p[i] > p[j] for i, j in combinations(range(4), 2)) % 2 == 0
    ]
    return multiplication(permutations4, lambda x, y: tuple(x[i] for i in y))


def affine_seven():
    # The 21 maps x -> a*x+b, a in the order-three subgroup of F_7^*.
    return multiplication(
        list(product([1, 2, 4], range(7))),
        lambda x, y: (x[0] * y[0] % 7, (x[0] * y[1] + x[1]) % 7),
    )


def cyclic(q):
    return multiplication(range(q), lambda x, y: (x + y) % q)


def class_sizes(m):
    q = len(m)
    inv = [r.index(0) for r in m]
    remaining = set(range(1, q))
    sizes = []
    while remaining:
        x = next(iter(remaining))
        orbit = {m[m[y][x]][inv[y]] for y in range(q)}
        sizes.append(len(orbit))
        remaining -= orbit
    return sorted(sizes)


def alternating_zeros(m, repetitions):
    # Enumerate products directly; do not infer the fibres from conjugacy.
    entries = list(product(range(len(m)), repeat=repetitions))
    left, right = [0] * len(entries), [0] * len(entries)
    for i, x in enumerate(entries):
        for j, y in enumerate(entries):
            a = 0
            for s in range(repetitions):
                a = m[m[a][x[s]]][y[s]]
            if a == 0:
                left[i] |= 1 << j
                right[j] |= 1 << i
    return left, right


def overlap(z):
    counts = Counter((x & y).bit_count() for x, y in combinations(z, 2))
    # A candidate output g outside {x,y} is possible under diagonal tests
    # only when Z(g) is covered by Z(x) union Z(y). This same test checks
    # the obstruction to ternary majority on three distinct input values.
    return z[0].bit_count(), counts


def two_cover_attack(z):
    # Transpose: indices of candidate outputs still consistent with all
    # tests after the context is fixed. Work in large-integer bitsets.
    n = len(z)
    inc = [0] * n
    for i, neighbours in enumerate(z):
        for j in bits(neighbours):
            inc[j] |= 1 << i
    # For each output g, precompute which second inputs cover its residual
    # fibre after each possible first input x is taken into account.
    violations = 0
    for g in range(n):
        for x in range(n):
            if g == x:
                continue
            residual = z[g] & ~z[x]
            candidates = ((1 << n) - 1) ^ (1 << g)
            for j in bits(residual):
                candidates &= inc[j]
                if not candidates:
                    break
            violations += candidates.bit_count()
    return violations


def bits(s):
    while s:
        low = s & -s
        yield low.bit_length() - 1
        s -= low


def implication_reach(fibres, reverse):
    # Compress all arcs (i,x,x') -> (1-i,v,u) through a witness (i,x,u)
    # whenever Z(x,u), !Z(x',u), !Z(x,v). For reverse reachability swap
    # the two input arguments on every vertex. This conjugates all arcs.
    n = len(fibres[0])
    full = (1 << n) - 1
    # seen[i][y] has the visited first components with second component y.
    seen = [[0] * n for _ in range(2)]
    used = [[0] * n for _ in range(2)]
    queue = deque()

    def add(i, firsts, second):
        new = firsts & ~seen[i][second]
        if new:
            seen[i][second] |= new
            queue.append((i, new, second))

    add(0, 1 << int(reverse), 1 - int(reverse))
    while queue:
        i, firsts, second = queue.popleft()
        z = fibres[i]
        for x in bits(firsts):
            fresh_witness = z[x] & ~used[i][x] & ~z[second]
            used[i][x] |= fresh_witness
            for u in bits(fresh_witness):
                add(1 - i, full ^ z[x], u)
    return sum(v.bit_count() for side in seen for v in side)


def repeated_check(name, m, repetitions, expect_rigid, exhaustive=True):
    f = alternating_zeros(m, repetitions)
    n = len(f[0])
    assert all(a.bit_count() * len(m) == n for side in f for a in side)
    profile = [overlap(z) for z in f]
    assert profile[0] == profile[1]
    size, counts = profile[0]
    if exhaustive:
        bad = [two_cover_attack(z) for z in f]
    else:
        assert 2 * max(counts) < size
        bad = [0, 0]
    reach = [implication_reach(f, rev) for rev in (False, True)]
    vertices = 2 * n * (n - 1)
    print(name, "AB" * repetitions, "nonidentity classes", class_sizes(m),
          "fibre", size, "intersection histogram", dict(sorted(counts.items())),
          "off-input candidates", bad, "out/in", reach, "of", vertices, flush=True)
    if expect_rigid:
        assert bad == [0, 0] and reach == [vertices] * 2
    else:
        assert max(bad) or min(reach) < vertices


def three_department_check(m):
    # A B A C B C. Store all forbidden contexts for A, B and C independently.
    # Also store the AB, BC slices with the third department fixed to identity.
    q = len(m)
    n = q**2
    inverse = [row.index(0) for row in m]
    zero = [[0] * n for _ in range(3)]
    slices = [([0] * n, [0] * n) for _ in range(2)]
    for a, b, d, c, e in product(range(q), repeat=5):
        f = inverse[m[m[m[m[a][b]][d]][c]][e]]
        x, y, z = a * q + d, b * q + e, c * q + f
        zero[0][x] |= 1 << (y * n + z)
        zero[1][y] |= 1 << (x * n + z)
        zero[2][z] |= 1 << (x * n + y)
        if not z:
            slices[0][0][x] |= 1 << y
            slices[0][1][y] |= 1 << x
        if not x:
            slices[1][0][y] |= 1 << z
            slices[1][1][z] |= 1 << y
    profiles = [overlap(z) for z in zero]
    bounds = [(d, max(c)) for d, c in profiles]
    assert all(2 * common < d for d, common in bounds)
    # AB and BC share all B vertices. Their strong connectivity on these
    # restricted slices alone already suffices for all three departments.
    assert all(implication_reach(pair, rev) == 2 * n * (n - 1)
               for pair in slices for rev in (False, True))
    print("A4 ABACBC: (fibre, maximum overlap)", bounds,
          "joined implication SCC", 3 * n * (n - 1), flush=True)


def winner_attack(b):
    # Enumerate self-dual families after removing disjoint winning pairs.
    # Rejection by a three-way partition into losing blocks means that
    # the corresponding minor has the majority identities.
    all_indices = (1 << b) - 1
    pairs = [(s, s ^ all_indices) for s in range(1, (all_indices + 1) // 2)]
    pairs.sort(key=lambda p: -min(x.bit_count() for x in p))
    compatible = [sum(1 << j for j in range(1, all_indices + 1) if i & j)
                  for i in range(all_indices + 1)]
    partitions = set()
    for assignments in product(range(3), repeat=b):
        blocks = [0] * 3
        for j, c in enumerate(assignments):
            blocks[c] |= 1 << j
        if all(blocks):
            partitions.add(sum(1 << s for s in blocks))
    survivors = []
    tested = 0

    def recurse(k, chosen, possible):
        nonlocal tested
        if k == len(pairs):
            tested += 1
            if all(w & chosen for w in partitions):
                survivors.append(chosen)
            return
        for s in pairs[k]:
            if possible & (1 << s):
                recurse(k + 1, chosen | (1 << s), possible & compatible[s])

    recurse(0, 1 << all_indices, compatible[all_indices])
    assert sorted(survivors) == sorted(compatible[1 << j] for j in range(b))
    print("arity", b, "intersecting self-dual", tested,
          "without majority", len(survivors), flush=True)


def binary_tree_images(x, y, f):
    # Least fixed point over *all finite* binary trees. The state encodes
    # precisely which branch numbers have appeared above the current node.
    states = [set() for _ in range(4)]
    for i in range(4):
        if i & 1:
            states[i].add(x)
        if i & 2:
            states[i].add(y)
    while True:
        proposals = [{f(a, b) for a in states[i | 1] for b in states[i | 2]}
                     for i in range(4)]
        if all(proposals[i] <= states[i] for i in range(4)):
            return states[0]
        for i in range(4):
            states[i] |= proposals[i]


def row_attack(domain, functions, predicted):
    # Every checked classifier is independent of the tree saturation routine.
    d = len(domain)
    ix = {x: i for i, x in enumerate(domain)}
    outputs = [[0 for _ in domain] for _ in domain]
    for f in functions:
        for i, x in enumerate(domain):
            for j, y in enumerate(domain):
                values = binary_tree_images(x, y, f)
                assert len(values) == 1
                outputs[i][j] |= 1 << ix[next(iter(values))]
    surviving = 0
    for support in range(1, 1 << d):
        members = list(bits(support))
        closed = all(not outputs[i][j] & ~support for i in members for j in members)
        assert closed == predicted({domain[i] for i in members})
        surviving += int(closed)
    return (1 << d) - 1, surviving


def row_tests():
    # A department in two independent C3 words of length two has a safe
    # local support in a 2x2 subgrid, up to renaming. Attach three labels.
    domain = list(product(range(2), range(2), range(3)))
    ops = [lambda x, y, p=p: tuple((x, y)[j][i] for i, j in enumerate(p))
           for p in product(range(2), repeat=3)]
    ops += [lambda x, y, z=z: x if x == y else (x[0], x[1], z)
            for z in range(3)]

    def paired(s):
        u, v, _ = map(set, zip(*s))
        return len(s) == 1 or s == set(product(u, v, range(3)))

    print("paired local supports, survivors", row_attack(domain, ops, paired))
    labels = list(range(5))
    ops = [lambda x, y, z=z: x if x == y else z for z in labels]
    print("separate label supports, survivors",
          row_attack(labels, ops, lambda s: len(s) in (1, 5)))


if __name__ == "__main__":
    repeated_check("C3", cyclic(3), 1, True)
    repeated_check("control:C2", cyclic(2), 1, False)
    repeated_check("control:C3", cyclic(3), 2, False)
    repeated_check("A4", alternating_four(), 2, True)
    repeated_check("Aff21", affine_seven(), 2, True)
    repeated_check("A4", alternating_four(), 3, True, exhaustive=False)
    three_department_check(alternating_four())
    for arity in range(2, 7):
        winner_attack(arity)
    row_tests()
```

```text
C3 AB nonidentity classes [1, 1] fibre 1 intersection histogram {0: 3} off-input candidates [0, 0] out/in [12, 12] of 12
control:C2 AB nonidentity classes [1] fibre 1 intersection histogram {0: 1} off-input candidates [0, 0] out/in [2, 2] of 4
control:C3 ABAB nonidentity classes [1, 1] fibre 3 intersection histogram {0: 27, 3: 9} off-input candidates [252, 252] out/in [108, 108] of 144
A4 ABAB nonidentity classes [3, 4, 4] fibre 12 intersection histogram {0: 7344, 3: 2304, 4: 648} off-input candidates [0, 0] out/in [41184, 41184] of 41184
Aff21 ABAB nonidentity classes [3, 3, 7, 7] fibre 21 intersection histogram {0: 71442, 3: 21609, 7: 3969} off-input candidates [0, 0] out/in [388080, 388080] of 388080
A4 ABABAB nonidentity classes [3, 4, 4] fibre 144 intersection histogram {0: 1003104, 32: 23328, 36: 442368, 48: 23328} off-input candidates [0, 0] out/in [5968512, 5968512] of 5968512
A4 ABACBC: (fibre, maximum overlap) [(1728, 576), (1728, 576), (1728, 576)] joined implication SCC 61776
arity 2 intersecting self-dual 2 without majority 2
arity 3 intersecting self-dual 4 without majority 3
arity 4 intersecting self-dual 12 without majority 4
arity 5 intersecting self-dual 81 without majority 5
arity 6 intersecting self-dual 2646 without majority 6
paired local supports, survivors (4095, 21)
separate label supports, survivors (31, 6)
```

</details>


<details>
<summary>保存演算の射影性を仮定せず、対の型で彩色を直接列挙する</summary>

[有限計算で支持された予想] 長さ 2 の語の第二位置を逆元で読み、各語の条件を不等号にする。
左右の入力列を頂点とし、同時に許される列を辺とする。各語の出力は隣接頂点で色が異なる。
定数列だけを先に固定し、各語で全ての彩色を探す。二案から六案で異なる語数と集計先数を使う。
最後の二例は大きい整数の隣接表を持つので、実行には 1 GB 程度以上の空きメモリを見込む。

```python
from itertools import product


def bit_indices(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length() - 1
        mask -= x


def build(word_sizes, labels, b):
    alphabets = [range(q) for q in word_sizes]
    left = list(product(*alphabets, range(labels)))
    right = list(product(*alphabets))
    assignment = []
    graph = []
    for source, target, offset in ((left, right, len(left)**b), (right, left, 0)):
        adj = [[i for i, y in enumerate(target) if all(u != w for u, w in zip(x, y))]
               for x in source]
        for v in product(range(len(source)), repeat=b):
            assignment.append(tuple(source[i] for i in v))
            nbr = 0
            for w in product(*(adj[i] for i in v)):
                j = 0
                for y in w:
                    j = j * len(target) + y
                nbr |= 1 << j
            graph.append(nbr << offset)
    valid = labels
    for q in word_sizes:
        valid *= q * (q - 1)
    assert sum(x.bit_count() for x in graph) == 2 * valid**b
    return assignment, graph


def enumerate_coordinate(assignment, graph, coord, modulus):
    b = len(assignment[0])
    full = (1 << len(graph)) - 1
    domain = [full] * modulus
    known = [[0] * modulus for _ in range(b)]
    for i, v in enumerate(assignment):
        for j, x in enumerate(v):
            known[j][x[coord]] |= 1 << i
        if len(set(v)) == 1:
            for c in range(modulus):
                if c != v[0][coord]:
                    domain[c] ^= 1 << i
    found = []
    calls = 0

    def dfs(unset, domains):
        nonlocal calls
        calls += 1
        while unset:
            one = two = three = 0
            for mask in domains:
                three |= two & mask
                two |= one & mask
                one |= mask
            if one != full:
                return
            forced = unset & ~two
            if not forced:
                preferred = (unset & ~three) or unset
                x = preferred & -preferred
                for c in range(modulus):
                    if domains[c] & x:
                        dfs(unset, [a if d == c else a & ~x for d, a in enumerate(domains)])
                return
            for c in range(modulus):
                blocked = 0
                for i in bit_indices(forced & domains[c]):
                    blocked |= graph[i]
                if blocked & forced & domains[c]:
                    return
                domains[c] &= ~blocked
            unset ^= forced
        if all(any(mask & (1 << i) for mask in domains) for i in range(len(graph))):
            # Independently check every edge of each complete colouring.
            assert all(not graph[i] & mask for mask in domains for i in bit_indices(mask))
            assert domains in known, ("nonprojection", coord, calls)
            found.append(known.index(domains))

    dfs(full, domain)
    assert sorted(found) == list(range(b))
    print("coordinate", coord, "branches+root", calls, "all colourings project to",
          sorted(found), flush=True)


if __name__ == "__main__":
    for sizes, labels, arity in [((3, 4), 2, 2), ((3, 4), 2, 3),
                                ((3, 3), 1, 4), ((3,), 3, 5), ((3,), 2, 6)]:
        a, g = build(sizes, labels, arity)
        print("words", sizes, "labels", labels, "arity", arity,
              "variables", len(g), "constraints",
              sum(x.bit_count() for x in g) // 2, flush=True)
        for coord, modulus in enumerate(sizes):
            enumerate_coordinate(a, g, coord, modulus)
```

```text
words (3, 4) labels 2 arity 2 variables 720 constraints 20736
coordinate 0 branches+root 3 all colourings project to [0, 1]
coordinate 1 branches+root 3 all colourings project to [0, 1]
words (3, 4) labels 2 arity 3 variables 15552 constraints 2985984
coordinate 0 branches+root 5 all colourings project to [0, 1, 2]
coordinate 1 branches+root 5 all colourings project to [0, 1, 2]
words (3, 3) labels 1 arity 4 variables 13122 constraints 1679616
coordinate 0 branches+root 7 all colourings project to [0, 1, 2, 3]
coordinate 1 branches+root 7 all colourings project to [0, 1, 2, 3]
words (3,) labels 3 arity 5 variables 59292 constraints 1889568
coordinate 0 branches+root 9 all colourings project to [0, 1, 2, 3, 4]
words (3,) labels 2 arity 6 variables 47385 constraints 2985984
coordinate 0 branches+root 11 all colourings project to [0, 1, 2, 3, 4, 5]
```

</details>


<details>
<summary>三値の不等号と二集計先の全被覆を、条件付きの極大行でまとめて数える</summary>

[有限計算で支持された予想] 先に §7.12 の三入力と追加前の表を直接検査する。
次に二つの型でそれぞれ対角の検査に通る全行を列挙してから、包含極大な行だけを取った反鎖を全て調べる。
同じ反鎖の下位の行は、対角を通りさえすれば、異なる行の出力を覆う検査では
上位の行の検査が使える。下位の行を足しても覆えない出力は救えない。
この自由な選択の個数を掛け、全被覆の中で対角を通る個数は別に包除でも求める。
必要側は許容木で不変な二つの射影を混ぜ、十分側は各引数対での集計先の値からあり得る像を全て作る。
群成分の第二射影の場合は入力順を逆にすれば含まれる。
この両者が三条件の判定を挟んで各反鎖で一致する。

```python
from itertools import product


def bits(mask):
    while mask:
        u = mask & -mask
        yield u.bit_length() - 1
        mask -= u


def union(items):
    result = 0
    for x in items:
        result |= x
    return result


def row(ga, h):
    return sum(1 << (3 * i + j) for i in bits(ga) for j in bits(h))


def groups(ga):
    return union(1 << (i // 2) for i in bits(ga))


def labels(ga):
    return union(1 << (i % 2) for i in bits(ga))


def join(g, a):
    return sum(1 << (2 * i + j) for i in bits(g) for j in bits(a))


def outputs(left, right, paired):
    # All possible output supports of a single idempotent binary operation
    # selecting the first group coordinate. Choices at different ordered
    # arguments are completely independent. Union the singleton outcomes.
    result = {0}
    if paired:
        for i, j in product(bits(left), bits(right)):
            local = (1 << i,) if i == j else (1 << (i & ~1), 1 << (i | 1))
            result = {x | y for x, y in product(result, local)}
        return result
    for i, j in product(bits(labels(left)), bits(labels(right))):
        local = (1 << i,) if i == j else (1, 2)
        result = {x | y for x, y in product(result, local)}
    return {join(groups(left), a) for a in result}


def covering_count(rows, universe):
    # Inclusion-exclusion over assignments absent from the union.
    uncovered = universe
    total = 0
    while True:
        count = sum(not (uncovered & x) for x in rows)
        total += (-1)**uncovered.bit_count() * (1 << count)
        if not uncovered:
            return total
        uncovered = (uncovered - 1) & universe


def example():
    full = 0b111
    original = [(join(full^(1<<i),3),1<<i) for i in range(3)]
    fourth = original + [(join(6,1),1)]
    last = [(join(1<<i,1<<a),1<<j) for i,j,a in product(range(3),range(3),range(2)) if i!=j]
    last.append((join(2,3),1))
    for family, paired, expected in [(original,True,True),(fourth,True,False),
                                     (fourth,False,True),(last,False,False)]:
        support = [row(a,h) for a,h in family]
        assert union(support).bit_count() == 12
        ok = all(any(not row(t,h) & ~c for k,c in enumerate(support)
                     if i != j or k==i)
                 for i,(a,h) in enumerate(family) for j,(b,_) in enumerate(family)
                 for t in outputs(a,b,paired))
        assert ok == expected
        print("rows",len(family),"paired",paired,"one step",ok)

def attack(paired):
    universe = row(0b111111, 0b111) & ~sum(
        1 << (3 * i + i // 2) for i in range(6))
    safe = [(ga, h) for ga in range(1, 64) for h in range(1, 8)
            if not groups(ga) & h
            and (paired or ga == join(groups(ga), labels(ga)))]
    eligible = []
    for a, h in safe:
        # Poison and independent projection are unavoidable under every
        # admissible tree. Test their diagonal closure first.
        poison = [a] if not paired or a.bit_count() == 1 else [
            a | join(groups(a), 1), a | join(groups(a), 2)]
        projected = join(groups(a), labels(a))
        diagonal = all(not x & ~a for x in poison + [projected])
        shape = not paired or a.bit_count() == 1 or a == join(groups(a), 3)
        assert shape == diagonal
        if diagonal:
            eligible.append((a, h))

    support = [row(*x) for x in eligible]
    universe_count = covering_count([row(*x) for x in safe], universe)
    diagonal_count = covering_count(support, universe)
    n = len(eligible)
    ids = list(range(n))
    full = (1 << n) - 1

    def containers(x):
        return sum(1 << i for i, y in enumerate(support) if not x & ~y)

    up = [containers(x) for x in support]
    down = [sum(1 << j for j, y in enumerate(support) if not y & ~x)
            for x in support]
    # For the lower bound choose g from first row and label from second.
    # For the upper bound use every possible one-step label operation.
    # All output supports are tested; no independence of different row
    # pairs is assumed since the target row may depend on the operation.
    mixed = {}
    any_op = {}
    for i, (a, h) in enumerate(eligible):
        for j, (b, _) in enumerate(eligible):
            mixed[i, j] = containers(row(join(groups(a), labels(b)), h))
            any_op[i, j] = [containers(row(t, h)) for t in outputs(a, b, paired)]

    # It suffices to enumerate the antichain of globally maximal rows in
    # each family. A proper subrow can never repair an uncovered output.
    # Each test on maximal row pairs passes to subrow pairs by monotonicity.
    # The diagonal tests on all eligible subrows have already been checked.
    cell_cover = [containers(1 << p) for p in bits(universe)]
    antichains = 0
    passed = 0
    weighted = 0
    weighted_passed = 0

    def test(mask, covered, ideal):
        nonlocal antichains, passed, weighted, weighted_passed
        antichains += 1
        count = 1 << (ideal.bit_count() - mask.bit_count())
        weighted += count
        chosen = list(bits(mask))
        necessary = all(mixed[i, j] & mask for i in chosen for j in chosen)
        sufficient = all(w & mask for i in chosen for j in chosen for w in any_op[i, j])
        words = {(groups(eligible[i][0]), eligible[i][1]) for i in chosen}
        lab = {labels(eligible[i][0]) for i in chosen}
        mw = {(g, h) for g, h in words if not any(
            (u, v) != (g, h) and not g & ~u and not h & ~v for u, v in words)}
        ml = {a for a in lab if not any(b != a and not a & ~b for b in lab)}
        criterion = {row(join(g, a), h) for (g, h), a in product(mw, ml)}
        predicted = criterion <= {support[i] for i in chosen}
        assert necessary == predicted == sufficient, (chosen, criterion)
        if predicted:
            passed += 1
            weighted_passed += count

    def visit(mask, candidates, covered, ideal):
        if covered == universe:
            test(mask, covered, ideal)
        elif any(not ((mask | candidates) & v) for v in cell_cover):
            return
        while candidates:
            take = candidates & -candidates
            candidates ^= take
            i = take.bit_length() - 1
            visit(mask | take, candidates & ~(up[i] | down[i]),
                  covered | support[i], ideal | down[i])

    visit(0, full, 0, 0)
    assert weighted == diagonal_count
    print("paired" if paired else "separate",
          "safe rows", len(safe), "eligible", n,
          "all covers", universe_count, "diagonal covers", diagonal_count,
          "maximal antichains", antichains, "passing", passed,
          "all passing covers", weighted_passed, flush=True)


if __name__ == "__main__":
    example()
    attack(True)
    attack(False)
```

```text
rows 3 paired True one step True
rows 4 paired True one step False
rows 4 paired False one step True
rows 13 paired False one step False
paired safe rows 54 eligible 30 all covers 17810649354648465 diagonal covers 786247073 maximal antichains 10384 passing 72 all passing covers 200205105
separate safe rows 36 eligible 36 all covers 58051604569 diagonal covers 58051604569 maximal antichains 385513 passing 128 all passing covers 3662121185
```

</details>

<a id="ten-prediction"></a>
### 7.19　十箇所のどれか一つをやめると一欄で済むか（追加検算前）

[開予想] 今度は同じ価格差が、**既に与えられた特定の表の強さ**を越えて、
実装を自由に選び直すときの修復費用の差になるかを判別する。
五部門 $A,B,C,D,E$ が二位置ずつ扱う十位置の一語 $ABCDEACEBD$ を使う。
末尾と先頭も隣接させると、各二部門がちょうど一辺を共有する。
§7.8 の群、変更と極限を用い、$\kappa=1/5,\delta=1/10$。
(7.7) で $d=\lceil q^{n/10}\rceil$、$K=\lceil q^{n/5}\rceil$、
$B=0$。同じ枠のまま二欄の編集を一欄に下げたい。
記録の上限は各二部門の組全てに同じ $r$ を課す。部門単独や中央には別の上限を課さない。

[開予想] 対立する説明は次の三つ。第一は、互いに交差しない記録先での (7.1) 全てと
記録のエントロピーが取り得る値だけで全ての下界が出るというもの。
第二は、共同記録の全てが効いても、どれか一箇所をなくすだけでは編集費の達成が変わらないというもの。
第三は、違う二部門から読まれる同じ点を一度だけ数え、実装から読める出力先を加える (7.1) である。
ここで集合が交差するとは、交わって一方が他方に含まれないことをいう。

| 同じ語での入力 | 第三説による予測 |
| --- | --- |
| 二欄、一欄、別型で交換も課す一欄、対の型で交換も課す一欄 | 必要な共通率が順に $28/5,\ 29/5,\ 6,\ 62/5$ |
| $r=23/4$、交換なし | 二欄なら全件可。一欄での割合の損は $1/14$。どの一組を監査対象から外しても一欄で全件可 |
| $r=119/20$、一欄 | 交換なしなら全件可。別型の交換では全件不可だが、どの一組を外しても全件可 |
| 交差しない監査先全てで強化した形式的な検査 | $s$ 人で読む群の情報を $s=1,\ldots,5$ の順に $3.2,5.5,7,8,8$ とすれば全て通り、十の共同上限での下界は出ない |

[開予想] 最後の行では出力先の情報を別に加える。実際のエントロピーで全ての非交差の価格に通れば
第一説の**この証明方法**を退ける。どの一箇所の欠落でも達成を作れ、
全てそろった場合に同じ予想の下で不可能となれば第二説との予測差を確定する。
追加で、群の各値から選べる出力先を変え、五部門の出力先の番号の和にも偶数条件を課した場合に、
交換なしの同じ損と一箇所の欠落による変化が残るかを試す。

[開予想] **さらに強い判別。** 交差しないという制限も外し、十の二人組のどれか一つさえ
価格 0 なら、他の全ての集合を同時に使ってよい、とする。
先の形式的な情報量を $3.5,5.5,7.5,8,8$ に替えた表で、
この全ての検査に通りながら十組同時の検査にだけ落ちると予測する。
一組がなくても同じ下界が出せる説と、十組全ての同時の価格が必要な説をこれで分ける。
また一組を外した実際の達成率を $23/4$ からどこまで下げられるかを試す。
共通の上限を一欄で $57/10$ まで下げて全件に届き、それ未満は (7.1) の下で不可能と予測する。

[開予想] **部門数を変える判別。** §7.15 の巡回だけを語とし、$m\ge4$、
各対の辺数を $r_0=1$（奇数部門）または $2$（偶数部門）とする。
全件の共通上限から出力先分を引いた値は、全組なら
$(2m-3)(r_0-2/\binom m2)$、一組を外せばどれを外してもこれより真に小さい、と予測する。
さらに価格を付ける部門集合の種類数が $\binom m2$ より少ない全ての検査を合わせても
下界を再現できないエントロピー表があるかを調べる。
五部門以外の判別入力を四、六、七、十、十三部門に取る。

[開予想] **一組を欠いたときの値の予測。** $j=m-2$ とし、欠けた一組の二部門を特別とする。
特別どうし、特別と一般、一般どうしで伝達しない量を対ごとに
$(j-2)g,0,g$ と置く。総量を 2 に合わせた
$g=4/(j^2+j-4)$ で、必要な共通上限は出力先分を除き
$(2j+1)r_0-(2j-3)g$ と予測する。
この予測は、全組での最適な伝達をそのまま使う方法より鋭く、
$j=2$ では一般どうしの辺を二本とも使わなくてよいとするものである。

<a id="one-less"></a>
### 7.20　一組だけ監査を外せる設計と、全ての監査を要求する設計

[紙上証明済み・査読通過] **部分定理と条件付きの最適性。** §7.19 の各対を $r_0$ 回ずつ通る語で、
$m=j+2$、$p=\binom m2$、$k=r_0p$、$g=4/(j^2+j-4)$ と置く。
各部門の出力先のために必要な追加率を同じ $a$ とする。
一欄では $a=\kappa-\delta$、別型での交換を要求し $d<K$ なら $a=\kappa$、
二欄で全ての集計先を扱えるとき $a=0$ である。
各二人組の登録に課す同じ上限を、全件が通るようにどこまで下げられるか。
次の上限で達成でき、(7.1) が成立すればこれが最小である。

$$
 \begin{aligned}
     r_{\text{全て}} &= (2j+1)(r_0-2/p)+2a,\\
     r_{\text{一組除く}} &=(2j+1)r_0-(2j-3)g+2a,\\
     r_{\text{全て}}-r_{\text{一組除く}}
                    &=\frac{8(j-1)}{(j^2+j-4)(j+1)(j+2)}>0 .                \tag{7.18}
 \end{aligned}
$$
(7.1) の全てを要するわけではない。以下の二種類の価格だけで足りる。
変更の手順が持つ有料欄の上限の判定は §7.5、交換を課す場合は §7.9 による。

**全組の構成。** 全件には伝達量が合計 $k-2$、出力先は各 $a$ 必要となる (7.9) を用いる。
ここでの「必要」はこの計画の損が 0 であるための条件である。
伝達をどの対にも $r_0-2/p$ ずつ配る。一組は $2j+1$ 通りの対に触れる。
全ての対に $1/(2j+1)$ を付けると、全ての辺の価格が 1 になり、各部門の価格の和は
対の価格の総和の二倍。よって (7.10) の下界と構成が一致する。

**一組を除いた構成。** 記録しない一組の部門を特別、残り $j$ 部門を一般と呼ぶ。
一つの対の伝達量を $r_0$ から次の表の第二行だけ引く。同じ対に辺が複数あれば均分してよい。

| 対 | 特別どうし | 特別と一般 | 一般どうし |
| --- | ---: | ---: | ---: |
| 伝達しない量 | $(j-2)g$ | 0 | $g$ |
| 記録先につける価格 | 0 | $1/(2j)$ | $(j-2)/(j(2j-3))$ |

伝達しない量の総和は $(j-2+\binom j2)g=2$。一対 $r_0$ の範囲を越えない。
実際 $j=2$ なら $g=2=r_0$、$j\ge3$ なら $g\le1/2$ かつ $(j-2)g\le1$。
特別と一般を一つずつ選ぶと、触れる対にある非伝達量は $(j-2)g+(j-1)g$。
一般どうしなら $(2j-3)g$。従って全ての指定で同じ上限に達する。

第三行で一辺に集まる価格は特別どうし、一般どうしで 1、
特別と一般で $1-(j-1)/(2j(2j-3))$。各部門に集まる価格も 1 以下である。
価格の総和 $S$ は $(j^2+j-4)/(4j-6)$。価格 1 の辺が少なくとも二本あり、
$F=(2j+1)r_0 S-2$ なので、$F/S+2a$ は構成と等しい。
差は通分で得る。二つの達成では、全体を一度に見て各対の伝達を決め、件数で割り振る。
各部門が許可範囲の内部で選び直すたびにこの計算を行う必要はない。

[紙上証明済み・査読通過] **五部門での設計判断。** $r=23/4$ なら、交換なしで次の三通りに分かれる。

- 編集二欄なら $r\ge28/5$ であり、全件の準備が可能。
- 一欄でも任意の一組の監査を免除すれば $r\ge57/10$ なので全件が可能。
  このとき残ったどの監査先も記録数の上限を変えない。
- 十組とも必要で一欄なら、全件には (7.1) の下で $r\ge29/5$ が要る。
  一部の処理なら、$y_i=1/10$、全辺 $x_e=111/140$ で
  $7x_e+2/10=23/4$。従って $8-10x_e=1/14$ の損で達成。
  各対の価格 $1/7$ で $8+5(4/7)(1/10)-(10/7)(23/4)=1/14$ だから、
  予想が与える下界も同じ。全件の費用に限らず処理率にも差が残る。

この三つでは、§7.8 の各桁の出力先を一つずつ除く条件を課し、さらに五部門の集計先の
番号の和が偶数という条件を課しても値は変わらない。
各部門で各偶奇の残りは $\lfloor K/2\rfloor-l$ 以上で、十分大きい件数で一定割合以上になる。
偶数条件は 16 行の直積で覆える。従って §7.8 の追加条件の二つを満たす。
各部門で許す集計先が群入力によって異なり、全部門を結ぶ条件もある例である。

[紙上証明済み・査読通過] 追加条件を課す前の同じ五部門で、$r=119/20$ とする。
$\kappa=1/5,\delta=1/10$ の一欄で交換なしなら $29/5$ で達成できる。
別型の交換も課すと三条件により出力先は単点になり、
一組の免除では $59/10$ で達成、全てでは (7.1) の下で 6 が必要である。
対の型の全組では、各部門で全二位置と集計先が単点に限られる。
従って必要十分な率は無条件に $2(6+1/5)=62/5$。
各案の交換を証明するのに使う表は一件一語と各出力先の独立な組合せになっている。
ここで決めたのは交換を求める全行で一欄とする場合であり、
救済行に別の編集を許す表とは分ける。


<a id="entropy-gap"></a>
### 7.21　十のうち九つまでの同時検査からは、十組の下界を証明できない

[反証済み no-go] **(7.1) を小さい価格族に分ける試み。** §7.20 の一般の $m$ に対し、
出力先は一つとする。$D>1$ とし、一語の情報量を $\log_2 D$ 単位で測り、偏りを 0 とする。
空集合の情報は 0 とし、任意の $s$ 部門が読む情報を次の値にする。
$$
 \begin{aligned}
   H_1&=r_0(m-1)-(j-2)g,\\
   H_s&=\min\left(k-2,\ r_0\left(p-\binom{m-s}2\right)-(2j-3)g\right)
                                            &&(2\le s\le m).                \tag{7.19}
 \end{aligned}
$$
この表は以下の三つの性質を持つ。

1. 適当な単位を選べば実際の確率変数のエントロピーである。
2. 二部門の集合のうち一つでも価格 0 のものがあれば、他の**任意の大きさの集合**に
   どんな価格を付けても (7.1) を満たす。
3. 全ての二部門の集合に $1/(2j+1)$ を付けると (7.1) を満たさない。

**第一。** $H_0=0$ として増分は非負で単調非増加。
実際、上限 $k-2$ で切る前の最初の三つの増分は
$r_0(j+1)-(j-2)g,\ r_0j-(j-1)g,\ r_0(j-1)$ である。
$(j-1)g\le r_0$ なのは $j=2$ で等号、$j\ge3$ では $4(j-1)\le j^2+j-4$ による。
以後は $r_0$ ずつ減り、最後は 0。上から切っても順序は同じである。
よって $H_s$ は $\min(s,l)$（$1\le l\le m$）の非負有理結合である。
係数は増分とその次の増分の差でよい。$m$ 以上の素数 $P$ を取り、
有限体上の独立一様な $l$ 個の係数を持つ次数 $l-1$ 以下の多項式を、
各部門に一つずつ割り当てた相異なる点で評価する。$s$ 個の評価の階数は
Vandermonde 行列から $\min(s,l)$。分母を払った個数だけ独立な多項式を使えばよい。
$D>1$ で $\log_2 D$ と同じ単位を厳密に要するなら、$D$ の素因数ごとにその素数の十分大きい
共通の次数の拡大体を使い、素因数の重複も含めて足す。語の件数も同じ整数倍にすればよい。


**第二。** 抜けた対を特別として §7.20 の伝達量を取る。
一部門には少なくとも $(j-2)g$ の非伝達量が接し、その対以外の二人組には $(2j-3)g$ が接する。
三人以上なら必ずそのような二人組を含む。従って価格が正のどの集合 $I$ でも、
触れる伝達量は $H_{|I|}$ 以下である。各位置の辺に戻して、伝達量は合計 $k-2$、一本あたり 1 以下なので
$$
       F\le\sum_e x_e c(e)\le\sum_I u_I \sum_{e:\,e\cap I\ne\varnothing}x_e
                       \le\sum_I u_I H_{|I|}.
$$
価格の異なる検査ごとに、どの対が抜けるかを変えても、左辺の記録に使う情報の表は同じである。

**第三。** $H_2=r_{\text{一組除く}}$（$a=0$）は (7.18) の全組の必要値に厳密に足りない。
従って (7.1) の成立を仮定したとき、価格族をこれより小さくし、
記録どうしのエントロピーに関する全ての制約を加えても、全組の下界を導くことはできない。
出力先についても各部門に独立な情報量 $a$ を付ければ、
費用が $H_s+sa$ になり、(7.1) の追加分はその増分以下で、全組の価格ではちょうど等しい。
ここでも**安全な行を作れたという主張ではない**。反例が退けるのは、実際の行の構造に戻らずに
小さい価格族だけから下界を推論する方法である。
$\log_2 D$ に対する許可組一様の偏りが十分小さければ、この厳密な差は偏りを入れても残る。

[反証済み no-go] 五部門では (7.19) が §7.19 の二つ目の情報量を与える。
一つ目 $3.2,5.5,7,8,8$ も交差しない監査先の全価格で通る。
この増分も非負で単調非増加である。正価格の二人組と、正価格の三人組の補集合を対のリストに入れる。
異なる対は互いに素なので、高々二対である。そのどれも使わない五角形が取れる。
この五辺の非伝達量を各 $2/5$、他を 0 とする。
単独には $4/5$、指定の二人組には $8/5$、三人以上の指定には全ての非伝達量が接する。
よって同じ証明で通る。全組の検査に入れると両方の表が落ちる。

<details>
<summary>全ての欠落対について二つの式の一致を照合し、エントロピーの実現係数を再構成する</summary>

[有限計算で支持された予想] $m=4,5,6,7,10,13$ で両方の式を有理数で計算。
全ての正価格候補の検査は欠落対を一つに固定して全ての部分集合で行う。
後半は編集数による違いと、群入力に応じて先を除く条件、集計先の偶数条件の検算である。

```python
from itertools import combinations, product, permutations
from fractions import Fraction as Q
from math import comb

def edges(m):
    return [(1<<i) | (1<<j) for i,j in combinations(range(m),2)]

def examine(m):
    j=m-2
    r=1 if m%2 else 2
    pairs=edges(m)
    k=r*len(pairs)
    g=Q(4,j*j+j-4)
    full=Q((2*m-3)*(k-2),len(pairs))
    less=(2*j+1)*r-(2*j-3)*g
    assert full-less==Q(8*(j-1),(j*j+j-4)*(j+1)*(j+2))
    unif=Q(k-2,len(pairs))
    assert sum([unif]*len(pairs))==k-2 and 0<unif<r
    assert all(sum(bool(e&p) for p in pairs)==2*m-3 for e in pairs)

    H=[0,r*(m-1)-(j-2)*g]+[min(k-2,r*(len(pairs)-comb(m-s,2))-(2*j-3)*g)
                            for s in range(2,m+1)]
    delta=[a-b for a,b in zip(H[1:],H)]+[0]
    mult=[a-b for a,b in zip(delta,delta[1:])]
    assert min(mult)>=0 and H[2]==less
    assert all(H[s]==sum(t*min(s,l) for l,t in enumerate(mult,1)) for s in range(m+1))
    passed=0
    # By symmetry use one missing pair for all 2^m-1 subsets.
    # Independently test every missing pair against all remaining pair budgets.
    for missing in pairs:
        a={e:(e&missing).bit_count() for e in pairs}
        x={e:r-[g,0,(j-2)*g][a[e]] for e in pairs}
        u={e:[Q(j-2,j*(2*j-3)),Q(1,2*j),0][a[e]] for e in pairs}
        assert sum(x.values())==k-2 and 0<=min(x.values())<=max(x.values())<=r
        assert all(sum(x[e] for e in pairs if e&p)==less for p in pairs if p!=missing)
        load={e:sum(u[p] for p in pairs if e&p) for e in pairs}
        assert max(load.values())==1
        F=sum(sorted(list(load.values())*r)[:-2])
        assert F/sum(u.values())==less
        if missing==pairs[0]:
            for s in range(1,1<<m):
                if s==missing:continue
                assert sum(x[e] for e in pairs if e&s)<=H[s.bit_count()]
                passed+=1
    print("teams, full, one less, difference, subsets checked",
          m,full,less,full-less,passed)
    if m==5:print("profile",*[str(x) for x in H])

def examples():
    w='ABCDEACEBD'
    assert {frozenset(t) for t in zip(w,w[1:]+w[:1])}==set(map(frozenset,combinations('ABCDE',2)))
    rc=Q(23,4)
    a=Q(1,10)
    t=(rc-2*a)/7
    assert t==Q(111,140) and 8-10*t==8+5*a*Q(4,7)-10*rc/7==Q(1,14)
    for extra in (Q(0),a,2*a):
        print("extra, all, any nine",extra,Q(28,5)+2*extra,Q(11,2)+2*extra)
    assert Q(11,2)+2*a<rc<Q(28,5)+2*a
    assert Q(11,2)+4*a<Q(119,20)<Q(28,5)+4*a
    print("one-edit loss",8-10*t,"paired",2*(6+2*a))

    # Non-product local masks and an even sum of all five flags.
    l=3
    k=12
    for tag in range(1<<l):
        choices=set(range(k))-{2*i+((tag>>i)&1) for i in range(l)}
        assert len(choices)==k-l
        assert all(len([a for a in choices if a%2==p])>=k//2-l for p in (0,1))
    mask_count=0
    for a in product(range(4),repeat=5):
        hits=sum(all(x%2==b for x,b in zip(a,p)) for p in product((0,1),repeat=5)
                 if not sum(p)%2)
        assert hits==int(sum(a)%2==0)
        mask_count+=hits
    print("covered flag tuples mod four",mask_count)

for n in (4,5,6,7,10,13):
    examine(n)
examples()
```

```text
teams, full, one less, difference, subsets checked 4 25/3 8 1/3 14
teams, full, one less, difference, subsets checked 5 28/5 11/2 1/10 30
profile 0 7/2 11/2 15/2 8 8
teams, full, one less, difference, subsets checked 6 84/5 67/4 1/20 62
teams, full, one less, difference, subsets checked 7 209/21 129/13 8/273 126
teams, full, one less, difference, subsets checked 10 1496/45 565/17 7/765 1022
teams, full, one less, difference, subsets checked 13 874/39 717/32 5/1248 8190
extra, all, any nine 0 28/5 11/2
extra, all, any nine 1/10 29/5 57/10
extra, all, any nine 1/5 6 59/10
one-edit loss 1/14 paired 62/5
covered flag tuples mod four 512
```

</details>


<details>
<summary>別の実現と全ての非交差の価格族を使った五部門での独立検算</summary>

[有限計算で支持された予想] 五元体で次数 0–3 の多項式を全て評価し、
31 通りの射影の繊維を実際に数えた。
交差しない価格の台を列挙し、各台で全ての重みを同時に処理できる五角形を探した。
一組が抜けるときの伝達と全組のときの損も別に検査する。

```python
"""Independent finite tests for the five-party claim. Python 3, stdlib only."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from functools import cache

V = frozenset(range(5))
E = tuple(map(frozenset, combinations(sorted(V), 2)))
Isets = tuple(frozenset(i for i in V if mask >> i & 1) for mask in range(1, 32))
h = [F(0), F(16,5), F(11,2), F(7), F(8), F(8)]

def check_lp():
    def loss(x,y,missing=None):
        assert all(0 <= a <= 1 for a in x.values()) and sum(x.values()) <= 8
        assert all(0 <= a <= F(1,10) for a in y.values())
        for p in E:
            total = sum(x[e] for e in E if e & p) + sum(y[i] for i in p)
            assert (total > F(23,4)) == (p == missing)
        return F(17,2)-sum(x.values())-sum(y.values())
    # Check coefficients in the aggregate dual, then compare primal and dual.
    assert all(sum(bool(e&p) for p in E) == 7 for e in E)
    assert all(sum(i in p for p in E) == 4 for i in V)
    y = {i:F(1,10) for i in V}
    bound = F(17,2)-(len(E)*F(23,4)+(7-4)*sum(y.values()))/7
    assert loss({e:F(111,140) for e in E}, y) == bound == F(1,14)
    assert F(17,2)-8-sum(y.values()) == 0
    for p in E:
        assert not loss({e:F(1,2) if e==p or e.isdisjoint(p) else 1 for e in E},y,p)
    print('LP dual and primal agree:', bound, 'and 0 for all 10 omitted pairs')

def check_entropy():
    # A uniform vector over F_5^r is viewed through the five evaluation maps
    # of the polynomial with the vector as its coefficients. Verify all ranks
    # by directly counting image fibers. Independent copies add entropies.
    hh = {I: 0 for I in Isets}
    for r, copies in enumerate((9,8,5,10), start=1):
        images = [tuple(sum(a * i**j for j,a in enumerate(coefs)) % 5 for i in range(5))
                  for coefs in product(range(5),repeat=r)]
        for I in Isets:
            fibers = {}
            for z in images:
                t = tuple(z[i] for i in I)
                fibers[t] = fibers.get(t,0)+1
            assert len(set(fibers.values())) == 1
            dim = min(r,len(I))
            assert len(fibers) == 5**dim
            hh[I] += F(copies*dim,10)
    assert all(hh[I]==h[len(I)] for I in Isets)
    print('All 31 entropy values verified from uniform fibers in units of 10 log(5)')

def check_prices():
    # A fractional eight-edge vector gives an upper bound on the price of
    # the cheapest eight edges. Its uncapped price is a further upper bound.
    # Requiring all active-set loads <= h certifies every real price vector.
    # No need to test size 1,4,5 for compatibility: they always obey the load.
    cycles = set()
    for p in permutations(range(5)):
        cycles.add(frozenset(frozenset((p[i-1],p[i])) for i in range(5)))
    assert len(cycles)==12
    certs = []
    for c in cycles:
        x = {e:F(3,5) if e in c else 1 for e in E}
        assert sum(x.values())==8 and all(0<=v<=1 for v in x.values())
        good = frozenset(I for I in Isets if sum(x[e] for e in E if e&I)<=h[len(I)])
        assert all(I in good for I in Isets if len(I) in (1,4,5))
        certs.append(good)

    def supports(indices):
        yield frozenset()
        for j,I in enumerate(indices):
            rest = [J for J in indices[j+1:] if I<=J or J<=I or I.isdisjoint(J)]
            for tail in supports(rest):
                yield tail | {I}
    # Include size 4 as well to count all laminar supports, not only maximal ones.
    count = 0
    minimum = len(certs)
    for S in supports([I for I in Isets if 2<=len(I)<=4]):
        forbidden = {I if len(I)==2 else V-I for I in S if len(I) in [2,3]}
        assert all(a.isdisjoint(b) for a,b in combinations(forbidden,2))
        ncerts = sum(S<=c for c in certs)
        assert ncerts
        count+=1
        minimum=min(minimum,ncerts)
    # Each singleton and the whole set may independently be present or absent.
    print('Laminar supports certified:',count*2**6,'minimum number of cycle certificates:',minimum)

if __name__=='__main__':
    check_lp()
    check_entropy()
    check_prices()
```

```text
LP dual and primal agree: 1/14 and 0 for all 10 omitted pairs
All 31 entropy values verified from uniform fibers in units of 10 log(5)
Laminar supports certified: 15104 minimum number of cycle certificates: 4
```

</details>


<details>
<summary>線形計画から離れ、五部門が実際に取り替えられる行を射影直線上に作る</summary>

[有限計算で支持された予想] $q=4,8$ で全行列から置換を作る。
始点と比較先を置く 90 通りの位置で、非単位の入力に対する行の探索、
半分に近い集合とその補集合での行の正確な大きさを検算する。
最後に十組での伝達、各一組を外した伝達とも整数件数の割付から計算する。
有限の $q$ では点数が $q+1$ で試行番号にも費用がかかる。表示した率は二重極限での率である。

```python
"""Finite projective-action stress test. Standalone, no external data or packages."""
from itertools import combinations, product
from fractions import Fraction as F
from random import Random
from math import prod

WORD = 'ABCDEACEBD'
EDGES = tuple(frozenset((WORD[i-1], WORD[i])) for i in range(10))
assert len(set(EDGES))==10 and all(len(e)==2 for e in EDGES)

def matrices(h,poly):
    q=1<<h
    def mul(a,b):
        z=0
        while b:
            if b&1: z ^= a
            b >>= 1
            a <<= 1
            if a&q: a ^= poly
        return z
    inv = [q] + [next(b for b in range(1,q) if mul(a,b)==1) for a in range(1,q)]
    def dehom(a,b):
        return mul(a,inv[b]) if b else q
    # Row vectors: applying permutations from left to right gives the word product.
    H = [tuple([dehom(mul(x,a)^c,mul(x,b)^d) for x in range(q)] + [dehom(a,b)])
         for a,b,c,d in product(range(q),repeat=4) if mul(a,d)^mul(b,c)==1]
    assert len(H) == len(set(H)) == q*(q*q-1)
    assert all(len(set(p))==q+1 for p in H)
    assert len(set(p[:3] for p in H))==len(H)
    return H

def check(h,poly):
    q=1<<h
    N=q+1
    H=matrices(h,poly)
    rng=Random(9129+h)
    pts=range(N)
    sep = [frozenset(x for x in pts if ((x>>j)&1)==b)
           for j in range(q.bit_length()) for b in (0,1)]
    assert all(any(x in S and y not in S for S in sep) for x in pts for y in pts if x!=y)
    balanced=frozenset(range(N//2))
    assert balanced in sep or len(balanced)==q//2
    U = frozenset(pts)
    singles = [frozenset((x,)) for x in pts]
    # Bit masks represent entire sets of admissible matrices. Test cardinality
    # and label identifiability separately on every possible local transition.
    masks = {}
    for A in singles+[U-balanced]:
        for B in singles+[balanced]:
            if len(A)>1 and len(B)>1: continue
            masks[A,B]=sum(1<<k for k,g in enumerate(H) if any(g[x] in B for x in A))
            assert masks[A,B].bit_count()*N == len(A)*len(B)*len(H)
    assert len(set(masks.values()))==len(masks)
    seen=0
    for start in range(10):
        for cut in range(10):
            if cut==start: continue
            active = set(range(10)) - {start,cut}
            nlabels = {P:N**sum(bool(EDGES[e]&P) for e in active) for P in EDGES}
            assert prod(nlabels.values())==N**56
            # The selected bounded tests include adjacent cuts and cuts opposite
            # the start. Arbitrary subsets of the labels could be kept.
            for trial in range(15):
                word=[rng.choice(H) for _ in range(10)]
                v=list(range(3))
                for i in range(10):
                    v=[word[(start+i)%10][x] for x in v]
                if v==[0,1,2]: continue
                r=next(x for x,y in enumerate(v) if x!=y)
                states={start:r}
                i=start
                u=r
                while i!=cut:
                    u=word[i][u]
                    i=(i+1)%10
                    if i!=cut: states[i]=u
                i=start
                v=r
                while i!=cut:
                    i=(i-1)%10
                    v=word[i].index(v)
                    if i!=cut: states[i]=v
                assert u!=v and set(states)==active|{start}
                S=next(S for S in sep if u in S and v not in S)
                for j,g in enumerate(word):
                    if (j+1)%10==cut:
                        assert g[states[j]] in S
                    elif j==cut:
                        assert g.index(states[(j+1)%10]) not in S
                    else:
                        assert g[states[j]]==states[(j+1)%10]
                # Now test exact product counts for a balanced separating set
                # on the same state labels. Compute all reachable images before
                # the cut and all possible preimages after the cut.
                counts=[]
                allowed=[]
                for j in range(10):
                    A=U-balanced if j==cut else singles[states[j]]
                    B=balanced if (j+1)%10==cut else singles[states[(j+1)%10]]
                    mask=masks[A,B]
                    counts.append(mask.bit_count())
                    allowed.append(mask)
                row=F(prod(counts),len(H)**10)
                assert row==F(len(balanced)*(N-len(balanced)),N**10)
                mass=row*N**8
                assert mass**7*(q-1)**56 <= prod(nlabels.values())
                if trial==0:
                    A={r}
                    for k in range((cut-start)%10):
                        j=(start+k)%10
                        A={g[x] for l,g in enumerate(H) if allowed[j]>>l&1 for x in A}
                    B={r}
                    for k in range((start-cut)%10):
                        j=(start-k-1)%10
                        B={g.index(x) for l,g in enumerate(H) if allowed[j]>>l&1 for x in B}
                    assert A==balanced and B==U-balanced and not A&B
                seen+=1
    print(f'q={q}, group={len(H)}, distinct local masks={len(masks)}, covered samples={seen}, all 90 ordered cuts')

def check_mixture():
    pairs = tuple(combinations(range(10),2))
    for p in range(10):
        # Missing constraint, average over both-free edges inside the four
        # half-weight edges. The omitted pair is the only over-budget one.
        free = [i for i,e in enumerate(EDGES) if i==p or not e&EDGES[p]]
        assert len(free)==4
        schedule=tuple(combinations(free,2))
        x=[F(sum(i not in a for a in schedule),len(schedule)) for i in range(10)]
        assert sum(x)==8
        used=[sum(x[i] for i in range(10) if EDGES[i]&P)+F(1,5) for P in EDGES]
        assert used[p]>F(23,4) and max(used[:p]+used[p+1:])==F(57,10)
    # Full constraints. Pin one additional marked state in 1/14 of the
    # coordinates, symmetrically over eight possible choices and all cuts.
    schedule = [set(a) for a in pairs for _ in range(13*8)] + [
        set(a)|{i} for a in pairs for i in range(10) if i not in a]
    x=[F(sum(i not in a for a in schedule),len(schedule)) for i in range(10)]
    assert set(x)=={F(111,140)} and 8-sum(x)==F(1,14)
    assert all(sum(x[i] for i in range(10) if EDGES[i]&P)+F(1,5)==F(23,4) for P in EDGES)
    print('Coordinate mixtures verified, including all ten omitted pairs')

if __name__=='__main__':
    check(2,0b111)
    check(3,0b1011)
    check_mixture()
```

```text
q=4, group=60, distinct local masks=35, covered samples=1325, all 90 ordered cuts
q=8, group=504, distinct local masks=99, covered samples=1349, all 90 ordered cuts
Coordinate mixtures verified, including all ten omitted pairs
```

</details>


<a id="inverse-prediction"></a>
### 7.22　既に二欄で動く設計だけから元の予想を取り戻せるか（追加検算前）

[開予想] 残った論点は、同じ登録予算で動く二欄の実装が既にあるとき、
**最小横断数を一つに減らす問題だけ**に (7.1) の内容がどれほど残るかである。
次の三説を比較する。

1. 一次の横断数だけを問題にすれば、全ての要求方向が既に実現できるので追加の制約は消える。
2. 追加の制約はあるが、全件、係数は整数、集計先が三つで、
   しかも二欄の実装が既にある入力だけなら、偏った分布と任意の出力先を扱う (7.1) の一部しか残らない。
3. この限定を全て付けても、全件の一次の横断数を一つにする登録費の普遍的な下界と、
   一般の (7.1) は同値である。より高次の変更の実行も同じ中間空間で保証できる。

[開予想] 次の入力で分ける。固定した有限の候補 $v$ に対して三つの集計先のうち一つを
$\sigma_i(v)$ として除き、残る二つから $a$ を選ぶ。§7.5 で $d=1,B=2$。
$v$ は二次の識別用、集計先は一次で、各部門の $h$ は $L+2l+2$。
全件について、二欄で同時に動かせたときにも一欄を不可能にする入力を試す。
次に §7.1 の任意の安全な行族の和集合だけを許可組にしたものを何件も束ね、
上の三集計先を一度だけ付ける。比較するのは同一の公開変更を持つ二つの中間空間である。
一次での可否と形式的変更の可否が等しくなり、さらにこの制限から
任意の入力分布での (7.1) を導ければ前の二説を退ける。
三集計先以外に、集計先が一つで二次の識別が二通りの例も使い、一次の判定が破れる範囲を調べる。

<a id="tau-equivalence"></a>
### 7.23　真に横断数を下げる再設計と、任意の分布の下界が同値になる

[紙上証明済み・査読通過] **固定した手順での費用と、手順の選び直し。**
[第11章 定理11.8](../../docs/aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md)
の有限次元の双対分類を、手順の微分の列に使う。
未課金で動かせる出力の方向は 0 とし、承認と運用点は修復中には動かさない。
有料の一欄 $e$ は剰余体上で微分の一列 $B_e$ を持つ。
一つの変更量についての公開の一次の要求を $o$ とする。
$\lambda(o)\ne0$ となる全ての一次形式で $\{e:\lambda B_e\ne0\}$ を取る。
この族の最小横断数 $\tau$ は $o$ を張る最小列数である。
実際、選んだ列で張れなければ、その列を全て消し $o$ を消さない一次形式が取れる。
ここでは変更量自体も出力するので $o\ne0$。二欄編集なら $\tau\le2$ である。
以下の最大値は全ての対象の運用点、部門、各候補、単独の各変更量について取る。

[紙上証明済み・査読通過] **部分定理。** §7.22 の整数係数の入力で、公開の許可関係は
任意の非空な $\bar R\subseteq\prod_i V_i$ として
$$
 R=\{(v_i,a_i)_i:v\in\bar R,\quad a_i\in\{0,1,2\},\quad a_i\ne\sigma_i(v_i)\}.
$$
$v_i$ は $\ell_i$ 桁の二進で識別し、各桁の応答は二次。集計先の応答は一次である。
$L_i>2\ell_i+3$、$h_i=L_i+2\ell_i+2$ とし、全件での任意の共同登録上限を $N_I$ とする。
実装は §7.4 の固有な中間空間、積と実行の検査、同じ範囲での手順の共用、
構造層の保存を全て満たすものに限る。登録数はそこで定義した極大な範囲の組で数える。
このとき次の三条件が同値である。

1. 全量の同時変更を実行でき、一次での最大の $\tau$ が 1 となる実装がある。
2. 全量の同時変更を実行でき、単独変更の実際の最大編集欄数が 1 となる実装がある。
3. 同じ $N_I$ の全件の安全な表があり、各行各部門の集計先が一種類である。

**証明。** 2 から 1 は微分すればよい。1 から 3 には、各集計先 $a$ と各変更量 $r_j$ に対する
$o=e_j+e_a$ を使う。異なる対の二ベクトルはどの剰余体でも比例しない。
$\tau=1$ なら一つの列が担当できるのは一対だけである。
従って二つの集計先には $2L_i>h_i$ 欄が必要であり、同じ範囲に入らない。
§7.4 と同様に極大な範囲から表を取り出す過程は高次の編集の費用に依存しない。
3 から 2 は (7.4) で $L_i+2\ell_i$ 欄あれば足り、整数係数の実装を作れる。
全ての撤回と差し戻しで公開関数を保つこともできる。
同じ手順の一次式をそのまま高次へ延長できるとの主張は用いていない。

[反証済み no-go] 既に全要求を実現することから 1 を推論できない。
一部門一つの $v$ に対して一つの登録だけを許し、二つの集計先を許す。
$\ell=0,L=4,h=6$ なら (7.6) 後の差を使う方法で最大編集数と最大 $\tau$ は 2 になる。
両方の先を含む唯一の範囲が要るので 1 には下がらない。
一つの集計先だけで他の読み方がなければこの差はない。

逆に (7.7) の一次の集計先と欄の割当てを離れ、(7.3) の一般の読み方に移ると、
1 から 2 への含意には反例がある。一部門、登録一つ、集計先一つとその変更量 $r$、
加えて二候補を識別する一つの読み方に二つの変更量 $t_1,t_2$、次数 2 を用いる。
$T=t_1+t_2$ と置く。有料欄を $r,t_1,t_2,z$ とし、出力は変更量自体、集計先に $r$、
二つの識別用の先に $T(T-z),Tz$ とする。$z=0,T$ の使い分けで全量を実行でき、
単独の各要求の $\tau$ は 1 になる。ところが (7.4) により実際の一欄編集には
$1+2\cdot2=5$ 欄が要る。整数上の同じ実装の費用で一次と高次を比較した例である。


[開予想] **(7.1) と同値な中間抽象の予想。** 上の三集計先の全件の問題だけを取る。
さらに、最大 $\tau$ も最大編集欄数も 2 である実装が同じ上限で既に与えられた場合だけを取る。
許可組一様とし、各部門の $v_i$ から語の各担当位置に値を与え、
全許可組が群の検査を通る任意の読み方を使う。$a_i$ はそのまま読み、$\lambda_i$ は三値一様。
群への読み方と集計先を同時に使って §7.2 の $b$ を計算する。
次の**再設計の必要条件**を予想する。

> 同じ公開応答、同じ有料欄と登録の上限を保ちながら、全量の同時変更を保ち、
> 一次の最大横断数を 2 から 1 に下げる固有な中間抽象が存在するなら、
> 全ての読み方と全ての価格について (7.20) が成立する。

$$
  \boxed{\displaystyle
       \sum_I u_I\log_2 N_I
           \ \ge\ \sum_w F_w\log_2 D_w+\sum_i c(\{i\})\log_2 3-\log_2 b .}     \tag{7.20}
$$

[紙上証明済み・査読通過] **二つの予想の同値性の証明。** (7.1) からは先の 1 から 3 を使い、集計先が一種類という
局所条件で (7.2) を適用すればよい。$\alpha_i=1/3$、全件なので $\rho(U)=1$。
ここでは登録数をすでに調べた一つの実装に限定していない。
全件を処理する中間空間の探し方と有料欄の使い方を両方変えてよい。

逆に (7.20) から、まず集計先を持たない任意の語族と任意の安全な表を取る。
その和集合を $U\ne\varnothing$、部門集合別の登録数を $M_I$、群の入力総数を $V$ とする。
全許可組を覆わなくてよい。この表を $t$ 件直積にして、$\bar R=U^t$ とする。
部門の $v_i$ は自分の $t$ 件の群入力全部である。
初めの表で同じ部門が異なる語の間で候補を連動させていてもよい。
三値の集計先を**部門ごとに一度だけ**付け、$v_i$ ごとに一つの先を任意に除く。
局所値が二種類以上なら除く先を一定にしなくてもよい。$m$ を部門数とする。


- 先に与える実装では、元の表の各局所範囲の $t$ 件分から、
  $v_i$ ごとに許される二つの集計先の両方を含める。§7.4 の中間空間を作り、
  §7.5 で一つの先の量を差で出す。識別用に $2\ell_i$ 欄を残しても
  $L_i+2$ 欄がある。どの範囲にも基準以外の先があるので、最大の $\tau$ も編集数も 2 である。
- 次の実装では各範囲を集計先ごとに分け、空でない範囲の全組を残す。各候補がもとの
  範囲に入り、与えた先を含む部分に入るので全件が通る。先の 3 から 2 で一欄になる。
- 両方とも $N_I=3^{|I|}M_I^t$ の上限で足りる。各局所範囲は元の $t$ 件の局所範囲と
  分割した先だけで決まる。二つの実装で公開側も全ての費用上限も同じである。

許可組一様で、群と集計先の組は $|U|^t2^m$ 通りに一様。従って
$b=V^t3^m/(|U|^t2^m)=(3/2)^m\mu(U)^{-t}$。
(7.20) の語の項は $t$ 倍になり、集計先と分割による追加の項は $t$ によらない。
$t$ で割って極限を取ると
$$
      -\log_2\mu(U)+\sum_I u_I\log_2 M_I\ \ge\ \sum_w F_w\log_2D_w .
$$
これを任意の安全な表に使えば §7.3 の出現数による逆向きで任意の分布の (7.1) が従う。
この部分では $q$ を大きくしたり、群を取り替えたりしない。

[紙上証明済み・査読通過] この逆向きだけなら、三つの先を付けたときの一定の負担が消えることを使っている。
**逆に消えない費用**は §7.20 で分かる。そこでは扱う先が増えるのと同時に
二欄で全件が通る同じ予算で、一欄への変更だけが新たな制約を受ける。
そこでの不可能性は一次の $\tau$ にも及ぶ。
実際 $d_i$ と $K_i$ が異なる (7.7) でも、先の比例しない列の議論から
$\tau=1$ なら各範囲で $p_iL_i\le h_i<(d_i+1)L_i$。逆に $p_i\le d_i$ なら
実際の一欄で全変更ができる。この二つが、変更量の接線が同じ二次の識別だけを加えた場合と異なる。


<a id="sharp"></a>
### 7.24　何がどれだけ鋭いか

[紙上証明済み・査読通過] **三つの集計先での一次の判定はどこまで使えるか。**
§7.23 の $L>2\ell+3$ は (7.7) から持ち込んだ扱いやすい範囲である。
三条件の同値には、$h=L+2\ell+2$ のまま $L>\ell+2$ で足りる。
実際、集計先を二つ入れて全ての $\tau$ を 1 にするには
$2L$ 本のほかに、桁ごとの変更量の単位方向に $\ell$ 本必要である。
$2L+\ell>h$ であれば前の証明が通る。

[反証済み no-go] **この下端を含めると全ての $\ell\ge1$ で破れる。**
独立反証で得た例では一部門一登録とし、全ての $\ell$ 桁と集計先 0、1 の組を使う。
$L=\ell+2$ とすれば $h=2L+\ell$。有料欄 $u_s,w_s$（$1\le s\le L$）、
$z_j$（$1\le j\le\ell$）から次の出力を作る。
$$
  r_s=u_s+w_s,\qquad t_j=z_j,\qquad
  \left(\sum_s u_s,\sum_s w_s,0\right),\qquad
  (z_j^2-u_j^2,u_j^2)\quad(1\le j\le\ell).
$$
桁の値を $b_j$、選んだ先を $a$ とし、$z_j=t_j$、
$u_j=b_j t_j$（$j\le\ell$）、
$u_{\ell+1}=\mathbf1_{a=0}\sum_s r_s-\sum_{j\le\ell}u_j$、
$u_L=0$、$w_s=r_s-u_s$ と書く。全量の同時実行ができる。
微分の列には要求する全ての単位方向と $e_s+e_a$ があり最大 $\tau$ は 1。
しかし一欄編集には (7.4) で $2L+2\ell$ 欄必要である。
一つの登録なので、全範囲を含む運用点を避けることもできない。
$\ell=1,L=3$ では七欄と八欄の差にすぎない。
同じ七欄でも、はじめから最大二欄で処理できる §7.5 の実装はある。


[開予想] **五部門の体積の式。** 全ての対に $1/7$ を付けて (7.1) の体積による形を
七乗すると、十位置の $n$ 件では
$$
         \mu(U)^7 D^{56n}(K/d)^{20}\le\prod_{i<j}M_{\{i,j\}} .                \tag{7.21}
$$

[反証済み no-go] この予想式で、右辺を固定して三指数を別々に強める試験をする。
一行の場合、§7.15 と同様に射影直線上で八つの点を固定し、一つの始点と
半分に近い集合の区切りを置くと、$q=16$ では質量が $72/17^{10}$、
$D\ge15$ なので 7 を 6 に替えれば破れる。
一般に $q$ を大きくすると一行の質量は $q^{-8}/4$ に漸近する。
従って 7 を減らすか、56 を増やす任意の固定量の強化が破れる。
また同じ一行を全ての集計先の単点の組ごとに使えば、質量不変で右辺は $K^{20}$ となる。
よって $d=1$ として $K$ を大きくすれば 20 のどんな増加でも破れる。

<details>
<summary>四つの価格で反証できる古い情報量と、十位置で指数を増減する試験</summary>

[有限計算で支持された予想] §7.19 の最初の情報量は、交差を許すと
$A,BC,CDE,BDE$ に各 $1/3$ を付けて破れる。
三つ以下なら、大きさ四以上の集合は伝達の全てを払えるので、
大きさ三以下の台 2,625 通りで伝達量の割当てを検査した。
後半では $q=4,8,16,1024,2^{20}$ の行を使う。

```python
"""Sharpness tests, including the smallest possible failure of unrestricted prices."""
from fractions import Fraction as F
from itertools import combinations
V=frozenset(range(5))
E=tuple(map(frozenset,combinations(V,2)))
S=[frozenset(A) for j in (1,2,3) for A in combinations(V,j)]
h=[0,F(16,5),F(11,2),7,8,8]

def prices():
    # A size 4 or 5 price never obstructs the fractional-load certificate.
    # Check ALL (including nonlaminar) supports of at most 3 smaller prices.
    cert=set()
    for ticks in combinations(range(20),4):
        x=[2-(2*j in ticks)-(2*j+1 in ticks) for j in range(10)]
        assert sum(x)==16 and min(x)>=0 and max(x)<=2
        good=sum(1<<j for j,I in enumerate(S)
                 if sum(a for e,a in zip(E,x) if e&I)<=2*h[len(I)])
        cert.add(good)
    count=0
    for k in range(1,4):
        for a in combinations(range(len(S)),k):
            mask=sum(1<<j for j in a)
            assert any(mask&r==mask for r in cert)
            count+=1
    active=[{0},{1,2},{2,3,4},{1,3,4}]
    lhs=sum(h[len(I)] for I in active)/3
    costs=sorted(min(1,F(sum(bool(e&I) for I in active),3)) for e in E)
    rhs=sum(costs[:8])
    assert lhs==F(227,30) < rhs==F(23,3)
    print('All supports with <=3 nontrivial prices certified:',count)
    print('Without laminarity, four prices suffice:',lhs,'<',rhs)

def exponent():
    # In SL2(F_q), q even >=4, fix the returning projective point and
    # eight intermediate points. Split one edge into two complementary
    # half sets to ensure safety. One row, one output, one word.
    for q in (4,8,16,1024,2**20):
        N=q+1
        D=q-1
        m=F((N//2)*(N-N//2),N**10)
        assert m**7*D**56 <= 1
        if q>=16: assert m**6*D**56 > 1
        if q>=2**20: assert m**7*D**57 > 1
    q=16
    m=F(72,17**10)
    print('Replacing 7 by 6 fails at q=16, ratio',float(m**6*15**56))
    # For the output exponent take singleton outputs for all parties on the
    # SAME safe input rectangle and vary every output. Then prod M=K^20.
    K=10**8
    assert m**7*15**56*K**21 > K**20
    print('Replacing 20 by 21 fails at q=16, K=10^8, d=1')
if __name__=='__main__':
    prices()
    exponent()
```

```text
All supports with <=3 nontrivial prices certified: 2625
Without laminarity, four prices suffice: 227/30 < 23/3
Replacing 7 by 6 fails at q=16, ratio 1507.1976316255093
Replacing 20 by 21 fails at q=16, K=10^8, d=1
```

</details>

<details>
<summary>五部門十位置で、一部門だけ全ての安全な相手に広げてから重複を数える</summary>

[有限計算で支持された予想] $A_5$ で一語の八位置を先に絞り、
残り二位置で選べる組を群の積から全て求める。240 組から 702 件の試験を作った。
各候補の所属先の共通部分を数えて正確な和集合に戻し、(7.21) の左辺と右辺を比較する。
この試験での最大比は 1 から遠い。こちらは相関を増やすための試験である。

```python
"""Exact union test for correlated A_5 rectangles with overlapping local choices.
Each word has its own two-position mask per output. Intersect membership
signatures to combine words, outputs and departments, without sampling inputs.
"""
from itertools import permutations, combinations, product
from collections import Counter
from random import Random
from fractions import Fraction
from math import prod

rng=Random(104691)
V='ABCDE'
W='ABCDEACEBD'
I={v:(W.index(v), W.rindex(v)) for v in V}
G=[p for p in permutations(range(5)) if sum(a>b for a,b in combinations(p,2))%2==0]
ix={p:i for i,p in enumerate(G)}
N=len(G)
D=3
mul=[[ix[tuple(h[i] for i in g)] for h in G] for g in G]
inv=[m.index(0) for m in mul]
assert N==60 and all(mul[inv[i]][i]==0 for i in range(N))
allmask=(1<<(N*N))-1

def rect(A,B):
    b=sum(1<<j for j in B)
    return sum(b<<(i*N) for i in A)
def product_set(sets):
    out={0}
    for s in sets:
        out={mul[a][b] for a in out for b in s}
        if len(out)==N: break
    return out

def local_masks():
    # Start with a cut path, then thin some transitions and replace both
    # positions in one randomly chosen department by the full set of pairs
    # admitting no forbidden completion in the eight remaining positions.
    r,c=rng.sample(range(10),2)
    t=[rng.randrange(5) for i in range(10)]
    S=set(rng.sample(range(5),rng.randrange(1,5)))
    pos=[]
    for j in range(10):
        k=(j+1)%10
        if k==c:
            A=[i for i,g in enumerate(G) if g[t[j]] in S]
        elif j==c:
            A=[i for i,g in enumerate(G) if g.index(t[k]) not in S]
        else:
            A=[i for i,g in enumerate(G) if g[t[j]]==t[k]]
        if j in ((r+1)%10,(r+2)%10,(r+4)%10,(r+7)%10) and rng.randrange(2):
            A=rng.sample(A,rng.randint(1,3))
        pos.append(A)
    expanded=rng.choice(V)
    a,b=I[expanded]
    U=product_set(pos[a+1:b])
    T=product_set(pos[b+1:]+pos[:a])
    safe=0
    correlated=False
    first=None
    for g in range(N):
        # g u h t = 1 exactly when h = (g u)^(-1) t^(-1).
        forbidden={mul[inv[mul[g][u]]][inv[s]] for u in U for s in T}
        ok=((1<<N)-1)^sum(1<<v for v in forbidden)
        safe |= ok<<(g*N)
        if ok:
            if first is not None and first!=ok: correlated=True
            first=ok
    masks={v:rect(pos[j],pos[k]) for v,(j,k) in I.items()}
    assert masks[expanded]&safe == masks[expanded] and safe
    masks[expanded]=safe
    return masks,correlated

def signatures(dom,masks):
    # Split only nonempty pieces of a partition of the entire domain.
    regions={0:(1<<dom)-1}
    for j,m in enumerate(masks):
        out={}
        for z,A in regions.items():
            if A&m: out[z|1<<j]=A&m
            if A&~m: out[z]=A&~m
        regions=out
    return Counter({z:A.bit_count() for z,A in regions.items() if z})
def combine(a,b):
    out=Counter()
    for i,x in a.items():
        for j,y in b.items():
            if i&j: out[i&j]+=x*y
    return out

def experiment(n,K,d,bases):
    # Each dictionary entry is a tuple indexed by the shared output.
    # An active output has a nonempty mask in each of the n words.
    rows=[]
    for base in bases:
        choices={}
        for v in V:
            options=[]
            for j in range(rng.randint(2,5)):
                labels=rng.sample(range(K),rng.randint(1,d))
                local=[None]*K
                for o in labels:
                    t=[]
                    for w in range(n):
                        A=base[w][v]
                        if j>0 and rng.randrange(4):
                            B=A & rng.getrandbits(N*N)
                            if B: A=B
                        t.append(A)
                    local[o]=tuple(t)
                options.append(tuple(local))
            choices[v]=options
        for j in range(rng.randint(6,17)):
            rows.append(tuple(rng.choice(choices[v]) for v in V))
    rows=list(set(rows))
    R=len(rows)
    B=Counter({(1<<R)-1:1})
    for i in range(5):
        C=Counter()
        for o in range(K):
            z=Counter({(1<<R)-1:1})
            for w in range(n):
                z=combine(z,signatures(N*N,[r[i][o][w] if r[i][o] else 0 for r in rows]))
            C.update(z)
        B=combine(B,C)
    m=Fraction(sum(B.values()),(K*N**(2*n))**5)
    audit=prod(len({(r[i],r[j]) for r in rows}) for i,j in combinations(range(5),2))
    ratio=m**7*D**(56*n)*Fraction(K,d)**20/audit
    assert 0<ratio<=1
    return ratio, any(t.bit_count()>1 for t in B), R

if __name__=='__main__':
    data=[local_masks() for _ in range(240)]
    pool=[x for x,_ in data]
    corr=sum(c for _,c in data)
    assert corr
    largest=Fraction(0)
    total=overlap=0
    for n,K in product((1,2,3),(1,2,4,7)):
        for d in sorted({1,(K+1)//2,K}):
            for rep in range(26):
                b=[rng.sample(pool,n) for _ in range(rng.randint(1,3))]
                r,o,R=experiment(n,K,d,b)
                total+=1
                overlap+=o
                largest=max(r,largest)
    print('Non-Cartesian two-position expansions:',corr,'of',len(pool))
    print('Exact-union worlds:',total,'overlapping worlds:',overlap,'maximum LHS/RHS:',float(largest))
```

```text
Non-Cartesian two-position expansions: 46 of 240
Exact-union worlds: 702 overlapping worlds: 648 maximum LHS/RHS: 2.2890698748558438e-27
```

</details>


<details>
<summary>一次と二次の食い違い、三つの集計先から元の費用を回収する計算</summary>

[有限計算で支持された予想] 二つの二次応答の反例を整数の変更で検査し、
次に (7.20) の逆向きで、一語三位置の二元群の許可組から三つを選んで 1、2、4、6 件にする。
件数によらず三集計先を一度だけ付け、全ての射影と $b$ を直接数え直す。

```python
from fractions import Fraction as Q
from itertools import product, combinations

def quadratic():
    count=0
    for r,t,u,b in product(range(-3,4),range(-3,4),range(-3,4),(0,1)):
        s=t+u
        z=b*s
        out=(r,s*(s-z),s*z)
        assert out==(r,(1-b)*s*s,b*s*s)
        reverse=(-r,(-s)*(-s+z),(-s)*(-z))
        assert tuple((c-d)//2 for c,d in zip(out,reverse))==(r,0,0)
        count+=1
    assert 1+2*2>4
    print("one flag, quadratic double read",count,"four vs five slots")

def edge_case(l):
    L=l+2
    h=L+2*l+2
    assert h==2*L+l and h<2*L+2*l
    def decode(x):
        u,w,z=x[:L],x[L:2*L],x[2*L:]
        return (tuple(a+b for a,b in zip(u,w))+z+(sum(u),sum(w),0)+
                tuple(v for a,b in zip(z,u) for v in (a*a-b*b,b*b)))
    # Linear part: centre differences, then test every required direction.
    basis=[tuple(int(i==j) for j in range(h)) for i in range(h)]
    columns={tuple((c-d)//2 for c,d in zip(decode(e),decode(tuple(-a for a in e))))
             for e in basis}
    want={tuple(int(j==i or (i<L and j==L+l+a)) for j in range(L+3*l+3))
          for i in range(L+l) for a in (0,1)}
    assert columns==want and len(columns)==h
    count=0
    for b in product((0,1),repeat=l):
        for a in (0,1):
            for rt in product((-1,0,1),repeat=L+l):
                r,t=rt[:L],rt[L:]
                part=tuple(v*k for v,k in zip(b,t))
                u=part+((a==0)*sum(r)-sum(part),0)
                w=tuple(c-d for c,d in zip(r,u))
                out=rt+((a==0)*sum(r),a*sum(r),0)
                out+=tuple(v for s,d in zip(t,b) for v in ((1-d)*s*s,d*s*s))
                assert decode(u+w+t)==out
                count+=1
    print("bits, controls, tangent slots, one-edit minimum, trials",l,L,h,2*L+2*l,count)

def reverse(t):
    # Three independent slots mod 2 in the group word: odd parity.
    # Use three allowed singleton rows; group slots are still counted jointly.
    base=((0,0,1),(1,0,0),(0,1,0))
    points=[tuple(zip(*x)) for x in product(base,repeat=t)]
    def names(v):
        return [i for i in range(3) if i!=sum(v)%3]
    old=[tuple((v,tuple(names(v))) for v in x) for x in points]
    new=[tuple(zip(x,a)) for x in points for a in product(*map(names,x))]
    assert len(new)==len(set(new))==3**t*2**3
    b=Q(8**t*3**3,len(new))
    assert b==Q(3,2)**3 * Q(8,3)**t
    for n in range(1,4):
        for I in combinations(range(3),n):
            def size(rows):return len({tuple(z[i] for i in I) for z in rows})
            M=size(base)
            assert size(old)==M**t and size(new)==M**t*2**n<=M**t*3**n
    print("copies, before, after, b",t,len(old),len(new),b)

quadratic()
for l in range(1,4): edge_case(l)
for t in (1,2,4,6): reverse(t)
```

```text
one flag, quadratic double read 686 four vs five slots
bits, controls, tangent slots, one-edit minimum, trials 1 3 7 8 324
bits, controls, tangent slots, one-edit minimum, trials 2 4 10 12 5832
bits, controls, tangent slots, one-edit minimum, trials 3 5 13 16 104976
copies, before, after, b 1 3 24 9
copies, before, after, b 2 9 72 24
copies, before, after, b 4 81 648 512/3
copies, before, after, b 6 729 5832 32768/27
```

</details>

<details>
<summary>別の計算で整数の一次と二次の全係数を検査する</summary>

[有限計算で支持された予想] $1\le\ell\le9$ の全候補で、各書き込みを線形形式で保持し、
二次式は係数の外積で比較する。出力末尾はこの構成で実際に編集した欄数の度数である。
最小横断数を 1 にする列と、全高次の応答を実行する書き込みとは異なり得る。

```python
"""Independent finite checks for the borderline L=ell+2, no dependencies.
A coordinate of a linear form is its coefficient, quadratic forms are
compared as full outer-product matrices (stronger than comparing polynomials).
"""
from itertools import product
from collections import Counter

def vector(n,j):
    return tuple(int(i==j) for i in range(n))

def add(*xs):
    return tuple(map(sum,zip(*xs)))

def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))

def square(x):
    return tuple(s*t for s in x for t in x)

def decode(L,ell,slots):
    u,w,z = slots[:L],slots[L:2*L],slots[2*L:]
    assert len(z)==ell
    zero=tuple(0 for c in u[0])
    return (tuple(map(add,u,w)),z,(add(*u),add(*w),zero),
            tuple((sub(square(t),square(a)), square(a)) for t,a in zip(z,u)))

def check(ell):
    L=ell+2
    n=L+ell
    h=L+2*ell+2
    assert h==2*L+ell
    basis=tuple(vector(n,i) for i in range(n))
    r,t=basis[:L],basis[L:]
    zero=(0,)*n
    zero2=square(zero)
    derivative_cols=set()
    for j in range(h):
        d=decode(L,ell,tuple((v,) for v in vector(h,j)))
        derivative_cols.add(tuple(v[0] for v in d[0]+d[1]+d[2]))
    demanded=set()
    edit_hist=Counter()
    for bits in product(range(2),repeat=ell):
        for a in (0,1):
            goals=tuple(add(*r) if k==a else zero for k in range(3))
            out=tuple(tuple(square(t[j]) if b==bits[j] else zero2 for b in (0,1))
                      for j in range(ell))
            u=tuple(v if b else zero for b,v in zip(bits,t))
            u=u+(sub(goals[0],add(*u)),zero)
            w=tuple(map(sub,r,u))
            slots=u+w+t
            assert decode(L,ell,slots)==(r,t,goals,out)
            for j in range(n):
                demand=tuple(row[j] for row in r+t+goals)
                assert demand in derivative_cols
                demanded.add(demand)
                edit_hist[sum(bool(row[j]) for row in slots)]+=1
    assert len(demanded)==h
    # Each varying bit requires a different slot for each of its two
    # assignments under a genuine one-edit solution, via the public inverse.
    assert 2*L+2*ell>h
    print(f'ell={ell} L={L} h={h} candidates={2**(ell+1)} '
          f'tau=1 single-edit minimum={2*L+2*ell} '
          f'actual writes in this tau=1 construction={dict(sorted(edit_hist.items()))}')

if __name__=="__main__":
    for ell in range(1,10):
        check(ell)
```

```text
ell=1 L=3 h=7 candidates=4 tau=1 single-edit minimum=8 actual writes in this tau=1 construction={1: 10, 3: 4, 5: 2}
ell=2 L=4 h=10 candidates=8 tau=1 single-edit minimum=12 actual writes in this tau=1 construction={1: 28, 3: 12, 5: 8}
ell=3 L=5 h=13 candidates=16 tau=1 single-edit minimum=16 actual writes in this tau=1 construction={1: 72, 3: 32, 5: 24}
ell=4 L=6 h=16 candidates=32 tau=1 single-edit minimum=20 actual writes in this tau=1 construction={1: 176, 3: 80, 5: 64}
ell=5 L=7 h=19 candidates=64 tau=1 single-edit minimum=24 actual writes in this tau=1 construction={1: 416, 3: 192, 5: 160}
ell=6 L=8 h=22 candidates=128 tau=1 single-edit minimum=28 actual writes in this tau=1 construction={1: 960, 3: 448, 5: 384}
ell=7 L=9 h=25 candidates=256 tau=1 single-edit minimum=32 actual writes in this tau=1 construction={1: 2176, 3: 1024, 5: 896}
ell=8 L=10 h=28 candidates=512 tau=1 single-edit minimum=36 actual writes in this tau=1 construction={1: 4864, 3: 2304, 5: 2048}
ell=9 L=11 h=31 candidates=1024 tau=1 single-edit minimum=40 actual writes in this tau=1 construction={1: 10752, 3: 5120, 5: 4608}
```

</details>


<details>
<summary>一欄の問題から戻した三角形の価格を二つずつの範囲で検算する</summary>

[有限計算で支持された予想] $A_5,A_6,A_7$ の三角形で両端に各二つの範囲を置く。
一つの点の像と逆像の所属先で定め、互いに重なってもよい。
中央は組み合わせる両端を決めてから許せる最大の範囲を二つ作る。
中央で同じ範囲になる場合は一つとして価格を再計算した。
合計 1,542,900 配置で各単独の価格を $1/2$、$D$ を上界 $n-1$ に置き換えて試す。
表示の最大値は中央の二範囲が相異なる場合である。

```python
from itertools import permutations, combinations, combinations_with_replacement, product
from fractions import Fraction

def canonical_pairs(n):
    # Four membership counts classify two ordered subsets up to S_n.
    # Some class has >=2 elements. Its transposition corrects parity,
    # so classification holds independently under A_n on either side.
    for a in range(n+1):
        for b in range(n+1-a):
            for c in range(n+1-a-b):
                x0=(1<<(a+c))-1
                x1=((1<<(b+c))-1)<<a
                if x0 and x1 and x0!=x1:
                    yield x0,x1

def even_permutations(n):
    for p in permutations(range(n)):
        if sum(x>y for x,y in combinations(p,2))%2==0:
            yield p

def check(n):
    D=n-1 # upper bound from the permutation representation
    perms=list(even_permutations(n))
    size=n*n*len(perms)
    points=range(n)
    transitions=[[0]*n for _ in points]
    for t,b in enumerate(perms):
        for x,y in enumerate(b):
            transitions[x][y]|=1<<t
    labels=list(canonical_pairs(n))
    atoms={x for pair in labels for x in pair}
    invalid,cell={},{}
    for X,Z in product(atoms,repeat=2):
        forbid=area=0
        for x,y in product(points,repeat=2):
            if X>>x&1 and Z>>y&1:
                forbid |= transitions[x][y]
                area |= 1<<(n*x+y)
        invalid[X,Z]=forbid
        cell[X,Z]=area
    E=[tuple(j for j in range(4) if m>>j&1) for m in range(1,16)]
    choices=[(i,j) for i,j in combinations_with_replacement(range(len(E)),2)
             if all((i+1|j+1)&side for side in (3,12,5,10))]
    trials=valid=merged=0
    best=0
    witness=None
    for X,Z in product(labels,repeat=2):
        pairs=list(product(X,Z))
        B=[]
        for e in E:
            bad=area=0
            for idx in e:
                bad |= invalid[pairs[idx]]
                area |= cell[pairs[idx]]
            mask=(1<<len(perms))-1-bad
            B.append((area,mask,area.bit_count()*mask.bit_count()))
        trials+=len(choices)
        for i,j in choices:
            a,b,u=B[i]
            c,d,v=B[j]
            if not b or not d:
                continue
            volume=u+v-(a&c).bit_count()*(b&d).bit_count()
            # F=1 at singleton prices 1/2. Test in exact squared form.
            if b==d:
                merged+=1
                assert (D*volume)**2 <= 4*size**2
                continue
            valid+=1
            assert (D*volume)**2 <= 8*size**2
            if volume>best:
                best=volume
                witness=(X,Z,E[i],E[j])
    print(f'A{n}: {trials} incidence patterns, {valid} distinct and {merged} merged maximal pairs, '
          f'largest mu={Fraction(best,size)}, '
          f'max (D*mu)^2/8={Fraction((D*best)**2,8*size**2)}, witness={witness}')

if __name__=="__main__":
    for n in (5,6,7):
        check(n)
```

```text
A5: 160000 incidence patterns, 12003 distinct and 2253 merged maximal pairs, largest mu=16/125, max (D*mu)^2/8=512/15625, witness=((1, 2), (3, 12), (1, 2), (0, 3))
A6: 422500 incidence patterns, 35294 distinct and 6502 merged maximal pairs, largest mu=14/135, max (D*mu)^2/8=49/1458, witness=((1, 2), (3, 12), (1, 2), (0, 3))
A7: 960400 incidence patterns, 85712 distinct and 15412 merged maximal pairs, largest mu=152/1715, max (D*mu)^2/8=103968/2941225, witness=((1, 6), (3, 12), (1, 2), (0, 3))
```

</details>

<a id="change-synthesis"></a>
### 7.25　同じ設計のどの判断が変わるか

[開予想] **予想を使う前と後。**
最初に調べるのは、ある運用点の上で**誰が、どの候補のまま、どの変更を実行できるか**である。
その点から見た各部門の範囲を、三つの問題で共通に扱える。

| 手を加える条件 | 変わらないもの | 実際に変わるもの |
| --- | --- | --- |
| 同じ表を未知の接続先に渡し、候補と集計先を別型から対の型へ替える | 候補、許可組、実装で使える各欄 | 同じ集計先の異なる候補にも (7.12) が使える。全集計先のない行に許される候補が一つになる |
| 一欄への低減を課す | 公開関係、用意する欄の上限、全量の実行、登録上限 | (7.4) と §7.23 により、同じ範囲に入れられる集計先の集合が変わる |
| 費用を二部門それぞれから、組として読める種類数に替える | 各範囲の中で許される変更、承認全体の安全性 | 二部門に接する伝達点は一つ。二つの異なる集計先は二つ。四角形では損 $2/3$ を無条件で決定 |
| 監査する全ての組から任意の一組だけ上限をなくす | 全部門の公開仕様、局所の費用、残る全ての上限 | (7.18) の差。五部門の一欄への低減が可能になる。**元の上限での不可能性が予想による部分** |

[開予想] **作業の順序。** 例えば五部門の十操作なら、中央の担当は各二操作の候補と
集計先の指定を受け、十操作を順に合成した結果が許されるかを確認する。
§7.20 の伝達の割当て、試行番号、伝達点と集計先の区画を選んで一行を発行する。
一件の全件用の試行は、§6.9 の確率的な存在証明の代わりに、
始点三つと射影直線上の点の二進表記の異なる桁を使ってもよい。
恒等でない射影変換が動かす始点を選び、伝達しないもう一辺で出会う二点を
その桁と向きで区別できる。各部門には自分に属する位置の像・逆像への条件と、
選べる集計先、変更量をどの欄に書くかだけを渡す。
監査先は自分の部門集合に対応する範囲の組を登録する。
その後、同じ版の同じ承認である限り、各チームや AI は相手の変更前後の実装を読まずに
局所検査だけで候補を入れ替えられる。語の積が単位元でないことは行の全組について既に保証されている。
承認の発行そのものを各部門が独立に行えるとは仮定していない。


[開予想] **既知の方法だけでどこまで行けるか。**
[§6.25](#comparison) に加えて、三つの近い考え方を切り分ける。

- Shearer の不等式、分数辺被覆による関係の結合サイズの上界、線形計画の双対は
  与えた値を各集合へ射影したときの計数に使える。例えば §7.15 の伝達点を
  各所属範囲から回収できる場合は (7.16) の割当てが作れる。
  一般の承認では同じ入力の行を他部門の値にも依存して選べる。各行が直積であっても
  同じ位置の間で受け渡す点を固定できるとは限らない。§7.21 では
  記録変数どうしのエントロピーが満たす全ての制約と、一組でも価格のない場合の全予想を与えても足りない。
- 冪等保存演算を使う A1 は未知の接続先での比較を演算の延長に変換する。
  §6.8 の語だけの射影性を使っても、集計先を加えると任意の集計先演算が残る。
  各行だけを検証する方法も、極大な行だけを検証する方法も §7.13 で破れる。
  ここで新たに得たのは、所与の全ての行に対する**二案での必要性と任意案数での十分性**である。
- [n1027 定理3.6](../../docs/note/n1027_shigure_v2_mathematical_foundations.md)
  では固定した直結表示と中間表示で横断数を比較する。
  ここでの問いは、公開関数を保つ固有な空間を選び直しても、指定された数の登録で
  一欄へ下げられない条件である。多項式の枝の交わりと、同時に実行する手順の必須の列を用いて、
  登録する範囲を与えられていない空間からもその範囲を読み取る。
  (7.20) には、初めから二欄の実装が与えられているという制限を付けられる。


[開予想] **三つの仮説に戻る。** H1 の「同じ成否」では同じ公開許可組での
§7.12 の一行の差と §7.23 の二欄から一欄への差を説明できない。
H2 のうち、交換と修復を独立に判定して最後に突き合わせれば足りるという説明も、
一欄で許される範囲が交換のためさらに単点に絞られる例を取りこぼす。
同じ構造を異なる費用で読む H3 を採る。位置を保った B1 からの復元、撤回と退路、
G-143 との関係は [§6.22](#cross) を使う。
ただし三つの成否が常に同値だという結論や、全ての有限関係の最適費用を
一つの群検査が達成するという結論は得ない。
A13 全体、無限時間の波及半径、一般の導来ブローアップの最適中心、
記録の再承認や新旧併用の実費はこの結果の外にある。

</details>

<a id="verdict"></a>
## 8　第 6 サイクルの部分結果と判定の訂正

[開予想] **どの量を同時に制御するか。** [設定 B](#old-overview) の体積不等式を、
[分布と集計先を含む (7.1)](#joint) で問う。
達成する構成では、語に沿って隣り合う二部門が一つの点を共有する。
その一方だけを監査しても、両方を一緒に監査しても、伝達点の記録は一つ分である。
ところが、一欄で引き受けられる集計先を増やす費用は部門ごとにかかる。
同じ承認のどの部分を誰が区別できるかを固定すると、両者を合わせてどれだけの登録が要るか、
その登録を減らすと引き受けられる割合にどれだけの損が出るかを一つの式で問える。

[紙上証明済み・査読通過] **三つの問いの関係。** (7.1) と、次の二つの**普遍的な下界**は互いに同値である。

1. 記録を設計する前に、任意の有限 Law で、合成の検査と局所の変更費から得られる (7.2)。
2. 二欄の実装があるものに限り、同じ公開応答と予算のまま一次の最大横断数を 1 にする再設計に課す (7.20)。

前者には [§7.3](#equivalence) で記録の情報を集計先で条件付ける。
後者には [§7.23](#tau-equivalence) で、部分被覆を何件も束ねた後にだけ三値の集計先を付ける。
この逆向きでは集計先の費用は極限で消える。
集計先の費用が極限で消えない場合の帰結を、次の例で見る。

[開予想] **設計判断が分かれる例。** 五部門の [§7.20](#one-less) で、
全件の処理に必要な率と、率の上限が $23/4$ のときの損を並べる。
「損」は許可組一様で指定の欄数で処理する割合 $\theta$ に対する
$-\log_2(\theta)/(n\log_2 q)$ の二重上極限の最適値である。$q$ を固定して件数 $n$ を増やし、次に $q$ を増やす。

| 同じ変更を届ける方法 | この率で全件を処理できる | $23/4$ で達成できる損 | (7.1) が真なら |
| --- | ---: | ---: | --- |
| 二欄、全十組 | $28/5$ | $0$ | この率が最小 |
| 一欄、どの九組でも | $57/10$ | $0$ | この率が最小 |
| 一欄、全十組 | $29/5$ | $1/14$ | この率が最小で、この損が最小 |

左から二、三列目は構成で確定している。予想を使うのは、表も中間空間も自由に選び直すとき、
さらに低い費用で同じ要求を扱える可能性を排除する向きである。
この区別が [第 5 サイクル](#fifth) から残った課題であった。
三角形の X1 では同じ向きが、共通率 $2/3$ に届くための最後の下界になる。

[反証済み no-go] **退けた説明と系譜。**

| 当初同一視したもの | 差を示すもの | その先に残した量 |
| --- | --- | --- |
| 点の被覆と、変更後の全候補の被覆 | 三値不等号の一列 | 同じ範囲に含めて選び直せる候補 |
| 一つの表と、それを分割した表の交換 | 案件の組替えで 12 と 16 が分かれる | 手元の範囲の再利用と組合せ |
| 公開関数の保存と、編集費の低減 | 同じ点で接する枝、撤回する三つの承認 | 局所環で残る応答と必要な有料欄 |
| 個々の承認の良さと、表の費用 | 重みを最適化しても足りない和集合 | 捨てた入力と部門別の登録数 |
| 合成に足りる登録と、編集を下げる登録 | 二欄でも準備不足になる最小例は $L=3$、二つの集計先 | 実行できる範囲ごとの集計先数 |
| 個別の最大値または合計と、共同で読む組 | 四角形の損は 0 と 1 の両予測に対し無条件に $2/3$ | 任意の監査先が同じ行から読む範囲の組 |

[開予想] **独立査読。** 第 5 サイクルで保留した (6.25) と採用条件を含めて再判定した。六回を通じて掲載した 44 本の Python はそれぞれ別のプロセスで再実行し、全ての掲載出力と一致した。

| 観点 | 中心予想 | 部分結果 |
| --- | --- | --- |
| 厳密性・反証 | No major findings。分布の条件付け、複製による逆向き、二種類の証明の壁を確認 | No major findings。§§6–7 の検算 40 本の出力、加法鎖、(6.25)、交換の条件、一次と高次の費用を照合 |
| 新規性・統一性 | No major findings。X1 と、二欄が既に動く同じ予算での横断数低減に効く | No major findings。非極大な行を含む交換、五部門の率と処理割合の区別を確認 |
| 工学への影響 | No major findings。全十組と各九組の差を有理数の線形計画で独立に確認 | No major findings。三始点の全探索、(6.25)、二つの料金比較、型による交換の差を再現 |

査読上の注意点は三つある。公開要求全体を維持しても一承認での選択は狭まり得る。
A1 が比べるのは接続後の費用である。[§7.17](#pointwise) の点での検査は、公開座標の多項式が誘導する関数を使う。

[開予想] **当初の七条件の評価。** 以下は第 6 サイクル時点の記録であり、2、4–7 の充足判定を撤回する。

| 条件 | 判定の根拠 |
| --- | --- |
| 1　多世界での反証 | [§7.18](#joint-tests)、[§7.21](#entropy-gap)、[§7.24](#sharp)。交代群での相関、非一様な入力、候補の型、冪零を含む係数環、複数の読み方を検査。一般の (7.1) の反例は得ていない |
| 2　一般性と鋭さ | [§7.2](#repair-inspection) の任意の有限 Law、[§7.4](#color-edit) の非零可換環上の複数の非線形応答。個別の密度比、点だけでの判定、一次への置換、(7.21) の三指数の強化に反例 |
| 3　部分証明と証明の壁 | [§7.7](#joint-proofs) の二色と四角形、[§6.24](#odd) の三角形など。[§7.16](#proof-failures) では第一の手法と、第二の手法が必要とする強い命題を別々に反証 |
| 4　新規性と統一性 | [§6.25](#comparison)、[§7.25](#change-synthesis)。最大値と合計の双方を退け、合成と集計先が同じ記録を使う効果を測った。[§7.21](#entropy-gap) では全ての二人組に同時に価格を付ける必要が生じる |
| 5　波及力 | [§6.9](#reach) の X1 と [§7.23](#tau-equivalence) の中間抽象。さらに [§7.13](#cutoff) で、§6.8 の語と集計先の全件被覆に対する二案打切り。全てに共通する操作は、各部門が選び直せる範囲を分け、その組を残すこと |
| 6　工学 | [§7.10](#choice) の三案の全件では 19 回目で採用案が替わる。救済を許す場合の条件付き保証、監査を一つ外せる場合の構成、交換に用いる型を変えたときの判定を分離 |
| 7　独立査読 | 厳密性、新規性、工学の三者とも中心予想と部分結果の双方で No major findings |

[開予想] **設定 B に残す予想。** (7.1) の同値な形式を示しただけでは、設定 C で独立に必要とされた最適中心の選択は解けない。
新規性の判断は §6.25 と §7.25 の比較範囲による。一般形の証明は残る。
未解決の核心の一つは、単一の三角形で、重なりに制限のない行の和集合が
$\mu(U)^2 D^2\le M_1M_2M_3$ を常に満たすかどうかである。
ここで三つの価格は各 $1/2$、集計先は一つとした。
一方、これを証明しても、合成中に同じ部門が何度も現れ、
複数の監査先に記録がまたがる場合まで導く手順が要る。
次に調べるべきなのは、[§7.18](#joint-tests) の分布による最大化 (7.17) で、
行の組合せと群の積の条件を保ったまま、同じ範囲の再利用を評価できるかである。
