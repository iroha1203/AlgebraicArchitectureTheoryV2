# G-144　何日先まで直せるか、何件を独立に承認できるか

[研究目標](../goals/G-144-aat-change-containment-and-structural-decoupling.md) ・ [AAT の第 4・7 問](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) ・ [第 1〜6 回](evidence/G-144-cycles-01-06.md) ・ [第 7〜12 回](evidence/G-144-cycles-07-12.md)

<a id="overview"></a>
## 同じ変更を最後まで扱えるか、誰が独立に出荷できるか

[開予想] **第 13 回で確定した二予想（H2）。** 更新を発行した後でどの値を読むかが決まり、
部門は許可を受けた後で別々の候補を選び直す。前者には何日分の訂正を残すか、
後者には各部門が何ビット読むかという二つの費用がある。
[同じ移管で片方だけを変えた比較](#same-release) では、一方の全ての応答を知っても他方は決まらない。
[第 12 回の配備判断](evidence/G-144-cycles-07-12.md#one-time-axis) は必要な記憶と計算を
現実の範囲に抑えられず撤回した。今回は移管後の 16 ビットカウンタの差を一日ごとに合計する。

| 問い | 無条件で分かる範囲 | 予想が真なら |
| --- | --- | --- |
| A　後から読まれる変更の封じ込め | [三候補の 11 要求](#three-names) で 28 日分が必要。全登録に 52 日分で十分 | [四週で全登録を受けられる](#admission)。二系列・16 ビット・幅 3。翌日報告込み |
| B　三部門の並列統合 | [管理表を移す](evidence/G-144-cycles-07-12.md#primary-choice) と 1,024 件を一部門 1,056 バイトで承認できる | 直結と共通振替表はその枠で不可。一部門の移行で十分。移動が半数未満なら別枠を使う |

[開予想] **[A　最後の一層を分ける](#gamma)。** $k$ は可換 Artin 局所環、
$\mathfrak m$ は極大イデアル。日付を $t$ の次数とし、今見える要求ごとに
[全ての候補を発行してから一つが読まれる](evidence/G-144-cycles-07-12.md#local-response)。
計 $D$ 成分で任意の $D$ 要求ずつの無期限の試験を幅 $c\ge1$ で通したとき、
全要求に通じる最良の一律半径を $F_D$ とする。$s=1/t,\ R=k[[s]]$ とし、
$s^{-c}R^D$ と $R^D$ の間の部分加群 $L_I$ を各試験 $I$ に置く。
$(Z:L)=\{a\in R:aL\subseteq Z\}$ とし、$Z$ は全要求 $e$ で $Z=\sum_{I\ni e}(Z:L_I)L_I$ を満たす $R^D$ の最大部分加群。
$\gamma_D$ は $s^j\in\sum_{I\ni e}(Z:L_I)$ となる最小 $j$ の全入力での上限である。
一成分の [共通イデアル](#scalar-ideal) で剰余の最初の位置 $b$ と単項 $s^d$ の最初の位置 $d$ を測る。
予想は $b=d$ と次の式である。
$$
             \gamma_D(k,c)=c+\gamma_1(k/\operatorname{Ann}_k\mathfrak m,c)
                    \qquad(D\ge2,\ \mathfrak m\ne0).
$$
[開予想] これで $F_D=c-1+\gamma_D$ が出る。$\gamma_1=c+d$、体では $\gamma_D=c$。
[非線形な多段合成](#same-position) と [同じ履歴で全知が節約する日数](#history-price) にもこの値が現れる。

[開予想] **[B　三つの接点での縮約](evidence/G-144-cycles-07-12.md#trace-cost)。**
任意の同時分布で、有限の提出 $X$ と各者の受信記録 $Z_i$ から決まる許可に $X\in\prod_i B_i(Z_i)\subseteq R$ を課す。
ここで $R$ は任意の有限許容関係。全台の積確率 $\mu$ に対し、三者が各自の文字に割り当てる有限複素行列の列表示の
二次モーメントが各 $\mu_i$ で単位行列以下、積の跡が $R$ 上で一定の $\lambda>0$ なら
$$
                    \sum_i H(Z_i)+2D_{\rm KL}(p_X\Vert\mu)\ge4\log_2\lambda .
$$
[開予想] これで [n1033 X1 の全奇数長](evidence/G-144-cycles-07-12.md#x1-odd) に届く。
三角形では共通率の下界を $11/21$ から構成値 $2/3$ まで引き上げる。

[開予想] **[第 13 回の判定](#round-thirteen)。** 二予想の発見で停止する。一般形はどちらも未証明。
A の四週保証には (16.3) の [一つの有限な帰結](#admission) で足りる。
B の判断は 1,024–1,109 バイトの範囲で変わる。移動が半数未満の案件には別に 4,128 バイトを確保する。

| 条件 | A | B |
| --- | --- | --- |
| 1・2　反証と一般性 | [整数](#integer-triangle)、[合流と次元](#growth)、冪零、読取り順と積 | [重複・非可換積・整数の三次式](evidence/G-144-cycles-07-12.md#integer-trace) |
| 3　部分結果と壁 | [一成分の全解](#prepared)、三層、[全方向と係数の違い](#barriers-13) | [一部門による上界](#local-trace)、[記録と行列の二つの壁](evidence/G-144-cycles-07-12.md#obstructions-10) |
| 4・5　新規性と固有要件 1・2 | [n1029 の (19)・(101) への帰結](#reach-13) | X1。C の一般解は含めない |
| 6　固有要件 3 | [登録から二版の保管までの費用](#deploy-cost) | [分担、最小横断数、混在](#same-release) |
| 7 と横断 | [三査読とも中心・部分を別に通過](#review-13) | [第 5・6・8 問と G-143](#reach-13) |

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

<a id="first-modules"></a>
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

[紙上証明済み・査読通過] **(15.1) での上限を移す。** $c=1$ で (15.2) が $X_0=V$ を保ったまま止まったとする。
各 $I$ には、もとの試験で一手延ばせる状態のうち無期限に保てるものの $k$ 線形包
$W_I=V+tU_I$ を使う。型が複数なら型ごとの直和。列は一つの型に属するように取れる。
各 $X_j$ も型の直和である。$t^j a$ 倍した $B_I$ の列には
同じ $t^j a$ 倍を施した局所応答を使う。$a\in P_{I,j}$ ならそれが発行する全候補も
$\sum t^j X_j$ に入る。任意の入力を (15.2) の当該要求の和に分解し、
必要な型への射影を取って応答を足せばよい。
逆に (15.1) は標準基底の列で入力等式を消去でき、(13.7) の形になる。
従ってこの最大値を測れば全規則に共通する最良上限が分かる。
この段階では候補数を動かしている。配備で実際に必要な数は別に検査する。

[紙上証明済み・査読通過] **係数を比べられるとき。** 以後しばらく $\mathfrak m=(\pi)$、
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

[紙上証明済み・査読通過] **§15.3 の三説の判別。** 二成分では次の等号を示せる。
$$
        F_2(k,1)=\min\{r\ge1: T(r)+1\ge h\}.                           \tag{15.4}
$$
法 16 では 3、法 128 では 4、8 ビット語では 5。順に第一説、第二説が消え、第三説が残る。

[紙上証明済み・査読通過] **上限の証明。** $U\subseteq V=k^2$ は
$U=\pi^a(k v+\pi^l V)$、$0\le a\le a+l\le h$ と書ける。
非零なら最小の桁 $a$ を持つ列を一つ取り、$\pi^a$ を除いた原始列 $v$ を基底に延ばし、
他の列から第一成分を消せばよい。零のときは $a=h,l=0$。
$v$ の向きは $\pi^l$ を法とする単数倍までの情報を持つ。
最初の $d$ 桁の向きとは $d\le l$ に対する $k v+\pi^d V$ のこととする。
各要求 $e$ から出る全辺に共通する最長の向きを $L_e$ とする（長さは $|L_e|$）。
どの二要求も一辺を共有するから、二つの $L_e$ は短い方の長さまで一致する。
全てを延ばす原始列 $v_*$ を固定し、$P_d=k v_*+\pi^d V$ と置く。
「一致」は所定の長さまで情報を持つことも要求する。

[紙上証明済み・査読通過] 各 $e$ での $a$ の最大を $p_e$ とする。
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

[紙上証明済み・査読通過] 各要求について、$N_b$ に入るように各辺の $U$ を個別にスカラー倍して張る和を $M$ とする。
次の二点が鍵である。

- $M+\pi^b V=N_b$。$d_b>0$ なら一致する辺で先頭を作れ、$d_b=0$ なら直ちに成り立つ。
- $M\ne N_b$ なら $p_e\ge1$、かつ **ある辺がそのまま $N_{b+1}$ に入る**。

[紙上証明済み・査読通過] 二点目を示す。$M\ne N_b$ なら $b<h$ である。
まず $a>A_b$ の辺があれば、その $U$ が $N_{b+1}$ に入る。
実際、基底を $v_*$ とその補で取る。第一成分は既に $\pi^{A_b+1}$ の倍数である。
第二成分に桁 $b$ 以下のものがあれば、この辺を必要なだけ $\pi$ 倍して第二成分の最小の桁を
$b$ にできる。$d_b>0$ なら先頭の列を引いて第二成分の桁 $b$ を残せる。
$d_b=0$ では $a>b$ に反する。従って第二成分も $\pi^{b+1}$ の倍数でよい。

[紙上証明済み・査読通過] 残る場合は全辺で $a\le A_b$ である。$d_b=0$ なら、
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

[紙上証明済み・査読通過] $X_0=V$ とし、第 $j$ 日には $b=b_0+j-1$ について
$X_j=\pi^{s}N_b$ を置く。$s$ はそれまでの $b$ の和。
前日から遅れた列で $\pi^s M$ を出せる。足りないときだけ、当日の定数の列の係数に
$\pi^{s+b}$ を使う。そのための辺は二点目にあり、翌日の全候補も保てる。
最後の $r$ 日目には $s+b\ge T(r)\ge h-1$ だから、
$p_e\ge1$ であることから $\pi^{s+b}U=0$ となる辺を使えば、翌日は零にできる。
これで (15.2) の各次数を生成した。

### 15.6　下限を使い切る族

[紙上証明済み・査読通過] $r\ge2$ で $h\ge T(r-1)+2$ とする。要求は $*,0,\ldots,r-1$ の $r+1$ 個。
$(a,b)$ で $U=\pi^a k\oplus\pi^b k$ を表して
$$
 U_{*,0}=(0,0),\quad U_{*,i}=(1,i)\ (i\ge1),\qquad
 U_{i,j}=(0,\max(1,j-1))\quad(0\le i<j\le r-1).                         \tag{15.5}
$$
$X_j=(s_j,b_j)$ と書く。対角の場合、(15.2) は対角のまま止まる。
$X_0=V$ が保てて半径 $r-1$ で済むと仮定する。$s_0=b_0=0,\ s_r=b_r=h$ である。

[紙上証明済み・査読通過] 要求 0 から $s_1=0$。一般に $s_j\le b_{j-1}$ かつ $s_j<b_j$ なら、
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

[有限計算で支持された予想] 法 2、4、8 の全三要求は [§15.3](#first-modules) の同じ検査を参照。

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

[紙上証明済み・査読通過] **一様上限と等号を与える環。** §15.2 の全ての非零可換 Artin 局所環と
全ての $D,c\ge1$ に対して
$$
                   F_D(k,c)\le (h+1)c-1.                                 \tag{15.6}
$$
各 $h,D,c$ で等号を取る環と規則がある。体なら常に $2c-1$ が最良である。
この主張は試験での応答に次数ごとの分解を要求しない。

[紙上証明済み・査読通過] **反転して足す。** $z=t^{-1},\ \kappa=k/\mathfrak m$ として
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

[紙上証明済み・査読通過] **全族に共通の和。** この形の $D+1$ 個の加群 $T_i$ を取る。
各 $T_j$ の生成列は $z^{q_j}x_j$ の形、$q_j=r_I-d_I,\ x_j\in M_I$。
$i$ 以外の各 $T_j$ から一列ずつ取った剰余の行列式の最小付値を $p_i$ とする。
定数由来の列を選べるため有限である。任意のそのような行列式は、剰余を取る前から
$z^{p_i}A$ に入る。実際、重みを外した列の行列 $B$ の剰余の Smith 指数を $s_l$ とし、
零には無限大を使う。剰余での行列操作を $k[[z]]$ に持ち上げると、
各行が $z^{\min(c,s_l)} A$ に入る。持ち上げの誤差は $\mathfrak m k[[z]]$ に入るからである。
一方 $[\bar B\mid z^c\mathrm{Id}]$ の最大次数の小行列式の付値の最小は
$\sum_l\min(c,s_l)$。置き換えた各列には同じ重みを持つ同じ試験の定数由来の列を割り当てられる。
従って $p_i\le\sum_{j\ne i} q_j+\sum_l\min(c,s_l)$ である。

[紙上証明済み・査読通過] 最小値を取る行列式は $z^{p_i}$ と $A$ の単元の積になる。
選んだ第 $j$ 列を $T_i$ の任意の生成列に替えた行列式は $z^{p_j}A$ に入る。
従って Cramer の公式で、$v_i=p_i-\min_j p_j$ と置けば
$$
         z^{v_i}T_i\subseteq\sum_{j\ne i}z^{v_j} T_j .
$$
総和はどの一項を除いても変わらず、剰余で付値零の成分があるため、
どの表示にも重み零の項が残る。共通元のない極小な要求集合から $D+1$ 個を指定し、
そのうち一つずつを外した残りの全要求に共通する加群を $T_i$ に使うと、
この和は全ての要求の族に入って矛盾する。

[紙上証明済み・査読通過] **係数列に戻す。** 共通元 $T$ を取ると、各要求におけるその表示で
$$
 \{x\in k[t]^D:z^{2c-1}x\in T\}
     =\sum_{I}\sum_{a=0}^{h-1}\mathfrak m^a
        \sum_{0\le j\le (a+1)c-1+d_I-r_I}t^j W_I .
$$
右から左は代入。逆は級数を展開して $t$ の非負次数部分を取る。
負のシフトから残る次数 $c-1$ 以下の部分は、重み零の試験の標準基底のシフトで作れる。
従って左辺が定数を含み、どの要求でも型に合わせて局所応答を足して閉じられる。
$T\subseteq A^D$ から次数は (15.6) 以内となる。

[紙上証明済み・査読通過] **等号。** 任意の体 $K$ で $k=K[a_1,\ldots,a_{h-1}]/(a_1^2,\ldots,a_{h-1}^2)$。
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

[紙上証明済み・査読通過] **一日動く場合の式。** イデアルが一列に並ぶ環で全要求数 $n\ge D$ も固定すると、最悪値は
$$
   \min(n-D+1,r_D),\quad r_1=\min\{r\ge1:T(r+1)\ge h\},\quad
   r_D=\min\{r\ge1:1+T(r)\ge h\}\quad(D\ge2).                               \tag{15.7}
$$
§15.7 の第一説が残った。三成分、法 16 で第二説と第三説を同時に退ける。
以下では二成分での向きの比較の代わりに、一桁だけ広げたとき残せる部分空間を使う。

[紙上証明済み・査読通過] **各要求の二つの役割。** $Z\subseteq V$ に対して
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

[紙上証明済み・査読通過] **一桁の縮小。** $Z=C_{s+1}$ として $W=(Z:\pi)/Z$ を見る。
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

[紙上証明済み・査読通過] $e_0\in A_{s+1}$ があるとする。零までの列に使った要求と $e_0$ の合計が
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

[紙上証明済み・査読通過] **何桁ずつ進めるか。** 初回は全要求を対象に、次からは直前に選んだ $s$ に対する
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

[紙上証明済み・査読通過] **等号。** $m=\min(n-D+1,r_D)$ とする。$m=1$ は全辺で $U=V$ とする。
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

[紙上証明済み・査読通過] 半径 $m-1$ で (15.2) が定数を保つとし、$q_j$ を $\pi^{q_j}V\subseteq X_j$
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

[紙上証明済み・査読通過] **一般の幅の検査。** (15.1) の列を $V\subseteq W_I\subseteq k[t]^D_{\le c}$
の任意の生成列とする。半径 $r$ で必要十分な条件は、$V\subseteq X\subseteq k[t]^D_{\le r}$ で
$$
          X=\sum_{I\ni e}(X:W_I)W_I\quad(\forall e),\qquad
          (X:W)=\{f\in k[t]: f W\subseteq X\} .                            \tag{15.10}
$$
積は積の $k$ 線形包である。§14.11 と §15.4 の議論は列を替えても同じである。
特に $D=1$ で全要求数を動かすなら、**全ての $W$ で同じ $X$ が使えるか**を問える。
$X=k[t]_{\le r}$ から $X\mapsto(X:W)W$ で真に縮むものを一つずつ選ぶ。
各段で全ての解を含み、$k$ 上の長さが有限だから有限個の要求で成否が決まる。
失敗を示すのに要する要求数は高々 $(r+1)\operatorname{length}_k k$ である。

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

[紙上証明済み・査読通過] **一成分の強化。** イデアルが一列に並ぶ環で、剰余体の大きさを $q$ とする。
有限とは限らない。
$$
 \begin{aligned}
 h\ge3,\ c\ge2:\quad & F_1(k,c)\le (h+1)c-h+1 ,\\
 h\ge4,\ c\ge3:\quad & F_1(k,c)\le H=(h+1)c-h .
 \end{aligned}                                                             \tag{15.11}
$$
後者は $q\ge h-3$ なら等号。予想のために上限の立て方と下限の両方を述べる。

[紙上証明済み・査読通過] **上限。** 桁の下限 $\alpha_i$ を次数 $i=0,1,\ldots$ に並べ、
0 を $2c$ 個、1 を $c$ 個、$2,\ldots,h-1$ を順に各 $c-1$ 個使う。
二行目では末尾の $h-1$ を一個減らす。以降は $h$。最後の非零の位置を $r$ とし、
$X$ を $E_i=\pi^{\alpha_i}t^i$ の包とする。任意の $W$ について $P=(X:W)$ と置く。
$X/\pi X$ を、桁の下限が大きい順、同じ桁なら低い次数から順に $P W$ の像で生成する。
これで $X=PW+\pi X$ から $\pi^h=0$ を使い $X=PW$ が従う。

[紙上証明済み・査読通過] $W$ の正次数の全係数のうち最小の桁を $b$ とし、これを取る最大の次数を $m$ とする。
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

[紙上証明済み・査読通過] **例外の一手。** 末尾を縮め、$m=1$、$i$ が桁 $h-2$ の最後で、
$c$ 次の係数の最小の桁が 1 のときだけ、$i+c-1=r+1$ に達する。
$W$ で一次の係数と $c$ 次の係数を $\pi$ で割ったものを、それぞれ剰余体で読む。
両者が独立なら前者を 0、後者を 1 にした列に $\pi^{h-3}t^{i-c}\in P$ を掛ければよい。
従属なら全列で後者が前者の $\lambda$ 倍なので、$\lambda$ を $k$ に持ち上げ、
$$
                f=\pi^{h-2}t^{i-1}-\lambda\pi^{h-1}t^r
$$
を使う。$r+1$ 次の二項が打ち消し合い、さらに先は全て零。よって $f\in P$ であり、
一次の係数が単元の $w$ を使って同じ消去ができる。

[紙上証明済み・査読通過] **下限に必要な要求。** 二行目の条件、$q\ge h-3$ の下で $r=H-1$ として、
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

[紙上証明済み・査読通過] $w=t+\lambda\pi t^c,\ f\in (X:W),\ g=wf$ とする。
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

[紙上証明済み・査読通過] $h=4$ ならこれで $\beta_{A_2}\ge2$。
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

[紙上証明済み・査読通過] **二つの次数を結ぶ列が、別の日に及ぼす作用。**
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

[紙上証明済み・査読通過] **停止。** (15.8) までの桁だけの計算と違い、考えるのは個々の係数を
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

[紙上証明済み・査読通過] **逆向き。** $M$ の最大の次数を $d$ とする。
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

[紙上証明済み・査読通過] $Y=M^\perp$ と置くと $(M L_I)^\perp=(Y:L_I)$ であり、
$\{x:x L_I\subseteq M L_I\}$ は $(Y:L_I)L_I$ の直交である。
(15.13) の停止時には各要求についてその共通部分が $M$ に等しい。
従って $Y=\sum_{I\ni e}(Y:L_I)L_I$。
多項式の入力をこの和で表し、$W_I$ の列に掛ける級数を非負次数で切る。
$M$ の最大次数が $d$ だから $Y$ は $t^{2c-1} R^D$ を含み、
$t^{c-1}R\subseteq(Y:L_I)$。切った分もこの商に入り、指示した列との積の
非負次数部分は $c-1$ 次以下で、定数の列に掛けていつでも戻せる。
従って $X=Y\cap k[t]^D$ で (15.10) が成立する。

[紙上証明済み・査読通過] **一成分での下限。** $Q$ が $\pi^{h-1}t^b$ を含む最大の $b$ を取る。
試験に $W=\langle1,t^c\rangle,\langle1,t^{c-1}\rangle$ を含める。
定数 1 から二番目、次に最初の要求で剰余体上の $2c-1$ 次に非零の係数を残せる。
$c=1$ は最初だけでよい。(15.15) でこの係数を読むと
$$
                     2c-1+b\le F_1(k,c)\le 2c-1+d .                      \tag{15.17}
$$
この下限には $Q$ を作った有限個の列と上の二列しか使わない。
長さ 1 の違いも次数を読んだ下限であり、情報を符号化する手段に依存しない。


[紙上証明済み・査読通過] **どの $W$ でも通るかの有限検査。** 一成分で (15.14) を進め、候補の $Q$ を得たとする。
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

[紙上証明済み・査読通過] 各 $x$ について $L=t^cR$ から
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

<details>
<summary>すべての遅れの組を覆うかを (15.18) で調べる</summary>

[有限計算で支持された予想] 二元体の切断環。正次数の部分を二進の列で表す。各行は $h,c$、単項式と二項式の部分族、全試験での $(d,b,\dim_{\mathbb F_2}Q/R)$、追加が必要だった回数、両方の変数で消える商の次元、最後に (15.17) の上限と下限。二項式の係数は $\pi$ の冪同士と、一次と $c$ 次の組での $1+\pi^i$ を含める。x の積に必要な最大の次数は $d+1+c\le hc+1$。

```python
from itertools import product,combinations
from random import Random
class Algebra:
    def __init__(self,h,c):
        self.h=h;self.c=c
        self.gap=h*((h+2)*c+2)
        self.masks=[]
        M=(1<<h)-1
        for a in range(h):
            self.masks.append(sum((M>>a)<<(h*i) for i in range((h+1)*c+1)))
        self.basic={}
    def times(self,f,w):
        y=0
        for d,b in w:
            y^=(f&self.masks[b])<<(d*self.h+b)
        return y
    def insert(self,B,v):
        while v:
            x=B.get(v.bit_length())
            if x is None:
                B[v.bit_length()]=v
                return
            v^=x
    def rem(self,B,v):
        ans=0
        while v:
            x=B.get(v.bit_length())
            if x is None:
                x=1<<(v.bit_length()-1)
                ans|=x
            v^=x
        return ans
    def base(self,w):
        if w not in self.basic:
            B={}
            x=sum(1<<((d-1)*self.h+b) for d,b in w)
            while x:
                y=x
                while y:
                    self.insert(B,y)
                    y=(y&self.masks[1])<<1
                x>>=self.h
            self.basic[w]=tuple(B.values())
        return self.basic[w]
    def step(self,Q,W):
        B=Q.copy()
        for w in W:
            for t in self.base(w):
                self.insert(B,t)
            for t in Q.values():
                self.insert(B,self.times(t,w))
        if len(B)==len(Q):return Q
        Z=Q.copy()
        ker={}
        for key,x in B.items():
            if key in Q:continue
            v=0
            for w in W:v=(v<<self.gap)|self.rem(B,self.times(x,w))
            while v:
                pair=ker.get(v.bit_length())
                if not pair:
                    ker[v.bit_length()]=(v,x)
                    break
                v^=pair[0];x^=pair[1]
            else:
                self.insert(Z,x)
        return Z
    def solve(self,G,Q=None,history=None):
        if Q is None:Q={}
        while True:
            n=len(Q)
            for W in G:
                Z=self.step(Q,W)
                if len(Z)>len(Q) and history is not None:history.append(W)
                Q=Z
            if len(Q)==n:return Q
    def dump(self,Q):
        h=self.h
        d=(max(Q,default=0)+h-1)//h
        b=d
        while b>0 and self.rem(Q,1<<(b*h-1)): b-=1
        return d,b,len(Q)
    def series(self,Q):
        n=self.dump(Q)[0];h=self.h
        return [h-sum((v-1)//h==i for v in Q) for i in range(n)]
def tests(h,c):
    M=[(((j,i),),) for i in range(h-1,-1,-1) for j in range(1,c+1)]
    T=[(((i,a),(j,b)),) for i,j in combinations(range(1,c+1),2)
                              for a in range(h-1) for b in range(a+1,h)]
    C=[(((1,0),(c,1)),)]+[(((1,0),(c,1),(c,i)),) for i in range(2,h)]
    return M,C,T


def kernel(A,B,F):
    K={}; Y={}
    for x in B.values():
        v=F(x)
        while v:
            hit=K.get(v.bit_length())
            if hit is None:
                K[v.bit_length()]=(v,x)
                break
            v^=hit[0]; x^=hit[1]
        else:A.insert(Y,x)
    return Y
def terms(x,h):
    return tuple((i//h+1,i%h) for i in range(x.bit_length()) if (x>>i)&1)
def socle(A,Q):
    h=A.h
    d=max(Q,default=0)//h+2
    n=h*d
    B={}
    for i in range(n):
        if i+1 not in Q:B[i+1]=1<<i
    return list(kernel(A,B,lambda x:A.rem(Q,x>>h)|(A.rem(Q,(x&A.masks[1])<<1)<<A.gap)).values())
def witness(A,Q,x):
    h,c=A.h,A.c
    L={i+1:1<<i for i in range(h*c)}
    w=terms(x,h)
    while True:
        B=Q.copy()
        for f in L.values():
            A.insert(B,f)
            F=terms(f,h)
            for t in Q.values():
                A.insert(B,A.times(t,F))
        if A.rem(B,x):return None
        L2=kernel(A,L,lambda y:A.rem(B,A.times(y,w)))
        if len(L)==len(L2):return tuple(terms(b,h) for b in L.values())
        L=L2

def close(A,Q,report=False):
    h=A.h;c=A.c;extras=[]
    while True:
        S=socle(A,Q)
        if report:print('socle',len(S),[terms(x,h) for x in S],flush=True)
        tests=0
        for p in range(1,1<<len(S)):
            x=0
            for i,y in enumerate(S):
                if p>>i&1:x^=y
            W=witness(A,Q,x)
            tests+=1
            if W is not None:
                Q2=A.step(Q,W)
                assert A.rem(Q,x) and not A.rem(Q2,x)
                extras.append(W)
                if report:print('extra',terms(x,h),len(W),W[:5],flush=True)
                Q=Q2
                break
        else:
            if report:print('stable',h,c,tests,A.dump(Q),flush=True)
            return Q,extras
def test(h,c):
    A=Algebra(h,c)
    M,C,T=tests(h,c)
    G=M+C+T
    B=A.solve(G)
    x=B;E=[]
    while True:
        y,e=close(A,x)
        if len(y)==len(x):break
        E+=e
        x=A.solve(G+E,y)
    print(h,c,'sparse',A.dump(B),'all',A.dump(x),'extra',len(E),'socle',len(socle(A,x)),'bounds',tuple(2*c-1+a for a in A.dump(x)[:2]),flush=True)
    return E

for p in [(3,2),(9,2),(6,3),(6,4),(7,3),(7,6),(8,4),(8,7),(9,6)]:
    test(*p)
```

```text
3 2 sparse (3, 3, 4) all (3, 3, 4) extra 0 socle 3 bounds (6, 6)
9 2 sparse (8, 8, 29) all (8, 8, 29) extra 0 socle 8 bounds (11, 11)
6 3 sparse (10, 10, 26) all (10, 10, 26) extra 0 socle 6 bounds (15, 15)
6 4 sparse (14, 14, 38) all (14, 14, 38) extra 0 socle 6 bounds (21, 21)
7 3 sparse (11, 11, 34) all (11, 11, 34) extra 0 socle 7 bounds (16, 16)
7 6 sparse (27, 27, 86) all (27, 27, 86) extra 0 socle 7 bounds (38, 38)
8 4 sparse (17, 17, 57) all (17, 17, 57) extra 0 socle 8 bounds (24, 24)
8 7 sparse (36, 36, 129) all (36, 36, 129) extra 0 socle 8 bounds (49, 49)
9 6 sparse (33, 33, 132) all (33, 33, 132) extra 0 socle 9 bounds (44, 44)
```

</details>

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

<a id="sparse-columns"></a>
### 15.15　二つの位置だけでは足りない

[反証済み no-go] **§15.14 の一成分の三説。** $c=6$ とし、$k$ を
$\mathbb F_2[\pi]/(\pi^h)$ または $\mathbb Z/(2^h)$（後者で $\pi=2$）とする。
各欄を (15.14) の $(d,\operatorname{length}_k Q/R)$ で示す。

| $h$ | 単項式 | 第一説 | 第二説 | 第三説（全入力） | 全入力での $F_1$ |
| --- | --- | --- | --- | --- | --- |
| 7 | $(24,73)$ | $(26,81)$ | $(27,86)$ | $(27,86)$ | 38 |
| 11 | $(33,149)$ | $(36,165)$ | $(39,188)$ | $(40,197)$ | 51 |

[有限計算で支持された予想] 単項式欄のうち等標数の場合の再現には、下の小さい順での検査の
単項式直後の出力を使う。各欄で $b=d$ になるかは、最大次数の係数と、
独立に $\pi^{h-1}t^j$ の所属で検査する。等標数の二進で $h\ge2,c\ge1,h+c\le17$
の 120 組を全検査すると、全入力に届かない最小の $h+c$ は第一説で 13
（$(7,6),(8,5)$）、第二説で 17（$(11,6)$）である。体は常に $Q=R$。

[反証済み no-go] どこを変えれば反証できるかも一列に絞れる。第一説で作った $h=7$ の環、
第二説で作った $h=11$ の環を順に $Q$ とする。次の各行に対し
$x\notin Q,\ x,xw\in Q+Qw$。追加前に閉じていた補正に、同じ一列が二度効く。

| $h$ | $w$ | $x$ |
| --- | --- | --- |
| 7 | $t+\pi t^5$ | $\pi^2 t^6 w$ |
| 11 | $t^2+\pi t^5+\pi t^6$ | $\pi^9t^{34}+\pi^6t^{21}+\pi^4(t^{13}+t^{12})$ |

[紙上証明済み・査読通過] **有限検査の範囲。** (15.14) は $QL$ だけに依存する。
従って $L$ に $Q\cap t^c R$ を加えてよい。単項式の後で
$i_j=\min\{a:\pi^a t^j\in Q\}$ とすると、
二位置 $j<l$ の列は、単項式のほかに
$\pi^a t^j+u\pi^b t^l$、
$0\le a<b,\ a<i_j,\ b<i_l$ で単元 $u$ を $\pi^{i_l-b}$ まで動かせば尽きる。
$a\ge b$ では高い次数の単項式と $R$ の単元の積になり、片方が $Q$ にあれば取り除けるためである。

[紙上証明済み・査読通過] 全入力では加えた加群を $B$ と書き、有限長の $t^cR/B$ の全部分加群を作る。
$B$ を一段広げる全ての方法は、商で $\pi,t^{-1}$ の両方が零を与える部分の直線である。
可換な二つの冪零作用のもとで、任意の非零部分加群はこのような直線を含む。
従って直線の逆像を順に使えば漏れがない。$B$ には純粋な単項式だけの部分を使ってもよい。
等標数の検査では $t^{-c} B$ に含まれる単項式だけを先に取り、残る次数幅を桁ごとに並べた。
整数の検査では、最大次数で最も低い桁を軸とし、単元でその係数を $\pi^i$ に直す。
軸に掛けて消せる係数の生成元 $\pi^{h-i}$ を列全体に掛けて低い次数で再挿入する。
これで各軸より後に残る関係も生成される。所属と射影はこの消去による。

[有限計算で支持された予想] **独立計測。** 追加の $h=6,c=5$ でも二進の値は 27 で、§15.12 の三説を代入して得る
29、28、28 のどれでもない。三進 $h=8,c=5$ も 34。$h=16,c=7$ の二進では
純粋な単項式で残る幅が $7,4,1$、調べる部分加群は 225 個で、80 が得られた。
以下では $Q$ を増やす方法と、次節の $J$ を縮める方法を併用する。


<details>
<summary>等標数の二進で最小の反例を求める</summary>

[有限計算で支持された予想] 閉包の軸は正次数と桁の対で持つ。全入力に足りない最初の組と、二つの反証で上記の三つの所属検査を確認する。

```python
from itertools import combinations,product
from functools import reduce
from operator import xor
from random import Random
from time import perf_counter
def rem(x,b):
 while x:
  key=x.bit_length()
  y=b.get(key)
  if y is None:return x
  x^=y
 return 0
def add(b,x):
 x=rem(x,b)
 if not x:return 0
 b[x.bit_length()]=x
 return x
def norm(x,b):
 leftover=0
 while x:
  x=rem(x,b)
  if x:
   a=1<<(x.bit_length()-1)
   leftover|=a
   x^=a
 return leftover
def pivots(x):
 while x:
  i=x.bit_length()-1
  yield i
  x^=1<<i
class Two:
 def __init__(s,h,c):
  s.h=h;s.c=c
  s.H=H=2*c*h+3
  s.mask=(1<<(h*H))-1
  s.Q={}
  s.rules=[(s.mon(a,i),) for i in reversed(range(1,c+1)) for a in range(1,h)]
  s.lo=sum(1<<(a*H) for a in range(h))
 def mon(s,a,i):return (1<<(a*s.H+i-1))&s.mask
 def fmt(s,x):return [(k//s.H,k%s.H+1) for k in pivots(x)]
 def down(s,x):return (x&~s.lo)>>1
 def mul(s,x,ws):
  return reduce(xor,[(x<<k) for k in ws],0)&s.mask
 def span(s,w):
  b=s.Q.copy()
  for a in w:
   x=a
   while x:
    z=x
    while z:
     if not add(b,z):break
     z=(z<<s.H)&s.mask
    x=s.down(x)
   ks=list(i+1 for i in pivots(a))
   for q in s.Q.values(): add(b,s.mul(q,ks))
  return b
 def enlarge(s,w,mut=True):
  H=s.H;Q=s.Q
  M=s.span(w)
  ks=[list(i+1 for i in pivots(a)) for a in w]
  B={};change=[]
  for i,q in list(M.items()):
   if i in Q:continue
   y=sum(norm(s.mul(q,k),M)<<(j*H*s.h) for j,k in enumerate(ks))
   while y:
    k=y.bit_length();b=B.get(k)
    if b is None:
     B[k]=(y,q);break
    y^=b[0];q^=b[1]
   if not y:
    assert rem(q,Q)
    if not mut:return q
    z=add(Q,q)
    change.append(z)
  return change
 def inspect(s):
  h=s.h;H=s.H
  r=[]
  d=0
  for j in range(h):
   r.append(next((i-1 for i in range(1,H) if rem(s.mon(j,i),s.Q)),H-1))
  for q in s.Q.values():
   d=max(d,max(i%H+1 for i in pivots(q)))
  return (r,d,len(s.Q),[s.fmt(norm(x^(1<<(k-1)),s.Q)|(1<<(k-1))) for k,x in s.Q.items() if x.bit_count()>1 and rem(1<<(k-1),s.Q)])
 def close(s,extra=None,show=False):
  if extra is None: extra=[]
  while True:
   n=len(s.Q)
   for w in s.rules+extra:
    change=s.enlarge(w)
    if show and change:print('w',s.fmt(w[0]),'chg',[s.fmt(z) for z in change])
   if len(s.Q)==n:
    return s.inspect()
def rules2(a,r):
 for i,j in combinations(range(1,a.c+1),2):
  for b in range(1,a.h):
   if r[b]>=j:break
   k=next((u for u in range(b+1,a.h) if r[u]>=j),a.h)
   for l in range(b):
    if r[l]>=i:break
    for v in range(1,1<<(k-b),2):
     yield (a.mon(l,i)|sum(a.mon(b+m,j) for m in pivots(v)),)
def all_ideals(q,widths):
    """Enumerate ideals in the finite monomial quotient, starting at zero.
    An immediate extension of U is a line in the socle of C/U.
    """
    from collections import deque
    from itertools import product
    b=[(i,j) for i,width in enumerate(widths) for j in range(width)]
    n=len(b)
    def pivot(v):
        return next(i for i,x in enumerate(v) if x)
    def sub(v,w,a):
        return tuple((x-a*y)%q for x,y in zip(v,w))
    def reduce(v,R):
        for r in R:
            k=pivot(r)
            if v[k]:v=sub(v,r,v[k])
        return v
    def add(R,v):
        v=reduce(v,R)
        if not any(v):return R
        k=pivot(v)
        v=tuple(x*pow(v[k],-1,q)%q for x in v)
        return tuple(sorted([sub(r,v,r[k]) for r in R]+[v],key=pivot))
    def times(v,delta):
        d={(i+delta[0],j+delta[1]):x for (i,j),x in zip(b,v)}
        return tuple(d.get(m,0) for m in b)
    sp=[(1,0),(0,1)]
    todo=deque([()]);seen={()}
    while todo:
        R=todo.popleft()
        m=()
        for v in R:
            for delta in sp:m=add(m,times(v,delta))
        gens=[]
        for v in R:
            t=add(m,v)
            if len(t)>len(m):
                gens.append([(i,j,1 if x==1 else -1) for (i,j),x in zip(b,v) if x])
                m=t
        yield gens
        cols={};null=[]
        for idx in range(n):
            if idx in {pivot(v) for v in R}:continue
            v=tuple(int(i==idx) for i in range(n))
            w=tuple(x for delta in sp for x in reduce(times(v,delta),R))
            while any(w):
                k=pivot(w)
                if k not in cols:
                    inv=pow(w[k],-1,q)
                    cols[k]=(tuple(x*inv%q for x in w),tuple(x*inv%q for x in v))
                    break
                a,t=cols[k];v=sub(v,t,w[k]);w=sub(w,a,w[k])
            else:null.append(v)
        for coeff in product(range(q),repeat=len(null)):
            if not any(coeff) or coeff[pivot(coeff)]!=1:continue
            u=tuple(sum(a*x for a,x in zip(coeff,z))%q for z in zip(*null))
            T=add(R,u)
            if T not in seen:todo.append(T);seen.add(T)

def small(h,c):
 a=Two(h,c)
 m=a.close()
 r=m[0]
 d=next((i for i in range(1,h) if r[i]>=c),h)
 twists=[(a.mon(0,1)|sum(a.mon(1+j,c) for j in pivots(v)),)
         for v in range(1,1<<(d-1),2)] if c>1 else []
 tw=a.close(twists)[:3]
 inputs=list(rules2(a,r))
 bi=a.close(inputs)[:3]
 if h in (7,11) and c==6:
  z=Two(h,c)
  if h==7:
   z.close(twists)
   w=z.mon(0,1)|z.mon(1,5)
   x=z.mon(2,7)|z.mon(3,11)
  else:
   z.close(inputs)
   w=z.mon(0,2)|z.mon(1,5)|z.mon(1,6)
   x=z.mon(9,34)|z.mon(6,21)|z.mon(4,13)|z.mon(4,12)
  M=z.span((w,))
  assert rem(x,z.Q) and not rem(x,M) and not rem(z.mul(x,[j+1 for j in pivots(w)]),M)
 n=0
 while True:
  r=a.inspect()[0]
  for polys in all_ideals(2,[c-j for j in r if j<c]):
   n+=1
   W=tuple(sum(a.mon(i,c-j) for i,j,_ in poly) for poly in polys)
   if a.enlarge(W):a.close(inputs);break
  else:break
 full=a.inspect()[:3]
 assert all(val[0][-1]==val[1] for val in (m,tw,bi,full))
 if h in (7,11) and c==6:print('certificate',h,c,m[1:3],tw[1:],bi[1:],full[1:])
 return tw[2]!=full[2],bi[2]!=full[2],n
first=[[],[]]
num=0
for total in range(3,18):
 for h in range(2,total):
  c=total-h
  result=small(h,c)
  num+=result[2]
  for i in (0,1):
   if result[i] and (not first[i] or sum(first[i][0])==total):
    first[i].append((h,c))
print('minimum h+c',first,'ideals',num)
```

```text
certificate 7 6 (24, 73) (26, 81) (27, 86) (27, 86)
certificate 11 6 (33, 149) (36, 165) (39, 188) (40, 197)
minimum h+c [[(7, 6), (8, 5)], [(11, 6)]] ideals 4534
```

</details>

<details>
<summary>整数の剰余で全ての列を検査する</summary>

[有限計算で支持された予想] 出力は順に最大の極、最終桁だけで出る最大の極、長さ。最後の行は §15.17 以降で使う七要求だけでも下限の極が得られるかを調べる。

```python
from functools import lru_cache
from itertools import combinations, product
def shift(f,s):
    return {j+s:x for j,x in f.items() if j+s>0}
def terms(f):
    return tuple(sorted(f.items()))
def g(w):
    return (w,)
class Solver:
    def __init__(self,p,h,c):
        self.p=p
        self.h=h
        self.c=c
        self.m=p**h
        self.width=(h+2)*c+2
        @lru_cache(100000)
        def piv(a):
            l=1
            while not a%p:l*=p;a//=p
            return l,pow(a,-1,self.m)
        self.piv=piv
    def scale(self,f,b):
        return {j:a for j,x in f.items() if (a:=x*b%self.m)}
    def mul(self,f,w):
        y={}
        for i,a in f.items():
            for j,b in w:
                k=i+j
                z=(y.get(k,0)+a*b)%self.m
                if z:y[k]=z
                elif k in y:del y[k]
        return y
    def axpy(self,u,a,v):
        for j,b in v.items():
            z=(u.get(j,0)+a*b)%self.m
            if z:u[j]=z
            elif j in u:del u[j]
    def insert(self,B,v):
        v=v.copy()
        while v:
            i=max(v); b=B.get(i)
            if b and v[i]%b[i]==0:
                self.axpy(v,-v[i]//b[i],b)
                continue
            d,x=self.piv(v[i])
            v=self.scale(v,x)
            B[i]=v
            z=self.scale(v,self.m//d)
            if z:self.insert(B,z)
            if not b:return
            v=b.copy()
    def has(self,B,v):
        if v in B.values():return True
        v=v.copy()
        while v:
            i=max(v); b=B.get(i)
            if not b or v[i]%b[i]:return False
            self.axpy(v,-v[i]//b[i],b)
        return True
    def size(self,B):
        m=1
        for i,v in B.items():m*=self.m//v[i]
        return m
    def extend(self,Q,W):
        B=Q.copy()
        for w in W:
            for x in Q.values():self.insert(B,self.mul(x,w))
            x=dict(w)
            while x:
                self.insert(B,x)
                x=shift(x,-1)
        return B
    def kernel(self,U,B,W):
        # x in U satisfying xw in B for each w
        E={};w=self.width
        for i in range(len(W)):
            for y in B.values():self.insert(E,shift(y,(i+1)*w))
        for x in U.values():
            z=x.copy()
            for i,y in enumerate(W):z.update(shift(self.mul(x,y),(i+1)*w))
            self.insert(E,z)
        return {i:x for i,x in E.items() if i<w}
    def step(self,Q,W):
        B=self.extend(Q,W)
        if self.size(Q)==self.size(B):return Q
        Z=self.kernel(B,B,W)
        return Z if self.size(Z)!=self.size(Q) else Q
    def solve(self,G,Q=None,record=None):
        if Q is None:Q={}
        while True:
            B=Q
            for W in G:
                Z=self.step(Q,W)
                if Z is not Q and record is not None:record.append(W)
                Q=Z
            if B is Q:return Q
    def dump(self,Q):
        d=max(Q,default=0)
        b=d
        while b>0 and not self.has(Q,{b:self.m//self.p}):b-=1
        return d,b,sum(self.h-self.val(x[i]) for i,x in Q.items())
    def val(self,x):
        if not x:return self.h
        a=0
        while x%self.p==0:a+=1;x//=self.p
        return a


def ideals(S,Q):
    c=S.c;p=S.p
    def canonical(B):
        C={}
        for i in sorted(B):
            f=B[i].copy()
            for j in reversed(C):
                if j in f:S.axpy(f,-(f[j]//C[j][j]),C[j])
            C[i]=f
        return C
    def key(B):return tuple(terms(f) for f in B.values())
    P={i:{i:1} for i in range(1,c+1)}
    B=canonical({i:x for i,x in Q.items() if i<=c})
    todo=[(B,())];seen={key(B)}
    while todo:
        B,W=todo.pop()
        yield W
        V=S.kernel(P,B,(((0,p),),))
        base=[];C=B.copy()
        for i,x in sorted(V.items()):
            if not S.has(C,x):
                base.append(x);S.insert(C,x)
        assert S.size(C)==S.size(B)*p**len(base)
        for j,x in enumerate(base):
            for a in product(range(p),repeat=j):
                y=x.copy()
                for u,v in zip(a,base):S.axpy(y,u,v)
                if not S.has(B,shift(y,-1)):continue
                F=B.copy()
                S.insert(F,y)
                F=canonical(F)
                if key(F) in seen:continue
                seen.add(key(F))
                todo.append((F,W+(terms(y),)))
def complete(S,G,report=False):
    H=[]
    Q=S.solve(G,record=H)
    extra=[]
    n=0
    initial=S.dump(Q)
    while True:
        for W in ideals(S,Q):
            n+=1
            Z=S.step(Q,W)
            if Z is not Q:
                if report:print('extra',S.h,S.c,W,S.dump(Z),flush=True)
                extra.append(W)
                H.append(W)
                Q=S.solve(G+extra,Z,H)
                break
        else:
            if report:print('full',S.p,S.h,S.c,'pre',initial,'all',S.dump(Q),'F',2*S.c-1+S.dump(Q)[0],'extra',len(extra),'steps',n,'active',len(set(H)),flush=True)
            return Q,H,n
def fast(S):
    h,c,p=S.h,S.c,S.p
    m=[g(((j,p**a),)) for a in [1,2,3,4] if a<h for j in range(c,0,-1)]
    t=[g(((i,1),(j,u*p))) for i,j in combinations(range(1,c+1),2) for u in range(1,p)]
    return m+t

def sparse(S):
    p,h,c=S.p,S.h,S.c
    mono=[g(((j,p**a),)) for a in range(h-1,-1,-1) for j in range(c,0,-1)]
    M=S.solve(mono)
    cuts=[0]+[next(a for a in range(h) if S.has(M,{j:p**a})) for j in range(1,c+1)]
    W=[g(((1,1),(c,p*u))) for u in range(1,p**(cuts[c]-1)) if u%p]
    T=[g(((j,p**a),(k,v*p**b))) for j,k in combinations(range(1,c+1),2)
       for a in range(cuts[j]) for b in range(a+1,cuts[k])
       for v in range(1,p**(cuts[k]-b)) if v%p]
    B=S.solve(mono+W,M)
    C=S.solve(mono+T,B)
    print((p,h,c),cuts[1:],len(W),len(T),S.dump(M),S.dump(B),S.dump(C))
    if h==7:
        w=((1,1),(5,p))
        x=S.mul({6:p**2},w)
        Z=B
    else:
        w=((2,1),(5,p),(6,p))
        x={34:p**9,21:p**6,13:p**4,12:p**4}
        Z=C
    P=S.extend(Z,g(w))
    print('certificate',S.has(Z,x),S.has(P,x),S.has(P,S.mul(x,w)))
    assert not S.has(Z,x) and S.has(P,x) and S.has(P,S.mul(x,w))
    F,H,n=complete(S,mono+T+[g(w)],True)
for h in (7,11):sparse(Solver(2,h,6))
for p,h,c in [(2,6,4),(2,8,4),(3,8,5),(2,15,3),(2,16,3)]:
    S=Solver(p,h,c)
    complete(S,fast(S),True)


for h,c in [(2,3),(3,3),(4,3),(4,4),(5,4),(5,5),(6,5),(8,6)]:
 S=Solver(2,h,c)
 Q,H,n=complete(S,fast(S))
 print('scalar',h,c,S.dump(Q),2*c-1+S.dump(Q)[0],n)
S=Solver(2,15,3)
weights=[((3,2),),((2,2),),((3,4),),((2,4),),((3,8),),((3,16),),((1,1),(3,2))]
print('star',S.dump(S.solve(list(map(g,weights)))))
```

```text
(2, 7, 6) [1, 1, 1, 2, 2, 2] 1 12 (24, 24, 73) (26, 26, 81) (27, 27, 86)
certificate False True True
full 2 7 6 pre (27, 27, 86) all (27, 27, 86) F 38 extra 0 steps 48 active 20
(2, 11, 6) [1, 1, 2, 2, 3, 3] 2 37 (33, 33, 149) (36, 36, 165) (39, 39, 188)
certificate False True True
full 2 11 6 pre (40, 40, 197) all (40, 40, 197) F 51 extra 0 steps 48 active 41
full 2 6 4 pre (14, 14, 38) all (14, 14, 38) F 21 extra 0 steps 19 active 11
full 2 8 4 pre (17, 17, 57) all (17, 17, 57) F 24 extra 0 steps 53 active 14
full 3 8 5 pre (25, 25, 90) all (25, 25, 90) F 34 extra 0 steps 54 active 24
full 2 15 3 pre (18, 18, 104) all (18, 18, 104) F 23 extra 0 steps 72 active 14
full 2 16 3 pre (19, 19, 118) all (19, 19, 118) F 24 extra 0 steps 72 active 15
scalar 2 3 (3, 3, 3) 8 4
scalar 3 3 (5, 5, 7) 10 9
scalar 4 3 (6, 6, 10) 11 12
scalar 4 4 (9, 9, 16) 16 19
scalar 5 4 (12, 12, 27) 19 19
scalar 5 5 (16, 16, 37) 25 26
scalar 6 5 (18, 18, 48) 27 33
scalar 8 6 (30, 30, 108) 41 48
star (18, 18, 99)
```

</details>


<a id="scalar-ideal"></a>
### 15.16　どの要求でも分け直せる係数

[紙上証明済み・査読通過] **一列に並ばないイデアルも扱う。** $k$ は §15.2 の任意の環とし、
$s=t^{-1},\ R=k[[s]]$ とする。$J=R$ から出発して
$$
     J\ \longleftarrow\ (J:L)L,\qquad
     R\subseteq L\subseteq s^{-c}R,\qquad
     (J:L)=\{a\in R:aL\subseteq J\}                                      \tag{15.19}
$$
で真に小さくなる $R$ 部分加群 $L$ を一つずつ選ぶ。止まった $J=J(k,c)$ は、
どの $L$ でも $L$ の倍数の和に分け直せる最大のイデアルである。無限に多い $L$ にも同じ定義を使う。

[紙上証明済み・査読通過] **停止と読み方。** §15.8 の $A$ に対し $AL=s^{-i}A$ が、剰余での最大次数 $i$ で成立する。
実際、剰余で先頭が単元の列を $s^i$ 倍したものは $A$ の単元であり、全列が $s^{-i} A$ に入る。
従って $s^{(h-1)c} A\subset R$ は (15.19) の全更新で固定される。
残りの長さは有限で、包含を保つ各更新により最大の共通固定点で止まる。
$$
       b=\min_{f\in J}\operatorname{ord}_s(f\bmod\mathfrak m),\qquad
       d=\min\{j:s^j\in J\}.                                                \tag{15.20}
$$
零の位数は無限大。剰余で残る最初の位置と、その位置だけを使える最初の日を別々に読む。
主イデアル環なら (15.13) の直交で $J=(R:Q)$ である。従って (15.20) の $d$ は
$Q$ の最大の極、$b$ は $\pi^{h-1} t^b\in Q$ となる最大の指数である。
後者は $b>0$ なら $s^{b-1}$ までで打ち切った対で、$\pi^{h-1}$ が剰余だけを読むことからも分かる。
正確には $\pi^{h-1}t^j J\subseteq R$ と、全ての剰余の位数が $j$ 以上であることが同値である。

[紙上証明済み・査読通過] **一成分。** 主イデアル環に限らず
$$
                2c-1+b(k,c)\ \le\ F_1(k,c)\ \le\ 2c-1+d(k,c).              \tag{15.21}
$$
上限は $r=2c-1+d,\ Y=t^r J,\ X=Y\cap k[t]$。全ての $L$ に対し
$Y=(Y:L)L$ で、$t^{2c-1}R\subseteq Y$。§15.13 と同じく、$L=RW$ で
$W$ の有限個の列に掛かる係数を多項式部分に切る。落とした分は $(Y:L)$ に入り、
その積の多項式部分は $c-1$ 次以下で、定数の列を使える。
下限には $J$ の計算で使った有限個の $L$ のそれぞれについて $W=L\cap k[t]$ を使う。
これに $\langle1,t^c\rangle,\langle1,t^{c-1}\rangle$ を加える。
解 $X$ があれば $s^r RX\subseteq R$ はこれらの $L$ の更新で固定される。
従って計算の全段で残り $J$ に入る。$X$ の剰余の最大次数は $2c-1$ 以上である。
$c>1$ なら、$1$ の表示から $t^{c-1}$ の要求でその次数に単元を持つ元を作り、
次に $t^c$ の要求でその係数を $c$ 日先にも出せる。$c=1$ は $t$ の要求だけでよい。
従って $r-(2c-1)\ge b$ となる。

[紙上証明済み・査読通過] 残る差 $b\le d$ は剰余体が十分大きいと消える。
$J$ は $s\mapsto us$（$u\in k^\times$）で不変である。
$N=(h-1)c>0$ として剰余体の非零元が $N$ 個以上なら、$s^N$ 未満の各項を
Vandermonde 行列で分離できる。$b<N$ のとき単元を掛けた $s^b$ が残る。
$N=0$ または $b=N$ のときは初めから $b=d$ である。


<details>
<summary>反対側からの独立な計算</summary>

[有限計算で支持された予想] 等標数で (15.19) を直接計算する。$M=(h+1)c$ とし $s^M R$ を含むイデアルをその商で持つ。$s^c L$ による積を $s^{M+c}$ まで計算し、$s^c J$ に入る条件を消去する。$J$ を保つ単項式を $L$ に追加しても、$(J:L)$ を保つ作用でもあるため (15.19) の右辺は同じである。この商で全ての $L$ を尽くす。profile は各桁単独で入る最小指数である。

```python
"""Finite local divisibility certificate, standard Python. Equal-characteristic chain rings.
Use blocks h*j+i for u^i s^j. Two bits per coordinate, 01=1, 10=-1.
"""
class Local:
    def __init__(self,q,h,c,M):
        assert q in (2,3)
        self.q=q; self.h=h; self.c=c; self.M=M
        self.N=2*h*(M+c)
        self.s=2*h*c
        self.A=(1<<self.N)-1
        self.U=(1<<(self.N-self.s))-1
        self.odd=self.A//3
        self.mask=[self.A//((1<<(2*h))-1)*((1<<(2*(h-i)))-1) for i in range(h)]
    def plus(self,a,b):
        if self.q==2:return a^b
        a0=a&self.odd;a1=(a>>1)&self.odd;b0=b&self.odd;b1=(b>>1)&self.odd
        z=~(a0|a1);w=~(b0|b1)
        return (a0&w)|(z&b0)|(a1&b1)|(((a1&w)|(z&b1)|(a0&b0))<<1)
    def neg(self,a):
        if self.q==2:return a
        return ((a&self.odd)<<1)|((a>>1)&self.odd)
    def coord(self,i,j,sign=1):
        if i>=self.h or j>=self.M+self.c:return 0
        return 1<<(2*(j*self.h+i)+(sign==-1 and self.q==3))
    def form(self,terms):
        v=0
        for i,j,*sign in terms:v=self.plus(v,self.coord(i,j,*sign))
        return v
    def adjust(self,a,b):
        if self.q==2:return a^b
        if (a&-a)&self.odd:return self.plus(a,self.neg(b))
        return self.plus(a,b)
    def reduce(self,a,R):
        while a:
            k=(a&-a).bit_length()-1
            b=R.get(k//2)
            if b is None:break
            a=self.adjust(a,b)
        return a
    def insert(self,a,R):
        a=self.reduce(a,R)
        if a:
            k=(a&-a).bit_length()-1
            R[k//2]=self.neg(a) if k%2 else a
    def image(self,R,polys):
        # Gaussian elimination in blocks of the quotient by s^c V, tracking all lifts.
        piv={};out={};shift=self.s;low=(1<<shift)-1
        for j in range(self.M+self.c):
            for i in range(self.h):
                f=self.coord(i,j)
                g=[(f<<shift)&self.A]
                for p in polys:g.append(self.form((i+u,j+v,*coef) for u,v,*coef in p))
                a=g[:]
                for t,b in enumerate(a):
                    while b:
                        if not b&low:
                            b=self.reduce(b>>shift,R)<<shift
                            if not b:break
                        k=(b&-b).bit_length()-1; key=(t,k//2)
                        if key not in piv:
                            a[t]=b
                            piv[key]=([self.neg(z) for z in a],[self.neg(z) for z in g]) if k%2 else (a,g)
                            break
                        prev,old=piv[key]
                        if k%2:
                            b=self.plus(b,prev[t])
                            for z in range(t+1,len(a)):a[z]=self.plus(a[z],prev[z])
                            for z in range(len(g)):g[z]=self.plus(g[z],old[z])
                        else:
                            b=self.plus(b,self.neg(prev[t]))
                            for z in range(t+1,len(a)):a[z]=self.plus(a[z],self.neg(prev[z]))
                            for z in range(len(g)):g[z]=self.plus(g[z],self.neg(old[z]))
                    if b:break
                else:
                    for z in g:self.insert(z>>shift,out)
        return out
    def maximal(self,tests):
        R={i:1<<(2*i) for i in range(self.h*self.M)}; desc=[]
        while True:
            start=len(R)
            for idx,J in enumerate(tests):
                V=self.image(R,J)
                if len(V)<len(R):
                    R=V; desc.append(idx)
            if len(R)==start:return R,desc
    def signature(self,R):
        profile=[next((j for j in range(self.M) if not self.reduce(self.coord(i,j),R)),self.M) for i in range(self.h)]
        def order_mod_u(v):
            a=v&self.mask[self.h-1]
            return ((a&-a).bit_length()-1)//(2*self.h)
        mu=min((order_mod_u(v) for v in R.values() if v&self.mask[self.h-1]),default=self.M)
        return mu,profile
    def stable(self,R,i,d,target=None):
        if target is None:target=R
        for a in list(R.values())+[self.coord(0,self.M)]:
            b=(a&self.mask[i])<<(2*i)
            if b&((1<<(2*d*self.h))-1):return False
            b=(b>>(2*d*self.h))&self.U
            if self.reduce(b,target):return False
        return True
    def tests(self,extended=1):
        c=self.c
        js=[[[ (1,c-d) ]] for d in range(c,0,-1)]
        for beta in ([1] if self.q==2 else [1,-1]):
            js.append([[(0,c-1),(1,0,beta)]])
            if extended:
                js.append([[(0,c-2),(1,0,beta)],[(1,1)]])
                for eta in ([0,1] if self.q==2 else [0,1,-1]):
                    js.append([[(0,c-2),(1,0,beta)]+([(1,1,eta)] if eta else [])])
        js.extend([[(i,0)]] for i in range(2,min(self.h,5)))
        if (self.q,self.h,c)==(2,16,7):
            js.extend([[[(0,6),(1,3)]],[[(2,2)]],[[(2,1)]],[[(0,6),(1,2)]],[[(0,5),(1,1)]]])
        return js

def all_ideals(q,widths):
    """Enumerate ideals in the finite monomial quotient, starting at zero.
    An immediate extension of U is a line in the socle of C/U.
    """
    from collections import deque
    from itertools import product
    b=[(i,j) for i,width in enumerate(widths) for j in range(width)]
    n=len(b)
    def pivot(v):
        return next(i for i,x in enumerate(v) if x)
    def sub(v,w,a):
        return tuple((x-a*y)%q for x,y in zip(v,w))
    def reduce(v,R):
        for r in R:
            k=pivot(r)
            if v[k]:v=sub(v,r,v[k])
        return v
    def add(R,v):
        v=reduce(v,R)
        if not any(v):return R
        k=pivot(v)
        v=tuple(x*pow(v[k],-1,q)%q for x in v)
        return tuple(sorted([sub(r,v,r[k]) for r in R]+[v],key=pivot))
    def times(v,delta):
        d={(i+delta[0],j+delta[1]):x for (i,j),x in zip(b,v)}
        return tuple(d.get(m,0) for m in b)
    sp=[(1,0),(0,1)]
    todo=deque([()]);seen={()}
    while todo:
        R=todo.popleft()
        m=()
        for v in R:
            for delta in sp:m=add(m,times(v,delta))
        gens=[]
        for v in R:
            t=add(m,v)
            if len(t)>len(m):
                gens.append([(i,j,1 if x==1 else -1) for (i,j),x in zip(b,v) if x])
                m=t
        yield gens
        cols={};null=[]
        for idx in range(n):
            if idx in {pivot(v) for v in R}:continue
            v=tuple(int(i==idx) for i in range(n))
            w=tuple(x for delta in sp for x in reduce(times(v,delta),R))
            while any(w):
                k=pivot(w)
                if k not in cols:
                    inv=pow(w[k],-1,q)
                    cols[k]=(tuple(x*inv%q for x in w),tuple(x*inv%q for x in v))
                    break
                a,t=cols[k];v=sub(v,t,w[k]);w=sub(w,a,w[k])
            else:null.append(v)
        for coeff in product(range(q),repeat=len(null)):
            if not any(coeff) or coeff[pivot(coeff)]!=1:continue
            u=tuple(sum(a*x for a,x in zip(coeff,z))%q for z in zip(*null))
            T=add(R,u)
            if T not in seen:todo.append(T);seen.add(T)

def certify(q,h,c):
    # R represents an ideal modulo s^M, with s^M lifted back in the full ring.
    ring=Local(q,h,c,(h+1)*c)
    V,desc=ring.maximal(ring.tests())
    mu,profile=ring.signature(V)
    assert mu==profile[0]<ring.M
    # Find d_i such that multiplication by u^i/s^d_i preserves the lifted ideal.
    ds=[0]+[max(d for d in range(c+1) if ring.stable(V,i,d)) for i in range(1,h)]
    assert ds==sorted(ds)
    widths=[c-d for d in ds if d<c]
    count=0
    for J in all_ideals(q,widths):
        W=ring.image(V,J)
        assert len(W)==len(V), (q,h,c,J)
        count+=1
    H=(h+1)*c-h; u=max(0,h-q-3)
    print((q,h,c),'F',mu+2*c-1,'pred',H,H-min(1,u),H-u,'mu',mu,'widths',widths,'ideals',count,'steps',len(desc),'profile',profile,flush=True)
    return mu+2*c-1

if __name__=='__main__':
    for q,h,c in [(2,4,3),(2,5,3),(2,6,3),(2,6,4),(2,6,5),(2,7,6),(2,8,4),(3,8,5),(2,16,7)]:
        certify(q,h,c)
```

```text
(2, 4, 3) F 11 pred 11 11 11 mu 6 widths [3, 2] ideals 12 steps 6 profile [6, 3, 1, 0]
(2, 5, 3) F 13 pred 13 13 13 mu 8 widths [3, 2] ideals 12 steps 11 profile [8, 5, 3, 1, 0]
(2, 6, 3) F 15 pred 15 14 14 mu 10 widths [3, 2] ideals 12 steps 19 profile [10, 7, 5, 3, 1, 0]
(2, 6, 4) F 21 pred 22 21 21 mu 14 widths [4, 2] ideals 19 steps 26 profile [14, 11, 8, 5, 2, 0]
(2, 6, 5) F 27 pred 29 28 28 mu 18 widths [5, 3] ideals 33 steps 31 profile [18, 14, 10, 6, 2, 0]
(2, 7, 6) F 38 pred 41 40 39 mu 27 widths [6, 3] ideals 48 steps 54 profile [27, 22, 17, 12, 7, 3, 0]
(2, 8, 4) F 24 pred 28 27 25 mu 17 widths [4, 3, 1] ideals 53 steps 40 profile [17, 14, 11, 8, 5, 3, 1, 0]
(3, 8, 5) F 34 pred 37 36 35 mu 25 widths [5, 3] ideals 54 steps 57 profile [25, 21, 17, 13, 9, 5, 2, 0]
(2, 16, 7) F 80 pred 103 102 92 mu 67 widths [7, 4, 1] ideals 225 steps 308 profile [67, 62, 57, 52, 47, 42, 37, 32, 27, 22, 18, 14, 10, 6, 3, 0]
```

</details>

<a id="star-lower"></a>
### 15.17　成分数を増やしたときの下限

[紙上証明済み・査読通過] **最終層を分ける。** $D\ge2,\ h\ge2$ の全ての §15.2 の環で
$k^-=k/\operatorname{Ann}_k\mathfrak m$ とする。
$$
                     F_D(k,c)\ \ge\ 3c-1+b(k^-,c).                        \tag{15.22}
$$
$\operatorname{Ann}_k\mathfrak m$ は $\mathfrak m$ の全ての元との積が消える部分であり、
イデアルの包含が一列なら $(\pi^{h-1})$ である。
これは特定の部品生成手順にだけ適用される下限ではない。(15.10) の必要性が、
全履歴を使う任意の実装にも及ぶからである。

[紙上証明済み・査読通過] **構成。** 標準基底を $x_1,\ldots,x_{D-1},y$ とする。
要求に $b_1,\ldots,b_{D-1}$ と $a$ を用意し、さらに各一成分試験 $W_i$ に要求 $i$ を一つずつ置く。
$W_i$ は前節の下限に使った $k^-$ 上の有限個の試験の生成列を $k$ へ持ち上げた包で、
定数 1 を含む。$t^c,t^{c-1}$ の試験は同じ単項式を使う。
(15.1) の各 $D$ 元集合に、$V$ と一緒に次の列を入れる。

| $D$ 元集合 | 加える列の包 |
| --- | --- |
| $b_j$ が一つ以上ない | 抜けた最初の $j$ に対して $t^c k x_j$ |
| 全ての $b_j$ と $a$ | $t^c\mathfrak m x_1$ |
| 全ての $b_j$ と $i$ | $W_i y$ |

[紙上証明済み・査読通過] **余分な一日幅。** 解 $X$ があるとし $H=\{f:fV\subseteq X\}$ とする。
全ての要求の分解に使う係数は $H$ に入る。
$a$ での分解では $y$ 座標に入るのは定数列経由だけであるから、
$X$ の $y$ 座標への射影は $H$ に等しい。各係数 $f$ に対し
$t^c\mathfrak m f$ の次数は $r$ 以下となる。従って $H$ の全ての元は
$k^-$ で次数 $r-c$ 以下となる。

[紙上証明済み・査読通過] **各 $i$ からの読取り。** $b_j$ での分解を見ると $X$ の $x_j$ への射影は
$H+t^c\mathfrak m H$ に入る。従って $i$ で $b_j$ が欠けたために $t^c x_j$ を持つ試験の
係数は $s^c H+\mathfrak m H$ に入る。全ての $b_j$ を使った組では、係数 $f$ は
$fW_i\subseteq H$ を満たす。$P=RH,\ L_i=RW_i$ として
$$
                 P\subseteq (P:L_i)L_i+s^c P+\mathfrak m P
                     =(P:L_i)L_i+\mathfrak m P .
$$
ここで商は $k((s))$ 内で取る。$1\in L_i$ かつ $s^cL_i\subseteq R$ を使った。
$\mathfrak m$ の冪零性より $P=(P:L_i)L_i$。この等式は $k^-$ へ写しても成立する。
左辺を生成した積は右辺に入るままで、逆の包含は商の定義による。
従って $s^{r-c}$ 倍した像は $J(k^-,c)$ に入る。

[紙上証明済み・査読通過] **残りの二日幅。** $H$ を剰余体へ写したときの最大次数を $n_0$ とする。
$1\in H$。$t^c$ を使う $i$ の分解では、$b_j$ を欠く組の係数は剰余で次数 $n_0-c$ 以下、
全て使う組も $t^c$ を掛けて $H$ に入るので同じ上限である。
従って $n_0\ge c$ で、$n_0-c$ より大きく $c$ より小さい次数の係数は全て零となる。
$c>1$ では $t^{c-1}$ を使う $i$ で最大次数の元を分解する。
$n_0$ 次を出せるのは $t^{c-1}$ を掛けた項だけで、
$n_0-c+1$ 次の係数が $H$ の剰余で非零になる。従って $n_0-c+1\ge c$。
以上から $r-c-n_0\ge b(k^-,c)$ と合わせて (15.22) を得る。

[開予想] **§15.14 の判別。** $D=2,h=4,c=3$ の場合に $k^-$ では §15.14 の四要求で
$b\ge 2c-1$ となる。実際、(15.14) で $w=\pi t^c$ を使うと $\pi^2 t^c$ が入る。
$\pi^2 t^{c+i-1}$ まであれば、$w=\pi t^{c-1}$ で $\pi t^i$、$w=\pi t^c$ で
$\pi^2 t^{c+i}$ が入る（$1\le i\le c-1$）。従って 13 が必要で第三説の 12 は破れる。
$h=5,c=4$ の $k=\mathbb Z/32$ では $k^-$ の $b=d=9$（§15.15 の整数検査）より 20 が必要。
第一説の上限を退けるには、一例の半径を調べるだけでは足りない。

[紙上証明済み・査読通過] **有限の要求数と整数。** 全要求数を $n\ge D$ として固定したときの
最悪半径を $F_{D,n}$ と書く。非零可換 Noether 環 $k$ が Artin 環でなければ
$$
                     F_{D,n}(k,c)\ \ge\ (n-D+1)c .                         \tag{15.23}
$$
実際、真に入れ子になった二素イデアルがある。小さい方で割り、
大きい方で局所化した整域を使う。そこで非零の非単元になる $\pi$ を $k$ から取る。
以下の列で $k$ 上の解があれば、写して生成した加群は同じ分解を持つ。

[紙上証明済み・査読通過] $D\ge2$ では上記の $a$ で $\mathfrak m$ に代えて $(\pi)$ を使う。
$n-D$ 個の $i$ について $W_i=\langle1,\pi^{2^{i-1}}t^c\rangle$（$i$ は 1 から）。
$H$ は次数 $r-c$ 以下となる。先の $P$ の等式は、$P/s^c P$ が局所整域上有限生成なので
中山の補題で同様に得られる。$D=1$ ならば $n$ 個の $W_i$ を直接使い
$P=RX$ の上限は $r$ とする。$P$ には $1$ があり、各 $i$ の前に
$(i-1)c$ 次の係数が $\pi^{2^{i-1}-1}$ と単元との積である元があるとする。
$P=(P:L_i)L_i$ のうち非定数列の寄与は $\pi^{2^{i-1}}$ の倍数なので、
同じ桁を持つ係数が $(P:L_i)$ に残る。これに非定数列を掛ければ
$ic$ 次に $\pi^{2^i-1}$ と単元の積が残る。最後まで零にはならない。

[紙上証明済み・査読通過] 従って全要求数を動かした $F_D$ は正次元では無限大である。
一方、Artin 環は局所環の有限直積なので $F_D$ は各局所因子の値の最大となる。
上限は各因子で別々に発行して合わせ、下限は一因子で作り、残りは零を発行して満たせる規則を使う。
以上は各規則が有限半径を持つかという [§13](evidence/G-144-cycles-07-12.md#local-response) の問いとは
量称が異なる。一つの $c$ で通った**全ての試験から一律に保証できる半径**を問う。

<a id="width-predictions"></a>
### 15.18　桁の種類と要求数を同時に変える（次の検算前）

[開予想] **組み直し。** §15.15 の二反例を分けたのは先頭の位置でも列の項数でもなく、
$J$ の中で他の位置の値も合わせて何度でも発行し直せるかであった。
さらに、$k^-$ の全試験を $D$ 成分で再現するのに、余分な $D-1$ 成分のうち
最後の一つにしか桁を消す作用が要らなかった。これを全ての $k$ の上限にも使えるか。
$x$ を $y$ に引き渡すとき、何番目の桁を使えるかが成分ごとに違ってもよい。
成分の向きも、日付を結ぶ合同も、複数の読取りへの影響も全て残す。

[開予想] **同じ入力に対する三説。** 体では §15.8、一成分と多成分で既に解いた場合には
その式を使う。未決の入力で比較する。$h\ge2,D\ge2$ とし、$F_1$ については
$b=d$ が全ての $k$ で成り立ち (15.21) が等号になることも独立に問う。

1. **各桁を独立に利用。** $c\ge2$ なら常に $(h+1)c-1$。幅の効果で制約が消える。
2. **最後の一層を分ける。** 常に $3c-1+d(k^-,c)$ であり、
   一成分の $k^-$ の検査値にちょうど $c$ を足すと全ての $D\ge2$ の値になる。
3. **向きの違いを一段ずつ利用。** 成分を増やすごとにもう一層外せる。
   $k_0=k,\ k_{j+1}=k_j^-$ とし、$a=\min(h-1,D-1)$ で
   $(2+a)c-1+d(k_a,c)$。$D=2$ では第二説と一致するが三成分から分かれる。

| 判別用の環と入力 | 第一説 | 第二説 | 第三説 |
| --- | --- | --- | --- |
| $\mathbb Z/2^7,\ D=3,\ c=5$ | 39 | 32 | 35 |
| $\mathbb Z/3^9,\ D=2,\ c=5$ | 49 | 39 | 39 |
| $\mathbb F_2[a,b]/(a^4,ab,b^2),\ D=3,\ c=3$ | 14 | 13 | 14 |
| $\mathbb F_2[a,b]/(a^3,b^2),\ D=2,\ c=2$ | 9 | $5+d(k^-,2)$ | $5+d(k^-,2)$ |
| 16 ビット、$D=2,\ c=3$（構成に使った入力） | 50 | 26 | 26 |

[開予想] 第一行の数は §15.16 の二進の長さ 6 と §15.15 の整数の長さ 5 から来る。
第三行の $k^-$ は $a^3=0$ の一変数である。第四行では $ab$ が残り、
一成分で制約が既に消える場合を検出する。同じ商を与える環同士の比較、
係数を三次以上で結んだ列、成分を独立に動かす列、全ての辺で同時に異なる列を使う。
(15.22) と同じ値が出る族だけでは、第一・第三説を退けない。
より大きい値を一例で強制するか、**全入力に通る上限**で退ける。
三成分の上限には幅一の (15.7) も照合し、$D$ を増やすと層が減るという説明を検査する。

[開予想] **整数への押し広げ。** (15.23) が整数では鋭いか。
全ての主イデアル整域で $(n-D+1)c$ が上限になる説と、
一次の幅でしかこの圧縮は通らない説を競わせる。
$D=2,n=3$、$D=3,n=4$ で、幅 $c=2,3,4$ に対する第一説の上限は $4,6,8$。
素数冪で上限を一度でも超えたら、同じ列を整数へ持ち上げて第一説を退けられる。
独立変数の数を増やした係数環でも同様に比較し、単に位置が一軸であることだけで十分かを分ける。

[開予想] **配備での判別。** 16 ビットの行では、第一段を日単位の二系列とし、
選ばれた候補に対する翌日の積の訂正も課す。11 種類の要求で全 55 対が 3 日の試験を通る。
全候補を今決めて合計 28 日分（当日を含む）で足りるという説と、
同じ試験で 29 日分以上を必要とする系があるという説を分ける。
この行での日数の下限は既に §15.15、§15.17 から得た。
有限メモリ・通信・生成計算量での一律上限と、先に選ぶ名前を知らされた場合の差を別々に調べる。

### 15.19　要求数だけから試験幅を足す方法の限界

[反証済み no-go] **整数でも $n-D+1$ 倍を超える。** $D=2,n=3$、基底を $u,v$ とし、
三辺 $A,B,C$ に $V$ と次の列を加える。$c\ge2$。
$$
       A:\ t^c u,\qquad B:\ t v,\ldots,t^c v,\qquad C:\ 2t^c u.
$$
この一族の最小半径は $3c-1$ である。$c=2$ は $B$ も一列 $tu+t^2v$ だけにできる。
一成分は全試験の積を使って $nc$ 以下、$n=D$ は試験そのものである。
幅一の整数の場合は §15.21 で示す。

[紙上証明済み・査読通過] **下限。** 半径 $3c-2$ で解があったとする。整数上で全乗数が $2c-2$ 次以下となる。
ここで乗数と解を二進の剰余体に写す。
各次数の係数への射影を見る。$AC$ で生成すると $2c-1$ 次以上は $u$ の方向、
$BC$ では $v$ の方向なので、両者とも零になる。
従って $A,B$ の乗数は剰余で $c-2$ 次以下となる。
$AB$ から $c-1$ 次は $v$ の方向だけである。
$C$ の乗数にその次数があれば両方の方向を作れるので、その次数がない。
$AC$ から $c-1$ 次は零となる。$B$ の列を順に掛ければ、$B$ の全乗数が零となる。
すると $AB$ より $c$ 次以上は $u$ の方向しかない。
$C$ の乗数はその範囲に係数を持てず、$BC$ よりそこも零、従って $A$ の乗数も零である。
$AB$ で定数を作れない。$c=2$ の一列版では $c-1$ 次の方向が $u$ に替わるだけで、
この次数が消えれば $B$ の定数乗数が消える点は同じである。

[紙上証明済み・査読通過] **上限。** $X$ を $2c-1$ 次までの全てと、
$2c$ 次から $3c-1$ 次の $2u$ の倍数で作る。
$C$ の乗数は $2c-1$ 次まで全て使える。$A,B$ の乗数は $c-1$ 次まで、
さらに $A$ では $c$ 次から $2c-1$ 次の偶数係数も使える。
$C$ だけでも、$AB$ でも $X$ を生成する。一列版では $tu+t^2v$ とその $t$ 倍から、
既に得た $tu,t^2u$ を引く。

[有限計算で支持された予想] 法 $2^{16}$ でも同じ下限と上限を確認した。
剰余体だけでやり直すと $C$ が消え、$C$ の乗数への次数制限を失う。
持ち上げを要する成分の桁と、低い次数にしか残らない方向を同時に見る必要がある。

<details>
<summary>三辺での最小例と任意幅への拡張</summary>

[有限計算で支持された予想] 法 $2^{16}$ の全係数空間から下の §16 で説明する一桁ずつの消去で判定する。最後の二列が $3c-2,3c-1$ での消去回数。

```python
# Equal labels within one test set share one group. A vector uses key 2*i+d.
from itertools import combinations
from struct import pack,unpack
from random import Random

MOD=65536
def plus(v,a,w):
    if a%MOD:
        for j,x in w.items():
            b=(v.get(j,0)+a*x)%MOD
            if b:v[j]=b
            else:v.pop(j,None)
def scale(v,a):
    y={}
    plus(y,a,v)
    return y
def restrict(columns,a,j,mask):
    # Each z is [f, (UB_i f)_i]. Cut by one congruence.
    p=[z[a+1].get(j,0)&mask for z in columns]
    if not any(p):return
    i=min((i for i,v in enumerate(p) if v),key=lambda i:p[i]&-p[i])
    v=p[i]&-p[i]
    inv=pow(p[i]//v,-1,MOD)
    for k,b in enumerate(p):
        if k!=i and b:
            for x,y in zip(columns[k],columns[i]):plus(x,-(b//v)*inv,y)
    columns[i]=[scale(z,(mask+1)//v) for z in columns[i]]
    columns[:]=[z for z in columns if z[0]]
def start(B,m):
    C=[[{i:1}]+[{j+2*i:x for j,x in b.items()} for b in B] for i in range(m)]
    for a,b in enumerate(B):
        for j in range(2*m,2*m+2*c):restrict(C,a,j,MOD-1)
    return C
def missing(I,C,alpha):
    target=sum(1<<i for i,a in enumerate(alpha) if a<16)
    piv={}
    for u in I:
        for z in C[u]:
            for a,x in enumerate(z[1:]):
                b=sum(((t>>alpha[i])&1)<<i for i,t in x.items())
                while b:
                    i=b.bit_length()-1
                    if i not in piv:
                        piv[i]=b,(u,a,z)
                        target^=1<<i
                        if not target:return 0,[src for _,src in piv.values()]
                        break
                    b^=piv[i][0]
    h=target&-target
    for i,(v,_) in sorted(piv.items()):
        if (h&v).bit_count()%2:h|=1<<i
    return h,None
def build(r,W,groups):
    N=2*r+2
    C=[start(w,r+1) for w in W]
    U=[{i:1} for i in range(N)]
    alpha=[0]*N
    for it in range(16*N+1):
        all_basis=[]
        for I in groups:
            h,B=missing(I,C,alpha)
            if h:break
            all_basis.append(B)
        if not h:return (U,alpha,all_basis),it
        S=[i for i in range(N) if h>>i&1]
        j=max(S,key=lambda i:alpha[i])
        J=[(i,1<<(alpha[j]-alpha[i])) for i in S if i!=j]
        def change(x):
            a=(x.get(j,0)+sum(v*x.get(i,0) for i,v in J))%MOD
            if a:x[j]=a
            else:x.pop(j,None)
        for i,v in J:plus(U[j],v,U[i])
        alpha[j]+=1
        mask=(1<<alpha[j])-1
        if any(U[j].get(i,0)&mask for i in (0,1)):return None,it+1
        for w,P in zip(W,C):
            for z in P:
                for v in z[1:]:change(v)
            for a in range(len(w)):restrict(P,a,j,mask)
    raise AssertionError


for k,c in enumerate([2]+list(range(2,10))):
    single=(k==0)
    e=({0:1},{1:1})
    W=[e+({2*c:1},),e+(({2*c-2:1,2*c+1:1},) if single else tuple({2*i+1:1} for i in range(1,c+1))),e+({2*c:2},)]
    I=[[0,1],[0,2],[1,2]]
    R=3*c-1
    a,n=build(R-1,W,I)
    b,m=build(R,W,I)
    assert a is None and b is not None
    print(c,'single' if single else 'all','r',R,n,m)
```

```text
2 single r 5 79 32
2 all r 5 79 32
3 all r 8 94 48
4 all r 11 109 64
5 all r 14 124 80
6 all r 17 139 96
7 all r 20 154 112
8 all r 23 169 128
9 all r 26 184 144
```

</details>

<a id="reverse-width"></a>
### 15.20　上限の二つの役割を分離する（追加の検算前）

[紙上証明済み・査読通過] **負の位置も残した試験。** 先を知る実装に限って一手の半径が試験の幅より小さいときは、
全体で要する上限そのものから因果性の費用が読み取れない。
§15.19 の反証で違いを生んだ二つの働きを分け、発行する日より前の値も許したまま、
全ての組の共通の係数を測る。$L_I=R W_I$ とし $Z=R^D$ から
$$
        Z\ \longleftarrow\
                \sum_{I\ni e}(Z:L_I)L_I                                  \tag{15.24}
$$
で真に縮む $e$ を選び、全てで止まったものを $Z(W)$ とする。
$(Z:L_I)$ は係数一つの商である。最小の $q$ で $s^q R^D\subseteq Z(W)$ となるものを取り、
$n,W$ にわたる上限を $E_D(k,c)$ とする。$E_1=d$。
(15.6) の証明で得た多項式の解に $R$ を掛けて上限の日数だけ $s$ でずらせば、
全更新で残る部分があり、停止と有界性は保証される。
主イデアル環なら (15.13) の最大の極を読んで同じ数が得られる。

[紙上証明済み・査読通過] **多項式に切るときの損失。** 全系で各単位入力と各要求に、
全出力を $p$ 日以内で満たす一手があれば
$$
          \text{因果的半径}\ \le\ E_D(k,c)+c-1+p.                         \tag{15.25}
$$
各試験の局所応答の包を $W_I$ とし、右辺を $r$、$Y=t^r Z(W)$ とする。
$Y$ は $t^{c-1+p}R^D$ を含む。(15.24) での表示の係数を多項式部分で切っても、
各列との積は $Y$ に残る。落とした分と列の積の和は、差し引きから多項式で $c-1$ 次以下。
これを、仮定の一手の $0,\ldots,c-1$ 日のシフトで補う。これらの出力は $Y$ に入るから、
同じ方法が続く。型が複数あれば各 $W_I$ を型ごとの直和で取り、
(15.24) の全段でもその直和に分かれる。表示は入力型へ射影し、
その型の列と局所応答だけを使う。
$p=c$ は常に使え、先を知らせた場合の最小半径も $p$ として使える。


[開予想] **検査。** $D\ge2,h\ge2$ で、$E_D$ はどこまで小さくできるか。
全要求を固定して $Z(W)$ だけで比較し、次いで多項式の最小半径を別に測る。

| 説 | $E_D$ の予測 | $k=\mathbb Z/4,\ c=1$ | $k=\mathbb Z/16,\ c=2$ | $k=\mathbb Z/65536,\ c=3$ |
| --- | --- | --- | --- | --- |
| 方向により最上層も利用 | $c+d(k,c)$ | 2 | 6 | 22 |
| 一層を分ける | $c+d(k^-,c)$ | 1 | 5 | 21 |
| 日付を結び直すと方向の費用が消える | $d(k,c)$ | 1 | 4 | 19 |

[開予想] 第二説を破るには、低次数の空白で半径を節約できる場合も含めて、
(15.24) だけで第二説の数より多く必要な入力を探せばよい。
例えば第一行の数が出ても、(15.25) が鋭くなければ §15.18 の第二説が破れたことにはならない。
幅一で要求数を変えるほか、幅二以上では方向と日付を同時に変え、
整数の反例でも (15.24) と (15.10) の双方を計測する。
また §15.19 の $3c-1$ が、三要求、二成分での整数の**全入力**の上限か、
$3c$ まで必要な系があるかを比較する。後者なら (14.8) の上限に一致する。

<a id="integer-triangle"></a>
### 15.21　整数の三要求では位置と桁を一緒に拡大する

[紙上証明済み・査読通過] **§15.20 の整数の二説の決着。** 体でない主イデアル整域では
$$
                 F_{2,3}(k,1)=2,\qquad F_{2,3}(k,c)=3c\quad(c\ge2).       \tag{15.26}
$$
$c=2$ に現れた順に、$(n-D+1)c=4$、前節の一列版で 5、さらに次の三列で 6 となる。
$k=\mathbb Z$ なら $8t^2 v,\ (t+4t^2)u,\ 8t^2 u$。
同じ二成分、同じ日付幅でも、入力内で別々の日に置く係数の比が効く。

[紙上証明済み・査読通過] **下限。** 素元 $\pi$ を取り、$c\ge2$ に対し
$$
   P(z)=
     \begin{cases}
       1+z & c=2,\\
       1+z+z^{c-1} & c>2 ,
     \end{cases}
   \qquad
   g=\pi^{2c-1}t^c,\qquad w=tP(\pi^2t).
$$
三辺に順に $gv,wu,gu$ を加える。半径 $3c-1$ までで解があれば、
各乗数の次数は $2c-1$ 以下である。$t=z/\pi^2$ として三辺の乗数を一斉に
$\pi^\lambda$ 倍し、全てが $k_{(\pi)}[z]$ に入る最小の整数 $\lambda$ を取る。
乗数加群は有限生成であり、少なくとも一つの剰余は非零である。
局所化して変換した乗数加群を $A,B,C$ とすると、各対で同じ $X$ を生成するので
$u,v$ の二射影から順に
$$
       A+B+\frac{zP}{\pi^2} B=A+C+\frac{z^c}{\pi} C,\qquad
       A+B+\frac{z^c}{\pi} A=B+C .
$$
第一式を $\pi^2$ 倍、第二式を $\pi$ 倍して剰余を取ると $\bar A=\bar B=0$。
続いて第一式を $\pi$ 倍、第二式をそのまま使うと
$$
              zP B_1=z^c\bar C,\qquad z^c A_1=\bar C\ne0,
             \qquad A_1=\overline{A/\pi},\quad B_1=\overline{B/\pi}.
$$
従って $P B_1=z^{2c-1}A_1$。$P(0)=1$ と乗数の次数制限から
$B_1=\langle z^{2c-1}\rangle,\ A_1=\langle P\rangle$ である。
$A_1$ に定数係数が非零の元があるので、変換前の整性から $\lambda\le1$。
一方、単位入力から $\pi^\lambda\in A+B+(z^c/\pi) A$。定数係数から $\lambda\ge1$。
$\lambda=1$ としてこの包含を $z^2$ を法として読み、$\pi$ で割って剰余を取ると
$1\in\langle1+z\rangle\bmod z^2$ となり矛盾する。
ここで最後の包は剰余体上の線形包である。

[紙上証明済み・査読通過] **上限と最小性。** (13.12) で $3c$ は常に足りる。
$c=1$ では $W_i=V+tU_i$ とし、全ての $U_i$ の全成分の最大公約元を $g_0$ とする。
全零なら $V$ でよい。他の二辺を $j,k'$ とし、$U_j,U_{k'}$ の全成分を $g_0$ で割ったものと
$t\det(U_j,U_{k'})/g_0$ で乗数 $P_i$ を生成する。
$X=\sum_i P_i W_i$ は定数を含み二次以下である。どの辺 $i$ を除いても同じになる。
定数の乗数は他の辺にも出る。一次の乗数と定数列の積は、行列式を一列について展開して
残りの二辺の一次の列に移せる。$u_j^a u_i-u_i^a u_j$ は符号を除き二列の行列式と
標準基底の積なので、定数の乗数と一次の列の積も移せる。ここで $u_i\in U_i$、上添字は座標である。
二次の項には (13.12) がそのまま使える。下限 2 は (15.23)。
従って §15.19 の反例は $(D,n,c)$ の辞書式順序で最小である。

[有限計算で支持された予想] **どこまで有限の桁で読めるか。**
(15.26) の例を $\pi=2$ として $2^h$ で読んだとき、$c=2,3,4,5,6$ に対し
$3c$ を強制する最初の $h$ は順に $13,19,28,34,42$。
整数で使えた乗数の次数の上限 $2c-1$ は、法を取った後には課せない。
例えば $c=2,h=9$ はこの上限を外すと半径 5 で通る。
一辺の乗数を定数列にしか使わない別の検査が残っていたため、三辺全ての列を使って再計算した。
後半は §15.19 の一列版で $t$ を $t^s$ に替え、半径 $5s-1$ での全体の消去と
$5s$ での整数の生成を別の方法で確認する。


<details>
<summary>整数の二つの族を別々に検査する</summary>

[有限計算で支持された予想] 前半は §15.19 と同じ一桁ずつの消去。後半は二進の全係数と、整数上で各対が生成した格子の指数を使用する。

```python
# Equal labels within one test set share one group. A vector uses key 2*i+d.
from itertools import combinations
from struct import pack,unpack
from random import Random

MOD=65536
def plus(v,a,w):
    if a%MOD:
        for j,x in w.items():
            b=(v.get(j,0)+a*x)%MOD
            if b:v[j]=b
            else:v.pop(j,None)
def scale(v,a):
    y={}
    plus(y,a,v)
    return y
def restrict(columns,a,j,mask):
    # Each z is [f, (UB_i f)_i]. Cut by one congruence.
    p=[z[a+1].get(j,0)&mask for z in columns]
    if not any(p):return
    i=min((i for i,v in enumerate(p) if v),key=lambda i:p[i]&-p[i])
    v=p[i]&-p[i]
    inv=pow(p[i]//v,-1,MOD)
    for k,b in enumerate(p):
        if k!=i and b:
            for x,y in zip(columns[k],columns[i]):plus(x,-(b//v)*inv,y)
    columns[i]=[scale(z,(mask+1)//v) for z in columns[i]]
    columns[:]=[z for z in columns if z[0]]
def start(B,m):
    C=[[{i:1}]+[{j+2*i:x for j,x in b.items()} for b in B] for i in range(m)]
    for a,b in enumerate(B):
        for j in range(2*m,2*m+2*c):restrict(C,a,j,MOD-1)
    return C
def missing(I,C,alpha):
    target=sum(1<<i for i,a in enumerate(alpha) if a<H)
    piv={}
    for u in I:
        for z in C[u]:
            for a,x in enumerate(z[1:]):
                b=sum(((t>>alpha[i])&1)<<i for i,t in x.items())
                while b:
                    i=b.bit_length()-1
                    if i not in piv:
                        piv[i]=b,(u,a,z)
                        target^=1<<i
                        if not target:return 0,[src for _,src in piv.values()]
                        break
                    b^=piv[i][0]
    h=target&-target
    for i,(v,_) in sorted(piv.items()):
        if (h&v).bit_count()%2:h|=1<<i
    return h,None
def build(r,W,groups):
    N=2*r+2
    C=[start(w,r+1) for w in W]
    U=[{i:1} for i in range(N)]
    alpha=[0]*N
    for it in range(H*N+1):
        all_basis=[]
        for I in groups:
            h,B=missing(I,C,alpha)
            if h:break
            all_basis.append(B)
        if not h:return (U,alpha,all_basis),it
        S=[i for i in range(N) if h>>i&1]
        j=max(S,key=lambda i:alpha[i])
        J=[(i,1<<(alpha[j]-alpha[i])) for i in S if i!=j]
        def change(x):
            a=(x.get(j,0)+sum(v*x.get(i,0) for i,v in J))%MOD
            if a:x[j]=a
            else:x.pop(j,None)
        for i,v in J:plus(U[j],v,U[i])
        alpha[j]+=1
        mask=(1<<alpha[j])-1
        if any(U[j].get(i,0)&mask for i in (0,1)):return None,it+1
        for w,P in zip(W,C):
            for z in P:
                for v in z[1:]:change(v)
            for a in range(len(w)):restrict(P,a,j,mask)
    raise AssertionError




for c in range(2,7):
    e=({0:1},{1:1})
    for H in range(2*c,12*c):
        MOD=1<<H
        g=1<<(2*c-1)
        f={2:1,4:4,2*c:1<<(2*c-2)}
        W=[e+({2*c+1:g},),e+(f,),e+({2*c:g},)]
        G=[[0,1],[0,2],[1,2]]
        if build(3*c-1,W,G)[0] is None:
            assert build(3*c,W,G)[0]
            print('c',c,'min h',H,flush=True)
            break
    else:print(c,'no counter',H,flush=True)

# Direct check of every integral upper certificate for the one-column family.
from itertools import combinations
import argparse

def basis(rows):
    pivots = {}
    for v in rows:
        while v:
            p = v.bit_length()-1
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return tuple(pivots[i] for i in sorted(pivots, reverse=True))

def orthogonal(rows, n):
    P = basis(rows)
    mask = sum(1 << (x.bit_length()-1) for x in P)
    ret = []
    for j in range(n):
        if (mask >> j) & 1:
            continue
        x = 1 << j
        for row in reversed(P):
            if (row & x).bit_count() & 1:
                x |= 1 << (row.bit_length()-1)
        ret.append(x)
    assert len(P)+len(ret)==n
    assert all((x&y).bit_count()%2==0 for x in ret for y in P)
    return ret

def lower(s):
    r = 5*s-1
    n, nf = 2*(r+1), r-2*s+1
    u,v = 1,2
    generators = [
        [u,v,u << (4*s)],
        [u,v,(u << (2*s)) | (v << (4*s))],
        [u,v,0],
    ]
    # Annihilator of the current upper bound for the image of X.
    perp, records = (), [n]
    while True:
        pieces = []
        for W in generators:
            conditions = [sum((((w << (2*h)) & row).bit_count() & 1) << h
                              for h in range(nf)) for w in W for row in perp]
            polys = orthogonal(conditions,nf)
            prods = []
            for f in polys:
                for w in W:
                    out = 0
                    for h in range(nf):
                        if (f>>h)&1:
                            out ^= w << (2*h)
                    prods.append(out)
            pieces.append(basis(prods))
        nxt = basis(row for a,b in combinations(pieces,2) for row in orthogonal(a+b,n))
        assert len(nxt)>=len(perp)
        if len(nxt)==len(perp):
            break
        perp = nxt
        records.append(n-len(perp))
    # It is enough if either u or v is absent.
    assert any(row & 3 for row in perp), (s,records)
    return records

def index(rows, n):
    # Absolute determinant for the first n independent rows after integral
    # Euclidean elimination. The row operations preserve the Z-span.
    A = [list(x) for x in rows]
    idx = 1
    for j in range(n):
        for i in range(j+1,len(A)):
            while A[i][j]:
                q = A[j][j] // A[i][j]
                A[j] = [x-q*y for x,y in zip(A[j],A[i])]
                A[j],A[i] = A[i],A[j]
        idx *= abs(A[j][j])
    return idx

def upper(s):
    # Basis of X: degrees 0,s,2s,3s each have u and v; 4s,5s have 2u.
    X = [(i*s,d,1) for i in range(4) for d in (0,1)]+[(4*s,0,2),(5*s,0,2)]
    coords = {(h,d):(i,a) for i,(h,d,a) in enumerate(X)}
    blocks = []
    for extra,multipliers in [
        ([(2*s,0,1)],[(0,1),(s,1),(2*s,2),(3*s,2)]),
        ([(s,0,1),(2*s,1,1)],[(0,1),(s,1)]),
        ([(2*s,0,2)],[(0,1),(s,1),(2*s,1),(3*s,1)]),
    ]:
        rows=[]
        for h,b in multipliers:
            for w in [[(0,0,1)],[(0,1,1)],extra]:
                row=[0]*len(X)
                for j,d,a in w:
                    i,scale=coords[(h+j,d)]
                    assert (a*b)%scale==0
                    row[i]+=a*b//scale
                rows.append(row)
        blocks.append(rows)
    ids=[index(A+B,len(X)) for A,B in combinations(blocks,2)]
    assert ids==[1,1,1]
    return ids


for s in range(1,7):
    print('shift',s,lower(s),upper(s))
```

```text
c 2 min h 13
c 3 min h 19
c 4 min h 28
c 5 min h 34
c 6 min h 42
shift 1 [10, 6, 4, 2, 0] [1, 1, 1]
shift 2 [20, 12, 8, 4, 0] [1, 1, 1]
shift 3 [30, 18, 12, 6, 0] [1, 1, 1]
shift 4 [40, 24, 16, 8, 0] [1, 1, 1]
shift 5 [50, 30, 20, 10, 0] [1, 1, 1]
shift 6 [60, 36, 24, 12, 0] [1, 1, 1]
```

</details>

<details>
<summary>要求の生成と直交を入れ替えて再検査する</summary>

[有限計算で支持された予想] 幅 2,3 で二進と三進について、整数から残した乗数次数の条件の有無を比較する。各対の全積の包の直交を足すことで、最大の解を一斉に縮める。

```python
"""Local maximal module iteration over Z/p^s, using its orthogonal dual."""
from random import Random
from itertools import combinations,product
from math import gcd
import sys

def v(x):
    if x==0:return s
    if p==2:return (x&-x).bit_length()-1
    e=0
    while x%p==0:x//=p;e+=1
    return min(s,e)

def dual(A,n):
    """Generators for orthogonal complement of rows of A."""
    A=[list(a) for a in A if any(a)]
    if not A:return [[int(i==j) for i in range(n)]for j in range(n)]
    B=[[int(i==j)for i in range(n)]for j in range(n)]
    for i in range(min(n,len(A))):
        x=s
        for j in range(i,len(A)):
            for h in range(i,n):
                d=v(A[j][h])
                if d<x:
                    x=d;y=j;z=h
                    if not x:break
            if not x:break
        if x==s:break
        A[i],A[y]=A[y],A[i]
        if i!=z:
            for a in A:a[i],a[z]=a[z],a[i]
            B[i],B[z]=B[z],B[i]
        D=p**x
        inv=pow(A[i][i]//D,-1,q)
        for j in range(i+1,len(A)):
            if not A[j][i]:continue
            f=A[j][i]//D*inv%q
            A[j]=[(a-f*b)%q for a,b in zip(A[j],A[i])]
        for j in range(i+1,n):
            if not A[i][j]:continue
            f=A[i][j]//D*inv%q
            B[j]=[(a-f*b)%q for a,b in zip(B[j],B[i])]
        B[i]=[(q//D*b)%q for b in B[i]] if D>1 else []
    return [b for b in B if b]

def image(W,n):
    return [[(0,)*(2*j)+tuple(w)+(0,)*(2*n-len(w)-2*j) for j in range(n-len(w)//2+1)]for w in W]
def shifts(W,n):
    return [image([(1,0),(0,1)]+[tuple(w) for w in L],n) for L in W]
def colon(ann,S,m):
    if not ann:return dual([],m)
    return dual([[sum(a*b for a,b in zip(u,row))%q for row in T[:m]] for u in ann for T in S],m)
def mult(F,S,n):
    return [[sum(a*b for a,b in zip(u,col))%q for col in zip(*T[:len(u)])]for T in S for u in F]

def solve(W,c,r=None,show=False,integral=False):
    if r is None:r=3*c-1
    m=r+1 if not integral else r+1-c
    n=r+1+c if not integral else r+1
    S=shifts(W,n)
    ann=[[int(j==i) for j in range(2*n)] for i in range(2*(r+1),2*n)]
    prev=None
    for it in range(2*n*s+2):
        F=[colon(ann,T,m)for T in S]
        dims=[sum(s-min(map(v,a))for a in L) for L in F]
        if show:print("round",it,"dims",dims,"F",F,flush=True)
        if dims==prev:return True
        prev=dims
        M=[mult(L,T,n)for L,T in zip(F,S)]
        ann=sum([dual(M[i]+M[j],2*n)for i,j in combinations(range(3),2)],[])
        if any(a[0]or a[1]for a in ann):
            if show:print('failure witness',next(a for a in ann if a[0]or a[1]))
            return False
    raise AssertionError
def ring(P,N):
    global p,s,q
    p=P;s=N;q=p**s
def diagonal(c,P):
    # g=P^(2c-1)t^c, h=t H(P^2 t), H=1+z [+z^(c-1) if c>2].
    g=(0,)*c+(P**(2*c-1),)
    h=(0,1,P**2)+(0,)*(c-2)
    if c>2:h=h[:-1]+(P**(2*c-2),)
    rows=lambda u,coord:[sum(((0,x) if coord else (x,0) for x in u),())]
    return [rows(g,1),rows(h,0),rows(g,0)]


for p,c in [(2,2),(2,3),(3,2),(3,3)]:
    W=diagonal(c,p)
    for shrink in [True,False]:
        for N in range(1,12*c):
            ring(p,N)
            if not solve(W,c,integral=shrink):
                assert solve(W,c,r=3*c)
                print(p,c,'degree cut',shrink,N,flush=True)
                break
```

```text
2 2 degree cut True 9
2 2 degree cut False 13
2 3 degree cut True 13
2 3 degree cut False 19
3 2 degree cut True 9
3 2 degree cut False 13
3 3 degree cut True 13
3 3 degree cut False 19
```

</details>


<a id="two-residues"></a>
### 15.22　(15.24) だけを使う証明は一日目から破れる

[反証済み no-go] **最小反例。** $D=2,n=3$ とし $k=K[a,b]/(a,b)^2$。
$\mathfrak m=(a,b)$、$k^-=K$。$u,v$ を標準基底とし、
$\lambda=0,a,b$ の三辺で $L_\lambda=R^2+s^{-c}R(u+\lambda v)$ とする。
$E_2$ の第二説は $c$ を予測するが、この一組で $2c$ が必要である。

[紙上証明済み・査読通過] **計算。** 初回の各辺の商は $s^c R$。各対の和を取り三対で交わすと
$$
                  W=\mathfrak m R u+s^c R^2
$$
を得る。実際、$s^c$ で切って第二座標を見ると $(a)\cap(b)=0$。
残る一対から第一座標には $a-b$ を掛けると零になる。
さらに $(W:L_\lambda)=s^c(\mathfrak m R+s^c R)$。各辺にこれを掛けると全て
$$
     Z=(\mathfrak m R+s^c R)u+(s^c\mathfrak m R+s^{2c}R)v
$$
となり、この表示で既に各辺の更新で固定されている。
$s^{2c-1}v$ は入らない。一方、幅一、二成分、三要求でこれより小さい $D,c,n$ は対象外か
一つの辺だけであり、そのとき $s^c R^D$ が残る。
法 4 と双対数環の全三組に反例はなく、位数 8 の上記二元体の例で 300 組。
位数 8 未満の非体の有限可換局所環はこの二つで尽きる。
位数 4 でも幅 2 なら $\lambda=0,2,s$（双対数環では $2$ をその冪零生成元に置き換える）
で $s^2 v$ が落ちる。

[反証済み no-go] §15.20 の第一説も常には成り立たない。幅一、双対数環、
$D=2$ の全要求数で $E_2=1$ であることを下で検査する。
第三説では $k=\mathbb Z/16,c=2$ で 4 だが、
(15.22) の下限 8 と (15.25) より少なくとも 5。
**破れたのは一様な上限を強めた補助命題**である。
(15.6) により $\mathfrak m^2=0$ なら本来の半径は $3c-1$ で足りる。
$Z$ の全方向を使い切る前に、今の要求で足せる係数を別に見る必要がある。


<details>
<summary>各辺の初回と二回目の係数を計算する</summary>

[有限計算で支持された予想] 幅一の部分加群を全列挙し、重複を許す順不同の三つ組で計算する。幅二は一組の反証である。

```python
"""Exact finite tests for the triangle of rank 2 lattices. Python 3.9+.

For c=1 write L(U)=R^2+s^(-1)U, U<=k^2. Every module Z
containing sR^2 has the form W+sR^2. For f=a+sb+s^2d+...
membership in (Z:L(U)) is equivalent to
    aU=0, a k^2<=W, bU<=W.
Thus (Z:L(U))L(U) is P + sQ + s^2R^2, where
    P = sum_{allowed a} a k^2 + sum_{allowed b} bU,
    Q = sum_{allowed b} b k^2 + U.
All degrees are independent because each allowed monomial works alone.
For n=3 the three stars consist of the three pairs of lattices. Iterate
the intersection of their sums. A loss of any degree-one vector rules
out every fixed Z containing sR^2, by monotonicity. If W stabilizes
without such a loss then the intersection is fixed for each star,
because every star sum lies in Z.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, product


def ring(tag):
    if tag == 'Z4':
        return range(4), lambda x, y: (x+y) % 4, lambda x, y: x*y % 4
    if tag in ('dual', 'squarezero'):
        # Bit 0 is the scalar. The other bits span the square-zero ideal.
        return (range(4 if tag == 'dual' else 8), int.__xor__,
                lambda x, y: (x & y & 1) ^ ((x & 1)*(y & ~1)) ^ ((y & 1)*(x & ~1)))
    raise ValueError(tag)


def exhaust(tag):
    k, add, mul = ring(tag)
    V = frozenset(product(k, repeat=2))
    O = frozenset([(0, 0)])

    def scale(a, x):
        return mul(a, x[0]), mul(a, x[1])

    def line(x):
        return frozenset(scale(a, x) for a in k)

    @lru_cache(None)
    def times(a, M):
        return frozenset(scale(a, x) for x in M)

    @lru_cache(None)
    def plus(M, N):
        if M <= N:
            return N
        if N <= M:
            return M
        return frozenset((add(x,u), add(y,v)) for x,y in M for u,v in N)

    def total(family):
        S = O
        for T in family:
            S = plus(S, T)
        return S

    cyclic = set(map(line, V))
    modules, seen = [O], {O}
    for M in modules:
        for N in cyclic:
            T = plus(M, N)
            if T not in seen:
                seen.add(T)
                modules.append(T)

    @lru_cache(None)
    def trace(W, U):
        A = [a for a in k if times(a,U) == O and times(a,V) <= W]
        B = [b for b in k if times(b,U) <= W]
        P = total([times(a,V) for a in A] + [times(b,U) for b in B])
        Q = total([times(b,V) for b in B] + [U])
        return P, Q

    def step(W, triple):
        (Pa,Qa), (Pb,Qb), (Pc,Qc) = [trace(W,U) for U in triple]
        P = plus(Pa,Pb) & plus(Pb,Pc) & plus(Pc,Pa)
        Q = plus(Qa,Qb) & plus(Qb,Qc) & plus(Qc,Qa)
        assert P <= W
        return P, Q

    def works(triple):
        W = V
        while True:
            P, Q = step(W, triple)
            if Q != V:
                return False
            if P == W:
                return True
            W = P

    if tag == 'squarezero':
        triple = tuple(line((1,a)) for a in (0,2,4))
        W, Q = step(V, triple)
        radical = [a for a in k if not (a & 1)]
        assert Q == V and W == frozenset((a,0) for a in radical)
        P, Q = step(W, triple)
        assert P == W and Q == frozenset(product(k, radical))
        assert (0,1) not in Q
        # For each U the explicit multipliers s*m, s^2 realize this
        # entire smaller module, which therefore is itself fixed.
        for U in triple:
            assert total(times(a,U) for a in radical) == P
            assert plus(total(times(a,V) for a in radical), U) == Q
        print("witness W0=k^2, W1=m e1 + s R^2, "
              "Z=m e1 + s(k e1 + m e2) + s^2 R^2; s e2 missing")

    failed = tested = 0
    for triple in combinations_with_replacement(modules, 3):
        tested += 1
        failed += not works(triple)
    print(tag, "submodules", len(modules), "unordered triples", tested, "failed", failed)
    assert (failed > 0) == (tag == 'squarezero')


def check_order_four_c_two(tag):
    # A=k[s]/s^2. For L_i=R^2+s^-2 R(1,a_i) we must have f=s^2 b.
    # First star sums modulo s^2 are A-spans of pairs (1,a_i).
    k, plus, times = ring(tag)
    A = list(product(k,repeat=2))
    def add(x,y):
        return plus(x[0],y[0]), plus(x[1],y[1])
    def mul(x,y):
        return times(x[0],y[0]), plus(times(x[0],y[1]),times(x[1],y[0]))
    slopes = ( (0,0), (2,0), (0,1) )
    U = [{(a,mul(a,t)) for a in A} for t in slopes]
    W = set.intersection(*[
        {(add(x,u),add(y,v)) for x,y in U[i] for u,v in U[j]}
        for i,j in ((0,1),(1,2),(0,2))
    ])
    assert not any(x[0] & 1 for x,y in W)
    # Consequently for both edges of the star with slopes 0,2,
    # b mod (m,s) = 0. The second components of all f L_i reduce
    # to multiples of s^3 modulo m, which excludes s^2 e2.
    print(tag, "c=2 |W|",len(W),"unit first components",0,"s^2 e2 missing")


if __name__ == '__main__':
    for tag in ('Z4','dual','squarezero'):
        exhaust(tag)
    for tag in ('Z4','dual'):
        check_order_four_c_two(tag)
```

```text
Z4 submodules 15 unordered triples 680 failed 0
dual submodules 15 unordered triples 680 failed 0
witness W0=k^2, W1=m e1 + s R^2, Z=m e1 + s(k e1 + m e2) + s^2 R^2; s e2 missing
squarezero submodules 101 unordered triples 176851 failed 300
Z4 c=2 |W| 16 unit first components 0 s^2 e2 missing
dual c=2 |W| 16 unit first components 0 s^2 e2 missing
```

</details>

### 15.23　イデアルが一列でない環での判別

[紙上証明済み・査読通過] **長さ三層まで。** $\mathfrak m^3=0$ なら $b=d$。実際、
$S=\operatorname{Ann}_k\mathfrak m$ と書く。$S[[s]]$ は全ての更新 (15.19) で固定される。
$L$ の剰余での最大の極が $i$ なら $s^i S[[s]] L=S[[s]]$ だからである。
$\mathfrak m\ne0$ として
$$
         H_p=(J:R+s^{-p}\mathfrak m R),\qquad
         J=H_p+s^{-p}\mathfrak m H_p\quad(0\le p\le c).
$$
$H_c$ に剰余が $s^b$ の元 $f$ がある。剰余の単元は持ち上げて割れる。
その $c$ 次未満の係数は $S$ に入るので $b\ge c$ である。
$\mathfrak m^2=0$ ならこれで $b=d=c$。

[紙上証明済み・査読通過] $\mathfrak m^2\ne0$ として、$b\le2c-2$ なら $j=b-c,\ p=c-1$ で
$j<p,\ j+p<b$ である。上記の分解から $J$ の $j$ 次係数は全て
$S+\mathfrak m^2=S$ に入る。ところが $s^{-c}\mathfrak m f\subseteq J$ の
$j$ 次係数には $\mathfrak m$ の任意の値を取れるので矛盾する。
従って $2c-1\le b\le d\le2c$。$b=2c-1$ の場合、
$s^{-c}\mathfrak m f$ の $c-1$ 次以外は $S$ に入るから、
$s^{c-1}\mathfrak m\subseteq J$。従って $f$ の $b$ 次以外を取り除き、
$s^b$ が入る。これは小さい剰余体で項を別々に読む方法を与える。
四層以上では $\mathfrak m^2\subseteq S$ という一手が通らない。

[有限計算で支持された予想] **§15.18 の第三・第四の入力。** $a^4=ab=b^2=0$ の環で幅 3 なら
$b=d=6$、その $k^-$ は三層の一変数なので $b=d=5$ となる。
一方 $a^3=b^2=0$ だけを課す環では幅 2 で $b=d=5$、
最終層 $(a^2 b)$ を落とした商では $b=d=4$ である。このとき二成分の下限は 9 となり、(15.6) と一致した。
$h=4,c=2$ の一変数では (15.22) の下限が 8 であった。
同じ日付幅と冪零指数でも、一成分のどの要求を合わせるかが既に効いている。
標数 2 と 4 で型の違う環をさらに調べた。二元体上で
$\mathfrak m/\mathfrak m^2$ の次元 $u$、$\mathfrak m^2$ の次元 $v$、
$\mathfrak m^3=0$ として $(u,v)=(2,1),(2,2),(3,1)$ の対称な積の表
112 通りも幅 1,2 で全て調べた。同型な場合を含む。


<details>
<summary>二元体上の一般の積と非斉次の関係</summary>

[有限計算で支持された予想] mono は零にならない極大の単項式の指数、glued は $ab=0,a^p=b^q$ を表す。出力は幅、検査した $L$ の数、切断した $J$ の次元、$b,d$、異なる次数を結ぶ制限のある箇所の数。polys では全ての $W$ について (15.10) での半径の下側と上側を確認する。

```python
"""Independent finite tests over binary algebras. Python 3.10+, standard library only."""
from itertools import product
from time import monotonic
from functools import cache
from sys import argv

def ones(x):
    while x:
        bit=x&-x
        yield bit.bit_length()-1
        x-=bit

def rem(B,x):
    y=0
    while x:
        p=x.bit_length()-1
        if p in B:x ^= B[p]
        else:
            y|=1<<p
            x^=1<<p
    return y

def add(B,x):
    x=rem(B,x)
    if not x:return False
    p=x.bit_length()-1
    for i,y in B.items():
        if y>>p&1:B[i]^=x
    B[p]=x
    return True

def basis(xs):
    B={}
    for x in xs:add(B,x)
    return B

def restrict(B,fn):
    """Vectors of B with fn(x)=0, by binary elimination."""
    hist={}
    K={}
    for x in B.values():
        y=fn(x)
        while y:
            p=y.bit_length()-1
            if p in hist:
                h,k=hist[p]
                x^=h
                y^=k
            else:
                hist[p]=x,y
                break
        else:add(K,x)
    return K

def meet(A,B):
    return restrict(A,lambda x:rem(B,x))

def unpack(B):
    xs=[0]
    for b in B.values():xs += [x^b for x in xs]
    return xs

class Ring:
    def __init__(self,name,M,gens):
        self.name=name
        self.n=n=len(M)
        self.mask=(1<<n)-1
        self.M=M
        self.gens=gens
        @cache
        def mul(x,y):
            z=0
            for i in ones(x):
                for j in ones(y):z^=M[i][j]
            return z
        self.mul=mul
        self.q=1
        S={1<<i for i in range(1,n)}
        while S:
            S={mul(x,g) for x in S for g in gens}-{0}
            self.q+=1
            assert self.q<=n
        for x,y,z in product([1<<i for i in range(n)],repeat=3):
            assert mul(x,y)==mul(y,x) and mul(x,mul(y,z))==mul(mul(x,y),z)
        @cache
        def scal(x,y):
            if not x or not y:return 0
            if x==1:return y
            z=0
            while y:
                shift=((y&-y).bit_length()-1)//n*n
                z ^= mul(x,(y>>shift)&self.mask)<<shift
                y &= ~(self.mask<<shift)
            return z
        self.scal=scal
        def poly(x,y):
            z=0
            while y:
                shift=((y&-y).bit_length()-1)//n*n
                z^=scal((y>>shift)&self.mask,x)<<shift
                y &= ~(self.mask<<shift)
            return z
        self.poly=poly

    def subs(self,c,stable):
        """All submodules of k^c, optionally s-stable, via simple extensions."""
        n=self.n
        ops=[lambda x,g=g:self.scal(g,x) for g in self.gens]
        if stable:ops.append(lambda x:x<<n&((1<<(n*c))-1))
        seen={()}
        current=[({},())]
        while current:
            nxt=[]
            for B,G in current:
                yield B,G
                Q={i:1<<i for i in range(n*c) if i not in B}
                for op in ops:
                    Q=restrict(Q,lambda x:rem(B,op(x)))
                for a in unpack(Q)[1:]:
                    C=B.copy()
                    add(C,a)
                    key=tuple(sorted(C.values()))
                    if key in seen:continue
                    seen.add(key)
                    radical=basis(op(x) for op in ops for x in C.values())
                    H=[x for x in C.values() if add(radical,x)]
                    nxt.append((C,tuple(H)))
            current=nxt

    def exact(self,c,tail=True,r=None,verbose=False,limit=None):
        """Compute J or the maximal simultaneous polynomial space for D=1."""
        n=self.n
        N=(self.q-1)*c if tail else r+1
        B={i:1<<i for i in range(n*N)}
        def update(B,G):
            C=B.copy()
            if tail:
                C.update({i:1<<i for i in range(n*N,n*(N+c))})
                W=[1<<(n*c),*G]
                low=(1<<(c*n))-1
                def mult(x,g):
                    return self.poly(x,g) & ((1<<((N+c)*n))-1)
                def resid(y):
                    return (rem(B,y>>(c*n))<<(c*n))|(y&low)
                def clip(y):
                    return y>>(c*n)
            else:
                W=[1,*(g<<n for g in G)]
                def mult(x,g):return self.poly(x,g)
                def resid(y):return rem(B,y)
                def clip(y):return y
            for g in W[1:]:
                C=restrict(C,lambda x:resid(mult(x,g)))
            out=basis(clip(mult(x,g)) for g in W for x in C.values())
            assert all(not rem(B,x) for x in out.values())
            return out
        def measures(B):
            if not tail:return len(B),not rem(B,1)
            b=min((i for i in range(N) if any(y>>n*i&1 for y in B.values())),default=N)
            d=min((i for i in range(N) if not rem(B,1<<(n*i))),default=N)
            mixed=sum(any(y>>(n*i)&self.mask for y in B.values() if y.bit_length()>n*(i+1)) for i in range(N))
            return len(B),b,d,mixed
        cnt=0
        tests=[]
        for _,G in self.subs(c,tail):
            cnt+=1
            if G:tests.append(G)
            U=update(B,G)
            if len(U)<len(B):
                B=U
                if verbose:print('  new',measures(B),G,flush=True)
                if not tail and rem(B,1):return False,cnt
            if limit and cnt>=limit:break
        while True:
            old=len(B)
            for G in tests:
                U=update(B,G)
                if len(U)<len(B):
                    B=U
                    if verbose:print('  new',measures(B),G,flush=True)
                    if not tail and rem(B,1):return False,cnt
            if len(B)==old:break
        if tail:return measures(B),cnt,sorted(B.values())
        return True,cnt

def monomial(*bounds):
    """Monomial algebra from maximal allowed exponent tuples."""
    E=sorted(set().union(*(set(product(*(range(t+1) for t in b))) for b in bounds)),key=lambda x:(sum(x),x))
    words={e:1<<i for i,e in enumerate(E)}
    M=[[words.get(tuple(a+b for a,b in zip(x,y)),0) for x in E] for y in E]
    return Ring('mono'+str(bounds),M,[words[e] for e in E if sum(e)==1])

def cubic(u,v,p):
    """m^3=0; u linear generators, v independent socle directions."""
    n=1+u+v
    M=[[0]*n for _ in range(n)]
    for i in range(n):M[i][0]=M[0][i]=1<<i
    it=iter(p)
    for i in range(1,1+u):
        for j in range(i,1+u):
            M[i][j]=M[j][i]=next(it)<<(1+u)
    return Ring('cubic'+str((u,v,p)),M,[1<<i for i in range(1,n)])

def glued(p,q):
    """x^p=y^q, xy=0."""
    n=p+q
    M=[[0]*n for _ in range(n)]
    for i in range(n):M[i][0]=M[0][i]=1<<i
    for i in range(1,p+1):
        for j in range(1,p-i+1):M[i][j]=1<<(i+j)
    for i in range(1,q):
        for j in range(1,q-i+1):M[p+i][p+j]=1<<(p+i+j if i+j<q else p)
    return Ring('glued'+str((p,q)),M,[2,1<<(p+1)])

def test(A,c,poly=True,verbose=False):
    T=monotonic()
    (dim,b,d,mixed),cnt,B=A.exact(c,verbose=verbose)
    row=[A.name,c,cnt,(dim,b,d,mixed)]
    if b!=d or mixed:row.append(B)
    if poly:
        u=2*c-1+d
        row+=['polys',A.exact(c,False,u-1),A.exact(c,False,u)]
    assert b==d and not mixed
    if poly:assert not row[-2][0] and row[-1][0]
    if A.name.startswith('cubic'):return cnt
    print(*row,flush=True)

if __name__=='__main__':
    mode='small'
    if mode=='small':
        for c in (1,2):
            for A in [monomial((i,)) for i in range(1,6)]+[monomial((1,1)),glued(2,2),glued(2,3),monomial((2,0),(0,2)),monomial((2,0),(0,1)),monomial((2,1)),monomial((1,1,1))]:
                test(A,c,poly=A.n*c<=10)
    if True:
        for A in [monomial((2,)),monomial((3,)),monomial((4,)),glued(2,2),monomial((1,1)),glued(2,3),monomial((2,0),(0,1)),monomial((2,1))]:
            for c in (3,4,5):
                if A.n*c<=18:test(A,c,False)
    if True:
        test(monomial((3,0),(0,1)),3,False)
        test(monomial((2,0),(1,1)),2,True)
        n=0;total=0
        for c in (1,2):
            for u,v in [(2,1),(2,2),(3,1)]:
                for p in product(range(1<<v),repeat=u*(u+1)//2):
                    if len(basis(p))==v:
                        total+=test(cubic(u,v,p),c,False);n+=1
        print('quadratic',n,total)
```

```text
mono((1,),) 1 3 (1, 1, 1, 0) polys (False, 3) (True, 3)
mono((2,),) 1 4 (5, 1, 1, 0) polys (False, 4) (True, 4)
mono((3,),) 1 5 (9, 2, 2, 0) polys (False, 5) (True, 5)
mono((4,),) 1 6 (16, 2, 2, 0) polys (False, 6) (True, 6)
mono((5,),) 1 7 (26, 2, 2, 0) polys (False, 7) (True, 7)
mono((1, 1),) 1 7 (4, 2, 2, 0) polys (False, 7) (True, 7)
glued(2, 2) 1 7 (4, 2, 2, 0) polys (False, 7) (True, 7)
glued(2, 3) 1 10 (11, 2, 2, 0) polys (False, 10) (True, 10)
mono((2, 0), (0, 2)) 1 14 (6, 2, 2, 0) polys (False, 14) (True, 14)
mono((2, 0), (0, 1)) 1 9 (7, 1, 1, 0) polys (False, 9) (True, 9)
mono((2, 1),) 1 13 (13, 2, 2, 0) polys (False, 13) (True, 13)
mono((1, 1, 1),) 1 47 (12, 3, 3, 0) polys (False, 47) (True, 47)
mono((1,),) 2 7 (2, 2, 2, 0) polys (False, 10) (True, 15)
mono((2,),) 2 13 (8, 3, 3, 0) polys (False, 23) (True, 37)
mono((3,),) 2 23 (17, 4, 4, 0) polys (False, 50) (True, 83)
mono((4,),) 2 37 (29, 5, 5, 0) polys (False, 105) (True, 177)
mono((5,),) 2 59 (49, 5, 5, 0)
mono((1, 1),) 2 47 (8, 4, 4, 0) polys (False, 102) (True, 159)
glued(2, 2) 2 43 (8, 4, 4, 0) polys (False, 102) (True, 159)
glued(2, 3) 2 85 (21, 4, 4, 0) polys (False, 289) (True, 461)
mono((2, 0), (0, 2)) 2 163 (12, 4, 4, 0) polys (False, 885) (True, 1153)
mono((2, 0), (0, 1)) 2 61 (12, 3, 3, 0) polys (False, 250) (True, 331)
mono((2, 1),) 2 207 (22, 5, 5, 0)
mono((1, 1, 1),) 2 4979 (24, 6, 6, 0)
mono((2,),) 3 38 (11, 5, 5, 0)
mono((2,),) 4 87 (14, 7, 7, 0)
mono((2,),) 5 192 (17, 9, 9, 0)
mono((3,),) 3 87 (26, 6, 6, 0)
mono((3,),) 4 331 (32, 9, 9, 0)
mono((4,),) 3 192 (43, 8, 8, 0)
glued(2, 2) 3 199 (12, 6, 6, 0)
glued(2, 2) 4 787 (16, 8, 8, 0)
mono((1, 1),) 3 207 (12, 6, 6, 0)
mono((1, 1),) 4 899 (16, 8, 8, 0)
glued(2, 3) 3 608 (32, 6, 6, 0)
mono((2, 0), (0, 1)) 3 333 (17, 5, 5, 0)
mono((2, 0), (0, 1)) 4 1441 (22, 7, 7, 0)
mono((2, 1),) 3 2481 (31, 8, 8, 0)
mono((3, 0), (0, 1)) 3 918 (35, 6, 6, 0)
mono((2, 0), (1, 1)) 2 151 (12, 4, 4, 0) polys (False, 629) (True, 849)
quadratic 224 27101
```

</details>

<details>
<summary>標数 4、加法群に位数 2 と 4 が混在する例</summary>

[有限計算で支持された予想] simple は $x^p=q,ox=0$ の商、quad は $1,x,y$ の加法位数と $x^2,xy,y^2$ の積を二ビットずつ詰めたもの。零化イデアルによる制限も入れて (15.19) の両端と、小さい場合には多項式の半径を調べる。

```python
"""Finite local Z/4-algebras, exact tests incl. mixed-characteristic carries."""
from itertools import product
from functools import cache
from time import monotonic
from sys import argv

class Ring:
    def __init__(self,name,M,orders,gens):
        self.name=name
        self.n=n=len(orders)*2
        self.mask=(1<<n)-1
        self.legal=sum((o-1)<<(i*2) for i,o in enumerate(orders))
        low=sum((o==4)<<(i*2) for i,o in enumerate(orders))
        self.gens=gens
        self.carry=low*(((1<<(n*1000))-1)//self.mask)
        @cache
        def mul(x,y):
            z=0
            for i in range(len(M)):
                a=x>>(2*i)&3
                if not a:continue
                for j in range(len(M)):
                    b=y>>(2*j)&3
                    for _ in range(a*b%4):z=self.plus(z,M[i][j])
            return z
        self.mul=mul
        S={1<<(2*i) for i in range(len(M))}
        for x,y,z in product(S,repeat=3):
            assert mul(x,y)==mul(y,x) and mul(x,mul(y,z))==mul(mul(x,y),z)
            assert self.plus(mul(x,z),mul(x,z))==mul(x,self.plus(z,z))
        self.q=0
        S={1}
        while S:
            S={mul(x,g) for x in S for g in gens}-{0}
            self.q+=1
            assert self.q<=n
        @cache
        def scal(x,y):
            if x==1:return y
            z=0
            while y:
                shift=((y&-y).bit_length()-1)//n*n
                z |= mul(x,(y>>shift)&self.mask)<<shift
                y &= ~(self.mask<<shift)
            return z
        self.scal=scal

    def poly(self,x,y):
        z=0
        while y:
            shift=((y&-y).bit_length()-1)//self.n*self.n
            z=self.plus(z,self.scal((y>>shift)&self.mask,x)<<shift)
            y &= ~(self.mask<<shift)
        return z

    def plus(self,x,y):return x^y^((x&y&self.carry)<<1)
    def sub(self,x,y):return x^y^(((~x)&y&self.carry)<<1)

    def rem(self,B,x):
        z=0
        while x:
            p=x&-x
            if p in B:x=self.sub(x,B[p])
            else:
                z|=p
                x^=p
        return z

    def add(self,B,x):
        x=self.rem(B,x)
        if not x:return False
        p=x&-x
        B[p]=x
        double=(x&self.carry)<<1
        if double:self.add(B,double)
        return True

    def basis(self,xs):
        B={}
        for x in xs:self.add(B,x)
        return B

    def key(self,B):
        """Canonical rows modulo all larger pivots."""
        C={}
        for p in sorted(B,reverse=True):
            C[p]=p|self.rem(C,B[p]^p)
        return tuple(C.values())

    def kernel(self,B,fn,C):
        """Kernel of B -> additive target modulo C, using full binary bases."""
        H={p:(0,y) for p,y in C.items()}
        K={}
        for p in sorted(B,reverse=True):
            x=B[p]
            y=fn(x)
            while y:
                r=y&-y
                if r not in H:
                    H[r]=(x,y)
                    break
                h,k=H[r]
                x=self.sub(x,h)
                y=self.sub(y,k)
            else:self.add(K,x)
        assert len(K)==len(B)+len(C)-len(H)
        return K

    def universe(self,c):
        return {1<<i:1<<i for i in range(c*self.n) if self.legal>>(i%self.n)&1}

    def subs(self,c,stable):
        n=self.n
        ops=[lambda x,g=g:self.scal(g,x) for g in self.gens]
        if stable:ops.append(lambda x:x<<n&((1<<(n*c))-1))
        seen={()}
        current=[({},())]
        while current:
            nxt=[]
            for B,G in current:
                yield B,G
                Q=self.universe(c)
                for op in ops:Q=self.kernel(Q,op,B)
                ext=[x for p,x in Q.items() if p not in B]
                xs=[0]
                for x in ext:xs += [self.plus(x,y) for y in xs]
                for a in xs[1:]:
                    C=B.copy()
                    self.add(C,a)
                    assert len(C)==len(B)+1
                    key=self.key(C)
                    if key in seen:continue
                    seen.add(key)
                    radical=self.basis(op(x) for op in ops for x in C.values())
                    H=[x for x in C.values() if self.add(radical,x)]
                    nxt.append((C,tuple(H)))
            current=nxt

    def exact(self,c,tail=True,r=None):
        n=self.n
        N=(self.q-1)*c if tail else r+1
        B=self.universe(N)
        ext={p:x for p,x in self.universe(N+c).items() if p>=1<<(n*N)}
        def update(B,G):
            if tail:
                C=B|ext
                W=[1<<(n*c),*G]
                target={p<<(n*c):x<<(n*c) for p,x in B.items()}
                def mult(x,g):return self.poly(x,g)&((1<<((N+c)*n))-1)
                def clip(y):return y>>(c*n)
            else:
                C=B.copy()
                W=[1,*(g<<n for g in G)]
                target=B
                def mult(x,g):return self.poly(x,g)
                def clip(y):return y
            for g in W[1:]:C=self.kernel(C,lambda x:mult(x,g),target)
            out=self.basis(clip(mult(x,g)) for g in W for x in C.values())
            assert all(not self.rem(B,x) for x in out.values())
            return out
        tests=[G for _,G in self.subs(c,tail)]
        while True:
            old=len(B)
            for G in tests:
                U=update(B,G)
                if len(U)<len(B):
                    B=U
                    if not tail and self.rem(B,1):return False,len(tests)
            if len(B)==old:break
        if not tail:return True,len(tests)
        b=min((i for i in range(N) if any(y>>n*i&1 for y in B.values())),default=N)
        d=min((i for i in range(N) if not self.rem(B,1<<(n*i))),default=N)
        mixed=sum(any(self.rem(B,y&(self.mask<<(n*i))) for y in B.values()) for i in range(N))
        return (len(B),b,d,mixed),len(tests),self.key(B)

def simple(p,q=0,o=4):
    """Z4[x]/(x^p-q, o*x). For q=2 and o=2, p>=2."""
    M=[[0]*p for _ in range(p)]
    for i in range(p):
        for j in range(p):
            if i+j<p:M[i][j]=1<<(2*(i+j))
            else:M[i][j]=(q<<(2*(i+j-p))) if o==4 or i+j==p else 0
    return Ring('simple'+str((p,q,o)),M,[4]+[o]*(p-1),[2]+([4] if p>1 else []))

def quad(orders,a,b,c):
    M=[[1,4,16],[4,a,b],[16,b,c]]
    return Ring('quad'+str((orders,a,b,c)),M,[4,*orders],[2,4,16])

def test(A,c,poly):
    T=monotonic()
    (dim,b,d,mixed),cnt,B=A.exact(c)
    row=[A.name,c,cnt,(dim,b,d,mixed)]
    if b!=d or mixed:row.append(B)
    if poly:
        u=2*c-1+d
        row+=['poly',A.exact(c,False,u-1),A.exact(c,False,u)]
    assert b==d and not mixed
    if poly:assert not row[-2][0] and row[-1][0]
    if A.name.startswith('cubic'):return cnt
    print(*row,flush=True)

if __name__=='__main__':
    mode='small'
    if mode=='small':
        for c in (1,2,3):
            for A in [simple(1),simple(2),simple(2,2),simple(3,2,2),simple(3),simple(3,2),quad((2,2),2,0,2),quad((2,2),0,2,0),quad((4,2),0,8,0),quad((4,4),8,0,32)]:
                if A.legal.bit_count()*c<=16:test(A,c,A.legal.bit_count()*c<=10)
```

```text
simple(1, 0, 4) 1 3 (1, 1, 1, 0) poly (False, 3) (True, 3)
simple(2, 0, 4) 1 7 (4, 2, 2, 0) poly (False, 7) (True, 7)
simple(2, 2, 4) 1 5 (9, 2, 2, 0) poly (False, 5) (True, 5)
simple(3, 2, 2) 1 5 (9, 2, 2, 0) poly (False, 5) (True, 5)
simple(3, 0, 4) 1 13 (13, 2, 2, 0) poly (False, 13) (True, 13)
simple(3, 2, 4) 1 7 (26, 2, 2, 0) poly (False, 7) (True, 7)
quad((2, 2), 2, 0, 2) 1 7 (4, 2, 2, 0) poly (False, 7) (True, 7)
quad((2, 2), 0, 2, 0) 1 7 (4, 2, 2, 0) poly (False, 7) (True, 7)
quad((4, 2), 0, 8, 0) 1 20 (6, 2, 2, 0) poly (False, 20) (True, 20)
quad((4, 4), 8, 0, 32) 1 27 (7, 2, 2, 0) poly (False, 27) (True, 27)
simple(1, 0, 4) 2 7 (2, 2, 2, 0) poly (False, 15) (True, 15)
simple(2, 0, 4) 2 47 (8, 4, 4, 0) poly (False, 159) (True, 159)
simple(2, 2, 4) 2 23 (17, 4, 4, 0) poly (False, 83) (True, 83)
simple(3, 2, 2) 2 23 (17, 4, 4, 0) poly (False, 83) (True, 83)
simple(3, 0, 4) 2 207 (22, 5, 5, 0)
simple(3, 2, 4) 2 59 (49, 5, 5, 0)
quad((2, 2), 2, 0, 2) 2 43 (8, 4, 4, 0) poly (False, 159) (True, 159)
quad((2, 2), 0, 2, 0) 2 47 (8, 4, 4, 0) poly (False, 159) (True, 159)
quad((4, 2), 0, 8, 0) 2 311 (12, 4, 4, 0) poly (False, 4025) (True, 4025)
quad((4, 4), 8, 0, 32) 2 761 (14, 4, 4, 0)
simple(1, 0, 4) 3 13 (3, 3, 3, 0) poly (False, 129) (True, 129)
simple(2, 0, 4) 3 207 (12, 6, 6, 0)
simple(2, 2, 4) 3 87 (26, 6, 6, 0)
simple(3, 2, 2) 3 87 (26, 6, 6, 0)
quad((2, 2), 2, 0, 2) 3 199 (12, 6, 6, 0)
quad((2, 2), 0, 2, 0) 3 207 (12, 6, 6, 0)
quad((4, 2), 0, 8, 0) 3 3134 (18, 6, 6, 0)
```

</details>

<a id="coefficient-at-request"></a>
## 16　要求ごとに合計できる係数

### 16.1　全方向と同時発行の間（第 13 回、追加の検算前）

[紙上証明済み・査読通過] **残す観測。** §15.22 の三方向は、どの一つの方向を次に使えるかに対しては
$s^{2c}$ を要求する。その一方、どの対の係数を加えても
$s^c(\mathfrak m R+s^c R)$ が得られるので、$s^{2c}$ の位置では全ての応答を同時に作れる。
全ての方向に同じ列を使う保証を先に取り、その後で $c$ を足したのが (15.25) の損失である。
**次に読む値の方向を選ぶ前に、既に使える係数**を直接測る。

[紙上証明済み・査読通過] $Z=Z(W)$ は (15.24) で作る。$k$ は §15.2 の任意の環。
$L_I$ は $R^D\subseteq L_I\subseteq s^{-c}R^D$ の全てを動く。
このような $L_I$ は、多項式部分との共通部分を取って $W_I$ とすれば $L_I=RW_I$ である。
$$
         B_e=\sum_{I\ni e}(Z:L_I),\qquad
         \gamma_D(k,c)=\sup_{n,(L_I),e}
                           \min\{j\ge0:s^j\in B_e\}.                      \tag{16.1}
$$
$E_D\le\gamma_D\le E_D+c$。一成分のとき $Z$ は常に $J$ を含み、
$L=s^{-c}R$ と $J$ の計算に使った試験で $\gamma_1=c+d$ である。
$D$ を増やす効果が残るのはどこか。

[紙上証明済み・査読通過] **切り戻し。** $r=\gamma_D+c-1,\ Y=t^r Z$ なら
$t^{c-1}R^D\subseteq Y$ なので、$sR$ は全ての $(Y:L_I)$ に入る。
$X=Y\cap k[t]^D$ の元を表示し、係数の負次数を切れば、
(15.25) と同様に $c-1$ 次以下の補正だけが残る。
ここで各座標の補正は $t^r B_e$ に入る。
定数列に掛ける係数を各辺に分け、各係数をさらに多項式部分で切る。
捨てた負次数は和が零なので、元の補正がちょうど出る。従って
$$
                         F_D(k,c)\le c-1+\gamma_D(k,c).                     \tag{16.2}
$$
今回の証明は一手ごとの最小半径を使っていない。

[開予想] **対立予想。** $D\ge2,\ h\ge2$ で同じ $B_e$ を比較する。
第三説は制限を一層だけ外したまま一日以上損をするかを調べるため、反証が出ればその大きさも測る。

| 説 | 全ての $n$ の $\gamma_D$ | $h=4,c=1$ | $h=4,c=2$ | $h=7,c=5$ | $h=16,c=3$ |
| --- | --- | --- | --- | --- | --- |
| 全桁を使い切る | $hc$ | 4 | 8 | 35 | 48 |
| 最終層を分ける | $2c+d(k^-,c)$ | 3 | 7 | 28 | 24 |
| 方向の選択で最後の層も残る | $\min(hc,2c+d(k,c))$ | 4 | 8 | $10+d(k,5)$ 以下 | 25 |

[開予想] 数字は整数の二進の剰余を用いた。第三説の $h=4,c=1$ は
(15.7) の $F_1=3$ を使う。$h=7,c=5$ は第二説と第一説を区別する。
有限の環では要求数を無制限にした検査も行う。先の三辺を含む
$\mathfrak m^2=0$ で $2c$ を超えるか、幅一で $D$ と桁を同時に変えて半径と係数の間に差が出るか、
幅二で異なる次数を結ぶ列が差を作るかを測る。
未使用の入力として幅 4、法 $2^9$、三成分以上での全く異なる向きの組、
および非主イデアル環での合流も調べる。第二説から一日でもはみ出れば、
(16.2) での損か半径の予想自体の反証かを従来の多項式の消去で判別する。


### 16.2　一軸を外しても何が残るか（検算前）

[開予想] **経路の合流を戻す。** [§13.2](evidence/G-144-cycles-07-12.md#local-response) の一般の
有限生成可換 $k$ 代数 $S$ に戻り、生成元の積の長さで測る。長さ零の入力は $k$ の像とする。
全要求数で共通に保証できる半径を $F_D(S/S_0,c)$ と書く。
有限個の生成元を固定しても日ごとに区別できる内訳が増える場合に、次の三つを区別する。

1. **長さの上限だけで足りる。** $k$ が Artin 環なら常に有限。
2. **増え方で決まる。** $k$ が Artin 局所環で剰余体が無限のときは、
   $S$ の Krull 次元が 1 以下ならば有限、2 以上なら無限。
   $k$ が有限なら全ての $S$ で有限。
3. **独立な最初の移動で決まる。** 剰余体が無限のとき、
   剰余体上でも一次で区別できる移動が二つあれば無限。

[開予想] $\mathbb Q[x,y]$ は第一説、$\mathbb Q[x,y]/(xy)$ や
$\mathbb Q[x,y]/(xy-1)$ は第三説と第二説で異なる。
二変数を残したまま $\mathbb F_q$ で有限の側に替わるなら、一成分、幅一の同じ上限は
射影直線の $q+1$ 個の向きを合わせた $q+1$ か、二つの向きを同時に使う要求も課した
$q+2$ か、全係数の消去で区別する。逆元の項がある場合は、片端だけを見る方法と
両方の端に同じ補正を使う方法を比較する。

[開予想] **履歴ごとの比較。** 先を知らない選択と知っている選択について、別々に最大値を取る方法に加え、
[n1029 (19)](../../docs/note/n1029_locality_of_irreversible_change.md) と同じく、
一つの戦略が**各履歴で個別の最適値から何日まで遅れるか**を調べる。
$x=y_1+y_2$ と分ける要求を通常の要求と同様に許し、別の要求でも同じ試験幅を課す。
先に二者の最大を取って引けば §15.17 の例で試験の幅だけ引ける。
各履歴で先に引いてもその分が消えるか、元の半径が全て残るか。
二つの成分の積を読み取る翌日の訂正を同じ履歴に含め、
全履歴で一つの戦略を使う場合と個々の履歴で別々に決めてよい場合を比較する。

<a id="gamma"></a>
### 16.3　どの要求にも合う係数が何日目に得られるか

[開予想] **候補 A の式。** 体では $\gamma_D=c$。一成分では (16.1) の通り。
全ての可換 Artin 局所環で $b=d$ と予想する。さらに
$$
    \boxed{\displaystyle
       \gamma_D(k,c)=c+\gamma_1(k/\operatorname{Ann}_k\mathfrak m,c)
       \qquad(D\ge2,\ \mathfrak m\ne0).
    }                                                                       \tag{16.3}
$$
これで (15.21)、(15.22)、(16.2) が上下から一致する。
つまり $F_D=c-1+\gamma_D$ であり、多成分で増えるのは最終層より下の一成分の値に
試験幅をもう一度足した分までである。
(16.3) の右辺は、成分数も要求数も候補数も入力しない (15.19) から求める。
一般の $k$ での開いた箇所は $b=d$ と (16.3) の上限である。

[紙上証明済み・査読通過] **無条件の両側。** $D\ge2,\ h\ge2$ なら
$$
                 2c+b(k^-,c)\le\gamma_D(k,c)\le hc.                        \tag{16.4}
$$
左は (15.22)、(16.2)。右は §15.8 の共通の $T$ に $s^{(h-1)c}$ を掛けたものが
(15.24) の全更新で固定されることによる。各要求で
$T=\sum_I s^{r_I+c-d_I}A L_I$、しかもある $I$ で $r_I=0$。
この $I$ の係数だけで $s^{hc}$ が使える。右は体も含めて成立する。
全ての試験を $s^{-c}R^D$ とすれば初めの商だけでも $s^cR$ が必要なので体の値が従う。
$h=2,3$ では $k^-$ が体または二層で左右が等しい。

[紙上証明済み・査読通過] **一日の幅。** $c=1$ なら $\gamma_D=F_D$ である。
実際、(15.10) の解から各次数の係数への射影の直和を取れば、
$W_I=V+tU_I$ なので (15.2) により再び解である。
$X$ をこの解とし上限を $r$ とすれば $s^r RX\subseteq Z$。
定数の標準基底を作るのに、各要求で乗数の定数項だけを取ってもよい。
このとき定数項と $W_I$ の積が $X$ に入る。従って $s^r\in B_e$。
逆は (16.2)。特に一列のイデアルの場合、(15.7) は任意の成分数で (16.3) を与える。
一成分の $b=d$ も、幅一の $L$ は次数について斉次で (15.19) が斉次性を保つことから従う。
$\mathbb Z/16$ の幅一で (16.1) の値は 3 であり、§16.1 の第一説と第三説の 4 は破れる。
§15.18 の第三説の式を幅一まで延ばすと、同じ環、三成分で
$2+F_1(\mathbb Z/4,1)=4$ と出て (15.7) に反する。こうして「成分ごとに層が外れる」
という説明は一般には使えない。ただし同節で既解決の場合を除いた比較、特に幅二以上の
三成分で第三説が予測した上限の等号までは、これで退けられない。

[紙上証明済み・査読通過] **幅二以上の検査を有限にする。** 環が有限なら、ラベルにできる $L$ は有限個である。
各要求が持つラベル集合はどの $D$ 個以下を取っても共通のラベルを持つ。
逆に、この交わり方を持つ集合族があれば、足りないときは同じ集合を複写し、
各 $D$ 元組に共通ラベルを一つ選ぶ。実際に使うラベルが減る側なので、
同じ試験での失敗は保たれる。

[紙上証明済み・査読通過] $s^g$ の保証を調べるとき、$Z$ は $s^{g+1}$、乗数は $s^{g+1+c}$ で切る。
候補の $Z$ は常に $s^gR^D$ を含むものとし、一度でも失えば失敗である。
商は乗数を切った以上の部分で変わらない。各更新結果が切断上で $s^gR^D$ を含めば、
全体でも含む。誤差を $s$ の冪倍で順に上げて $s^{g+c}R^D$ まで進めれば、
そこからは各更新結果に入っているからである。
$B_e$ の検査は乗数の全切断で行う。

[紙上証明済み・査読通過] $Z=R^D$ からの真の縮小を、選んだラベル集合が常に上の交わり方を保つように調べる。
縮小を起こす集合を、同じ $Z$ で縮小を起こす極大のものに広げてよい。
実際、失敗する元の入力があれば、広げた部分だけを使っても元の要求を引き続き選べる。
縮小の余地がなくなるまで元の要求を使うと、元の最大解に入るから、
遅くともその時点で失敗する。極大の集合は $Z/(\mathfrak m,s)Z$ のある超平面に
$(Z:L)L$ の像が入るラベル全部で得られる。中山の補題による。
各所で最後の一要求として $s^g\notin B_e$ となるラベル集合も探す。
既出の $D-1$ 個以下の集合の各交わりからラベルを一つずつ選べば全ての可能性を覆う。
このときの失敗も、実際に共通ラベルを各組に割り当てた入力で起きる。
従って探索が終われば、要求数には上限を置かずに判定したことになる。

[有限計算で支持された予想] **結果。** 二元体上で 10 条件に対し、各予測値とその一つ下を比較した。
例として一列の四層、幅一、二成分では 83 ラベル、上限の検査で 472 状態。
双対数環、幅二、二成分では 159 ラベル、505 状態。
前者で 3、後者で 4 が最小である。$E_2$ も幅一の二つの環について全要求数で比較した。
整数の剰余ではさらに (15.10) と (16.1) を同じ入力で検査した。
次表では全て (15.22) の下限が出るが、全要求での上限までは得ていない。

| $(D,h,c)$、法 $2^h$ | この入力の (15.24) の指数 | この入力の (16.1) の指数 | 多項式に戻した最小半径 |
| --- | --- | --- | --- |
| $(2,4,2)$ | 5 | 7 | 8 |
| $(3,7,5)$ | 23 | 28 | 32 |
| $(2,16,3)$ | 21 | 24 | 26 |
| $(3,9,4)$ | 21 | 25 | 28 |

[有限計算で支持された予想] 幅 4、法 $2^9$ の行は §15.15 の法 $2^8$ の $b=d=17$ からの予測である。
別に、向きと位置を変えた 137 組では全て上限を満たしたが、無作為に振るだけでは一例も
表の厳しい入力に届かない。重なる組で同じ制限を繰り返す構造が、大きな下限を探す手掛かりになった。


<details>
<summary>要求数を動かす反証側からの全検査</summary>

[有限計算で支持された予想] Dcg は (16.1)、DcE は (15.24) のみの検査。fails は指定した上限で失敗を強制できるかを示す。

```python
"""Independent finite tests over binary algebras. Python 3.10+, standard library only."""
from itertools import product
from time import monotonic
from functools import cache
from sys import argv

def ones(x):
    while x:
        bit=x&-x
        yield bit.bit_length()-1
        x-=bit

def rem(B,x):
    y=0
    while x:
        p=x.bit_length()-1
        if p in B:x ^= B[p]
        else:
            y|=1<<p
            x^=1<<p
    return y

def add(B,x):
    x=rem(B,x)
    if not x:return False
    p=x.bit_length()-1
    for i,y in B.items():
        if y>>p&1:B[i]^=x
    B[p]=x
    return True

def basis(xs):
    B={}
    for x in xs:add(B,x)
    return B

def restrict(B,fn):
    """Vectors of B with fn(x)=0, by binary elimination."""
    hist={}
    K={}
    for x in B.values():
        y=fn(x)
        while y:
            p=y.bit_length()-1
            if p in hist:
                h,k=hist[p]
                x^=h
                y^=k
            else:
                hist[p]=x,y
                break
        else:add(K,x)
    return K

def meet(A,B):
    return restrict(A,lambda x:rem(B,x))

def unpack(B):
    xs=[0]
    for b in B.values():xs += [x^b for x in xs]
    return xs

class Ring:
    def __init__(self,name,M,gens):
        self.name=name
        self.n=n=len(M)
        self.mask=(1<<n)-1
        self.M=M
        self.gens=gens
        @cache
        def mul(x,y):
            z=0
            for i in ones(x):
                for j in ones(y):z^=M[i][j]
            return z
        self.mul=mul
        self.q=1
        S={1<<i for i in range(1,n)}
        while S:
            S={mul(x,g) for x in S for g in gens}-{0}
            self.q+=1
            assert self.q<=n
        for x,y,z in product([1<<i for i in range(n)],repeat=3):
            assert mul(x,y)==mul(y,x) and mul(x,mul(y,z))==mul(mul(x,y),z)
        @cache
        def scal(x,y):
            if not x or not y:return 0
            if x==1:return y
            z=0
            while y:
                shift=((y&-y).bit_length()-1)//n*n
                z ^= mul(x,(y>>shift)&self.mask)<<shift
                y &= ~(self.mask<<shift)
            return z
        self.scal=scal
        def poly(x,y):
            z=0
            while y:
                shift=((y&-y).bit_length()-1)//n*n
                z^=scal((y>>shift)&self.mask,x)<<shift
                y &= ~(self.mask<<shift)
            return z
        self.poly=poly

    def subs(self,c,stable):
        """All submodules of k^c, optionally s-stable, via simple extensions."""
        n=self.n
        ops=[lambda x,g=g:self.scal(g,x) for g in self.gens]
        if stable:ops.append(lambda x:x<<(n*stable)&((1<<(n*c))-1))
        seen={()}
        current=[({},())]
        while current:
            nxt=[]
            for B,G in current:
                yield B,G
                Q={i:1<<i for i in range(n*c) if i not in B}
                for op in ops:
                    Q=restrict(Q,lambda x:rem(B,op(x)))
                for a in unpack(Q)[1:]:
                    C=B.copy()
                    add(C,a)
                    key=tuple(sorted(C.values()))
                    if key in seen:continue
                    seen.add(key)
                    radical=basis(op(x) for op in ops for x in C.values())
                    H=[x for x in C.values() if add(radical,x)]
                    nxt.append((C,tuple(H)))
            current=nxt

def monomial(*bounds):
    """Monomial algebra from maximal allowed exponent tuples."""
    E=sorted(set().union(*(set(product(*(range(t+1) for t in b))) for b in bounds)),key=lambda x:(sum(x),x))
    words={e:1<<i for i,e in enumerate(E)}
    M=[[words.get(tuple(a+b for a,b in zip(x,y)),0) for x in E] for y in E]
    return Ring('mono'+str(bounds),M,[words[e] for e in E if sum(e)==1])

def cubic(u,v,p):
    """m^3=0; u linear generators, v independent socle directions."""
    n=1+u+v
    M=[[0]*n for _ in range(n)]
    for i in range(n):M[i][0]=M[0][i]=1<<i
    it=iter(p)
    for i in range(1,1+u):
        for j in range(i,1+u):
            M[i][j]=M[j][i]=next(it)<<(1+u)
    return Ring('cubic'+str((u,v,p)),M,[1<<i for i in range(1,n)])

def glued(p,q):
    """x^p=y^q, xy=0."""
    n=p+q
    M=[[0]*n for _ in range(n)]
    for i in range(n):M[i][0]=M[0][i]=1<<i
    for i in range(1,p+1):
        for j in range(1,p-i+1):M[i][j]=1<<(i+j)
    for i in range(1,q):
        for j in range(1,q-i+1):M[p+i][p+j]=1<<(p+i+j if i+j<q else p)
    return Ring('glued'+str((p,q)),M,[2,1<<(p+1)])

from itertools import combinations
from math import comb

class Adversary:
    """Search obstructions for all n simultaneously, also check coefficient sums at each state.
    Q_i(X)=(X:W_i)W_i. Each vertex has a group of labels entering its edges.
    Groups are D-wise intersecting. Conversely for any such family choose each
    edge's label from the intersection (duplicate groups if fewer than D).
    It suffices to find a finite sequence of D-wise-intersecting groups where
    iterating X <- sum_{i in group} Q_i(X) drops a required vector or fails a coefficient test. Existence
    then follows by monotonicity, and any obstruction gives such a sequence
    by repeated cycling to the maximum fixed point in finite length.
    Each strict descent can be enlarged to a maximal group still proper.
    Such a group is cut out by a nonzero functional on X/(m,s)X. Supersets of
    the original groups still intersect, so one can repeat the argument at
    the new X until a test fails. This gives finite exhaustive search.
    """
    def __init__(self,A,D,c,r):
        self.A=A
        self.D=D
        self.c=c
        self.r=r
        n=A.n
        self.vectors=[1<<(n*i) for i in range(D)]
        self.labels=[tuple([v<<(D*n*c) for v in self.vectors]+list(G)) for _,G in A.subs(c*D,D)]
        self.vectors=[v<<(D*n*r) for v in self.vectors]
        self.start=tuple(1<<i for i in range(n*D*(r+1)))
        self.count=0
        self.memo={};self.fail={};self.cols={}
        self.candidates=0
        self.depth=0
        self.ops=0
        self.labelcount=len(self.labels)
        self.all=(1<<self.labelcount)-1

    def product(self,x,w):
        A=self.A
        D=self.D
        z=0
        while x:
            j=((x&-x).bit_length()-1)//A.n*A.n
            z ^= A.scal(x>>j&A.mask,w)<<(D*j)
            x &= ~(A.mask<<j)
        return z

    def output(self,X):
        A=self.A
        n=A.n
        D=self.D
        hi=(1<<(n*D*(self.r+1)))-1
        B=basis(v<<(D*n*self.c) for v in X)
        C={i:1<<i for i in range(n*(self.r+self.c+1))}
        constant=self.labels[0][:D]
        for w in constant:
            C=restrict(C,lambda x:rem(B,self.product(x,w)&((1<<(n*D*(self.r+self.c+1)))-1)))
        for W in self.labels:
            S=C
            for w in W[self.D:]:
                S=restrict(S,lambda x:rem(B,self.product(x,w)&((1<<(n*D*(self.r+self.c+1)))-1)))
            U=basis((self.product(x,w)>>(D*n*self.c))&hi for x in S.values() for w in W)
            yield tuple(U.values()),S

    @cache
    def candidates_at(self,X):
        A=self.A
        D=self.D
        sub,J=zip(*self.output(X))
        self.cols[X]=J
        self.fail[X]=sum(1<<i for i,b in enumerate(J) if rem(b,1<<(self.r*A.n)))
        self.ops+=len(sub)
        # Pass to X/mX to enumerate the maximal possible groups.
        M=basis(A.scal(g,x) for g in A.gens for x in X)
        for x in X:add(M,(x<<(D*A.n))&((1<<(D*A.n*(1+self.r)))-1))
        B=basis(rem(M,x) for x in X)
        keys=tuple(B)
        coords=lambda v:sum((v>>j&1)<<i for i,j in enumerate(keys))
        dual={i:1<<i for i in range(len(B))}
        groups={}
        for i,U in enumerate(sub):
            Q=basis(coords(rem(M,u)) for u in U)
            if len(Q)==len(B):continue
            ann=restrict(dual,lambda f:sum(((f&q).bit_count()&1)<<j for j,q in enumerate(Q.values())))
            for f in unpack(ann)[1:]:groups[f]=groups.get(f,0)|(1<<i)
        maximal=[]
        for g in sorted(set(groups.values()),key=int.bit_count,reverse=True):
            if any(g&h==g for h in maximal):continue
            maximal.append(g)
        out=[]
        for g in maximal:
            Y=tuple(sorted(basis(y for i in ones(g) for y in sub[i]).values()))
            assert len(Y)<len(X)
            out.append((g,Y))
        self.candidates+=len(out)
        return sorted(out,key=lambda z:len(z[1]))

    def obstruction(self,X=None,H=()):
        D=self.D
        if X is None:X=self.start
        if any(rem(basis(X),v) for v in self.vectors):return H
        self.depth=max(self.depth,len(H))
        requirements=[self.all]
        for m in range(min(D-1,len(H)),0,-1):
            for group in combinations(H,m):
                I=self.all
                for g in group:I &= g
                assert I
                if I not in requirements:requirements.append(I)
        key=(X,tuple(sorted(set(H))))
        if key in self.memo:return None
        self.count+=1
        opts=self.candidates_at(X)
        req=sorted(set(t & self.fail[X] for t in requirements),key=int.bit_count)
        if self.gamma and req[0]:
            def choose(level,B,mask):
                if level==len(req):return mask
                if mask&req[level]:return choose(level+1,B,mask)
                for j in ones(req[level]):
                    C=B.copy()
                    for z in self.cols[X][j].values():add(C,z)
                    if rem(C,1<<(self.r*self.A.n)):
                        z=choose(level+1,C,mask|(1<<j))
                        if z:return z
                return 0
            z=choose(0,{},0)
            if z:return H+(z,)
        for g,Y in opts:
            if any(not g&i for i in requirements):continue
            yes=self.obstruction(Y,H+(g,))
            if yes:return yes
        self.memo[key]=True
        return None


def check(A,D,c,q,gamma=True):
    adv=Adversary(A,D,c,q)
    adv.gamma=gamma
    H=adv.obstruction()
    print(A.name,('Dcg' if gamma else 'DcE'),(D,c,q),'labels',adv.labelcount,'fails',bool(H),'states',adv.count,'depth',adv.depth,'candidates',adv.candidates,'outputs',adv.ops,flush=True)
    adv.candidates_at.cache_clear()
    return bool(H)

for h,D,c,q in [(1,2,2,2),(2,2,1,2),(3,2,1,3),(4,2,1,3),(2,3,1,2),(2,2,2,4),(5,2,1,4)]:
    for d in [q-1,q]:
        assert check(monomial((h-1,)),D,c,d)==(d<q)
for A in [monomial((1,0),(0,1)),monomial((1,1)),glued(2,2)]:
    q=(2 if A.n==3 else 3)
    for d in [q-1,q]:assert check(A,2,1,d)==(d<q)

for A,q in [(monomial((1,)),1),(monomial((1,0),(0,1)),2)]:
    for d in [q-1,q]:assert check(A,2,1,d,False)==(d<q)
```

```text
mono((0,),) Dcg (2, 2, 1) labels 15 fails True states 1 depth 0 candidates 3 outputs 15
mono((0,),) Dcg (2, 2, 2) labels 15 fails False states 10 depth 2 candidates 18 outputs 150
mono((1,),) Dcg (2, 1, 1) labels 15 fails True states 3 depth 2 candidates 9 outputs 45
mono((1,),) Dcg (2, 1, 2) labels 15 fails False states 13 depth 2 candidates 21 outputs 165
mono((2,),) Dcg (2, 1, 2) labels 37 fails True states 6 depth 5 candidates 17 outputs 222
mono((2,),) Dcg (2, 1, 3) labels 37 fails False states 70 depth 5 candidates 63 outputs 1110
mono((3,),) Dcg (2, 1, 2) labels 83 fails True states 7 depth 6 candidates 21 outputs 581
mono((3,),) Dcg (2, 1, 3) labels 83 fails False states 472 depth 7 candidates 171 outputs 6308
mono((1,),) Dcg (3, 1, 1) labels 129 fails True states 4 depth 3 candidates 28 outputs 516
mono((1,),) Dcg (3, 1, 2) labels 129 fails False states 708 depth 4 candidates 350 outputs 14706
mono((1,),) Dcg (2, 2, 3) labels 159 fails True states 5 depth 4 candidates 19 outputs 795
mono((1,),) Dcg (2, 2, 4) labels 159 fails False states 505 depth 6 candidates 234 outputs 13356
mono((4,),) Dcg (2, 1, 3) labels 177 fails True states 81 depth 11 candidates 96 outputs 6018
mono((4,),) Dcg (2, 1, 4) labels 177 fails False states 6460 depth 12 candidates 480 outputs 35400
mono((1, 0), (0, 1)) Dcg (2, 1, 1) labels 101 fails True states 3 depth 2 candidates 13 outputs 303
mono((1, 0), (0, 1)) Dcg (2, 1, 2) labels 101 fails False states 133 depth 5 candidates 108 outputs 4141
mono((1, 1),) Dcg (2, 1, 2) labels 159 fails True states 7 depth 6 candidates 41 outputs 1113
mono((1, 1),) Dcg (2, 1, 3) labels 159 fails False states 13093 depth 8 candidates 444 outputs 22419
glued(2, 2) Dcg (2, 1, 2) labels 159 fails True states 7 depth 6 candidates 41 outputs 1113
glued(2, 2) Dcg (2, 1, 3) labels 159 fails False states 13153 depth 8 candidates 486 outputs 24327
mono((1,),) DcE (2, 1, 0) labels 15 fails True states 1 depth 0 candidates 3 outputs 15
mono((1,),) DcE (2, 1, 1) labels 15 fails False states 13 depth 2 candidates 21 outputs 165
mono((1, 0), (0, 1)) DcE (2, 1, 1) labels 101 fails True states 6 depth 4 candidates 21 outputs 606
mono((1, 0), (0, 1)) DcE (2, 1, 2) labels 101 fails False states 133 depth 5 candidates 108 outputs 4141
```

</details>

<details>
<summary>同じ列で級数の二つの指数と多項式の最小半径を比べる</summary>

[有限計算で支持された予想] (15.17) の検査とは独立に、値の空間を §17 の一桁ずつの手順で縮める。tail では負の位置からの寄与も入れ、$s^m$ で切った位置を逆順に保持する。切断より小さい指数で止まった例だけを使う。

```python
# Equal labels within one test set share one group. A vector uses key D*i+d.
from itertools import combinations
from struct import pack,unpack
from random import Random

MOD=65536
def plus(v,a,w):
    if a%MOD:
        for j,x in w.items():
            b=(v.get(j,0)+a*x)%MOD
            if b:v[j]=b
            else:v.pop(j,None)
def scale(v,a):
    y={}
    plus(y,a,v)
    return y
def restrict(columns,a,j,mask):
    # Each z is [f, (UB_i f)_i]. Cut by one congruence.
    p=[z[a+1].get(j,0)&mask for z in columns]
    if not any(p):return
    i=min((i for i,v in enumerate(p) if v),key=lambda i:p[i]&-p[i])
    v=p[i]&-p[i]
    inv=pow(p[i]//v,-1,MOD)
    for k,b in enumerate(p):
        if k!=i and b:
            for x,y in zip(columns[k],columns[i]):plus(x,-(b//v)*inv,y)
    columns[i]=[scale(z,(mask+1)//v) for z in columns[i]]
    columns[:]=[z for z in columns if z[0]]
def start(B,m):
    C=[[{i:1}]+[{j+D*i:x for j,x in b.items() if j+D*i>=0} for b in B] for i in range(-c if tail else 0,m)]
    for a,b in enumerate(B):
        for j in range(D*m,D*(m+c)):restrict(C,a,j,MOD-1)
    return C
def missing(I,C,alpha):
    target=sum(1<<i for i,a in enumerate(alpha) if a<H)
    piv={}
    for u in I:
        for z in C[u]:
            for a,x in enumerate(z[1:]):
                b=sum(((t>>alpha[i])&1)<<i for i,t in x.items())
                while b:
                    i=b.bit_length()-1
                    if i not in piv:
                        piv[i]=b,(u,a,z)
                        target^=1<<i
                        if not target:return 0,[src for _,src in piv.values()]
                        break
                    b^=piv[i][0]
    h=target&-target
    for i,(v,_) in sorted(piv.items()):
        if (h&v).bit_count()%2:h|=1<<i
    return h,None
def build(r,W,groups):
    N=D*(r+1)
    C=[start(w,r+1) for w in W]
    U=[{i:1} for i in range(N)]
    alpha=[0]*N
    for it in range(H*N+1):
        all_basis=[]
        for I in groups:
            h,B=missing(I,C,alpha)
            if h:break
            all_basis.append(B)
        if not h:return (U,alpha,C),it
        S=[i for i in range(N) if h>>i&1]
        j=max(S,key=lambda i:alpha[i])
        J=[(i,1<<(alpha[j]-alpha[i])) for i in S if i!=j]
        def change(x):
            a=(x.get(j,0)+sum(v*x.get(i,0) for i,v in J))%MOD
            if a:x[j]=a
            else:x.pop(j,None)
        for i,v in J:plus(U[j],v,U[i])
        alpha[j]+=1
        mask=(1<<alpha[j])-1
        if not tail and any(U[j].get(i,0)&mask for i in range(D)):return None,it+1
        for w,P in zip(W,C):
            for z in P:
                for v in z[1:]:change(v)
            for a in range(len(w)):restrict(P,a,j,mask)
    raise AssertionError



class Frame:
    def __init__(self):
        self.B={}
        self.C={}
    def push(self,v,c=None):
        v=v.copy()
        c=c.copy() if c else {}
        while v:
            i=max(v);x=v[i];w=self.B.get(i)
            if w and x%w[i]==0:
                a=-(x//w[i])
                plus(v,a,w);plus(c,a,self.C[i])
                continue
            d=x&-x
            a=pow(x//d,-1,MOD)
            v=scale(v,a);c=scale(c,a)
            u=self.C.get(i)
            self.B[i]=v;self.C[i]=c
            if d!=1:self.push(scale(v,MOD//d),scale(c,MOD//d))
            if w is None:return
            v=w.copy();c=u.copy()
    def read(self,v):
        v=v.copy()
        y={}
        while v:
            i=max(v);b=self.B.get(i)
            if not b or v[i]%b[i]:return None
            d=v[i]//b[i]
            plus(v,-d,b);plus(y,d,self.C[i])
        return y
    def length(self):
        return sum(H+1-v[i].bit_length() for i,v in self.B.items())



def profile(W,G,m):
    global tail
    tail=True
    (U,alpha,C),it=build(m-1,W,G)
    q=m-min([m]+[j//D for row,k in zip(U,alpha) for j,w in row.items() if w%(1<<k)])
    gs=[]
    for I in G:
        F=Frame()
        for i in I:
            for z in C[i]:F.push(z[0])
        gs.append(next((j for j in range(m) if F.read({m-1-j:1}) is not None),m))
    return q,max(gs)
def poly(W,G,r):
    global tail
    tail=False
    return build(r,W,G)[0] is not None
def setk(d,h,width):
    global D,H,c,MOD
    D,H,c,MOD=d,h,width,1<<h
def incidence(F,n):
    W=[];G=[[] for _ in range(n)]
    for I in combinations(range(n),D):
        w=tuple({i:1} for i in range(D))+F(I)
        if w not in W:W.append(w)
        j=W.index(w)
        for i in I:
            if j not in G[i]:G[i].append(j)
    return W,G
def star(weights,trans=lambda x:x):
    n=D+len(weights)
    def F(I):
        for i in range(1,D):
            if i not in I:return (trans({c*D+i:1}),)
        if 0 in I:return (trans({c*D+1:2}),)
        return tuple(trans({D*j:u for j,u in w}) for w in weights[max(I)-D])
    return incidence(F,n)
def one(W,G,r):
    q,g=profile(W,G,r)
    a=poly(W,G,r-1)
    b=poly(W,G,r)
    return q,g,a,b

def test(d,h,width,r):
    setk(d,h,width)
    vals=[((3,2),),((2,2),),((3,4),),((2,4),),((3,8),),((3,16),),((1,1),(3,2))] if h==16 else [((j,1<<i),) for j in range(c,0,-1) for i in range(1,min(h,5))]+[((i,1),(j,2)) for i,j in combinations(range(1,c+1),2)]
    vals+=[((i,1),) for i in (c,c-1) if i]
    W,G=star([(w,) for w in vals])
    data=one(W,G,r)
    assert data[1:]==(r-c+1,False,True)
    print(d,h,c,r,len(W),len(G),data,flush=True)
for arg in [(2,4,1,3),(2,4,2,8),(3,7,5,32),(2,16,3,26),(3,9,4,28)]:test(*arg)

def more():
    # Rotate individual coordinates, combine dates, keep the constants.
    rng=Random(202613)
    for D0,h,b,q,trials in [(2,4,1,3,60),(2,4,2,7,50),(3,4,3,11,10),
                           (3,7,5,28,2),(4,3,2,6,8),(3,9,4,25,3),(2,16,3,24,4)]:
        setk(D0,h,b)
        stats=[]
        def col():
            d={}
            for j in range(D,D*(c+1)):
                if not rng.randrange(3):
                    a=rng.randrange(h)
                    d[j]=(1<<a)*(1+2*rng.randrange(1<<(h-a-1)))
            return d or {rng.randrange(D,D*(c+1)):1}
        for z in range(trials):
            W,G=incidence(lambda I:tuple(col() for _ in range(1+rng.randrange(D))),D+1+z%2)
            a,g=profile(W,G,q+c)
            assert a<=g<=q and poly(W,G,q+c-1)
            stats.append(g)
        print(D,h,c,'mixed',len(stats),min(stats),max(stats))
more()
```

```text
2 4 1 3 6 6 (2, 3, False, True)
2 4 2 8 11 11 (5, 7, False, True)
3 7 5 32 35 35 (23, 28, False, True)
2 16 3 26 11 11 (21, 24, False, True)
3 9 4 28 27 27 (21, 25, False, True)
2 4 1 mixed 60 1 2
2 4 2 mixed 50 1 4
3 4 3 mixed 10 3 4
3 7 5 mixed 2 6 9
4 3 2 mixed 8 2 3
3 9 4 mixed 3 4 9
2 16 3 mixed 4 3 9
```

</details>

<a id="growth"></a>
### 16.4　いくつの移動を合流させても共通の上限がある場合

[紙上証明済み・査読通過] **(16.1) の対象を広げる。** $S$ を §16.2 の代数、$k$ を Artin 局所環とする。
$D,c\ge1$ に対して
$$
       F_D(S/S_0,c)<\infty
            \quad\Longleftrightarrow\quad
       |k|<\infty\ \ \text{または}\ \ \dim S\le1.                         \tag{16.5}
$$
ここで $S_0$ は $k$ の像であり、記号 $S/S_0$ は基礎環の指定だけを表す。
$S$ と生成系を固定し、要求数と全ての発行規則を動かす。
主張には §13.2 の任意の合流を含め、移動の逆が存在することも妨げない。
$k$ が直積なら因子ごとに零でない $S$ の成分でこの条件を見る。
一つの $S$ の有限個の生成系を入れ替えても判定は変わらない。

[紙上証明済み・査読通過] **係数が有限のとき。** $S_c^D$ が有限なので部分加群 $W$ とその集合は有限個。
要求ごとに入射する $W$ の集合だけを残せば (15.10) は同じである。
同じ集合を持つ要求を一つにすると、どの $D$ 要求以下にも共通の $W$ がある。
(15.10) の乗数は $S$ の中で取る。重なり合う $D+1$ 個の部分問題ごとに
[§13.10 の混合行列式](evidence/G-144-cycles-07-12.md#local-response)で合わせられる。
実際、一要求ずつ違うものを除いた $D+1$ 組の解の生成列を使うと、各要求で一組を使わずに生成でき、
残る組にはそれぞれその組から取った列に依存しない同じ行列式を掛けられる。
要求数についての帰納で有限上限が得られる。零次元でも、$S$ 自体が $k$ 上有限で
$S_m=S$ となる $m$ があるから、一期の局所可解性だけで十分である。

[紙上証明済み・査読通過] **二方向以上が独立に伸びるとき。** $k$ が無限なら剰余体 $\kappa$ が無限である。
$\dim S=l\ge2$ とする。極大イデアルで割り、さらに次元 $l$ の整域商 $S'$ を取る。
無限体上の線形 Noether 正規化で $S'$ を一次の $x_1,\ldots,x_l$ の生成する
多項式環 $P$ の上有限にできる。実際には最初の独立な二つだけ使う。
$P$ 線形写像 $\phi:S'\to P$ で $\phi(1)\ne0$ のものを取る。
商体上で 1 を含む基底を選び、座標を読んで有限個の生成元の分母を一斉に払えばよい。

[紙上証明済み・査読通過] 一成分では相異なる $\lambda\in\kappa$ に対し
$W_\lambda=\langle 1,x_1+\lambda x_2\rangle$ を使う。係数も列も元の環に持ち上げて使える。
半径 $r$ の解を $\phi$ まで送ると $P$ 上でも同じ列での分解が成り立つ。
必要なのは乗数と各列の積、および定数の像が全てこの空間に入ることだけである。
空間は非零であり、最高次数を $j$ とすれば、乗数の次数は $j-1$ 以下となる。
従って $j$ 次の斉次部分が全ての $x_1+\lambda x_2$ で割り切れる。
しかし $\phi(S_r)$ の像の係数空間は固定した有限次元であり、
その最大次数より多く異なる $\lambda$ を選べば矛盾する。

[紙上証明済み・査読通過] $D\ge2$ では §15.17 の構成で、全ての $b_i$ と $a$ の辺は定数だけ、
$b_i$ が欠けた辺は $t^c$ の代わりに $x_1$、葉には上記の $W_\lambda$ を使う。
$P$ まで移した解を $X$ とし、$H=\{f\in P:f\kappa^D\subseteq X\}$ と置く。
$a$ の表示から $y$ 射影が $H$、各 $b_i$ の表示からも第 $i$ 射影は $H$ に入る。
$H$ は $\phi(1)$ を含み、$X$ の座標すべてが $H$ に入る。
各葉で乗数の次数は $H$ の最高次数より真に小さいため、
$y$ 射影の最高次数について同じ矛盾を得る。$n$ に応じて新しい変数を足してはいない。


<a id="infinity"></a>
### 16.5　一次元での証明と、合流がある場合への同じ予想の適用

[紙上証明済み・査読通過] **長さの端の環。** $S$ の次元が 1 の場合を示す。
$S_{-1}=0$ とし、ある $x\in S_1$ と $m\ge0$ で
$$
          S_j/S_{j-1}\ \xrightarrow{\ x\ }\ S_{j+1}/S_j
                    \quad(j\ge m)                                        \tag{16.6}
$$
が同型になるとする。剰余体が無限ならこのような $x$ が取れる。
実際、随伴次数環 $G$ は標準次数付きで次元 1 である。
剰余で次元 1 の代数に Noether 正規化を施すと
$S_j$ の長さは $O(j+1)$ で、下からも正の一次で増える。
上からは剰余で一変数上有限となる生成列を 1 も含めて持ち上げる。
剰余の誤差は極大イデアル倍なので、冪零性まで繰り返せば $S$ も同じ列で有限となる。
元の各生成元の作用はその列の上で一変数の有限次数の行列で書ける。
下からは剰余での超越元の冪を使う。よって Hilbert 多項式の次元公式が使える。
$G$ の一次の元で次元 1 の極小素イデアルを全て避ければ、
これで割った次数環は零次元となり、高次数で (16.6) は全射、有限長の安定後に同型となる。

[紙上証明済み・査読通過] $S$ で $x$ を逆にし、$s=x^{-1}$ とする。$S$ 自体での $x$ の単射性は仮定しない。
$$
      A_0=\bigcup_{j\ge0}s^j S_j\ \subset S[1/x],\qquad
      A=\varprojlim_a A_0/s^a A_0 .
$$
$S_j$ はここでは像を表す。$A_0$ は $k[s]$ 上 $s^m S_m$ で生成される。
実際、(16.6) から $S_{j+1}=xS_j+S_j$。従って $A$ は $k[[s]]$ 上有限で、
$s$ は $A_0$ 上で正則なので完備化後も正則である。


[紙上証明済み・査読通過] $\rho:S\to A[1/s]$ を自然な写像とすると
$$
       S_j=\rho^{-1}(s^{-j}A)\quad(j\ge m),\qquad
       A[1/s]=\rho(S)+s^{1-m}A .                                          \tag{16.7}
$$
初めの式では、$A/sA$ が (16.6) の直極限に等しいことを使う。
具体的に $s^j f$ が $s A_0$ に入れば、分母を払い必要ならさらに $x$ の冪を掛けて
$x^a f\in S_{j+a-1}$ となる。逆も同様である。
従って真の次数が $m$ 以上なら先頭項が消えない。
次の式では $s^m S_m$ を使って展開し、各係数の $s^i$ の指数 $i\le-m$ の部分だけを戻す。

[紙上証明済み・査読通過] **同じ係数を使う。** (16.1) の $R$ を $A$ に替えて $\gamma_D(A,s,c)$ を定める。
$A^D\subseteq L_I\subseteq s^{-c}A^D$ は全てを許す。
有限性は次で示す。$L_I=A\rho(W_I)$ に適用し、$g=\gamma_D(A,s,c)$ とすれば
$$
                    F_D(S/S_0,c)\le m+c-1+g.                              \tag{16.8}
$$
右辺を $r$ とし $Y=s^{-r}Z$、$X=\rho^{-1}Y$ とする。
$Y$ は $s^{1-m-c}A^D$ を含む。従って $X$ は定数を含み $S_r^D$ に入る。
各 $W_I$ の列に掛かる係数を (16.7) で $S$ に戻す。ずれは $s^{1-m}A$ に入るので、
戻した係数と各列の積も $X$ にある。入力との差は $S_{m+c-1}^D$ に入る。
その各座標の像は $s^{-r}B_e$ にあるから、各辺の商の和で表示して再び $S$ に戻し、
今度は定数列に掛ける。この後の残りは像が $s^{1-m}A^D$ に入るため、
各座標をそのまま任意の試験の定数列に掛けてよい。
$\rho$ で消える変更の処理もこれに含まれる。これで (15.10) が成立する。


[紙上証明済み・査読通過] **長さの端が複数あっても同じ主張になる。**
$A$ が $s$ を保って有限個の $k_i[[s]]$ の直積になるなら、$k_i$ を各 Artin 局所環として
$g=\max_i\gamma_D(k_i,c)$。直積の各因子で独立に手続きを行え、下限は一因子だけを指定すればよい。
従って最初の移動をいくつ許しても、(16.3) の同じ式で (16.8) の上限が出る。
例えば $x=u+v$ として $uv=0$ または $uv=1$ を課した二方向の環では
$m=1$、$su$ の満たす式は $z(1-z)=0$ または $z(1-z)=s^2$ である。
$1,u$ を基底として $S$ が $k[x]$ 上自由であることから、これ以外に関係はない。
完備化すると二根が単元差で分離するので $A=k[[s]]\times k[[s]]$ となる。
前者は異方向を組にすると消え、後者では逆向きの移動を何度でも合成できる。

[紙上証明済み・査読通過] **一般の場合の有限上限。** $A$ は一次元の完備半局所 Noether 環で、
$s$ を逆にした環は Artin 環である。$A$ の被約化の正規化は有限個の離散付値環の積で、
被約化上有限である。ここでは一次元の完備被約局所環の正規化有限性を使った。
$A[1/s]$ の被約化は、被約化した $A$ の全商環に等しい。
実際、$s$ はどの極小素イデアルにも入らず、$s$ を逆にすれば体の有限直積になる。
正規化の有限生成列を $A[1/s]$ に持ち上げて添加し、環 $C$ を取る。
各元の整方程式を持ち上げれば、その値は冪零なので、ある冪を取って整方程式を得る。
従って $C$ は $A$ 上有限、被約化は上記の積である。
冪零イデアルを法とする冪等元の持ち上げで、積の各因子に分けて考えられる。


[紙上証明済み・査読通過] 一因子で、被約化の一様化元の持ち上げを $u$、$s$ の付値を $e$、
冪零根基を $\mathfrak n$ と置く。$u$ は $s$ を逆にすれば単元なので
$$
         C'= C[\,u^{-ec}\mathfrak n\,]\subseteq C[1/s]
$$
を取れる。有限個の冪零元を加えるので有限拡大である。
$s=u^e$ と単元の積が $C'$ で成立する。実際、被約化での表示を持ち上げた差は
$\mathfrak n\subseteq u^{ec} C'$ に入り、$u^e$ で割った差も冪零である。
従って $s^c L_I$ の列は $C^D$ にあり、$s^c$ 倍した定数列の包を含む。

[紙上証明済み・査読通過] §15.8 の共通の和の証明をここで使う。
$z,c,A$ をそれぞれ $u,ec,C'$ に替え、最初の列は $s^c L_I$ から選ぶ。
その証明で Smith の行列操作をするのは被約化の離散付値環上である。
操作を $C$ に持ち上げてからの誤差は $\mathfrak n\subseteq u^{ec} C'$ に入る。
列を置き換えるときには $s^c$ 倍の標準基底を使える。
従って同じ行列式の評価と共通の和 $T$ が得られる。
どの要求での表示にも重み零の試験があり、$T$ はその試験の
$s^c C' L_I$ を含む。積の各因子で作って合わせたものを再び $C',T$ と書く。
重み零の試験を因子ごとに替えてよい。

[紙上証明済み・査読通過] $s^\nu C'\subseteq A$ となる $\nu$ がある。有限生成列の分母を払えばよい。
$s^\nu T$ は $A^D$ に入り、どの要求でも $L_I$ と係数の積の和で生成される。
各係数は標準基底に掛けた値も $s^\nu T$ に入るため $A$ の元である。
従って (15.24) の全更新で固定される。
各因子で使えた $s^c$ の係数に $s^\nu$ とその因子の冪等元を掛けて足せば
$s^{\nu+c}\in B_e$。これで $g\le\nu+c$ となり、(16.5) の証明が終わる。

### 16.6　移動が二つでも、係数が有限ならどう違うか

[紙上証明済み・査読通過] **有限体の平面。** $S=\mathbb F_q[x,y]$、移動を $x,y$ とすると
$D=c=1$ で $F_1(S/S_0,1)=q+2$。定数を含む試験は、
定数だけ、一次形式の方向を一つ使う $q+1$ 個、$S_1$ 全体のどれかである。
全試験の積の線形包は全ての更新で固定されるので、$q+2$ で足りる。
解の最高次数を $j$ とすればその斉次部分は全方向の積で割り切れ、$j\ge q+1$。
$j=q+1$ なら一次部分全体を使う試験で $q$ 次に非零部分のある乗数が要る。
その斉次部分に $x,y$ のどちらを掛けても全方向の積で割れるので、
乗数の斉次部分だけでその積で割れることになり、次数が足りない。

[有限計算で支持された予想] 素体と拡大体の 8 入力で、全方向だけなら $q+1$、
同時に二方向へ送る試験を加えると $q+2$ が最小であった。
二元体上の平面で二成分、三要求、幅一の全 52,394 組（辺の置換を除く）にも
半径 3 を使い切る例が 13,332 組あった。
これに対し移動が $x,y$ でも $xy=0$ または $xy=1$ の体上の例は、
(16.8) により同じ幅で成分数、要求数、体の大きさをいくら増やしても 2 以内である。
§16.2 の第一説と第三説はともに破れる。


<details>
<summary>一般の移動と、一成分で足りない試験</summary>

[有限計算で支持された予想] 各直線の試験と全平面を合わせる場合で成功する解の各次数の次元を出力する。次に二成分で三辺を全て動かす。最後は双対数環上一軸に戻り、剰余の格子から冪零部分を広げる構成による緩い $4c-1$ の上限で 240 例の閉性を検査する。

```python
"""Independent checks.  Run with python3 growthh_independent13.py.

First two tests compute the greatest fixed submodule by descending from
the *entire* cutoff.  The third constructs witnesses using only bounded
jets at infinity and checks every equality directly in the polynomial ring.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from random import Random


def graded_scalar(q, cutoff, all_planes):
    """k[x,y], D=c=1. Exact even for nonhomogeneous candidate X."""
    modulus = {4: 7, 8: 11}.get(q)

    def prod(a, b):
        if not modulus:
            return a*b % q
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a >= q:
                a ^= modulus
        return c

    F = range(q)
    times = [[prod(i, j) for j in F] for i in F]
    plus = [[(i ^ j) if modulus else (i+j) % q for j in F] for i in F]
    minus = [i if modulus else -i % q for i in F]
    inv = [None] + [times[i].index(1) for i in range(1, q)]

    @lru_cache(None)
    def unit(n):
        return tuple(tuple(int(i == j) for i in range(n)) for j in range(n))

    def addmul(v, w, a):
        z = times[a]
        return tuple(plus[x][z[y]] for x, y in zip(v, w))

    def rref(rows):
        piv = {}
        for v in rows:
            for j, w in piv.items():
                if v[j]:
                    v = addmul(v, w, minus[v[j]])
            if any(v):
                i = next(j for j, x in enumerate(v) if x)
                v = tuple(times[inv[v[i]]][x] for x in v)
                for j, w in piv.items():
                    if w[i]:
                        piv[j] = addmul(w, v, minus[w[i]])
                piv[i] = v
        return tuple(piv[i] for i in sorted(piv))

    @lru_cache(None)
    def perp(n, rows):
        piv = {v.index(1): v for v in rows}
        return tuple(tuple(minus[piv[i][j]] if i in piv else int(i == j)
                           for i in range(n)) for j in range(n) if j not in piv)

    def multiply(v, L):
        a, b = L
        return tuple(plus[times[x][a]][times[y][b]]
                     for x, y in zip(v+(0,), (0,)+v))

    def adjoint(v, L):
        a, b = L
        return tuple(plus[times[x][a]][times[y][b]]
                     for x, y in zip(v, v[1:]))

    Ws = [((1, i),) for i in F] + [((0, 1),)]
    if all_planes:
        Ws += [((1, 0), (0, 1))]
    X = tuple(unit(d+1) for d in range(cutoff+1))
    while True:
        old = X
        for W in Ws:
            Y = []
            for d in range(cutoff):
                ann = perp(d+1, X[d])
                top = perp(d+2, X[d+1])
                rels = ann + tuple(adjoint(t, L) for t in top for L in W)
                Y.append(perp(d+1, rref(rels)))
            Y.append(())
            X = tuple(rref(Y[d] + tuple(multiply(v, L)
                                        for v in (Y[d-1] if d else ()) for L in W))
                      for d in range(cutoff+1))
            if not X[0]:
                return ()
        if X == old:
            return tuple(map(len, X))


def binary_basis(vectors):
    piv = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in piv:
                piv[i] = v
                break
            v ^= piv[i]
    idx = sorted(piv)
    for i in idx:
        for j in idx:
            if j > i and (piv[j] >> (i-1)) & 1:
                piv[j] ^= piv[i]
    return tuple(piv[i] for i in idx)


def inside(v, B):
    for b in reversed(B):
        if v.bit_length() == b.bit_length():
            v ^= b
    return not v


def triangle():
    """All 67 unordered choices with repetition for the three W_ij.

    Each degree is represented by two parallel binary lanes.  Scalar
    colon dimensions are tiny, so enumerate the scalar factors directly.
    """
    Wset = {binary_basis(z) for d in range(5)
            for z in combinations(range(1, 16), d)}
    assert len(Wset) == 67
    width = 5
    Ws = sorted(tuple((w & 3) | ((w >> 2) << width) for w in W) for W in Wset)

    def lin_product(f, w):
        return ((f if w & 1 else 0) ^ (f << 1 if w & 2 else 0)
                ^ (f << width if w & (1 << width) else 0)
                ^ (f << (width+1) if w & (2 << width) else 0))

    @lru_cache(65536)
    def generated(i, X):
        W = Ws[i]
        output = [[] for B in X]
        for d, B in enumerate(X):
            if d == len(X)-1 and W:
                continue
            for f in range(1, 1 << (d+1)):
                if not inside(f, B) or not inside(f << width, B):
                    continue
                up = [lin_product(f, w) for w in W]
                if W and not all(inside(v, X[d+1]) for v in up):
                    continue
                output[d].extend((f, f << width))
                if W:
                    output[d+1].extend(up)
        return tuple(map(binary_basis, output))

    @lru_cache(65536)
    def join(B, C):
        return B if B == C else binary_basis(B+C)

    whole = tuple(tuple(1 << (j+h) for h in (0, width) for j in range(d+1))
                  for d in range(4))

    def feasible(abc, r):
        X = whole[:r+1]
        while True:
            old = X
            for i, j in combinations(abc, 2):
                X = tuple(map(join, generated(i, X), generated(j, X)))
                if len(X[0]) < 2:
                    return False
            if X == old:
                return True

    hist = Counter()
    sharp = {}
    for abc in combinations_with_replacement(range(len(Ws)), 3):
        r = next(r for r in range(4) if feasible(abc, r))
        hist[r] += 1
        sharp.setdefault(r, tuple(Ws[i] for i in abc))
    assert sum(hist.values()) == 52394
    print('F2[x,y], D=2, c=1, n=3, exact minima', sorted(hist.items()),
          'max example (lanes x,y at bits 0,1 and 5,6)', sharp[max(hist)], flush=True)


def thick_curve():
    """k=F2[epsilon]/epsilon^2, S=k[t], arbitrary mixed k-submodules.

    Compute on F2[[z]]/z^c with z=1/t.  Then enlarge the nilpotent layer,
    lift and verify X = sum of weighted W_i over *each* incident family.
    """
    rng = Random(927311)
    records = Counter()
    for trial in range(240):
        D = 1 + trial % 4
        c = 1 + (trial // 4) % 4
        n = D + (trial // 16) % 5
        mask = (1 << D)-1
        V = [(1 << j, 0) for j in range(D)]
        sets = list(combinations(range(n), D))
        palettes = [[i for i, I in enumerate(sets) if e in I] for e in range(n)]
        Ws = []
        for I in sets:
            W = V[:]
            for _ in range(rng.randrange(D+3)):
                a = rng.getrandbits(D*rng.randint(0, c)) << D
                b = rng.getrandbits(D*c) << D
                if trial % 6 == 0:
                    a = 0
                if trial % 6 == 1:
                    a &= sum(1 << (D*j + I[0] % D) for j in range(c+1))
                W.append((a, b))
            Ws.append(W)

        def reversed_jet(u, degree):
            return sum(((u >> (D*i)) & mask) << (D*(degree-i))
                       for i in range(max(0, degree-c+1), degree+1))

        def local_pieces(W):
            low = max((a.bit_length()-1)//D for a, b in W)
            return [(m, [reversed_jet(a, m) for a, b in W])
                    for m in range(low, 2*c+1)]

        pieces = list(map(local_pieces, Ws))
        L = tuple(1 << i for i in range(D*c))
        trunc = (1 << (D*c))-1
        steps = 0
        while True:
            weights = [next((a, B) for a, B in choice if all(inside(u, L) for u in B))
                       for choice in pieces]
            for incident in palettes:
                new = binary_basis((v << (D*j)) & trunc
                                   for i in incident for v in weights[i][1] for j in range(c))
                if new != L:
                    assert len(new) < len(L) and any(u & mask for u in new)
                    L = new
                    steps += 1
                    break
            else:
                break
        s = min(a for a, B in weights)
        assert 0 <= s <= c and all(0 <= a-s <= c for a, B in weights)
        N = 2*c-1
        lane = D*(N+2*c+1)

        def lift(degree):
            return ([1 << i for i in range(D*(degree-c+1))]
                    + [reversed_jet(v, c-1) << (D*(degree-c+1)) for v in L])

        X = binary_basis(lift(N+s) + [v << lane for v in lift(N+s+c)])
        assert all(inside(1 << (i+h), X) for i in range(D) for h in (0, lane))
        G = []
        for W, (a, B) in zip(Ws, weights):
            d = N+s-a
            terms = [(u | (v << lane)) << (D*j)
                     for u, v in W for j in range(d+1)]
            terms += [u << (lane+D*j) for u, v in W for j in range(d+c+1)]
            G.append(binary_basis(terms))
        for incident in palettes:
            assert X == binary_basis(v for i in incident for v in G[i])
        records[steps] += 1
    print('F2[epsilon]/epsilon^2 over t, D,c=1..4, n=D..D+4,',
          'r <= 4c-1, strict lattice drops', sorted(records.items()), flush=True)


if __name__ == '__main__':
    for q in [2, 3, 4, 5, 7, 8, 11, 13]:
        lines = graded_scalar(q, q+1, False)
        short = graded_scalar(q, q+1, True)
        long = graded_scalar(q, q+2, True)
        assert lines and not short and long
        print('F_%d[x,y] D=c=1: lines at q+1 OK, all at q+1 fail, all at q+2' % q,
              long, flush=True)
    triangle()
    thick_curve()
```

```text
F_2[x,y] D=c=1: lines at q+1 OK, all at q+1 fail, all at q+2 (1, 2, 3, 4, 2)
F_3[x,y] D=c=1: lines at q+1 OK, all at q+1 fail, all at q+2 (1, 2, 3, 4, 5, 2)
F_4[x,y] D=c=1: lines at q+1 OK, all at q+1 fail, all at q+2 (1, 2, 3, 4, 5, 6, 2)
F_5[x,y] D=c=1: lines at q+1 OK, all at q+1 fail, all at q+2 (1, 2, 3, 4, 5, 6, 7, 2)
F_7[x,y] D=c=1: lines at q+1 OK, all at q+1 fail, all at q+2 (1, 2, 3, 4, 5, 6, 7, 8, 9, 2)
F_8[x,y] D=c=1: lines at q+1 OK, all at q+1 fail, all at q+2 (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 2)
F_11[x,y] D=c=1: lines at q+1 OK, all at q+1 fail, all at q+2 (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 2)
F_13[x,y] D=c=1: lines at q+1 OK, all at q+1 fail, all at q+2 (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 2)
F2[x,y], D=2, c=1, n=3, exact minima [(0, 67), (1, 15082), (2, 23913), (3, 13332)] max example (lanes x,y at bits 0,1 and 5,6) ((1,), (1, 2), (1, 2, 32))
F2[epsilon]/epsilon^2 over t, D,c=1..4, n=D..D+4, r <= 4c-1, strict lattice drops [(0, 207), (1, 28), (2, 3), (3, 1), (4, 1)]
```

</details>

<a id="incoming"></a>
### 16.7　前の変更が既に広がっている場合（追加の検算前）

[開予想] **同じ位置へ足す。** (14.14) のように複数の段の半径を加算すると、
同じ日に行き着く複数の補正を既存の分解で処理できる場合にも料金を払う。
本節では $S=k[t]$ の同じ位置を使う。ある段単独では定数から始めて $D$ 要求ずつの
試験を幅 $c$ で行う。次に、前段から受け入れる初期変更を全ての $t^i e_j$
（標準基底 $e_j$、$0\le i\le q$）まで広げたときの最悪値を $F_D(k,c;q)$ とする。
$F=F_D(k,c;0)$ は以前の $F_D(k,c)$ である。同じ段で後から何回でもこの範囲の
変更を受け取る場合も調べる。

| 説 | 予測 | 体、一成分、幅 3、$q=6$ | 体、二成分、幅 3、$q=6$ | 法 4、一成分、幅 2、$q=4$ |
| --- | --- | --- | --- | --- |
| 初めからの料金を毎回加算 | $q+F$ | 11 | 11 | 9 |
| 最初の空きと末尾の余裕をともに使う | $\max(F,q+E_D)$ | 6 | 9 | 6 |
| 既に広がった入力には新たな費用が不要 | $\max(F,q)$ | 6 | 6 | 5 |

[開予想] 体で $E_1=0$、法 4 で $E_1=c$ は (15.24)、§15.23 による。
二成分で共通の $L=R^2+s^{-c}R e_1$ を使うと $s^{c-1}e_2$ を失う。
体での $E_2\le c$ は (16.4) による。
独立な判別として、同じ非零入力から始め、上限で押し返された値の**各日ごと**に
二つの成分を掛ける要求と、期間どうしを掛ける要求と、訂正の要否を読んで
再計算を指示する要求を使う。最初の読取りは候補の発行後。
費用が必ず最も遅い単項式の積から決まるなら、冪零の環で末尾の訂正を実際に読み取れるかも確かめる。
二段以上での一律の採用には、係数を非零と読んで分岐する規則も許す。

[開予想] **独立な検査。** 初期位置を拡大して、多項式の解を直接縮める。
体と法 4 の上記 3 入力、幅 2 で §15.22 の三方向と、法 $2^{16}$ で §15.18 の十一要求にも適用する。
後二つは入力を固定しており、一系での成否と全系の保証を分ける。
特に十一要求で (15.24) の指数は 21、元の半径は 26 なので、
$q=3,8,19$ で第二説に対応する予測は $26,29,40$、第一説なら $29,34,45$ である。
これまでと同様、一例だけの小さい値では最悪値への反証としない。

<a id="input-theorem"></a>
### 16.8　入力の範囲を変えたときの正確な値

[紙上証明済み・査読通過] **無条件に得られる区間。** $E=E_D(k,c),\ g=\gamma_D(k,c)$ のとき
$$
   \max(F,q+E)\ \le\ F_D(k,c;q)\ \le\ \max(c-1+g,q+E).                       \tag{16.9}
$$
下限の左側は定数の入力を含むからである。$E$ を達成する有限個の $L_I$ を選び、
$W_I=L_I\cap k[t]^D$ を使う (15.1) にする。半径 $r$ で発行できれば、
初期変更と全候補の包 $X$ は (15.10) を満たし $t^q V$ を含む。
$s^r R X$ は (15.24) の全ての更新で固定され、$s^{r-q}R^D$ を含むため $r\ge q+E$ である。

[紙上証明済み・査読通過] 上限には右端を $r$ として §16.1 の切り戻しを使う。
$Y=t^r Z$ は $t^q R^D$ を含み、さらに $r\ge c-1+g$ なので同じ補正ができる。
同じ証明は新しい入力を毎期の**全候補に別々に加える**場合も通る。
局所の応答を (15.10) の係数倍で足した後、$k[t]_{\le q}^D$ にある任意の値を足しても
$X$ から出ない。次回の入力型に合わせた射影も許される。
従って従来の段階ごとの積算 $q+F$ と違って、最初の段で払った空き日付の費用を
毎段加えるとは限らない。

[開予想] $q\ge 2c-1$ なら $g\le E+c$ より無条件で下限と一致する。
特に **$E$ は広い入力を受けた後の追加日数**でもある。
有限の環なら §16.3 と同じ探索の最後に $B_e$ の代わりに $Z$ を調べて計算できる。
候補 A なら全ての $q$ で
$$
           F_D(k,c;q)=\max(c-1+\gamma_D(k,c),q+E_D(k,c)).                    \tag{16.10}
$$
有界性だけ、あるいは (15.6) だけからは $q$ が小さい側の値が出ない。

[反証済み no-go] **競合の判定。** §16.7 の三例は (16.9) の上下が一致し、
答えは 6、9、6 である。第一説と第三説はそれぞれ一成分と二成分で退けられる。
一系での最小値に (16.10) をそのまま使うこともできない。体で一成分、
$W=\langle1,t^c\rangle$ だけなら $E(W)=0$、元の最小値は $c$。
$c\ge2$ で $q=1$ なら、$t$ の表示で定数列に掛ける係数の一次項が消せないので、
$t^c$ を掛ける候補で $c+1$ が必要である。

[有限計算で支持された予想] 法 4、幅 2 の §15.22 の三方向では
$q=0,1,2,3,4,6$ で $q+3$、十一要求では $q=3,8,19$ で $26,29,40$ が正確な値であった。
二成分の体の例では $q=6$ の下限を一要求でも作れるが、$q=0$ の場合の一要求の 3 と
全系での 5 は異なる。検算は [§17 の発行手続き](#word-construction)の末尾に合わせて載せた。

<a id="same-position"></a>
### 16.9　非線形な再計算を何段も繰り返す

[開予想] **同じ一軸での合成。** [§14.14](evidence/G-144-cycles-07-12.md#cascade) の順序で
各段 $b$ の全試験を幅 $c_b$ とする。段ごとに $D_b$ を指定し、要求数は全てを動かす。
同じ外部の要求、同じ候補名を選び、各段の今の式を満たす候補それぞれに、
前の諸段の現状態と確定済み候補からの値を加える。次の入力になるのはその加算後の値である。
加える規則は、前の諸段の最大半径が $z$ なら半径 $g_b+d_b z$ 以内の任意の関数でよい。
$g_b\ge0,\ d_b\ge1$ は整数。段の局所試験ではこの加算を外す。
異なる日や部門の値の積、整数の多項式、条件に反応して変わる引当てなどが入る。
局所試験を通すべき基本の式は (13.1) であり、補正は過去と時点を読むことも許す。
その場合の $z$ はその時点までの低い段の最大である。

[開予想] $F_b(q)=F_{D_b}(k,c_b;q)$ とする。次の $r_b$ は第 $b$ 段までを
発行するのに必要な最良の一律半径である。
$$
  r_1=F_1(0),\quad q_b=g_b+d_b r_{b-1},\quad
  r_b=F_b(q_b)
      \ \overset{\text{候補 A}}{=}\,
       \max\{c_b-1+\gamma_{D_b}(k,c_b),\ q_b+E_{D_b}(k,c_b)\}.                \tag{16.11}
$$
[紙上証明済み・査読通過] **(16.11) のうち、候補 A を付した最後の等号の手前まで。**
最初の $F_1$ は第一段を指す。無条件の中間の等式には任意の分岐を許し、
最後の式では $q_b\ge2c_b-1$ の段を評価するだけなら (16.9) が使える。
$E$ が主項のときも前段の未決値に $d_b$ を掛けている。
一つの段の式だけ解けば済むという意味ではない。

[紙上証明済み・査読通過] **上界。** 第 $b$ 段単独で $q_b$ までの各単位入力から続けられる
応答の包 $X$ を取る。全ての型の各入力について一つずつ戦略を取り、全ての到達状態を
型ごとに足す。(13.1) よりこの包で応答でき、$k[t]_{\le q_b}^{D_b}$ を含むので、
先に確定した値からの加算を何度受けても同じ $X$ に入る。$r_b\ge q_b\ge r_{b-1}$。
この上界では補正を加える前の候補も同じ範囲に置ける。

[紙上証明済み・査読通過] **下界。** 一段で最悪値を実現する有限の系は常にあり、(15.1) の一つの型でよい。
半径 $r_b-1$ で全ての入力から続けられなければ、ある一つの $t^i e_j$ から続けられない。
各入力を実際に見てから個別の戦略を使えるからである。前段までの下限を使い切る系に、
この段のそのような系を合わせる。要求名は和集合とし、自分の段に関係ない要求と
余分な候補は零を返す。前段で費用が出た候補を読めるので、
その段の今の状態 $x$ の半径を $r_{b-1}$ 以上にできる。
ここで別の要求でその状態から、半径 $z$ の非零の訂正があり $i\le g_b+d_b z$ なら
$t^i e_j$ の再計算を指示し、それ以外は零にする。必要な要求と候補は有限で、
加算を外せば零を出すだけである。従って全ての局所試験が保たれ、
この先の戦略に前段の履歴を与えても下界が出る。途中の失敗は必ず有限の履歴で起こせる。
半径を一つ下げた有限長の加群から、続けられない値を順に除けばよい（次節）。

[紙上証明済み・査読通過] 帰納で維持する下界は、第 $b$ 段**自身**の候補に所定の半径が出ることである。
一段目では $r_1\ge c_1>0$ なので入力自身では達しない。次からは引渡し用の候補自体が
下界に達するか、その候補を選んだ後の単独の段で達する。
他の段が既にもっと広がっていてもこの議論は使える。

[紙上証明済み・査読通過] **本当に積だけでも下限が出る範囲。** 体上では、単なる分岐を使わず
[§14.16](evidence/G-144-cycles-07-12.md#nonlinear-cost) の多項式だけで (16.11) が正確である。
一般の $k$ では、各日の非零を 1、零を 0 と読む値の積も許せば、(16.10) の下限まで同じである。
実際、$F_b(0)$ の項にはこの段から始めればよい。
$q_b+E$ の項には $E$ を達成する $L_I$ と (15.1) の発行を使う。
前の段の最大次数 $z$ の成分を $u$ として
$$
                        t^{g_b}u^{d_b} e_j
$$
を全 $j$ に一つずつ追加の要求で選べるようにする。一般の $k$ で分岐を許す場合は
$u$ の係数を上記の零と 1 に替えてから積を取る。
こうして得る多項式の先頭は単元であり、$R$ 上では $t^{g_b+d_b z}$ と単元の積となる。
全ての $j$ の先で続けられたなら、今後の全状態の包を取った §16.8 の証明が通り、
$r\ge g_b+d_b z+E$ が必要である。冪零元にそのまま二乗を使うと、
法 4 で $2t$ の二乗が零になり、この証明の一手が失敗する。

[紙上証明済み・査読通過] **同じ段に積を戻すとき。** 同じ段へ戻す入力に任意の積を許せば、一成分二要求で破れる。
最初は $y=t$ を発行する定数多項式、もう一つは $y=x^2$ とするとどちらも単独で幅一である。
零を保つ規則だけでも、最初を $y\equiv tx\bmod t^2$（局所では $y=t x(0)$ を選ぶ）とすればよい。
$1$ から最初の要求の後に何度でも二乗を選べると、最小の非零次数が毎回倍になり、
単位係数が残る。これは一成分で一つの局所試験を通しても足りない最小の要求数である。

[紙上証明済み・査読通過] **同じ積での実例。** 法 4 の一成分で、最低次数を固定する §15.8 の $c=2$ の
$f,e,u_1$（$a_1=2$）を第一段とする。第二段は $y=2t^2x$ とし、
別の要求で前段の現状態 $x$ から $t x^2$ を受け取る。各要求は自分の段以外は零を返す。
$f,e$ の後に必ず三次で係数 1 が最初に現れ、ここから引き渡して第二段で 9 日目の
値 2 が必要となる。$u_1$ の後なら二乗は消える。$f,e$ では法の次数で切り、
その実装の全履歴で 9 以内にできる。
同じ引渡しで $x$ の各日を訂正の有無に替えた後に二乗すると、$f,e,u_1$ の順で
少なくとも五次まで残り、必要な日が $2\cdot5+1+2=13$ に延びる。
これは (16.9) と (16.11) の上限にも一致する。

[紙上証明済み・査読通過] 体での検査は第一段が二成分 $(x,y)$、候補は一つずつで
$(t^c y,0),(ty,0)$、または $x=t^c u+v$ の解 $(u,v)$ を発行する。
三つ目では商と余りを取れば、初めの二つの片方だけとの組なら幅 $c$ に留まる。
全要求では $y=1$ から二番目と三番目を $c-1$ 回繰り返すと、
$y$ の $t^c$ 未満の部分が $t^{c-1}$ となる。最初の要求で少なくとも $2c-1$ に達する。
$tx^2$ を第二段の一座標へ渡し、次に $t^3$ 倍で別の座標へ移して終えると、
この成分は消えず $1+2(2c-1)+3$ になる。幅 3 の二成分で $E_2=3$、
$F_2(0)=5$ なので、$c\ge2$ で (16.11) を使い切る。$c=1$ でもこの二段は 6 である。

<details>
<summary>二段を合わせた到達状態の全探索と同じ段に積を返した場合</summary>

[有限計算で支持された予想] 前半は前記の商と余りによる戦略を固定して全ての要求を許し、状態数と最長の日付を出す。最後は単位変更に一回作用させ、同じ段に二乗を 7 回返す。

```python
# Breadth first over ALL requests. Each update is a polynomial in t with integer residues.
from collections import deque
def clean(p,m):
    return tuple(x%m for x in p[:max([0]+[i+1 for i,x in enumerate(p) if x%m])])
def scale(p,a,i,m):
    return clean((0,)*i+tuple(a*x for x in p),m)
def sq(p,i,m,flag):
    p=tuple(int(bool(x)) for x in p) if flag else p
    w=[0]*(i+2*len(p))
    for a,u in enumerate(p):
        for b,v in enumerate(p):w[a+b+i]+=u*v
    return clean(w,m)
def bfs(first,step):
    seen=set()
    Q=deque(first)
    peak=[0,0]
    while Q:
        w=Q.popleft()
        if w in seen:continue
        seen.add(w)
        for i,p in enumerate(w):
            peak[int(i==len(w)-1)]=max(peak[int(i==len(w)-1)],len(p)-1)
        Q.extend(step(*w))
    return len(seen),peak
def field(m,c,j,d):
    # Third coordinate is the second coordinate of the second stage.
    # Add a fourth for its shifted output, which never feeds back.
    def step(x,y,z,w):
        yield scale(y,1,c,m),(),(),()
        yield scale(y,1,1,m),(),(),()
        yield clean(x[c:],m),clean(x[:c],m),(),()
        yield (),(),sq(x,j,m,False),()
        yield (),(),(),scale(z,1,d,m)
    n,p=bfs([(x,y,z,w) for x,y in (((),()),((1,),()),((),(1,)))
             for z,w in (((),()),((1,),()),((),(1,)))],step)
    assert p[1]==j+2*(2*c-1)+d
    return n,p[1]
def mod4(flag):
    def step(x,y):
        yield scale(x[:1],1,1,4),()
        yield scale(x[:2],1,2,4),()
        yield scale(x,2,2,4),()
        yield (),sq(x,1,4,flag)
        yield (),scale(y,2,2,4)
    return bfs([(x,y) for x in ((),(1,)) for y in ((),(1,))],step)
for m in (2,3,5):
    print('field',m,[field(m,c,1,3) for c in range(1,6)])
print('mod 4, values and flags',mod4(False),mod4(True))
assert mod4(False)[1]==[5,9] and mod4(True)[1]==[5,13]
for m in (2,3,4,8,9,65536):
    x=(0,1)
    for i in range(7):
        assert len(x)==1+(1<<i)
        x=sq(x,0,m,False)
print('same-stage squaring starts at',len(x)-1)
```

```text
field 2 [(15, 6), (22, 10), (29, 14), (36, 18), (43, 22)]
field 3 [(15, 6), (22, 10), (29, 14), (36, 18), (43, 22)]
field 5 [(15, 6), (22, 10), (29, 14), (36, 18), (43, 22)]
mod 4, values and flags (20, [5, 9]) (24, [5, 13])
same-stage squaring starts at 128
```

</details>

<a id="history-price"></a>
### 16.10　毎回の選択で、同じ履歴の全知の修復からどれだけ遅れるか

[紙上証明済み・査読通過] **問い。** [n1029 の (19) と §9.1 の (101)](../../docs/note/n1029_locality_of_irreversible_change.md)
に戻る。前節の非線形の段を使い、全知なら一つの履歴 $w$ ごとに何日で済むかと、
全履歴に先を見ずに答える**同じ戦略**がその $w$ で使う日数を比較する。
$w$ には各段独立の零または単位の初期変更、要求、発行後の読取り名、次の読取り条件、
停止時点を含める。任意の組と停止を許し、選んだ値にかかわらず同じ履歴を再生できる。
戦略には履歴、内部の計算、今の値による分岐を許す。零の半径は 0 とする。
$H_\sigma(w)$ は因果戦略 $\sigma$ での最大半径、
$B(w)$ は全知でのその履歴の最小値である。両方で読まれなかった候補も数える。
(19) が比べる履歴ごとの差の最善の定数を、この時間依存の発行について求める。
(19) の固定した線形表示での $O(1)$ を改めて主張するものではない。

[紙上証明済み・査読通過] **最後の読取り。** 発行された一候補を外部が選び、その最終段の二つの成分の
各日 $i$ の差を $a_i,b_i$ として、その日付に属する積の訂正
$$
       (l_i+a_i)(p_i+b_i)-l_i p_i=a_i b_i+l_i b_i+p_i a_i
                        \quad\text{を日付 }d i+g\text{ に発行する。}          \tag{16.12}
$$
$d\ge1,\ g\ge0$。最終段は一つの型で二成分以上とし、異なる二座標も基準値 $(l_i,p_i)$ も
最初の発行後に外部が決める。三通り $(0,0),(1,0),(0,1)$ があればよい。
同じ二座標を全日に使える。選ばれた元の候補が次の状態となり、この報告も費用に入る。
報告のない場合も扱い、そのときは $d=1,g=0$ と読み、型の制限も外す。

[紙上証明済み・査読通過] **答え。** $\ell$ 段、$k$ の加群としての長さを $L$、上限 $N$ 期までの非空履歴を使う。
$N=\infty$ なら全ての有限の履歴と無限履歴をともに許す。
$r_b$ は (16.11) の無条件の再帰である。すると
$$
       \boxed{\displaystyle
       \max_{\text{系}}\ \min_\sigma\ \sup_w
        (H_\sigma(w)-B(w))=d r_\ell+g,\qquad
       N\ge \ell + L\sum_{b=1}^{\ell}D_b r_b .}                            \tag{16.13}
$$
特に通常の翌日訂正なら、一段では $F_D(k,c)+1$ そのものになる。
これまでの [§14.26](evidence/G-144-cycles-07-12.md#foreknowledge) では、
二つの最大値を別々に取った差と、全知の値が一定になる部分族を中心に扱った。
ここでは個々の最小値が異なってよく、各履歴で先に差を取る。

[紙上証明済み・査読通過] **証明。** 上限は (16.11) と $B(w)\ge0$ から、一つの戦略で全期間に通用する。
下限の一段分を見る。半径 $r_b-1$ 以下の全状態 $P_0$ から、
どの要求にも全候補を $P_j$ に取れる $P_0$ の入力全体を $P_{j+1}$ とする。
加算前の式が線形なので下降する部分加群列となり、$D_b r_b L$ 回で安定する。
安定した部分からは続けられる。$P_{j+1}$ 外の入力なら既に半径超過か、
一つの要求でどんな発行にも $P_j$ 外の候補を出させてそれを選べる。
よって §16.9 の各段の下限までにこの回数、段間の引渡しは一回ずつでよい。

[紙上証明済み・査読通過] 第一段の下限を強制できる単位 $u$ を取り、最初に分配 $x=y_1+y_2$ を要求する。
ほかの段は零から始め、この要求では零を出す。(13.1) の通常の一要求である。
任意の $D_1$ 要求の試験は保たれる。この要求を除いた局所の包で $(x,0)$ を発行できる。
どの分け方でも片方は先の安定部分の外なので、そこから前節の下限を最後まで出せる。
最後の最大次数の非零の座標を含む対を取り、(16.12) の三つの値のどれかを非零にできる。
三つとも零なら、差を取って $a_i=b_i=0$ になるからである。
これは相手の戦略を固定して**一つの許された履歴を探す**議論である。
この履歴を知っていれば初手で読まれる側に零、反対側に $u$ を置ける。
以降、全て零で済む。下限で使った全ての引渡しは零を保つためである。
したがって同じ履歴で $B(w)=0$。指示された停止または以後の任意の延長も許される。

[紙上証明済み・査読通過] **式の意味と鋭さ。** 基準値がともに零でも $a_i=b_i=1$ なら積は残り、
一次の変化だけで近似すると見落とす。固定の零基準のままでは、片方だけに生じた変更は
すべて見落とす。三つのうち二つだけとすると、欠けたものが $(0,0)$ なら
$(-1,-1)$、$(1,0)$ なら $(0,1)$、$(0,1)$ なら $(1,0)$ が同時に消える。
また一成分だけの $t^c$ 倍の二座標間の移動を使い固定の零基準で読むと、
二座標の積のための翌日の費用は実際に消える。
初手の読取りを発行前に知らせれば同じ初手での下限も消える。
(101) そのものの発散はここの試験を前提にしていない。
立てた問いは、**局所で閉じる変更からどれだけの全知との差までを一律に保証できるか**である。

<details>
<summary>要求行を直接動かす独立検査と、分け方の全探索</summary>

[有限計算で支持された予想] 一行、候補一つと二つ、二元体で次数 1 以下、続いて一候補で次数 2 以下。幅 2 の後者では対で通り全体で失敗する三組を観測の型で数える。体と比較できない二つのイデアルを持つ環で、任意の戦略への下限、強制までの期間、三つの基準値も別に調べる。

```python
"""Run with plain Python 3. No repository imports or input files.

Test small row relations exhaustively, then an Artin ring in which deleting
any one demand strictly reduces the radius. Polynomial dates begin at 0.
"""
from collections import Counter, deque
from itertools import combinations, combinations_with_replacement, product


def artin_mul(a, b):
    # F2[p,q]/(p^2,q^2), bit positions 0,1,2,3 denote 1,p,q,pq.
    r = 0
    for i, j in product(range(4), repeat=2):
        if a >> i & 1 and b >> j & 1 and i & j == 0:
            r ^= 1 << (i | j)
    return r


def publications():
    rings = [(f'Z/{n}', n, lambda a, b, n=n: a*b % n,
              lambda a, b, n=n: (a+b) % n) for n in (2, 3, 4, 8, 9, 25)]
    rings.append(('F2[p,q]/(p^2,q^2)', 16, artin_mul, int.__xor__))
    checked = 0
    for name, n, mul, add in rings:
        for a, b in product(range(n), repeat=2):
            v = mul(a, b)
            assert any((v, add(v, b), add(v, a))) == bool(a or b), (name, a, b)
            checked += 1
    print('publication triples:', len(rings), 'rings,', checked, 'pairs')


def pmul(a, b):
    # F2[t] with one bit per coefficient.
    r = 0
    while b:
        if b & 1:
            r ^= a
        a, b = a << 1, b >> 1
    return r


def divisible(a, g):
    if not g:
        return not a
    while a.bit_length() >= g.bit_length():
        a ^= g << (a.bit_length() - g.bit_length())
    return not a


def all_inputs_solvable(a, bs):
    # Since all entries have degree <=1, the only possible nonunit
    # nonzero gcds are t and t+1.
    entries = sum(bs, ())
    g = 0 if not any(entries) else next(
        (d for d in (2, 3) if all(divisible(v, d) for v in entries)), 1)
    return all(divisible(v, g) for v in a)


def dot(row, x):
    return pmul(row[0], x[0]) ^ pmul(row[1], x[1])


def output_image(bs, space):
    image = {0}
    for b in bs:
        image = {u ^ dot(b, y) for u in image for y in space}
    return image


def row_relations():
    # Every k-submodule of degree <=1 containing constants arises by
    # choosing one of the five subspaces of F2^2 at date 1.
    constants = tuple(product(range(2), repeat=2))
    rows = tuple(product(range(4), repeat=2))
    top = [((0, 0),)] + [((0, 0), v) for v in constants[1:]] + [constants]
    spaces = [tuple((x+2*u, y+2*v) for x, y in constants for u, v in U) for U in top]
    low, high = spaces[0], spaces[-1]
    profiles = Counter()
    tested = local = positive = split_cases = 0
    for count in (1, 2):
        for bs in combinations_with_replacement(rows, count):
            images = [output_image(bs, M) for M in spaces]
            for a in rows:
                if not all_inputs_solvable(a, bs):
                    continue
                tested += 1
                profile = sum(1 << i for i, M in enumerate(spaces)
                              if all(dot(a, x) in images[i] for x in M))
                if not profile:
                    continue
                local += 1
                profiles[profile] += 1
                if profile & 1:
                    continue
                positive += 1
                # A hard basis vector for radius zero. Enumerate every
                # first-stage output within radius 1 for the added splitter.
                x = next(v for v in ((1, 0), (0, 1)) if dot(a, v) not in images[0])
                for y in high:
                    z = (x[0] ^ y[0], x[1] ^ y[1])
                    # A branch either leaks at date 2 immediately or
                    # requires at least one positive-degree output next.
                    assert any(u not in low or dot(a, u) not in images[0] for u in (y, z))
                    split_cases += 1
    legal = hard = 0
    for size in range(1, len(profiles)+1):
        for family in combinations(profiles, size):
            if not all(p & q for p, q in combinations(family, 2)):
                continue
            legal += 1
            common = 31
            for p in family:
                common &= p
            assert common, family
            hard += int(not (common & 1))
    print('F2 degree<=1 row relations, D=2, c=1, unordered candidate slots:',
          tested, 'solvable,', local, 'local,', positive, 'radius 1')
    print('invariance profiles:', dict(sorted(profiles.items())))
    print('pairwise-legal profile sets:', legal, 'of which radius 1:', hard,
          'splitter decompositions checked:', split_cases)


def quadratic_rows():
    # F2, D=2, c=2. Enumerate all 67 subspaces above the constants.
    subspaces = [frozenset({0})]
    seen = set(subspaces)
    for U in subspaces:
        for x in range(1, 16):
            W = U.union(x ^ y for y in U)
            if W not in seen:
                seen.add(W)
                subspaces.append(W)
    assert len(subspaces) == 67
    spaces = [[(2*(v%4)+a, 2*(v//4)+b) for v in U for a, b in product(range(2), repeat=2)]
              for U in subspaces]
    rows = list(product(range(8), repeat=2))
    images = {a: [{dot(a, x) for x in M} for M in spaces] for a in rows}
    profiles = {}
    for a, b in product(rows, repeat=2):
        p = sum(1 << i for i, (s, t) in enumerate(zip(images[a], images[b])) if s <= t)
        if p:
            # Inclusion on an invariant space implies solvability for
            # every polynomial input, by linearly extending from the basis.
            score = (sum(bin(v).count('1') for v in a+b), sum(v.bit_length() for v in a+b), a, b)
            profiles[p] = min(score, profiles.get(p, score))
    triples, lightest = 0, 100
    for p, q, r in combinations(profiles, 3):
        if p & q and p & r and q & r and not p & q & r:
            triples += 1
            lightest = min(lightest, sum(profiles[v][0] for v in (p, q, r)))
    print('F2 degree<=2 rows, D=2, c=2:', len(profiles), 'profiles,', triples,
          'triples with radius>2, least monomial count', lightest)
    assert (len(profiles), triples, lightest) == (214, 3792, 7)


def field_path(c):
    # One candidate. Three rows y1=t^c x2, y1=t x2, x1=t^c y1+y2.
    rows = (((0, 1 << c), (1, 0)), ((0, 2), (1, 0)), ((1, 0), (1 << c, 1)))

    def survival(cap, requests):
        live = set(product(range(1 << (cap+1)), repeat=2))
        dimensions = [len(live).bit_length()-1]
        while True:
            old = live
            for a, b in requests:
                allowed = {dot(b, y) for y in old}
                live = {x for x in live if dot(a, x) in allowed}
            if live == old:
                return dimensions, True
            dimensions.append(len(live).bit_length()-1)
            if (1, 0) not in live or (0, 1) not in live:
                return dimensions, False

    assert all(survival(c, pair)[1] for pair in combinations(rows, 2))
    dims, works = survival(2*c-2, rows)
    assert not works and len(dims) == 2*c
    assert survival(2*c-1, rows)[1]
    print('F2 three-row path c=%d: radius %d, failure below radius, live dimensions' %
          (c, 2*c-1), dims)


def path_test(D, c):
    # t^c p E11, E21, E32, ..., E_D,D-1, t^c q E_DD.
    # A state is (coordinate, scalar, degree). The zero state is omitted.
    edges = [(0, 0, 2, c)] + [(i, i+1, 1, 0) for i in range(D-1)] + [(D-1, D-1, 4, c)]

    def reachable(omit):
        queue = deque(((i, 1, 0), 0) for i in range(D))
        seen = set()
        peak, first = 0, 0
        while queue:
            state, time = queue.popleft()
            if state in seen:
                continue
            seen.add(state)
            coord, a, degree = state
            if degree > peak:
                peak, first = degree, time
            for index, (src, dst, b, shift) in enumerate(edges):
                if index != omit and coord == src:
                    ab = artin_mul(a, b)
                    if ab:
                        queue.append(((dst, ab, degree+shift), time+1))
        return peak, first

    maxima = [reachable(i)[0] for i in range(D+1)]
    assert maxima == [c] * (D+1)
    assert reachable(None) == (2*c, D+1)
    print('Artin path D=%d c=%d: local radius %d, full %d, first reached at %d'
          % (D, c, c, 2*c, D+1))


def artin_splits():
    # D=2,c=1. For any first-stage vector y, the complement is e1+y.
    # Only the first coordinate survives t p E11. The second coordinate
    # therefore contributes 16^3 identical copies of every test below.
    last = [artin_mul(4, artin_mul(2, a)) for a in range(16)]
    histogram = Counter()
    for a, b, d in product(range(16), repeat=3):
        best = 0
        for first in ((a, b, d), (a ^ 1, b, d)):
            # After the path the selected vector is (0, t^2 pq * first).
            # The publication with (l,r)=(1,0) has one later date.
            best = max([best] + [3+i for i, v in enumerate(first) if last[v]])
        assert best >= 3
        histogram[best] += 16**3
    assert sum(histogram.values()) == 16**6
    print('Artin path D=2 c=1: forced publication dates over all degree<=2 splits:',
          dict(sorted(histogram.items())))


if __name__ == '__main__':
    publications()
    row_relations()
    quadratic_rows()
    for c in (1, 2, 3, 4):
        field_path(c)
    for D, c in ((2, 1), (3, 2), (7, 4), (23, 17)):
        path_test(D, c)
    artin_splits()
```

```text
publication triples: 7 rings, 1055 pairs
F2 degree<=1 row relations, D=2, c=1, unordered candidate slots: 2114 solvable, 2078 local, 108 radius 1
invariance profiles: {2: 36, 4: 36, 8: 36, 23: 210, 27: 210, 29: 210, 31: 1340}
pairwise-legal profile sets: 39 of which radius 1: 24 splitter decompositions checked: 1728
F2 degree<=2 rows, D=2, c=2: 214 profiles, 3792 triples with radius>2, least monomial count 7
F2 three-row path c=1: radius 1, failure below radius, live dimensions [2, 1]
F2 three-row path c=2: radius 3, failure below radius, live dimensions [6, 4, 3, 2]
F2 three-row path c=3: radius 5, failure below radius, live dimensions [10, 7, 6, 5, 4, 2]
F2 three-row path c=4: radius 7, failure below radius, live dimensions [14, 10, 9, 8, 7, 5, 4, 2]
Artin path D=2 c=1: local radius 1, full 2, first reached at 3
Artin path D=3 c=2: local radius 2, full 4, first reached at 4
Artin path D=7 c=4: local radius 4, full 8, first reached at 8
Artin path D=23 c=17: local radius 17, full 34, first reached at 24
Artin path D=2 c=1: forced publication dates over all degree<=2 splits: {3: 4194304, 4: 4194304, 5: 8388608}
```

</details>

<a id="barriers-13"></a>
### 16.11　上界の証明をどこまで進めたか

[反証済み no-go] **第一の方法、全成分を同じ日から用意する。**
(15.25) の証明は、まずどの要求でもどの成分にも使える位置を確保し、
その後で局所試験の幅だけシフトして一つの辺から係数を出す。
(16.3) をこの方法で示すための $E_D\le c+d(k^-,c)$ は
§15.22 の三方向で $2c>c$ となって破れる。しかもその例では $B_e$ の指数も $2c$ である。
一つの制限を満たしているためにもう一つの制限も自動的に満たすという重なりを失った。
**より強い補助命題の反証**であり、(16.3) の反証ではない。

[反証済み no-go] **第二の方法、一成分で閉じるイデアルを各成分にそのまま使う。**
$J=J(k,c)$ に対し、一成分の検査では全ての $L$ で $J=(J:L)L$ が成立する。
任意の列から各座標を取り出したイデアルを $\widehat L$ とすると、
$(J^{\oplus D}:L)=(J:\widehat L)$ である。従って各辺にこれを掛ければ、
出力の全座標を合わせたイデアルは $J$ と一致する。全座標が別々に再使用可能なら
$s^{c+d(k,c)}$ を一つの辺だけで出せる。しかし $D=2,\ c=1,\ k=\mathbb Z/8$ で
$J=(s,2)$、$L=R^2+2s^{-1}R e_1$ とする。
商は $(s,4)$ になり、第二成分の 2 が出ない。一辺でも非対称な列で壊れる。
さらに $s^{c+d(k,c)}$ 自体が目標 $s^{2c+d(k^-,c)}$ より
**早すぎる**ことがある。この環で前者の指数は 2、(15.5) の下限は 3 である。
これは対角のイデアルの一律の充足を反証し、個別の $Z$ を求める方法は残す。

[反証済み no-go] **第三の方法、付値での構成を鋭くする。** §15.8 は一度に全成分を扱える。
ただし $A$ の代わりに同じ剰余を持つ小さい環を使い
$s^{-d_I}M_I$ を全てその環に入れるには、定数と $s^{-c}\mathfrak m$ だけの試験でも
$s^{-c}\mathfrak m$ を丸ごと添加する必要がある。積で閉じれば元の $A$ が必要になる。
法 $2^{16}$、幅 3 では $\mathfrak m^{15}s^{-45}$ の極まで含み、
(16.4) の 48 が残る。§15.13 の一成分の閉包 $Q$ への置換は、既に法 8、幅 1 で
$Q=R+4s^{-1}R$ に $2s^{-1}$ が入らず止まる。個々の列を別の重みで扱う余地がある。
**同じ正規化を使う一手の失敗**である。

[開予想] **$b=d$ について。** §15.16 の単元の作用で $s$ の各次数を取り出せたのは、
剰余で十分に異なる点があるときである。剰余体が二元体なら二つの次数の
係数行列さえ剰余で階数 1 となる。無限体へ移ってから戻すには全ての
$L$ についての試験の保存を別に示す必要がある。実際に $h=6,c=4$ の等標数で
二元体の $F_1$ は 21 だが、十分大きい体では (15.11) の 22 になる。
単項式の試験で生成しようとするもう一つの方法は、§15.15 の $h=11,c=6$ で
任意の二項を許しても $Q$ の極が 39 と 40 に分かれた。
前者は有限体への降下の一手、後者は閉包を計算する試験を減らす命題の失敗である。

[有限計算で支持された予想] **もう一つの独立検査。** 幅 1 の場合に限って
§16.3 の全要求数の探索を、更新の右辺全体を求めずに行った。
各次数の $Z$ の部分加群を $X_i$ とする。$X_i$ の極大部分加群 $H$ にまで
縮められるラベル集合を、$X_{i-1},X_i,X_{i+1}$ と各イデアルの作用で列挙する。
$X_{-1}=0$、試す指数 $q$ 以上で $X_i=V$ と置く。
全ラベル $B$ は $L=R^D+s^{-1}RB$ に対応し、
$A_i=\{a:aV\subseteq X_i,\ aB\subseteq X_{i-1}\}$ とすると条件は
$A_i V+A_{i+1}B\subseteq H$ である。
$s^q$ が使えない要求は、全辺で $B\not\subseteq X_{q-1}$ となる要求と同値である。
制約を満たす更新のたびに、その上限が後でさらに縮むことを許した。

[有限計算で支持された予想] これにより (15.7) を剰余体が二元体の等標数、
二成分で七層まで、三成分で三層まで比較し、全て予測の上限に収まった。
$k=\mathbb F_2[x,y]/(x^4,xy,y^3)$ では二成分で全 3,031 ラベル、制約を区別して
13,815 状態を調べ、$\gamma_2\le3$ を得た。
この環の $k^-$ は $x^3=xy=y^2=0$ であり、$J=(s,x,y)$ となる。
実際、$L=R+s^{-1}I$ で $I$ が極大イデアル以下なら
$(J:L)$ は $s,y,x^2$ を含み、$I$ に $x$ の係数を持つ元があれば
$s$ を掛けて残る $x$ を得られる。なければ $x$ 自体も商に入る。
$I=k^-$ なら $L=s^{-1}R$ である。§15.23 と合わせ $b=d=1$ となり、
(16.4) の下限も 3 である。

<details>
<summary>各日を一つずつ縮める検査</summary>

[有限計算で支持された予想] 同じ $X$ でより緩い制約が既に探索済みなら省く。制約の集合を包含で整理し、同じかそれより小さい許可集合を持つ場合の通過だけを使う。出力の count は制約も区別した探索数、states は区別しない数、best は除いた長さの最大。探索を打ち切ると検査に失敗する。

```python
"""Exhaustive c=1, all labels (off-diagonal included), all n, all stars.
Here k=F_2[t]/(t^l), or an indicated finite monomial local algebra.
For c=1 every L has form R^D+s^-1 B, B <= k^D, and iteration is graded.
A grade may shrink to a maximal submodule H only if a star forces it:
for every B on this star, A_i k^D + A_(i+1) B <= H, where
A_i = {a : a k^D <= X_i, a B <= X_(i-1)}.
All such star constraints can coexist iff their allowed sets of labels have
nonempty intersections in every family of <= D. They then give a complete
D-uniform hypergraph by labeling each edge from the intersection. A star
can exclude s^q exactly when no label on it satisfies B <= X_(q-1).
"""
import itertools as it
from functools import lru_cache

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b
def vector_basis(vs):
    rows={}
    for u in vs:
        while u and u.bit_length() in rows:u^=rows[u.bit_length()]
        if u:rows[u.bit_length()]=u
    return tuple(rows.values())
def span(vs):
    w=[0]
    for v in vs:
        w.extend([j^v for j in w])
    return sum(1<<j for j in w)
def ring_monomials(ell,ring):
    if ring=='chain':return [(i,) for i in range(ell)]
    if ring=='parallel':return [(i,0) for i in range(ell-1)]+[(0,1),(0,2)]
    raise ValueError(ring)
def main(d,ell,ring,q,limit,verbose,tail):
    mons=ring_monomials(ell,ring);l=len(mons);dim=l*d
    if dim>15:raise ValueError("large")
    mats=[]
    for m in mons:
        r=[]
        for i in range(dim):
            prod=tuple(a+b for a,b in zip(m,mons[i%l]))
            r.append(1<<(mons.index(prod)+l*(i//l)) if prod in mons else 0)
        mats.append(r)
    def mul(v,a):
        x=0
        for b in bits(a):
            for i in bits(v):x^=mats[b][i]
        return x
    @lru_cache(None)
    def basis(X):
        return vector_basis(bits(X))
    @lru_cache(None)
    def downs(X):
        v=basis(X)
        t=vector_basis(mul(k,1<<i) for i in range(1,l) for k in v)
        r=vector_basis(t+v)[len(t):]
        out=[]
        for j in range(1,1<<len(r)):
            h=next(bits(j))
            out.append(span(t+tuple(x^(r[h] if j>>i&1 else 0) for i,x in enumerate(r) if i!=h)))
        return tuple(out)
    top=(1<<(1<<dim))-1
    cat=[top];vs=set(cat)
    for X in cat:
        for H in downs(X):
            if H not in vs:
                vs.add(H);cat.append(H)
    full=(1<<len(cat))-1
    print(f'{d=} {ell=} {ring=} {l=} labels={len(cat)}',flush=True)
    # Representatives for principal ideals, since membership in ideals is all we test.
    repre={}
    for a in range(1,1<<l):
        repre.setdefault(span(vector_basis(mul(a,1<<j) for j in range(l))),a)
    aa=list(repre.values())
    prod={a:[sum(1<<i for i in set(mul(v,a) for v in basis(X))) for X in cat] for a in aa}
    @lru_cache(None)
    def maps(a,X):
        return sum(1<<i for i,B in enumerate(prod[a]) if B&X==B)
    @lru_cache(None)
    def core(X):
        return tuple(a for a in aa if all(X>>(a<<(j*l))&1 for j in range(d)))
    @lru_cache(None)
    def op(Y,X,Z,H):
        m=full
        for a in core(X):
            if a not in core(H):m&=~maps(a,Y)
        for a in core(Z):
            m&=~(maps(a,X)&~maps(a,H))
        return m
    def compatible(F,s):
        if not s:return False
        if d==2:return all(s&f for f in F)
        for sub in it.combinations(F,min(d-1,len(F))):
            a=s
            for f in sub:a &= f
            if not a:return False
        return True
    def restrict(F,s):
        if any(s&f==f for f in F):return F
        return tuple(sorted([f for f in F if s&f!=s]+[s]))
    def show(F):
        if d==2 and len(F)>=2:
            return [(i,j,basis(cat[next(bits(F[i]&F[j]))])) for i,j in it.combinations(range(len(F)),2)]
        return [[basis(b) for i,b in enumerate(cat) if f>>i&1] for f in F]
    def fmt(x):return tuple(tuple(basis(y)) for y in x)
    count=0;seen={};best=0
    def dfs(x,F,path):
        nonlocal count,best
        if count>=limit:raise OverflowError
        bad=full^maps(1,x[-1])
        if tail>=0 and any(y!=top for y in x[tail:]):return path,show(F)
        if tail<0 and compatible(F,bad):return path+[(fmt(x),-1)],show(restrict(F,bad))
        ext=(1,)+x+(top,);o=[]
        for i in range(q-1,-1,-1):
            for H in downs(x[i]):
                m=op(*ext[i:i+3],H)
                if not compatible(F,m):continue
                y=tuple(z&H if j<=i else z for j,z in enumerate(x))
                if any(f&m==f for f in F):
                    return dfs(y,F,path+[(fmt(x),i)])
                o.append((i,m,y))
        bucket=seen.setdefault(x,{})
        def dominated(trie):
            if -1 in trie:return True
            for a,t in trie.items():
                if any(a&b==b for b in F) and dominated(t):return True
            return False
        if dominated(bucket):return None
        for a in sorted(F,key=int.bit_count):bucket=bucket.setdefault(a,{})
        bucket[-1]=True;count+=1
        h=sum(dim-len(basis(z)) for z in x)
        if h>best:
            best=h
            if verbose:print('best',best,fmt(x),len(F),count,flush=True)
        for i,s,y in o:
            r=dfs(y,restrict(F,s),path+[(fmt(x),i)])
            if r:return r
    try:r=dfs((top,)*q,(),[])
    except OverflowError:r='limit'
    print(f'{d=} {ell=} {ring=} {q=} {count=} states={len(seen)} {best=}',flush=True)
    assert r is None

for d in (2,3):
    for l in range(2,8 if d==2 else 4):
        q=1+next(j for j in range(l) if j*(j+1)//2>=l-1)
        main(d,l,'chain',q,100000,False,-1)
main(2,5,'parallel',3,100000,False,-1)
```

```text
d=2 ell=2 ring='chain' l=2 labels=15
d=2 ell=2 ring='chain' q=2 count=13 states=11 best=2
d=2 ell=3 ring='chain' l=3 labels=37
d=2 ell=3 ring='chain' q=3 count=51 states=30 best=6
d=2 ell=4 ring='chain' l=4 labels=83
d=2 ell=4 ring='chain' q=3 count=191 states=73 best=7
d=2 ell=5 ring='chain' l=5 labels=177
d=2 ell=5 ring='chain' q=4 count=793 states=176 best=13
d=2 ell=6 ring='chain' l=6 labels=367
d=2 ell=6 ring='chain' q=4 count=3332 states=401 best=16
d=2 ell=7 ring='chain' l=7 labels=749
d=2 ell=7 ring='chain' q=4 count=14140 states=886 best=18
d=3 ell=2 ring='chain' l=2 labels=129
d=3 ell=2 ring='chain' q=2 count=478 states=114 best=4
d=3 ell=3 ring='chain' l=3 labels=802
d=3 ell=3 ring='chain' q=3 count=9120 states=703 best=9
d=2 ell=5 ring='parallel' l=6 labels=3031
d=2 ell=5 ring='parallel' q=3 count=13815 states=714 best=9
```

</details>

<a id="prepared"></a>
### 16.12　一成分では未証明の等号を使わなくてよい

[紙上証明済み・査読通過] **剰余を用いた別の切り戻し。** 独立検査で得た改善である。
$B_e$ の剰余の位数の最小を $v_e$ とし、$g'$ を $v_e$ の全要求・全ラベル族での上限とする。
(16.9) の右辺で $g$ を $g'$ に替えられる。特に一成分では、一般の可換 Artin 局所環で
$$
          F_1(k,c;q)=\max\{2c-1+b(k,c),\,q+d(k,c)\}.                        \tag{16.14}
$$
$J$ がどの $Z$ にも含まれ $s^cJ\subseteq B_e$ だから $g'\le c+b$、
下限は (15.21) と (16.9) である。$b=d$ の真偽から値を切り離した。
多成分の (16.3) の上限はまだ残っている。

[紙上証明済み・査読通過] **証明。** $r\ge\max(q+E,c-1+g')$ とし、$X=\{x\in k[t]^D:s^r x\in Z\}$ とする。
各要求である一つの $(Z:L_I)$ に剰余の位数 $v_e$ の元がある。
Weierstrass の準備により、この商はモニックな $v_e$ 次の多項式 $p(s)$ で
$p\bmod\mathfrak m=s^{v_e}$ となるものを含む。実際、剰余の単元を除き、低い次数の項だけを
$\mathfrak m^i$ ごとに順次残し、高い次数の誤差は $s^{v_e}$ の倍数として
単元に吸収すれば、$\mathfrak m^h=0$ で終わる。同様に任意の級数を $p$ で割って
次数 $v_e$ 未満の一意な余りを取れる。二つの表示の差を各層で比較すれば一意性が従う。

[紙上証明済み・査読通過] $s^r x$ の (15.24) の表示で、各 $W_I$ の列に掛かる級数を
$s^c p$ で割った余りに替える。列との積の誤差は一つずつ $p R^D\subseteq Z$ に入る。
各余りは次数 $c+v_e-1$ 以下。列は $s$ の正次数を持たず、積は $Z$ にあるので
負次数もない。入力との差は次数 $r$ 以下の $p R^D$ の元である。
多項式としても $p$ で割り切れる。各座標をそのまま先ほど選んだ一辺の
定数列に掛けると、その係数は $(Z:L_I)$ に入り、ほかのどの列に掛けても
次数 $0,\ldots,r$ に収まる。最後に $s^{-r}$ を掛けて戻すと (15.10) の表示ができた。
この方法では級数を切った誤差を全辺の係数で同時に処理する必要がない。

<details>
<summary>多項式の入力位置と逆向きの全試験を別々に計算する</summary>

[有限計算で支持された予想] 二元体、その冪零拡大と整数の剰余。初期位置を 0 から 3 まで増やす。後半は四種類以上の要求を組み合わせた例と二成分の幅一。終端の負のシフトと通常の多項式での消去を比較する。

```python
"""Independent exact finite tests for the polynomial and infinity games.

No third-party packages. The additive groups of these rings are free over
Z/(2^r). Every submodule is represented by additive generators. The universal
issuing game on a family U_I of local invariant modules is
    W = sum_{I contains e} (W : U_I) U_I
for each request e. Coefficients in the polynomial game are polynomials.
For the infinity game pass to k[[s]] / s^C, use t^j to denote s^(C-1-j),
and allow the coefficient of a local generator to start at t^(-c).
The check that s^(C-1) k^D lies in the truncated answer certifies this
cutoff: multiplying the lifts by s then gives all of s^C R^D by Nakayama.
The short set is used below.
"""
from itertools import product, combinations
from functools import lru_cache
import sys

class Ring:
    def __init__(self,name,m=2,exps=(1,)):
        self.name,self.m,self.exps=name,m,exps
        self.labels=list(product(*(range(i) for i in exps)))
        self.b=len(self.labels)
        self.one=(1,)+(0,)*(self.b-1)
        self.zero=(0,)*self.b
        self.elems=list(product(range(m),repeat=self.b))
        self.basis=[tuple(int(i==j) for i in range(self.b)) for j in range(self.b)]
        self.rules=[]
        for i,p in enumerate(self.labels):
            for j,q in enumerate(self.labels):
                z=tuple(x+y for x,y in zip(p,q))
                if z in self.labels:
                    self.rules.append((i,j,self.labels.index(z)))
        self.tables={(x,y):self.mul(x,y) for x in self.basis for y in self.elems}
    def mul(self,x,y):
        r=[0]*self.b
        for i,j,k in self.rules:r[k]+=x[i]*y[j]
        return tuple(x%self.m for x in r)
    def scalar(self,x,v):
        b=self.b
        return sum((self.tables[x,v[i:i+b]] for i in range(0,len(v),b)),())
    def __repr__(self):return self.name

def unit(n,i):
    return (0,)*i+(1,)+(0,)*(n-i-1)

def eliminate(k,rows,cols,keep=False):
    """Howell-style elimination. If !keep return the nonpivot tails."""
    m=k.m
    live=[v for v in rows if any(v)]
    piv=[]
    for j in range(cols):
        if not live:break
        a=min(((z[j]&-z[j],i) for i,z in enumerate(live) if z[j]),default=None)
        if not a:continue
        p,i=a
        v=live.pop(i)
        inv=pow(v[j]//p,-1,m)
        if inv!=1:v=tuple(inv*x%m for x in v)
        for i,w in enumerate(live):
            if w[j]:
                f=w[j]//p
                live[i]=tuple((x-f*y)%m for x,y in zip(w,v))
        if p>1:live.append(tuple((x*(m//p))%m for x in v))
        if keep:piv.append(v)
    return tuple(piv) if keep else tuple(v[cols:] for v in live if any(v[cols:]))

def basis(k,rows,n):return eliminate(k,rows,n,True)
def contains(k,W,v):
    for u in W:
        j=next(i for i,x in enumerate(u) if x)
        if v[j]:
            a,r=divmod(v[j],u[j])
            if r:return False
            v=tuple((x-a*y)%k.m for x,y in zip(v,u))
    return not any(v)
def size(k,W):
    r=1
    for v in W:r*=k.m//next(x for x in v if x)
    return r

def all_U(k,D,c):
    """Enumerate all invariant modules U inside P_c containing constants."""
    d=D*k.b; n=d*c
    vs=list(product(range(k.m),repeat=n))
    queue=[()]
    seen={frozenset({(0,)*n})}
    for B in queue:
        yield B
        for v in vs:
            if contains(k,B,v):continue
            T=basis(k,B+tuple(k.scalar(a,v) for a in k.basis),n)
            key=frozenset(x for x in vs if contains(k,T,x))
            if key not in seen:
                queue.append(T)
                seen.add(key)

@lru_cache(None)
def operators(k,D,c,U,h,infty):
    """Joint candidate maps and dimensions. h=C-1 for the infinity game."""
    d=D*k.b; n=(h+1)*d; q=n+c*d
    gs=[unit(d,j*k.b)+(0,)*(c*d) for j in range(D)]+[(0,)*d+v for v in U]
    maps=[]
    for j in range(-c if infty else 0,h+1):
        for x in k.basis:
            out=[]
            for g in gs:
                y=k.scalar(x,g)
                if j<0:y=y[-j*d:]
                else:y=(0,)*(j*d)+y
                out.extend(y+(0,)*(q-len(y)))
            maps.append(tuple(out))
    return tuple(maps),len(gs),q,n

def image(k,D,c,U,h,infty,W):
    M,r,q,n=operators(k,D,c,U,h,infty)
    rows=[]
    for i in range(r):
        for w in W:rows.append((0,)*(q*i)+w+(0,)*(q*(r-i)-n))
    f=len(M)
    rows=[w+(0,)*f for w in rows]+[v+unit(f,i) for i,v in enumerate(M)]
    ker=eliminate(k,rows,q*r)
    ret=[]
    for a in ker:
        p=tuple(sum(x*y for x,y in zip(a,col))%k.m for col in zip(*M))
        ret.extend(p[j*q:j*q+n] for j in range(r))
    return basis(k,ret,n)

def fixed(k,D,c,requests,h,infty=False):
    n=(h+1)*D*k.b
    W=tuple(unit(n,i) for i in range(n))
    cache={}
    while True:
        orig=size(k,W)
        for req in requests:
            acc=[]
            for U in req:
                key=(W,U)
                if key not in cache: cache[key]=image(k,D,c,U,h,infty,W)
                acc.extend(cache[key])
            W=basis(k,acc,n)
            if not W:return -1
        if size(k,W)==orig:break
    for j in range(h+1):
        if any(not contains(k,W,unit(n,j*D*k.b+l*k.b)) for l in range(D)):
            return j-1
    return h

def test(k,D,c,requests,C,qs=range(4)):
    E=C-1-fixed(k,D,c,requests,C-1,True)
    assert E<C, "Need a larger cutoff"
    data=[]
    h=0
    for q in qs:
        h=max(h,q)
        while fixed(k,D,c,requests,h)<q:
            h+=1
            if h>q+E+2*c:raise AssertionError((k,D,c,h,E))
        data.append(h)
    return E,data,[max(data[0],q+E) for q in qs]

def scalar_tests(k,c,C):
    us=list(all_U(k,1,c))
    requests=[(u,) for u in us]
    a=test(k,1,c,requests,C)
    print(k,'D=1','c=',c,'modules=',len(us),'E, F, conjecture',a,flush=True)
    assert a[1]==a[2]

def d2_extreme(k,c,h,infty=False,verbose=False):
    """Exhaust all distinct images with pairwise-intersecting request supports.

    A support S at a state W may be enlarged to contain every U with image
    inside the next state. Pairwise intersections suffice because one may
    assign to the edge ij any U in S_i intersect S_j. Repeated requests may
    be copied, which also permits a family with fewer than two requests.
    """
    D=2; n=(h+1)*D*k.b
    us=list(all_U(k,D,c))
    full=tuple(unit(n,j) for j in range(n))
    def contained(V,W):
        return all(contains(k,W,v) for v in V)
    @lru_cache(None)
    def jumps(W):
        images=[image(k,D,c,u,h,infty,W) for u in us]
        states={0:()}
        for U in images:
            for t,V in list(states.items()):
                if not t or not contained(U,V):
                    B=basis(k,V+U,n)
                    tag=sum((1<<i) for i,T in enumerate(images) if contained(T,B))
                    states[tag]=B
        return sorted(((size(k,V),t,V) for t,V in states.items() if t and size(k,V)<size(k,W)),key=lambda v:v[0])
    best=[h,None]
    seen=set()
    def dfs(W,previous):
        state=(W,previous)
        if state in seen:return
        seen.add(state)
        j=0
        while j<=h and all(contains(k,W,unit(n,j*D*k.b+l*k.b)) for l in range(D)):j+=1
        if j-1<best[0]:
            best[:]=j-1,previous
            if verbose:print('candidate',best,flush=True)
        if best[0]<0:return
        for _,t,V in jumps(W):
            if all(t&r for r in previous):
                ps=tuple(sorted(set(previous)|{t}))
                dfs(V,ps)
            if best[0]<0:return
    dfs(full,())
    if verbose:print('visited',len(seen),jumps.cache_info())
    return best[0],None if best[1] is None else [tuple(u for i,u in enumerate(us) if (t>>i)&1) for t in best[1]]

def witness(k,D,c):
    # Four supports on labels A, B, D, F, plus D-2 extra coordinates.
    # Each label is the positive-degree part of a k-submodule containing k^D.
    def term(i,x,tilted=False):
        v=k.zero*i+x+k.zero*(D-i-1)
        return (k.zero*(D*max(c-2,0))+
            (v if tilted else k.zero*D)*(c>1)+v)
    radical=[u for u in k.elems if u[0]%2==0 and u!=k.zero]
    def nil(i):
        return basis(k,[term(i,x) for x in radical],k.b*D*c)
    a=(term(1,k.one),); b=nil(1); d=nil(0); f=(term(0,k.one,True),)
    aux=[(term(j,k.one),) for j in range(2,D)]
    reqs=[(a,b),(a,f),(a,d),(b,d,f)]
    # A D-subset containing all extra requests uses the one common label
    # of its pair of original requests. If an extra request is missing,
    # choose its extra coordinate. Enlarging support sets can only help.
    out=[r+tuple(aux) for r in reqs]
    for i in range(len(aux)):
        out.append((a,b,d,f)+tuple(aux[:i]+aux[i+1:]))
    return out

def run(long=False):
    rings=[Ring('F2'),Ring('Z/4',4),Ring('Z/8',8),Ring('dual',2,(2,)),
        Ring('F2[x]/x^3',2,(3,)),Ring('F2[x,y]/(x^2,y^2)',2,(2,2))]
    for k in rings:
        for c in [1,2]:
            if c==2 and len(k.elems)>8:continue
            scalar_tests(k,c,1+c*((k.m.bit_length()-2)+sum(e-1 for e in k.exps)))
    f2=rings[0]
    local=test(f2,1,2,[(((0,1),),)],1,range(5))
    print('fixed-system counterexample',local,flush=True)
    assert local==(0,[2,3,3,3,4],[2,2,2,3,4])
    for k,D,c,ell in [(rings[1],2,2,2),(rings[2],2,2,3),(rings[2],3,2,3),
                     (rings[-1],2,1,3)]:
        reqs=witness(k,D,c)
        H=(ell+1)*c-1
        bad=fixed(k,D,c,reqs,H-1); good=fixed(k,D,c,reqs,H)
        print(k,'D=',D,'c=',c,'lower witness H=',H,
            'largest q won at H-1 and H:',bad,good,flush=True)
        assert bad<0<=good
    for k,E,H in [(f2,1,1),(rings[1],1,2),(rings[3],1,2)]+(
            [(rings[2],2,3)] if long else []):
        top=d2_extreme(k,1,E,True)[0]
        bad=d2_extreme(k,1,H-1)[0]
        good=d2_extreme(k,1,H)[0]
        assert top==0 and bad<0 and good==H-E
        print(k,'D=2 c=1 exhaustive E and F(0)',E,H,flush=True)
    if long:
        scalar_tests(rings[1],3,4)
        scalar_tests(rings[3],3,4)
        scalar_tests(Ring('Z/16',16),2,7)
if __name__=='__main__':run(False)
```

```text
F2 D=1 c= 1 modules= 2 E, F, conjecture (0, [1, 1, 2, 3], [1, 1, 2, 3])
F2 D=1 c= 2 modules= 5 E, F, conjecture (0, [3, 3, 3, 3], [3, 3, 3, 3])
Z/4 D=1 c= 1 modules= 3 E, F, conjecture (1, [2, 2, 3, 4], [2, 2, 3, 4])
Z/4 D=1 c= 2 modules= 15 E, F, conjecture (2, [5, 5, 5, 5], [5, 5, 5, 5])
Z/8 D=1 c= 1 modules= 4 E, F, conjecture (1, [2, 2, 3, 4], [2, 2, 3, 4])
Z/8 D=1 c= 2 modules= 37 E, F, conjecture (3, [6, 6, 6, 6], [6, 6, 6, 6])
dual D=1 c= 1 modules= 3 E, F, conjecture (1, [2, 2, 3, 4], [2, 2, 3, 4])
dual D=1 c= 2 modules= 15 E, F, conjecture (2, [5, 5, 5, 5], [5, 5, 5, 5])
F2[x]/x^3 D=1 c= 1 modules= 4 E, F, conjecture (1, [2, 2, 3, 4], [2, 2, 3, 4])
F2[x]/x^3 D=1 c= 2 modules= 37 E, F, conjecture (3, [6, 6, 6, 6], [6, 6, 6, 6])
F2[x,y]/(x^2,y^2) D=1 c= 1 modules= 7 E, F, conjecture (2, [3, 3, 4, 5], [3, 3, 4, 5])
fixed-system counterexample (0, [2, 3, 3, 3, 4], [2, 2, 2, 3, 4])
Z/4 D= 2 c= 2 lower witness H= 5 largest q won at H-1 and H: -1 3
Z/8 D= 2 c= 2 lower witness H= 7 largest q won at H-1 and H: -1 3
Z/8 D= 3 c= 2 lower witness H= 7 largest q won at H-1 and H: -1 3
F2[x,y]/(x^2,y^2) D= 2 c= 1 lower witness H= 3 largest q won at H-1 and H: -1 1
F2 D=2 c=1 exhaustive E and F(0) 1 1
Z/4 D=2 c=1 exhaustive E and F(0) 1 2
dual D=2 c=1 exhaustive E and F(0) 1 2
```

</details>

<a id="ordinary-deployment"></a>
## 17　出荷してからも処理できるか

### 17.1　少ない個数で再現する（追加の検算前）

[開予想] **判別。** 16 ビットの二系列で、試験は二要求ずつ 3 日、
要求は 12 個以下。翌日の (16.12) も課す。通常の当日込み四週（28 日分）に
収まるという §15.18 の予測を、候補 **三つ以下**、等式三本以下にまで押し広げる。
(15.1) が全ての係数と読取りを明示するためだけに日数を必要としたのなら、
発行しない値を組み替えて 26 より小さい半径にできるかもしれない。
これまでに使った試験の列を流用し、公開する関係そのものを変える。
係数と全候補を同時に検査する (15.10) とは独立に、等式の像で最小半径を調べる。

[開予想] 入力を $(a,b)$、名前順の出力を $(a_j,b_j)$ とする。
全ての値は $k[t]$ にある。書かれていない成分は自由。$k=\mathbb Z/(2^h)$。
遅れと係数の変換をまとめた列を $w$ とし、次の三種類を用意する。

| 要求 | 条件 | 候補数 |
| --- | --- | --- |
| 二つに分ける | $b=a_1+2t^c a_2$ | 2 |
| 遅らせる | $b_1=2t^c a$ | 1 |
| $w$ で配分する（一列で一要求） | $a_2=w a_1,\quad a_3=w b_1,\quad b_3=t^c(a-b_1-a_2)$ | 3 |

[開予想] 16 ビットでは $w=2t^3,2t^2,4t^3,4t^2,8t^3,16t^3,t+2t^3,t^2,t^3$。
併せて $h=4,c=2$ で $2t,2t^2,t,t^2$ の六要求も使う。
第二系列に送った値が前の系列で使えないのなら、全体で前者 26、後者 8 が必要になると予測する。
二つの系列をまとめる一候補への読取りによりどちらかでも 25、7 で通れば、この下限の説明を退ける。
同じ列で三つの候補を一つにした場合、単純な一成分の (15.22) の下限がそのまま残るかも比較する。

[開予想] **実装の比較。** 通常と八週まで広げた場合で、受け取る行列、
局所試験の検査、発行部品の生成、発行の記憶と通信と演算を同じ単位で数える。
各要求で候補 4 個、等式 10 行までの範囲と、1,024 個、2,050 行までの範囲を測る。
局所試験から部品を作る場合と、一般の式を直接消去する場合で、
同じ入力に対し一方が半径 26 で失敗するかも調べる。
両方とも一つの入力で成功するだけでは一律保証は主張しない。

<a id="three-names"></a>
### 17.2　三候補で予測どおりの日数になる

[紙上証明済み・査読通過] **二要求ずつの試験。** 各対に二つの定数列に加えて、次の一列を持たせた空間を使う。
分ける要求と遅らせる要求なら $(0,2t^c)$、分ける要求と $w$ なら $(w,0)$、
それ以外は $(0,t^c)$。分ける要求では第二座標の定数を第一候補へ、
$2t^c$ の一列は係数 1 として第二候補へ渡す。遅らせる要求では第一座標は定数なのでそのままよい。
$w$ の要求で $(w,0)$ を使えるなら $a=f+wg$ を定数二つで表示して $b_1=f,a_1=g$ とする。
それ以外の対では $a$ が定数なので $b_3=t^c a$ だけ出す。これで毎期どの候補も選べる。

[紙上証明済み・査読通過] **三つの役割。** 半径 $r$ の任意の戦略での全状態の $k$ 線形包を両成分に射影し、
$H,K$ とする。分ける要求と遅らせる要求から
$$
                        2t^c H\subseteq K\subseteq H+2t^c H .
$$
従って $H$ は法 $2^{h-1}$ では次数 $r-c$ 以下となる。
$P=RH$ とし、$w$ の要求で $f=b_1,\ g=a_1,\ p=a-f-wg$ と置く。
$$
               g,wg,wf\in H,\qquad t^c p\in K,\qquad p\in s^c H+2H.
$$
特に $f=a-wg-p\in P$。$L=R+Rw$ とすると $f,g\in(P:L)$ であり、
$P\subseteq (P:L)L+s^c P+2P$。$s^c P\subseteq(P:L)$ と 2 の冪零性で
$P=(P:L)L$ を得る。$f$ に $H$ への所属を課す必要はなかった。

[紙上証明済み・査読通過] §15.17 の残りの二日幅の議論も通る。
法 2 での $H$ の最大次数を $n_0$ とすれば $p$ は $n_0-c$ 以下。
$w=t^c$ の $f,g$ も $wf,wg$ から同じ上限になる。
従って $n_0-c$ より大きく $c$ より小さい位置に値がない。
$w=t^{c-1}$ では $a$ の $n_0$ 次が非零なら $g$ の $n_0-c+1$ 次が非零だから、
$n_0\ge 2c-1$ となる。
法 $2^{h-1}$ で $s^{r-c}P$ の像に対して、実際に使った $w$ だけでの (15.19) を適用できる。

[有限計算で支持された予想] 法 $2^{15}$ で必要な剰余次数は 18、法 8 では 3
（[§15.15](#sparse-columns) の整数検査と §15.17）。
従って $r\ge c+n_0+18$ または $c+n_0+3$。それぞれ 26、8 が下限となる。
この計算は候補の値を決める手続きについての仮定を使わない。

[紙上証明済み・査読通過] **読取りを制限した場合。** 全候補を変えず、必ず一番目だけが次に来るとすると、
最小半径は $c$。第一座標が定数なら $w$ の要求で第三候補の第二座標だけに送る。
第二座標が定数か $2t^c$ の定数倍なら、分ける要求で後者を第二候補に渡せる。
遅らせる要求は第一座標が定数のままなので足りる。単位入力で遅らせると $c$ が必要である。
§17.1 で三つから一つへ変える比較は、後続への経路を一つに減らした。
後の二つも等式と費用に含める。

[紙上証明済み・査読通過] **等式を直接検査する方法。** 半径内から始めた部分加群 $X$ に対し、
要求 $e$ で $X$ に値を全て戻せる入力だけを残す。
$X$ の各生成元 $v$ の $(v,A_e v)$ と各 $(0,B_{ej} v)$ の張る部分加群を作り、
後ろの座標が零の部分だけを取る。軸の消去は §15.15 と同じく、
軸を消す元を掛けて出る列を再び入れる。高い座標から順に消せるので、
低い座標だけに軸を持つ列で必要な部分が得られる。これは (15.10) を使わず、
法の零因子を許したまま入力ごとに全ての分け方を許す。
読取りを一つに絞る検査では、残りの候補に半径だけを課す。
縮小した段で入力と要求の組を覚えておけば、§16.10 の降下を使って
実装が何を出すかに応じた選択ができる。

[有限計算で支持された予想] **三候補版の実行。** 16 ビットで全 55 対が 3 日で通る。
半径 25 では 104 回の真の縮小で単位を失い、26 では 95 回で長さ 600 の空間に達する。
その 54 本の生成列に対する全応答 1,620 本を作った。
どの実装でも前者の 104 回以内に 26 日目以降を強制できる。
今回の実装は外部の選択に 12 回答えるまでに 26 日目へ達し、
翌日の報告で 27 日目に 32768 が出た。発行した全候補と 32 バイトの見出しは
一回で最大 356 バイト、12 回で 4,056 バイトであった。
この数には入力、後の指定、翌日報告の転送は含めていない。全てを含む料金は §17.5 で求める。
4 ビット、六要求の方も最小は 8 だった。

<details>
<summary>三候補と一つの読取りの比較、入力から報告まで</summary>

[有限計算で支持された予想] 各要求を行列の作用で与える。下限で得た縮小を逆にたどり、既に外に出た段は飛ばす。応答を全座標の列に直して送り、受信後に同じ値が得られることを確かめる。

```python
# Series are interleaved. Row j at date i is key 3*i+j.
from itertools import combinations
from struct import pack,unpack
from random import Random

MOD=65536
def plus(v,a,w):
    if a%MOD:
        for j,x in w.items():
            b=(v.get(j,0)+a*x)%MOD
            if b:v[j]=b
            else:v.pop(j,None)
def scale(v,a):
    y={}
    plus(y,a,v)
    return y
class Frame:
    def __init__(self):
        self.B={}
        self.C={}
    def push(self,v,c=None):
        v=v.copy()
        c=c.copy() if c else {}
        while v:
            i=max(v);x=v[i];w=self.B.get(i)
            if w and x%w[i]==0:
                a=-(x//w[i])
                plus(v,a,w);plus(c,a,self.C[i])
                continue
            d=x&-x
            a=pow(x//d,-1,MOD)
            v=scale(v,a);c=scale(c,a)
            u=self.C.get(i)
            self.B[i]=v;self.C[i]=c
            if d!=1:self.push(scale(v,MOD//d),scale(c,MOD//d))
            if w is None:return
            v=w.copy();c=u.copy()
    def read(self,v):
        v=v.copy()
        y={}
        while v:
            i=max(v);b=self.B.get(i)
            if not b or v[i]%b[i]:return None
            d=v[i]//b[i]
            plus(v,-d,b);plus(y,d,self.C[i])
        return y
    def length(self):
        return sum(H+1-v[i].bit_length() for i,v in self.B.items())



def init(h,c):
    global H,C,MOD,weights
    H,C,MOD=h,c,1<<h
    weights=[None,None]+([{3:2},{2:2},{3:4},{2:4},{3:8},{3:16},{1:1,3:2},{2:1},{3:1}]
                        if h==16 else [{1:2},{2:2},{1:1},{2:1}])

def K(e):return (2,1)[e] if e<2 else 3
def col(v,i):
    return {j//2:a for j,a in v.items() if j%2==i}
def act(e,node,x):
    # node zero for the input; positive indices for output slots.
    a,b=col(x,0),col(x,1)
    out={}
    def put(row,v,f,k=1):
        for i,r in v.items():
            for lag,z in f.items():
                h=3*(i+lag)+row
                out[h]=(out.get(h,0)+r*z*k)%MOD
    if e==0:
        if node==0:put(0,b,{0:1})
        elif node==1:put(0,a,{0:1})
        else:put(0,a,{C:2})
    elif e==1:
        if node==0:put(0,a,{C:2})
        else:put(0,b,{0:1})
    elif node==0:put(2,a,{C:1})
    elif node==1:
        put(0,a,weights[e],-1)
        put(1,b,weights[e],-1)
        put(2,b,{C:1})
    elif node==2:
        put(0,a,{0:1})
        put(2,a,{C:1})
    else:
        put(1,a,{0:1})
        put(2,b,{0:1})
    return {i:v for i,v in out.items() if v}
def check(e,x,y):
    assert K(e)==len(y)
    total=act(e,0,x)
    for j,v in enumerate(y,1):plus(total,-1,act(e,j,v))
    assert not total
def full(r):
    U=Frame()
    for i in range(2*r+2):U.push({i:1})
    return U

def direct(r,E,first=False):
    X=P=full(r)
    N=2*r+2
    trace=[]
    changed=True
    while changed:
        changed=False
        for e in E:
            Z=Frame()
            def lift(y):return {N+i:v for i,v in y.items()}
            for j in range(1,K(e)+1):
                for x in (P if first and j!=1 else X).B.values():
                    Z.push(lift(act(e,j,x)))
            for x in X.B.values():Z.push(x|lift(act(e,0,x)))
            Y=Frame()
            for i,v in Z.B.items():
                if i<N:Y.push(v)
            if Y.length()<X.length():
                changed=True
                trace.append((e,X))
                X=Y
                if any(X.read({i:1}) is None for i in (0,1)):return None,trace
    return X,trace

def adapter(X,e):
    Y=Frame()
    for j in range(1,K(e)+1):
        for i,x in X.B.items():Y.push(act(e,j,x),{(j,i):1})
    T={}
    for k,x in X.B.items():
        code=Y.read(act(e,0,x))
        assert code is not None
        y=[{} for _ in range(K(e))]
        for (j,i),a in code.items():plus(y[j-1],a,X.B[i])
        check(e,x,y)
        for v in y:assert X.read(v) is not None
        T[k]=y
    return T
def respond(e,x):
    y=[{} for _ in range(K(e))]
    for i,a in X.read(x).items():
        for u,v in zip(y,T[e][i]):plus(u,a,v)
    check(e,x,y)
    return y

def send(e,x,out,step,L):
    # 32 bytes with version, request, slots, outputs, transaction, sequence and reserved data.
    fmt='<4H3Q'
    head=pack(fmt,1,e,L,len(out),27,step,0)
    body=b''.join(pack('<%dH'%(2*L),*(v.get(i,0) for i in range(2*L))) for v in out)
    buf=head+body
    assert unpack(fmt,buf[:32])==(1,e,L,len(out),27,step,0)
    rows=[]
    for i in range(32,len(buf),4*L):
        a=unpack('<%dH'%(2*L),buf[i:i+4*L])
        rows.append({j:b for j,b in enumerate(a) if b})
    assert rows==out
    return len(buf)
def next_day(x,l,r,L):
    z=[0]+[(x.get(2*i,0)*x.get(2*i+1,0)+l*x.get(2*i+1,0)+r*x.get(2*i,0))%MOD for i in range(L)]
    return pack('<%dH'%len(z),*z)

for h,c,r in [(4,2,8),(16,3,26)]:
    init(h,c)
    E=range(len(weights))
    pairs=list(combinations(E,2))
    assert all(direct(c,I)[0] is not None for I in pairs)
    only=next(i for i in range(r+1) if direct(i,E,True)[0] is not None)
    fail,L=direct(r-1,E)
    X,G=direct(r,E)
    print('h c r pairs, first-only',h,c,r,len(pairs),only,flush=True)
    print('failure, success, length',len(L),len(G),X and X.length(),flush=True)
    assert fail is None and X is not None
    X.C={j:{j:1} for j in X.B}
    T=[adapter(X,e) for e in E]
    print('basis',len(X.B),'outputs',sum(len(u) for A in T for u in A.values()))
    x=next({i:1} for i in (0,1) if L[-1][1].read({i:1}) is not None
           and any(L[-1][1].read(y) is None for y in respond(L[-1][0],{i:1})))
    wire=[]
    for e,prev in reversed(L):
        if prev.read(x) is None:continue
        out=respond(e,x)
        wire.append(send(e,x,out,len(wire),r+1))
        x=next(v for v in out if prev.read(v) is None)
        if max(x)>=2*r:break
    assert max(x)//2==r
    daily=next(next_day(x,l,p,r+1) for l,p in [(0,0),(1,0),(0,1)] if any(next_day(x,l,p,r+1)[-2:]))
    print('adversary',len(wire),'wire peak and total',max(wire),sum(wire),'summary day, value',r+1,int.from_bytes(daily[-2:],'little'))
for lead,r in [(2,26),(4,24)]:
    init(16,3)
    weights[8][3]=lead
    E=range(11)
    sig=''.join(str(next(i for i in range(4) if direct(i,I)[0] is not None))
                for I in combinations(E,2))
    assert direct(r-1,E)[0] is None and direct(r,E)[0] is not None
    print('coefficient, pair minima, minimum',lead,sig,r)
```

```text
h c r pairs, first-only 4 2 8 15 2
failure, success, length 14 8 53
basis 18 outputs 270
adversary 5 wire peak and total 140 628 summary day, value 9 8
h c r pairs, first-only 16 3 26 55 3
failure, success, length 104 95 600
basis 54 outputs 1620
adversary 12 wire peak and total 356 4056 summary day, value 27 32768
coefficient, pair minima, minimum 2 3323233323333333333333333333333333333333333333333333333 26
coefficient, pair minima, minimum 4 3323233323333333333333333333333333333333333333333333333 24
```

</details>

[有限計算で支持された予想] **独立な測定と省ける要求の検査。** 直前の操作の最大解は $H\times K$ の形になる。
各要求が入力の片方にしか条件を掛けないからである。従って $T=t^c$ として
$$
    K\subseteq H+2T H,\qquad 2T H\subseteq K,\qquad
    H\subseteq \bigl(K\cap(H:w)\bigr)+(H\cap wH)+(K:T)
$$
の三つを独立に反復すればよい。最後の三項が $b_1,a_2,a-b_1-a_2$ の範囲である。
積がはみ出しても零に切らず、上限までの多項式を未知数とする商を使う。
全 11 要求の 26 に対し、表の順に一つずつ外すと
$3,23,23,24,23,24,23,23,24,25,24$ になった。一つも省けない。
$t+2t^3$ を $t$ に替えるだけでも 24 に減る。一方、全要求のまま $H,K$ のそれぞれを
日ごとに独立なイデアルの直和とする設計では **36** まで広がる。
26 日の最大解では例えば $2t^8+16t^{14}$ が $H$ に入り、その二項を切り離せない。
これが §15.15 の係数を結ぶ関係が、一つの出荷の予備に現れた例である。
この 36 は実装の制限を外した下限には使わない。

<details>
<summary>二系列の直積での検算と 11 通りの削除</summary>

[有限計算で支持された予想] 初めに小さい環で核と像を全数検査し、各最大解で具体的な生成列を照合する。次数ごとの部分だけを残す比較も、それ以外の列を使える比較も、一つ下と予測の二つの半径で行う。

```python
#!/usr/bin/env python3
"""Exact bounded-degree safety game over (Z/2^h)[t], no dependencies.

The safe region stays a rectangle A x B: request 0 only constrains b,
and every other request only constrains a.  For T=t^c, q=2T, the
conditions for keeping the rectangle indefinitely are

  B <= A + q A,   q A <= B,
  A <= (B intersect (A:w)) + (A intersect w A) + (B:T)   for each w.

The last sum comprises b1, a2=w*a1, and a-b1-a2 respectively.
No degree truncation of the equations is allowed.

Start at the full rectangle. Each individual update is monotone and
contracting, so iteration in any fair order gives the greatest invariant
rectangle, also for history-dependent play. Failure of a unit to survive
an update is conclusive. Log2 cardinalities detect stabilization exactly.

Pair bounds also follow directly. Without 0, take A=<1>, B=<1,T> and
answer each w with b1=a1=0. With 0 and 1 take A=<1>, B=<1,q>. With 0
and w take A=B=<1,w>: for a=x+y*w use b1=x, a1=y. All these modules
have degree at most c.

Check the minimum after single deletions and termwise tests.
"""

from argparse import ArgumentParser
from itertools import combinations, product
from random import Random


def monomial(degree, coefficient=1):
    return ((degree, coefficient),)


ONE = monomial(0)
LARGE = (16, 3, (monomial(3, 2), monomial(2, 2), monomial(3, 4),
                 monomial(2, 4), monomial(3, 8), monomial(3, 16),
                 ((1, 1), (3, 2)), monomial(2), monomial(3)))
SMALL = (4, 2, (monomial(1, 2), monomial(2, 2), monomial(1), monomial(2)))


class Solver:
    def __init__(self, instance, degree):
        self.h, self.c, ws = instance
        self.D = degree
        self.N = degree + self.c + 1
        self.m = 1 << self.h
        self.mask = self.m - 1
        self.T, self.q = monomial(self.c), monomial(self.c, 2)
        self.requests = (None, None) + ws
        self.zero = (0,) * self.N
        self.full = tuple((0,) * i + (1,) + (0,) * (self.N - i - 1)
                          for i in range(self.D + 1))
        self.one = self.full[0]

    def eliminate(self, rows, kernel=False):
        """Basis of first N columns and images of their relations.

        With kernel=True, rows carry a payload after column N. Each pivot
        has minimal valuation in the remaining matrix, hence divides the
        entire row and column. Row operations are invertible, and the
        annihilator of that pivot kills its whole constraint row. Its
        action on the payload must be retained, even for a nonzero pivot.
        """
        n, m, mask = self.N, self.m, self.mask
        work = list(rows)
        basis, relations = [], []
        while work:
            divisor = m
            for i, row in enumerate(work):
                for j, x in enumerate(row[:n]):
                    if x and (x & -x) < divisor:
                        divisor, pivot, column = x & -x, i, j
                        if divisor == 1:
                            break
                if divisor == 1:
                    break
            if divisor == m:
                if kernel:
                    relations.extend(row[n:] for row in work if any(row[n:]))
                break
            row = work.pop(pivot)
            inv = pow(row[column] // divisor, -1, m)
            if inv != 1:
                row = tuple((inv * x) & mask for x in row)
            basis.append(row[:n])
            if kernel and divisor != 1:
                rem = tuple((x * (m // divisor)) & mask for x in row[n:])
                if any(rem):
                    relations.append(rem)
            for i, other in enumerate(work):
                if other[column]:
                    f = other[column] // divisor
                    work[i] = tuple((x - f * y) & mask for x, y in zip(other, row))
        return tuple(basis), tuple(relations)

    def span(self, rows):
        return self.eliminate(rows)[0]

    def bits(self, P):
        return sum(self.h + 1 - min(x & -x for x in row if x).bit_length()
                   for row in P)

    def times(self, poly, P):
        if poly == ONE:
            return P
        out = []
        for p in P:
            r = [0] * self.N
            for i, x in enumerate(p):
                if x:
                    for e, coeff in poly:
                        r[i + e] = (r[i + e] + coeff * x) & self.mask
            out.append(tuple(r))
        return tuple(out)

    def pre(self, P, poly, Q):
        """Return all p in P for which poly*p belongs to Q."""
        if not P or (poly == ONE and P == Q):
            return P
        rows = [wp + p for wp, p in zip(self.times(poly, P), P)]
        rows.extend(q + self.zero for q in Q)
        result = self.span(self.eliminate(rows, kernel=True)[1])
        return P if self.bits(result) == self.bits(P) else result

    def has_one(self, P):
        return self.bits(P) == self.bits(self.span(P + (self.one,)))

    def axis_core(self, P):
        """Greatest direct sum of coefficient ideals contained in P."""
        return tuple(p for e in self.full for p in self.pre((e,), ONE, P))

    def solve(self, ids=None, trace=False, early=True, axis=False):
        ids = tuple(range(len(self.requests))) if ids is None else tuple(ids)
        A = B = self.full
        steps = 0
        while True:
            start = A, B
            steps += 1
            for j in ids:
                oldA, oldB = A, B
                if j == 0:
                    B = self.pre(B, ONE, A + self.times(self.q, A))
                elif j == 1:
                    A = self.pre(A, self.q, B)
                else:
                    w = self.requests[j]
                    b1 = self.pre(B, w, A)
                    a2 = self.pre(A, ONE, self.times(w, A))
                    residual = self.pre(self.full, self.T, B)
                    A = self.pre(A, ONE, b1 + a2 + residual)
                    if axis and len(w) > 1 and A != oldA:
                        # The monomial updates already preserve axis modules.
                        A = self.axis_core(A)
                if trace and (A != oldA or B != oldB):
                    print("pass", steps, "request", j, "bits", self.bits(A),
                          self.bits(B), "units", self.has_one(A), self.has_one(B))
                if early and ((A != oldA and not self.has_one(A)) or
                              (B != oldB and not self.has_one(B))):
                    return False, A, B, steps
            if start == (A, B):
                return self.has_one(A) and self.has_one(B), A, B, steps


def arithmetic_check():
    """Tiny nonfield kernel-image checks by exhaustive enumeration."""
    rng = Random(137)
    for h in (1, 2, 3):
        s = Solver((h, 1, ()), 1)
        def exhaust(rows, width):
            return {tuple(sum(x*y for x, y in zip(coeff, col)) % s.m
                          for col in zip(*rows))
                    for coeff in product(range(s.m), repeat=len(rows))} if rows else {(0,)*width}
        for _ in range(10):
            rows = [tuple(rng.randrange(s.m) for _ in range(2*s.N)) for _ in range(3)]
            rows[0] = tuple((2*x) % s.m for x in rows[0][:s.N]) + rows[0][s.N:]
            actual = exhaust(rows, 2*s.N)
            basis, images = s.eliminate(rows, kernel=True)
            assert (1 << s.bits(basis)) == len({r[:s.N] for r in actual})
            assert exhaust(images, s.N) == {r[s.N:] for r in actual if r[:s.N] == s.zero}


def verify_winning_modules(s, A, B):
    """Check a compact triangular generating set against the full fixed point."""
    if s.h == 4:
        va = [0,0,0,0,1,1,2,3,3]
        vb = [0,0,0,0,1,1,2,2,3]
        twists = ((), ())
    else:
        va = [0,0,0,0,0,0,1,1,1,2,2,3,3,4,5,5,6,6,8,8,9,11,11,13,15,15,15]
        vb = [0,0,0,0,0,0,1,1,1,2,2,2,3,3,4,4,5,6,6,7,7,9,9,10,12,12,14]
        twists = ((8,10,12), (11,13,15))
    for j, (module, v) in enumerate(((A, va), (B, vb))):
        rows = []
        for i, power in enumerate(v):
            row = [0] * s.N
            row[i] = 1 << power
            if i in twists[j]:
                row[14+3*j] = 16 << j
            rows.append(tuple(row))
        assert s.bits(module) == s.bits(s.span(rows)) == s.bits(s.span(tuple(rows) + module))


def check(instance, degree, expected):
    s = Solver(instance, degree)
    win, A, B, steps = s.solve(early=False)
    print("h,c", instance[:2], "degree", degree, "requests all",
          "win", win, "bits", (s.bits(A), s.bits(B)), "sweeps", steps,
          flush=True)
    assert win == expected
    if win:
        verify_winning_modules(s, A, B)
    else:
        assert all(row[0] % 2 == 0 for row in A + B)


def threshold_check(case, expected, ids=None, axis=False):
    outcomes = [Solver(case, d).solve(ids=ids, axis=axis)[0]
                for d in (expected - 1, expected)]
    assert outcomes == [False, True], (case, expected, ids, axis, outcomes)


def main():
    parser = ArgumentParser()
    parser.add_argument("--deletions", action="store_true")
    parser.add_argument("--axis", action="store_true")
    args = parser.parse_args(["--deletions","--axis"])
    arithmetic_check()
    for case, threshold in [(SMALL, 8), (LARGE, 26)]:
        s = Solver(case, case[1])
        pairs = list(combinations(range(len(s.requests)), 2))
        failed = [pair for pair in pairs if not s.solve(pair)[0]]
        print("h,c", case[:2], "pairs at c", len(pairs), "failures", failed,
              flush=True)
        assert not failed
        check(case, threshold - 1, False)
        check(case, threshold, True)
    if args.axis:
        threshold_check(LARGE, 36, axis=True)
        print("h=16, coefficient ideals only: minimum 36", flush=True)
        h, c, ws = LARGE
        pure = (h, c, ws[:6] + (monomial(1),) + ws[7:])
        threshold_check(pure, 24)
        print("h=16, t replacing t+2t^3: minimum 24", flush=True)

        for lead,r in [(2,26),(4,24)]:
            changed=(h,c,ws[:6]+(((1,1),(3,lead)),)+ws[7:])
            threshold_check(changed,r)
            pairs=combinations(range(11),2)
            sig=''.join(str(next(i for i in range(4) if Solver(changed,i).solve(ids=I)[0]))
                        for I in pairs)
            print('rectangle: coefficient, pair minima, minimum',lead,sig,r)
    if args.deletions:
        for case, costs in [(SMALL, [2, 6, 7, 6, 7, 6]),
                            (LARGE, [3, 23, 23, 24, 23, 24, 23, 23, 24, 25, 24])]:
            for j, d in enumerate(costs):
                ids = tuple(k for k in range(len(costs)) if j != k)
                threshold_check(case, d, ids=ids)
                print("h", case[0], "omit request", j, "minimum", d, flush=True)


if __name__ == "__main__":
    main()
```

```text
h,c (4, 2) pairs at c 15 failures []
h,c (4, 2) degree 7 requests all win False bits (18, 18) sweeps 8
h,c (4, 2) degree 8 requests all win True bits (26, 27) sweeps 5
h,c (16, 3) pairs at c 55 failures []
h,c (16, 3) degree 25 requests all win False bits (266, 289) sweeps 25
h,c (16, 3) degree 26 requests all win True bits (288, 312) sweeps 21
h=16, coefficient ideals only: minimum 36
h=16, t replacing t+2t^3: minimum 24
rectangle: coefficient, pair minima, minimum 2 3323233323333333333333333333333333333333333333333333333 26
rectangle: coefficient, pair minima, minimum 4 3323233323333333333333333333333333333333333333333333333 24
h 4 omit request 0 minimum 2
h 4 omit request 1 minimum 6
h 4 omit request 2 minimum 7
h 4 omit request 3 minimum 6
h 4 omit request 4 minimum 7
h 4 omit request 5 minimum 6
h 16 omit request 0 minimum 3
h 16 omit request 1 minimum 23
h 16 omit request 2 minimum 23
h 16 omit request 3 minimum 24
h 16 omit request 4 minimum 23
h 16 omit request 5 minimum 24
h 16 omit request 6 minimum 23
h 16 omit request 7 minimum 23
h 16 omit request 8 minimum 24
h 16 omit request 9 minimum 25
h 16 omit request 10 minimum 24
```

</details>

<a id="admission"></a>
### 17.3　登録前に何を買えばよいか

[開予想] **採用する単位。** [§12.7](evidence/G-144-cycles-07-12.md#primary-choice) と同じ
8,192 区画の移管 1,024 案件で、旧区画と新しい行先の一組ごとに
旧版と新版を照合する。移動した区画のうちどの区画で一件の訂正が来てもよい。
一括一回で各案件一件を扱う。各案件・版の同じ旧区画では一つの訂正列を順に進める。
次の一括に別の区画を選べる。休止した列を再開する保管は §17.5 の末尾で別に取る。
新しい接点は日次の集計器の一版を一括内で共用する。
別の集計器を使う顧客の一括はもう一版分の資源を購入する。
発行するのは例えば取込みと再送にある二つの巡回カウンタの差である。
一日の値は**下位 16 ビットが仕様**の二系列で、差を足し、一日送ると $t$ 倍になる。
同じ遅れなら同じ行へ足す。日付以外の内訳を求める集計や桁あふれを許さない
金額の照合にこの判断は使えない。稼働実績や市価を推定した例でもない。

[開予想] 一日に起こる読取りの**回数**と、値が属する**発効日の範囲**は別に測る。
取消し、再送、照合のやり直し等、最大 12 種類の切替えを各回に指定できる。
発行した版の各行は別々の読取り先から既に参照でき、後続の重複排除や再実行で
どの名前の結果を次入力にするかは後で決まる。日次の二系列から組数も報告するため、
後から届いた照合時点の二つの基準値を使い (16.12) の翌日訂正を出す。
この例では基準値二つは毎日任意である。入出力と報告の日付を**元の訂正から**数える。
既に締めた日付の再オープンは別運用となる。同じ履歴を隠れた引数に持たせたり、
符号化した行に分けたりしても、読み出した非零の値の発効日は同じである。
どのように分岐し、表や履歴や圧縮を使ってもよい。

[開予想] **固定する仕様。** 各要求は (13.1) で、二系列の一つの型、
係数の次数 3 以下、候補数は $1$ から $P$、行数は $2P+2$ 以下である。
四つまでの読取り先の通常の部品では $P=4$。移管先内の宛先ごとに照合できる
大きい部品も対象に含め $P=1024$ とする。どちらも一手の可解性に加えて、
どの二要求でも全候補を当日から 3 日先までに保てることを受入条件とする。
試験はこの二系列の発行に対するもの。翌日報告は共通の処理であり、日付をもう一つ使う。
全 66 対の判定に必要な入力は §17.4 で与える。
要求が少なければ同じ要求を複写してもよい。
顧客はこの範囲の**任意の係数と等式**を指定する。将来の登録に応じて
好きな組だけを断ることは一律保証に含めない。

[開予想] **選択肢。** 当日込み四週の区画を使い続けるか、八週まで更新できる領域を
先に確保するか。前者は $0,\ldots,27$、後者は $0,\ldots,55$ である。
同じ接点で予約日数の短い保証を優先する。
広い方なら (15.6) により二系列で 50 日先、翌日報告を入れて 51 日先までで足りる。
従って 52 日分を用意し、残り 4 日は使わない。
登録、運用、切替え時の保管と演算も全て次節以降の上限内という条件を課す。
一つの案件に何日必要かを知ってから設備を割り当てる個別審査も可能だが、
ここで決めたいのは**認定した全ての部品が将来も一律に四週の設備で動くか**である。

[開予想] **判断が残る範囲。** 次の有限な一件が、候補 A から従う。
$$
                          F_{2,12}(\mathbb Z/65536,3)=26 .                 \tag{17.1}
$$
§15.15 で $k^-$ の $b=d=18$。従って (16.3) の上限をこの一環、一幅、二成分、
12 要求までで示すだけで (17.1) が出る。下限は §17.2 で既に出ている。
後で読取り先と基準値をどちらも選べるため、27 日目以降の候補が一つでもあれば
28 日目以降に非零の訂正を要求できる。四週に必要十分な二系列の半径は従って 26 以下である。

[紙上証明済み・査読通過] (17.1) から二種類とも四週での採用が保証される。
逆に $P=1024$ での四週の保証から (17.1) が従う。
(15.1) の各対で $W_I$ は標準基底と残りの 6 行の部分加群で表せる。
後者の生成列は多くても 6 本（次節）。従って一要求で多くても
$11\cdot 8^2=704$ 候補。各乗数は標準基底の第一列に掛けた候補の第一成分そのものである。
この値を用いて各候補の等式と入力の二式を書けば、右辺の次数は 3 以下、
行は高々 $2\cdot704+2$ 本に収まる。行の和で複数の要求の値を略してはいない。
任意の局所試験から取ったこの系も局所試験を通り、その実際の登録用の応答は
自分の対の列に対応する乗数一つを 1、ほかを 0 とすればよい。
従って (17.1) が偽なら、同じ範囲の行列と、直ちに構成できる試験データを持つ一つの
登録で四週の保証が破れる。日数だけの数学的な最大値に手元の実装が到達する方向は
§17.4–5 の構成と費用も要する。

[開予想] これで**大きい部品も含める採用判断と (17.1) は同値**となる。
四候補だけでは逆向きは主張しない。ただし三候補で既に下限を使い切り、
四候補にも 26 を超えない一律の保証は得ていない。
(16.3) がほかの環やもっと多くの要求で破れることから、この出荷ができないとはいえない。

[開予想] **同じ履歴でも決まる。** §17.1 の 11 要求に通常の二者への分配を一つ加える。
四候補でも、§17.2 の 104 回と分配一回で、任意の因果戦略に対して
全知の費用零、因果的な費用 27 以上を示す履歴を選べる。分配を加える前に
半径 26 で続けられた実装を、分配では $(x,0)$ を出すように延ばせる。
従ってこの 12 要求では (16.13) の差の最小保証は 105 期以降 **ちょうど 27** である。
全ての許される部品にもこれが最悪という帰結は (17.1) による。

<a id="word-construction"></a>
### 17.4　試験の式から部品を作る

[紙上証明済み・査読通過] **入力と検査。** 各対 $I$ の担当は、二系列の 4 日分を一列にした
$8\times 8$ の表を渡す。初めの二本は定数の標準基底、足りない列は零で埋める。
この各列、対の両方の要求、全ての候補に、同じ表の列を組み合わせる係数 8 個を付ける。
検査側は初めに全ての欄数と 16 ビットの語の長さを検査し、過不足があれば受け付けない。
全ての発行値をこの表から復元して (13.1) の両辺の
$0,\ldots,6$ 次を全て比較する。後ろの三日を切って比較してはいけない。
通れば張る空間 $W_I$ から必ず同じ空間へ戻せる。
単位入力の応答があるので、多項式係数でそれらを足せば一期の全入力での可解性も従う。

[紙上証明済み・査読通過] この書式で無期限の保証を全て表せる。任意の手続きが試験を通れば、
到達状態の包を取る。定数項を引くと残りは 6 座標の部分加群である。
ある座標で零でない桁の最も低い列を選び、ほかの全ての列のその座標を消す。
選んだ列を残して次の座標へ移れば 6 本で生成できる。各列の応答を包に取れることは
(13.1) の線形性による。発行する手続き自体の線形性は仮定しない。
同じ対に複数の合格表があるときは任意の一つを使ってよい。
(17.1) の下では、どの表で作る (15.1) も上限 26 を満たすからである。
個別審査である表からの構成が失敗しただけで、ほかの表や手続きがないとは結論しない。

[紙上証明済み・査読通過] **試験データの用意。** 大きい部品は各対の設計者がこの有限の表を添えて登録する。
表そのものが、二要求で任意の順序と読取りに応じる局所の実装にもなる。
提出内容の大きさ、受信と検査を次節で数える。既存の巨大な行列だけから
そのような実装を発見する作業はこの枠では受けない。
一方、四候補なら行列だけからこの表まで作れる。

[紙上証明済み・査読通過] 後者は $W=k^8$ から各要求で入力と全候補に $W$ の列を使い、
(13.1) を満たす係数の核を計算して入力へ射影し、$W$ を置き換える。
高々 8 列に戻し、定数の消失を検査する。対の二要求で一巡し変化がなければ止める。
長さ 128 なので 129 巡あれば足りる。最後に定数二列と正次数の高々 6 列に直し、
一列ずつの応答を同じ消去で出す。$C v=b$ の可解性は $C v-\lambda b=0$
の核の生成列に $\lambda$ が奇数のものがあることと同値であり、逆数を掛ければ解が得られる。
次の検算は 12 要求を四候補に零列で広げた全 66 対を確認する。

[紙上証明済み・査読通過] **合同一つの追加。** いずれの消去でも、生成列の線形結合を
$2^a$ を法とする一つの合同に制限するには、各列の値を計算し、
全て零でなければ値の最低桁 $v<a$ の列を一つ取る。
その値を $2^v$ で割った奇数の逆元を使い、他の列のその合同の値を順に消す。
選んだ列は $2^{a-v}$ 倍したものと置き換える。こうすると制限後も全てを生成する。
ほかの列では残らない値を消す条件は、この一列の係数が $2^{a-v}$ の倍数となることだからである。
核を求める際は元の列の係数も持たせ、合同を一つずつ追加する。

<details>
<summary>行列だけから作った試験の再検査</summary>

[有限計算で支持された予想] 三候補の 11 要求に分配を加え、四つ目までの使わない候補の係数は零とする。検査のために係数を一つ壊す。空の応答や列の欠落、長さや語の範囲の違反も与える。組み合わせて初めて発散する二つの移動と、四候補の密な行列 5 対でも試す。

```python
# Local certificates from dense coefficient rows, using only 16-bit residues.
from itertools import combinations
from random import Random
M=65536
def unit(i,n):return tuple(int(j==i) for j in range(n))
def add(X,Y,a):
    return tuple((x+a*y)%M for x,y in zip(X,Y)) if a%M else X
def mix(B,x):
    v=(0,)*len(B[0])
    for a,w in zip(x,B):
        if a:v=add(v,w,a)
    return v
def pivot(B,i):
    k=min(range(len(B)),key=lambda j:(B[j][i]&-B[j][i]) or M)
    x=B[k][i]
    if not x:return B,None,0
    v=x&-x
    P=B[k]
    inv=pow(x//v,-1,M)
    return [add(z,P,-(z[i]//v)*inv) for l,z in enumerate(B) if k!=l],P,v
def ker(A):
    # A is a list of columns of the map.
    n=len(A)
    V=[a+unit(i,n) for i,a in enumerate(A)]
    r=len(A[0])
    for i in range(r):
        if not V:break
        V,x,v=pivot(V,i)
        if v and v>1:V.append(tuple((a*(M//v))%M for a in x))
    return [x[r:] for x in V]
def gen(B,d):
    B=list(B)
    out=[]
    for i in range(d):
        if not B:break
        B,x,v=pivot(B,i)
        if v:out.append(x)
    return out
def solve(B,x):
    for u in ker(B+[tuple(-a%M for a in x)]):
        if u[-1]&1:
            t=pow(u[-1],-1,M)
            return tuple(a*t%M for a in u[:-1])
    return None
def val(A,i,x):
    z=[0]*(len(A)*7)
    for j,row in enumerate(A):
        for u in (0,1):
            for s,a in enumerate(row[2*i+u]):
                if a:
                    for t,b in enumerate(x[u::2]):
                        k=7*j+s+t
                        z[k]=(z[k]+a*b)%M
    return tuple(z)
def images(A,W):
    return [val(A,i,x) for i in range(len(A[0])//2) for x in W]
def certificate(A,B):
    W=[unit(i,8) for i in range(8)]
    for it in range(129):
        old=len(W)
        saved=W
        for R in (A,B):
            V=ker(images(R,W))
            W=gen((mix(W,v) for v in V),8)
            if not W or any(solve(W,unit(i,8)) is None for i in range(2)):return None
        if old<=len(W) and all(solve(W,x) is not None for x in saved):break
    else:raise AssertionError
    W=[unit(i,8) for i in range(2)]+[(0,0)+x for x in gen((v[2:] for v in W),6)]
    ans=[]
    for R in (A,B):
        s=len(W)
        V=images(R,W)
        cols=[solve(V[s:],tuple(-a%M for a in y)) for y in V[:s]]
        assert None not in cols
        ans.append(cols)
    return W,ans,it+1
def check(A,B,T):
    if len(T)!=3:return False
    W,ans,it=T
    s=len(W)
    if not (2<=s<=8 and len(ans)==2):return False
    def vector(v,n):return len(v)==n and all(type(a) is int and 0<=a<65536 for a in v)
    if any(not vector(v,8) for v in W):return False
    if W[:2]!=[unit(i,8) for i in range(2)]:return False
    for R,cols in zip((A,B),ans):
        # Here the four-candidate matrices have ten polynomial columns.
        if not (1<=len(R)<=10 and len(cols)==s):return False
        if any(len(row)!=10 or not all(vector(v,4) for v in row) for row in R):return False
        for x,C in zip(W,cols):
            if not vector(C,4*s):return False
            h=val(R,0,x)
            for i in range(len(C)//s):
                h=add(h,val(R,i+1,mix(W,C[s*i:s*(i+1)])),1)
            if any(h):return False
    return True

def rules():
    W=[{3:2},{2:2},{3:4},{2:4},{3:8},{3:16},{1:1,3:2},{2:1},{3:1}]
    one={0:1}
    def row(*xs):
        pol=[[0]*4 for _ in range(10)]
        for col,w,a in xs:
            for lag,v in w.items():pol[col][lag]=(a*v)%M
        return pol
    yield [row((1,one,1),(2,one,-1),(4,{3:2},-1))]
    yield [row((0,{3:2},1),(3,one,-1))]
    for w in W:
        yield [row((2,w,1),(4,one,-1)),row((3,w,1),(6,one,-1)),
               row((0,{3:1},1),(3,{3:1},-1),(4,{3:1},-1),(7,one,-1))]
    yield [row((i,one,1),(2+i,one,-1),(4+i,one,-1)) for i in (0,1)]

U=list(rules())
data=[]
for A,B in combinations(U,2):
    T=certificate(A,B)
    assert T and check(A,B,T)
    data.append((len(T[0]),T[2]))
print('pairs, width, sweeps',len(data),min(data),max(data),sum(q for _,q in data))
# Corrupt the first coefficient of the first split.
A,B=U[0],U[1]
W,ans,n=certificate(A,B)
ans[0][0]=add(ans[0][0],unit(0,len(ans[0][0])),1)
assert not check(A,B,(W,ans,n))
# A one-step shift followed by the opposite transfer can repeat forever.
L=[[[[0]*4 for j in range(10)] for i in (0,1)] for e in (0,1)]
for e in (0,1):
    for i in (0,1):L[e][i][2+i][0]=1
    L[e][e][1-e][1]=M-1
assert all(certificate(A,A) for A in L) and certificate(*L) is None
assert not check(*L,([unit(i,8) for i in range(8)],[[],[]],0))
W,ans,n=certificate(A,B)
for w,c in [(W,ans[:1]),(W,[ans[0][:-1],ans[1]]),([W[0][:-1]]+W[1:],ans),
            (W,[[ans[0][0][:-1]]+ans[0][1:],ans[1]]),
            (W,[[ans[0][0]+(0,)]+ans[0][1:],ans[1]]),
            (W,[[(65536,)+ans[0][0][1:]]+ans[0][1:],ans[1]])]:
    assert not check(A,B,(w,c,n))
print('empty responses, 6 malformed records rejected')
# Dense conditions. Build some nontrivial local invariant spaces.
rng=Random(144)
for i in range(5):
    R=[]
    for e in range(2):
        A=[[[rng.randrange(M) for d in range(4)] for j in range(10)] for _ in range(10)]
        for row in A:
            for j in range(2):
                row[j]=[(-sum((i+e+l+1)*row[2+2*l+j][d] for l in range(4)))%M for d in range(4)]
        R.append(A)
    T=certificate(*R)
    assert T and check(*R,T)
print('corrupted certificate, pair failure, 5 dense pairs OK')
```

```text
pairs, width, sweeps 66 (4, 3) (8, 16) 183
empty responses, 6 malformed records rejected
corrupted certificate, pair failure, 5 dense pairs OK
```

</details>

[紙上証明済み・査読通過] **全ての対から一つの部品へ。** $m=r+1$ 日分、$N=2m$ とする。
まず $r=26$、広い領域では $r=50$ を使う。入力・出力を $k^N$ に入れる。
(15.10) の解を全て含む上限 $X$ を
$$
               X=\{x:(U x)_i\equiv0\bmod 2^{\alpha_i}\},\qquad
          U\in\operatorname{GL}_N(k),\quad 0\le\alpha_i\le16
$$
で保持する。初めは単位行列と全て零の指数にする。
$W_I$ の一列 $b$ と乗数 $f$ の積は二系列の畳込みである。
各対で $(X:W_I)$ の生成列を、$1,t,\ldots,t^{m-1}$ から始める。
各乗数の列に、8 本の $b$ それぞれについて、積の先頭 $N$ 語に $U$ を掛けた値と、
末尾にはみ出た 6 語を付ける。まず末尾が零となるよう全ての合同を追加する。
生成列は以後も各対で高々 $m$ 本である。

[紙上証明済み・査読通過] 各要求で (15.10) の右辺の生成列 $v=bf$ を取り、
$\alpha_i<16$ の各 $i$ で $(Uv)_i$ の下から $\alpha_i+1$ 番目のビットを読む。
これは $X/2X$ の座標である。どの要求でもこの二元ベクトルが全体を張れば、
$X=Y+2X$ から $X=Y$ が従う（$Y$ はその要求の右辺、$2^{16}X=0$）。
そうでないときには、ある要求で全てのベクトルを消す非零の線形形式を取り、
係数 1 の座標集合を $J$ とする。$j\in J$ を $\alpha_j$ が最大になるように選び、
$$
         U_j\ \longleftarrow\ U_j+
                \sum_{i\in J,\ i\ne j} 2^{\alpha_j-\alpha_i}U_i,\qquad
         \alpha_j\ \longleftarrow\ \alpha_j+1 .
$$
これで元の全条件に線形形式一つの消滅を足したことになる。
その要求に応じられる全ての解を含んだまま長さが一つ減り、$U$ は可逆のままである。
各対でも積に掛けた $U$ の第 $j$ 行だけ更新し、その行の合同を全ての $b$ で追加する。
単位入力が一つでも失われたらこの表での (15.10) は失敗。
一度も失わず全要求が通れば成功であり、真の縮小は高々 $16N$ 回で終わる。

[紙上証明済み・査読通過] **出荷する表。** 停止時に要求ごとに、二元ベクトルの基底を与えた元の列 $v$ を残す。
本数は $\alpha_i<16$ の個数で、高々 $N$。それらの $(Uv)_i$ を各行で $2^{\alpha_i}$
で割り、下位 $16-\alpha_i$ ビットを整数として取り出す。この正方行列は法 2 で可逆、
従って法 $2^{16}$ でも可逆である。その逆行列と、各列の $b$ に報告されていた
全ての局所応答に $f$ を掛けた値を記録する。
その発行値は $X$ に入り、(13.1) が成り立つ。

[紙上証明済み・査読通過] 入力 $x$ を受けたら $U x$ を同じように割った列に逆行列を掛ける。
これで入力がもとの列の和で正確に出る。実際、各行の等式を $2^{16-\alpha_i}$ で読み、
$2^{\alpha_i}$ を掛ければ $U x$ のその行の一致になり、$\alpha_i=16$ の行は既に零である。
同じ係数で発行値の表を足せばよい。どの名前を後で選ばれても次の $x$ にできる。
不定な表を探索している間に実行回数が膨らむ手順は含まない。

<a id="deploy-cost"></a>
### 17.5　有限の配備費と記録の検査

[開予想] **費用の規則。** ここでは次のような設備を固定して判定する。
稼働中は 1,024 案件の一括で各一件を処理し、各キーで一回ずつ順に確定する。
同時に処理する一括は一つ。次の一括と区別するための版と番号は固定長でよく、
古い番号の再利用は旧版の引継ぎと保管が終わってからにする。
アプリケーションの転送バイト、作業・保管バイト、16 ビット値の積和と
比較・ビット演算などの語の処理を課金する。一積和は 32 ビットで積と一項の加算を行い
直ちに下位 16 ビットを取る。負号はあらかじめ法の代表に直せる。
MiB、GiB はそれぞれ $2^{20}$、$2^{30}$ バイトである。
実時間の性能保証、通信路の再送や障害時の可用性の推定は行わない。

[開予想] **発行前の手配。** 一度の登録ごとに四候補版は 64 MiB、大きい版は 2 GiB の
作業域とし、仕様・試験データを受けて部品を送り出す転送を順に 4 MiB、1 GiB に置く。
一つの登録に $2^{38}$ 積和、階数の判定に $2^{34}$ 回の軸の照会と $2^{35}$ 回の
64 ビットの排他的論理和、さらに $2^{44}$ 回の 64 ビット以下の補助的な語の操作を割り当てる。
一度の登録で組み直すのは一版分である。運用する上限に直接合わせて一度作る。
以下に上限の計算を示す。初回の表作成も含む。

[紙上証明済み・査読通過] 要求数 $n=12$、対の数 $p=66$、列数 $w=8$、行数 $a=2P+2$ とする。
仕様の係数は $2na^2\cdot4$ バイト、対ごとの入力列と応答の係数は
$2pw(8+2Pw)$ バイトである。記録順は固定し、余る場所は零で埋める。
発行に要る指数、$U$、各要求の逆行列、各候補への変換に
$$
                       2\{N+(1+n+nP)N^2\}\quad\text{バイト}                \tag{17.2}
$$
を使う。製品に付ける版・幅・個数・表の位置などには一版 64 KiB を別に取る。
例えば一つの候補に 4 バイトずつの位置を持たせて 49,152 バイト。
部品の仕様に依存する値は登録時の変換と一緒に送る。列の一時記憶は
$Q=m+w(N+6)$ 語ずつ $pm$ 列、応答の復元値は $2pw\cdot8P$ 語あればよい。
行列の各行は 7 日分ずつ比較し、各対の作業域は再利用する。

[紙上証明済み・査読通過] **生成の積和。** $S=pwm,\ k_0=16N$ として各回の上限を足す。
係数環 $k$ と区別するため、ここだけ縮小回数の上限を $k_0$ と書いた。

| 操作 | 積和の上限 | 根拠 |
| --- | --- | --- |
| 受信した表の復元と検査 | $2pw(8Pw+16a^2)$ | 両要求の各入力列。行列の各位置で 4 日と 4 日の積 |
| 初期化 | $6S(Q+3)+8S$ | 初期のシフトと、各列の末尾 6 語での消去 |
| $U$ の更新と積への反映 | $k_0(S+N)N$ | 一つの行だけを変える |
| 各対の全ての合同 | $k_0 S(Q+3)$ | 各制限で高々 $m$ 列を更新、消去係数も含む |
| 逆行列 | $3nN^3$ | 単位行列と連結し、奇数の軸で行を消す |
| 出力の各列 | $nNPm\cdot8$ | 一つの局所応答と乗数との積 |

[紙上証明済み・査読通過] 逆元は奇数 32,768 個分を初めに $v=1$ から $v\gets v(2-av)$ を
4 回繰り返し作る。誤差 $1-av$ が毎回二乗される。積和は別に $2^{18}$ 回。
四候補の試験表を一から作る場合に限り、さらに $2^{34}$ 回以内を加える。
実際、一要求の核は最高 $T=40$ 列、$7a=70$ 行で、
係数を残す消去は $70T(T+70+3)$ 回、初期の列は $32aT$ 回。
入力への射影と 8 本への整理に $64T+8T(8+3)$ 回、
単位と前の 8 本を含むかの検査は各 $8\cdot9(8+9+3)+9$ 回から
一要求 50 万回以内である。最終列の作成と応答の計算を一対あたり
さらに 20 回分見込んで、$66(2\cdot129+20)\cdot500000<2^{34}$ となる。

[紙上証明済み・査読通過] **階数と入出力。** 二元の階数判定では一巡 $2S$ 本の列、各々 $N$ ビットなので、
$H=(k_0+1)2SN$ 回の軸照会、$H\lceil N/64\rceil$ 回の語の排他的論理和で足りる。
消去後の非零行の先頭位置は単調に動く。列を読んで座標を取り出す操作も $H$ 個のビットで足り、
消す線形形式は毎回独立な行を一度ずつ逆にたどれば得られる。
補助的な処理の数え方は配列上の語の読書き、比較、加減、シフト、論理演算を各一回とする。
最小桁は $v$ と $-v$ のビット積で読み、消去中の一列あたり
係数の選択、零の検査、書込みを含む $Q$ 語の走査を 8 回採ってもよい。
積和・軸照会・排他的論理和の各一回につき補助 64 操作を割り当てる。
積和では二つの入力と累積値の読書きと添字、比較を含め、
軸照会では 2 語以内の比較と対応する列・添字の記録を含められる。
零の列も走査する回数で上表を取っている。
初期・終了時の転送、逆元の準備、軸の逆順の読取りなどに別に
$2^{36}$ 操作を加えても、上表の大きい方の数値と試験表作成の和で $2^{44}$ に収まる。
これは語を一つずつ扱う配列での見積もりであり、Python のオブジェクトの大きさや命令数ではない。

[有限計算で支持された予想] **発行前の合計。** 表中はバイト。仕様、試験表、(17.2)、
列の一時記憶、復元した局所応答が主な配列である。これ以外は、各要求 $N$ 本までの軸番号、
一要求分の二元の行列、拡大行列、行比較、逆元表、固定長の目次を
4 MiB に収められる。例えば 64 ビットで $12N$ 個の軸番号、$2N^2$ 個の行列要素、
$7a$ 個の比較用の要素と $2^{15}$ 語の逆元表を取っても 1 MiB 未満である。
試験行列は重ねて保存せず、一式を読み込んで使い回せる。

| $P$ | 使用日数 | 仕様 | 試験表 | 部品一版 | 列 | 局所応答 | 上の表の積和の計 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 4 | 28 | 9,600 | 76,032 | 355,860 | 1,806,948 | 67,584 | 7,001,337,120 |
| 4 | 52 | 9,600 | 76,032 | 1,269,492 | 6,159,780 | 67,584 | 45,033,101,088 |
| 1,024 | 28 | 403,440,000 | 17,309,952 | 71,739,540 | 1,806,948 | 17,301,504 | 78,216,790,560 |
| 1,024 | 52 | 403,440,000 | 17,309,952 | 255,959,412 | 6,159,780 | 17,301,504 | 116,615,167,008 |

[紙上証明済み・査読通過] **出荷後の課金。** 一件ごとに①入力、②全候補、③読取り名と日次の二基準値、
④翌日報告を転送する。四つとも 32 バイトの見出しに版、要求、日数、個数、
案件・区画と処理番号、段階、選択番号を含める。例えば 16 ビット四つ、64 ビット三つを使う。
後の三語を順に処理番号、10 ビットの案件番号と各 13 ビットの旧・新区画番号、
段階と 10 ビットの候補番号に割り当てる。
新たな引数や別の発行データを渡すなら同じ転送に加算する。
二つの表引きによる座標変換と全候補の発行に続け、(16.12) を 3 積和で出す。
一件につき
$$
                128+2N(P+2)+2(m+1)\ \text{バイト},\qquad
                (P+2)N^2+3m\ \text{積和} .                                \tag{17.3}
$$
基準値は日ごとに受け取る。検査に必要な右辺の展開は登録時に済んでいる。
候補の一つを持ち越せば、過去の入力を毎回取り寄せる必要はない。

[有限計算で支持された予想] **1,024 件一括の必要量と手配する上限。** 二版分は
(17.2) の二倍に各 64 KiB を足しても収まる値を選んだ。
一括の全データをそのまま一部保管し、直近 365 回分を残す場合を示す。
一括は処理の単位であり、365 回を履歴の上限とはしていない。

| $P$ | 使用日数 | 一件のバイト | 一括のバイト / 枠 | 一括の積和 / 枠 | 二版の枠 | 保管バイト / 枠 |
| --- | --- | --- | --- | --- | --- | --- |
| 4 | 28 | 832 | 851,968 / 1 MiB | 17,998,848 / $2^{25}$ | 1 MiB | 310,968,320 / 512 MiB |
| 4 | 52 | 1,456 | 1,490,944 / 2 MiB | 64,078,848 / $2^{26}$ | 4 MiB | 544,194,560 / 1 GiB |
| 1,024 | 28 | 110,992 | 113,655,808 / 128 MiB | 3,063,702,528 / $2^{32}$ | 192 MiB | 41,484,369,920 / 48 GiB |
| 1,024 | 52 | 209,536 | 214,564,864 / 256 MiB | 10,930,848,768 / $2^{34}$ | 512 MiB | 78,316,175,360 / 80 GiB |

[紙上証明済み・査読通過] 転送はアプリケーションの四通分で、送受信両側で同じものを二度は課さない。
保管先は装置内。書込みには別に表中の一括分のバイト数を毎回使う。
作業域は二版と転送量二つ分、各案件で $N$ 語ずつ 4 列、目次と作業用にさらに 1 MiB
を見込んで、順に 8 MiB、16 MiB、512 MiB、1 GiB に収める。
積和の一回ごとに読書き・添字など 32 語操作、転送一バイトあたり
保管・復号を含め 64 語操作、さらに一括に $2^{20}$ 語操作を取る。
古い履歴を全て残す実装には、さらに全期間分の保管費が掛かる。
表の保管と伝送を全て数える比較に圧縮は必要ない。
これは経路表の審査と稼働に使う [§12.8](evidence/G-144-cycles-07-12.md#primary-choice)
の領域と参照回数を**別に購入して足す**場合の集計器分の値である。

[紙上証明済み・査読通過] **次の一括までの保管。** 読取りと翌日報告を終えた時点で一括を終える。
全ての区画で別々の訂正列を休止し再開できるように、上に加えて両方式とも 4 GiB を買う。
版・案件・旧区画で直接引ける各枠に、選んだ状態 $2N$ バイトと 32 バイトの見出しを置く。
見出しの空きで使用中かどうかも示す。二版で $2\cdot1024\cdot8192(2N+32)$ バイト、
四週で 2,348,810,240、広域で 3,959,422,976 である。
各一括で装置内の読書きは $2\cdot1024(2N+32)$ バイト、順に 286,720 と 483,328。
両方式とも 512 KiB と、各バイト 64 操作、各案件で添字等 64 操作を含め
$2^{25}$ 語操作を別に加える。始めに一回、各見出しの使用状態を零にするのにも
$2^{24}$ 枠、各 32 バイト、各 64 操作を取る。365 回分の記録が消えても
未完の列の状態は失わない。同じキーで複数の未完の列を扱うにはその分の追加枠を要する。
両版が使用中なら、古い版の全ての訂正列が終了するまで次の版の導入を待つ。
待たずにさらに一版を稼働させる場合は、経路表、部品、未完の列を含めた追加の保管が必要である。

<details>
<summary>発行前後の四つの場合の計算</summary>

[有限計算で支持された予想] 同じ規則で全配列と語の積和を数える。上表の積和の外に逆元の準備と、小さい場合には試験表の生成がある。

```python
from math import ceil
n=12

w=8
d=2
c=3
pairs=n*(n-1)//2
jobs=1024
from itertools import product
for P,m in product([4,1024],[27,51]):
    rows=2*P+2
    N=d*m
    steps=16*N
    Q=m+w*(N+6)
    S=pairs*w*m
    E=(n-1)*w*m
    R=n*E
    tests=2*pairs*w
    spec=2*n*rows**2*4
    cert=2*pairs*w*(8+2*P*w)
    program=2*(N+(1+n+n*P)*N*N)
    cache=2*pairs*m*Q
    print('P',P,'slots',m+1,'N',N,'cuts',steps)
    print('bytes: spec certificates program columns',spec,cert,program,cache)
    validate=tests*(P*8*w+rows*rows*16)
    init=pairs*w*6*m*(Q+3)+S*8
    regroup=steps*(S+N)*N
    filtercost=steps*pairs*w*m*(Q+3)
    invert=3*n*N**3
    generate=n*N*P*m*8
    probes=(steps+1)*R*N
    print('work: MAC',validate,init,regroup,filtercost,invert,generate,'sum',validate+init+regroup+filtercost+invert+generate)
    print('rank',probes,probes*ceil(N/64))
    print('offline bytes, table twice',spec+cert+program+cache,2*program)
    # An extra per request for each basis vector in each pair to keep all local responses.
    print('local value cache',tests*P*16)
    # request with input, candidates, selection and baselines, summary
    wire=4*32+2*N*(P+2)+2*(m+1)
    mac=(P+2)*N*N+3*m
    print('online: bytes, MAC per item',wire,mac,'batch',jobs*wire,jobs*mac)
    print('archive 365 batches',365*jobs*wire)
    suspended=2*8192*jobs*(2*N+32)
    traffic=2*jobs*(2*N+32)
    assert suspended<=4*2**30 and traffic<=2**19
    assert 64*traffic+1024*64<=2**25
    print('suspended states, local transfer per batch',suspended,traffic)
```

```text
P 4 slots 28 N 54 cuts 864
bytes: spec certificates program columns 9600 76032 355860 1806948
work: MAC 1959936 43737408 667647360 6281763840 5668704 559872 sum 7001337120
rank 1331795520 1331795520
offline bytes, table twice 2248440 711720
local value cache 67584
online: bytes, MAC per item 832 17577 batch 851968 17998848
archive 365 batches 310968320
suspended states, local transfer per batch 2348810240 286720
P 4 slots 52 N 102 cuts 1632
bytes: spec certificates program columns 9600 76032 1269492 6159780
work: MAC 1959936 148534848 4499521920 40342883328 38203488 1997568 sum 45033101088
rank 8970578496 17941156992
offline bytes, table twice 7514904 2538984
local value cache 67584
online: bytes, MAC per item 1456 62577 batch 1490944 64078848
archive 365 batches 544194560
suspended states, local transfer per batch 3959422976 483328
P 1024 slots 28 N 54 cuts 864
bytes: spec certificates program columns 403440000 17309952 71739540 1806948
work: MAC 71074646016 43737408 667647360 6281763840 5668704 143327232 sum 78216790560
rank 1331795520 1331795520
offline bytes, table twice 494296440 143479080
local value cache 17301504
online: bytes, MAC per item 110992 2991897 batch 113655808 3063702528
archive 365 batches 41484369920
suspended states, local transfer per batch 2348810240 286720
P 1024 slots 52 N 102 cuts 1632
bytes: spec certificates program columns 403440000 17309952 255959412 6159780
work: MAC 71074646016 148534848 4499521920 40342883328 38203488 511377408 sum 116615167008
rank 8970578496 17941156992
offline bytes, table twice 682869144 511918824
local value cache 17301504
online: bytes, MAC per item 209536 10674657 batch 214564864 10930848768
archive 365 batches 78316175360
suspended states, local transfer per batch 3959422976 483328
```

</details>

<a id="run-release"></a>
### 17.6　配備の再現

[有限計算で支持された予想] **別の実装からの確認。** 次の一つの検算では三つの経路を通った。

1. §17.2 の試験表で $W$ が等しいものをまとめた (15.1) を使う。候補数は分ける要求で 90、
   ほかは各 18。§17.4 の一ビットずつの縮小を 276 回行うと半径 25 が失敗、
   26 では 264 回で安定する。全生成列と 9,216 回の発行に対し
   乗数を候補から読み戻して元の入力と全候補の等式を確認する。
2. 三候補版と分配の 12 要求で、四候補分を持つ行列を直接渡す。
   §17.4 の局所試験生成から全 66 対の表、式 (17.2) の 355,860 バイトの発行部品を作る。
   全 2,592 本の出力列の応答を元の行列で確認し、
   保存した部品を別の読取り手続きで動かして 64 件各 16 回とも一致する。
   一つ下の半径ではこの試験表でも構成に失敗する。
3. 同じ三候補版と分配を §17.2 の短い列のまま検査する。
   追加の名前には初めの候補の係数付きの和を課して全部を埋める。
   一候補につき二行を加えるので行数は枠内である。局所試験の値も
   同じ線形結合で足り、追加したどの名前を次に選んでも同じ $X$ に入る。
   12 要求の全てを使い、四候補と 1,024 候補、二つの日数でそれぞれ
   1,024 件を発行、指定、報告まで実行した。四候補では各要求で全ての名前、1,024 候補では
   一括で全ての名前、各要求で 85 または 86 名を選んだ。追加候補の関係は復号した全ての語で比較した。
   入力は単位に加え、到達しないものも含め、安定した $X$ から選んで末日に値を持たせた。
   従って一括のバイト数を測る試験であり、全件に末日までの費用が不可避だという下限ではない。

[有限計算で支持された予想] 四場合で転送は §17.5 の一括分と一致した。
第三の検算では共通な組合せをまとめ、40 ビット間隔で係数を一時的に並べて
繰上がりが隣に入らないようにし、多数の候補を一度に計算している。
保存する発行値は 16 ビットである。この短縮を §17.5 の一般上限には使っていない。
検算に使う任意精度整数や辞書に関する時間・容量から計算の上限を推定したものでもない。

<details>
<summary>同じ構成を小さい規則と一括の発行で動かす</summary>

[有限計算で支持された予想] 末尾で §16.7 の入力拡大の予測を照合する。各組は (初期位置の上限, 最小半径, 一つ下で失敗するまでの縮小数, 成功までの縮小数)。半径が初期位置に足りないときの縮小数は零とした。

```python
# Equal labels within one test set share one group. A vector uses key 2*i+d.
from itertools import combinations
from random import Random

MOD=65536
def plus(v,a,w):
    if a%MOD:
        for j,x in w.items():
            b=(v.get(j,0)+a*x)%MOD
            if b:v[j]=b
            else:v.pop(j,None)
def scale(v,a):
    y={}
    plus(y,a,v)
    return y
def local_basis():
    e=({0:1},{1:1})
    # 0 is the center. 1..8 stress the lift. 9,10 test mod 2.
    tagged=[{7:2},{6:2},{4:2},{6:4},{4:4},{6:8},{6:16},{2:1,6:2}]
    groups=[[] for _ in range(11)]
    W=[]
    pair={}
    for i,j in combinations(range(11),2):
        if i==0:
            a=(tagged[j-1],) if j<=8 else (({4:1},) if j==9 else ({6:1},))
        else:a=({7:1},)
        z=e+a
        if z not in W:W.append(z)
        k=W.index(z)
        pair[i,j]=k
        for p in (i,j):
            if k not in groups[p]:groups[p].append(k)
    return W,groups,pair

def times(w,f):
    p={}
    for i,v in w.items():
        for j,b in f.items():
            k=i+2*j
            p[k]=(p.get(k,0)+v*b)%MOD
    return {i:x for i,x in p.items() if x}

def verify(e,x,out):
    k=0;total={}
    for j in groups[e]:
        for a,b in enumerate(W[j]):
            # The first direction publishes f in coordinate zero.
            f={q//2:v for q,v in out[k].items() if q%2==0}
            plus(total,1,times(b,f))
            for w in W[j]:
                assert out[k]==times(w,f)
                k+=1
    assert k==len(out) and x==total

def restrict(columns,a,j,mask):
    # Each z is [f, (UB_i f)_i]. Cut by one congruence.
    p=[z[a+1].get(j,0)&mask for z in columns]
    if not any(p):return
    i=min((i for i,v in enumerate(p) if v),key=lambda i:p[i]&-p[i])
    v=p[i]&-p[i]
    inv=pow(p[i]//v,-1,MOD)
    for k,b in enumerate(p):
        if k!=i and b:
            for x,y in zip(columns[k],columns[i]):plus(x,-(b//v)*inv,y)
    columns[i]=[scale(z,(mask+1)//v) for z in columns[i]]
    columns[:]=[z for z in columns if z[0]]
def start(B,m):
    C=[[{i:1}]+[{j+D*i:x for j,x in b.items()} for b in B] for i in range(m)]
    for a,b in enumerate(B):
        for j in range(D*m,D*(m+c)):restrict(C,a,j,MOD-1)
    return C
def missing(I,C,alpha):
    target=sum(1<<i for i,a in enumerate(alpha) if a<height)
    piv={}
    for u in I:
        for z in C[u]:
            for a,x in enumerate(z[1:]):
                b=sum(((t>>alpha[i])&1)<<i for i,t in x.items())
                while b:
                    i=b.bit_length()-1
                    if i not in piv:
                        piv[i]=b,(u,a,z)
                        target^=1<<i
                        if not target:return 0,[src for _,src in piv.values()]
                        break
                    b^=piv[i][0]
    h=target&-target
    for i,(v,_) in sorted(piv.items()):
        if (h&v).bit_count()%2:h|=1<<i
    return h,None
def build(r,W,groups):
    if r<q:return None,0
    N=D*(r+1)
    C=[start(w,r+1) for w in W]
    U=[{i:1} for i in range(N)]
    alpha=[0]*N
    for it in range(height*N+1):
        all_basis=[]
        for I in groups:
            h,B=missing(I,C,alpha)
            if h:break
            all_basis.append(B)
        if not h:return (U,alpha,all_basis),it
        S=[i for i in range(N) if h>>i&1]
        j=max(S,key=lambda i:alpha[i])
        J=[(i,1<<(alpha[j]-alpha[i])) for i in S if i!=j]
        def change(x):
            a=(x.get(j,0)+sum(v*x.get(i,0) for i,v in J))%MOD
            if a:x[j]=a
            else:x.pop(j,None)
        for i,v in J:plus(U[j],v,U[i])
        alpha[j]+=1
        mask=(1<<alpha[j])-1
        if any(U[j].get(i,0)&mask for i in range(D*(q+1))):return None,it+1
        for w,P in zip(W,C):
            for z in P:
                for v in z[1:]:change(v)
            for a in range(len(w)):restrict(P,a,j,mask)
    raise AssertionError


def inverse(A):
    n=len(A)
    M=[v+[int(i==j) for j in range(n)] for i,v in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i]&1)
        M[i],M[j]=M[j],M[i]
        t=pow(M[i][i],-1,MOD)
        M[i]=[(v*t)%MOD for v in M[i]]
        for j,row in enumerate(M):
            if i!=j and row[i]:
                M[j]=[(v-row[i]*w)%MOD for v,w in zip(row,M[i])]
    return [r[n:] for r in M]
def encode(U,alpha,x):
    y=[sum(x.get(i,0)*v for i,v in row.items())%MOD for row in U]
    assert all(t%(1<<a)==0 for t,a in zip(y,alpha))
    return [t>>a for t,a in zip(y,alpha) if a<16]
def prepare(e,B,alpha,K,local):
    A=[[z[a+1].get(i,0)>>v for g,a,z in B] for i,v in enumerate(alpha) if v<16]
    table=[]
    for g,a,z in B:
        f=z[0]
        y=[{} for _ in range(K)]
        for j,w in local(e,g,a):
            y[j]=times(w,f)
        table.append(y)
    return inverse(A),table
def apply(T,C):
    A,T=T
    v=[sum(x*y for x,y in zip(row,C))%MOD for row in A]
    y=[{} for _ in T[0]]
    for d,R in zip(v,T):
        if d:
            for x,w in zip(y,R):plus(x,d,w)
    return y
def columns(e,g,a):
    j=0
    for p in groups[e]:
        B=W[p]
        if g==p:
            yield from enumerate(B,j+a*len(B))
            return
        j+=len(B)**2
    raise AssertionError
D,height,c,q=2,16,3,0
W,groups,_=local_basis()
low,n=build(25,W,groups)
assert low is None
(U,alpha,B),m=build(26,W,groups)
print('cuts',n,m,'length',sum(16-a for a in alpha))
T=[]
for e,I in enumerate(groups):
    K=sum(len(W[g])**2 for g in I)
    code=prepare(e,B[e],alpha,K,columns)
    T.append(code)
    for g,a,z in B[e]:
        x=times(W[g][a],z[0])
        y=apply(code,encode(U,alpha,x))
        verify(e,x,y)
        for v in y:encode(U,alpha,v)
print('closed bases',sum(len(A) for A in B))
rng=Random(8597)
count=0
for i in range(1024):
    x={0:rng.randrange(MOD),1:rng.randrange(MOD)}
    for j in range(9):
        e=rng.randrange(11)
        y=apply(T[e],encode(U,alpha,x))
        verify(e,x,y)
        count+=1
        x=rng.choice([v for v in y if v] or y)
print('runs',count)

# Apply the same builder to the three-slot laws, with a split request.
from struct import pack,unpack
# Local certificates from dense coefficient rows, using only 16-bit residues.
from itertools import combinations
from random import Random
LOCMOD=65536
def unit(i,n):return tuple(int(j==i) for j in range(n))
def add(X,Y,a):
    return tuple((x+a*y)%LOCMOD for x,y in zip(X,Y)) if a%LOCMOD else X
def mix(B,x):
    v=(0,)*len(B[0])
    for a,w in zip(x,B):
        if a:v=add(v,w,a)
    return v
def pivot(B,i):
    k=min(range(len(B)),key=lambda j:(B[j][i]&-B[j][i]) or LOCMOD)
    x=B[k][i]
    if not x:return B,None,0
    v=x&-x
    P=B[k]
    inv=pow(x//v,-1,LOCMOD)
    return [add(z,P,-(z[i]//v)*inv) for l,z in enumerate(B) if k!=l],P,v
def ker(A):
    # A is a list of columns of the map.
    n=len(A)
    V=[a+unit(i,n) for i,a in enumerate(A)]
    r=len(A[0])
    for i in range(r):
        if not V:break
        V,x,v=pivot(V,i)
        if v and v>1:V.append(tuple((a*(LOCMOD//v))%LOCMOD for a in x))
    return [x[r:] for x in V]
def gen(B,d):
    B=list(B)
    out=[]
    for i in range(d):
        if not B:break
        B,x,v=pivot(B,i)
        if v:out.append(x)
    return out
def solve(B,x):
    for u in ker(B+[tuple(-a%LOCMOD for a in x)]):
        if u[-1]&1:
            t=pow(u[-1],-1,LOCMOD)
            return tuple(a*t%LOCMOD for a in u[:-1])
    return None
def val(A,i,x):
    z=[0]*(len(A)*7)
    for j,row in enumerate(A):
        for u in (0,1):
            for s,a in enumerate(row[2*i+u]):
                if a:
                    for t,b in enumerate(x[u::2]):
                        k=7*j+s+t
                        z[k]=(z[k]+a*b)%LOCMOD
    return tuple(z)
def images(A,W):
    return [val(A,i,x) for i in range(len(A[0])//2) for x in W]
def certificate(A,B):
    W=[unit(i,8) for i in range(8)]
    for it in range(129):
        old=len(W)
        saved=W
        for R in (A,B):
            V=ker(images(R,W))
            W=gen((mix(W,v) for v in V),8)
            if not W or any(solve(W,unit(i,8)) is None for i in range(2)):return None
        if old<=len(W) and all(solve(W,x) is not None for x in saved):break
    else:raise AssertionError
    W=[unit(i,8) for i in range(2)]+[(0,0)+x for x in gen((v[2:] for v in W),6)]
    ans=[]
    for R in (A,B):
        s=len(W)
        V=images(R,W)
        cols=[solve(V[s:],tuple(-a%LOCMOD for a in y)) for y in V[:s]]
        assert None not in cols
        ans.append(cols)
    return W,ans,it+1
def check(A,B,T):
    if len(T)!=3:return False
    W,ans,it=T
    s=len(W)
    if not (2<=s<=8 and len(ans)==2):return False
    def vector(v,n):return len(v)==n and all(type(a) is int and 0<=a<65536 for a in v)
    if any(not vector(v,8) for v in W):return False
    if W[:2]!=[unit(i,8) for i in range(2)]:return False
    for R,cols in zip((A,B),ans):
        # Here the four-candidate matrices have ten polynomial columns.
        if not (1<=len(R)<=10 and len(cols)==s):return False
        if any(len(row)!=10 or not all(vector(v,4) for v in row) for row in R):return False
        for x,C in zip(W,cols):
            if not vector(C,4*s):return False
            h=val(R,0,x)
            for i in range(len(C)//s):
                h=add(h,val(R,i+1,mix(W,C[s*i:s*(i+1)])),1)
            if any(h):return False
    return True

def rules():
    W=[{3:2},{2:2},{3:4},{2:4},{3:8},{3:16},{1:1,3:2},{2:1},{3:1}]
    one={0:1}
    def row(*xs):
        pol=[[0]*4 for _ in range(10)]
        for col,w,a in xs:
            for lag,v in w.items():pol[col][lag]=(a*v)%LOCMOD
        return pol
    yield [row((1,one,1),(2,one,-1),(4,{3:2},-1))]
    yield [row((0,{3:2},1),(3,one,-1))]
    for w in W:
        yield [row((2,w,1),(4,one,-1)),row((3,w,1),(6,one,-1)),
               row((0,{3:1},1),(3,{3:1},-1),(4,{3:1},-1),(7,one,-1))]
    yield [row((i,one,1),(2+i,one,-1),(4+i,one,-1)) for i in (0,1)]


def raw_registration():
    # Applicant gives dense rows only. Deduction of the local tables is included.
    def series(u):return {i:z for i,z in enumerate(u) if z}
    R=list(rules())
    G=[[] for _ in R]
    V=[]
    answer={}
    for e,f in combinations(range(12),2):
        data=certificate(R[e],R[f])
        assert data is not None and check(R[e],R[f],data)
        W0,L,n=data
        assert not check(R[e],R[f],(W0,[[],[]],n))
        g=len(V)
        V.append(tuple(map(series,W0)))
        size=len(W0)
        for i,A in zip((e,f),L):
            G[i].append(g)
            for b,y in enumerate(A):
                answer[i,g,b]=[(j,series(mix(W0,y[j*size:(j+1)*size]))) for j in range(4)]
    def loc(i,g,b):return answer[i,g,b]
    assert build(25,V,G)[0] is None
    (U0,alpha0,Y),cuts=build(26,V,G)
    K=4
    total=0
    tables=[]
    def verify_rows(e,x,y):
        for row in R[e]:
            T=[0]*30
            for j,v in enumerate([x]+y):
                for i,a in v.items():
                    for d,b in enumerate(row[2*j+i%2]):
                        T[i//2+d]+=a*b
            assert all(t%LOCMOD==0 for t in T)
    for e,cols in enumerate(Y):
        tab=prepare(e,cols,alpha0,K,loc)
        tables.append(tab)
        for g,a,z in cols:
            x=times(V[g][a],z[0])
            y=apply(tab,encode(U0,alpha0,x))
            verify_rows(e,x,y)
            for v in y:encode(U0,alpha0,v)
            total+=len(y)
    # Dense two-byte program with 54 slots, including unused positions.
    N=len(U0)
    def words(v,n):
        assert len(v)<=n
        return pack('<%dH'%n,*(list(v)+[0]*(n-len(v))))
    ser=bytearray(words(alpha0,N))
    def row(v):return [v.get(i,0) for i in range(N)]
    for u in U0:ser.extend(words(row(u),N))
    for inv,outputs in tables:
        for z in inv:ser.extend(words(z,N))
        ser.extend(bytes(2*N*(N-len(inv))))
        for cols in outputs:
            for v in cols:ser.extend(words(row(v),N))
        ser.extend(bytes(2*K*N*(N-len(outputs))))
    assert len(ser)==2*(N+(1+12+12*K)*N*N)
    # Execute this representation as decoded by a different reader.
    data=unpack('<%dH'%(len(ser)//2),ser)
    def dot(i,x):return sum(a*b for a,b in zip(data[i:i+N],x))%LOCMOD
    def send(e,x):
        p=[dot(N+i*N,x) for i in range(N)]
        a=[t>>v for t,v in zip(p,data[:N]) if v<16]
        h=N+N*N+e*N*N*(K+1)
        b=[dot(h+i*N,a) for i in range(N)]
        out=[[0]*N for _ in range(K)]
        for i,z in enumerate(b):
            for j,d in enumerate(out):
                start=h+N*N+(i*K+j)*N
                for u,t in enumerate(data[start:start+N]):d[u]+=z*t
        return [series([t%LOCMOD for t in d]) for d in out]
    random=Random(11)
    for i in range(64):
        x={i%2:1}
        for j in range(16):
            e=random.randrange(12)
            y=send(e,row(x))
            verify_rows(e,x,y)
            assert y==apply(tables[e],encode(U0,alpha0,x))
            x=random.choice([v for v in y if v] or y)
    print('dense build, pair tables, cuts, rows, bytes, decoded checks',len(V),cuts,total,len(ser),64*16,flush=True)
raw_registration()

W,groups,pair=local_basis()
for i in range(11):pair[i,11]=pair[0,i] if i else pair[0,1]
groups.append(sorted(set(pair[i,11] for i in range(11))))
def count(e):
    return 2 if e in (0,11) else (1 if e==1 else 3)
def local(e,g,a):
    if e==11:yield 0,W[g][a]
    elif e==0:
        if a==1:yield 0,{0:1}
        if a==2 and g==pair[0,1]:yield 1,{0:1}
    elif e==1:
        if a==0:yield 0,{7:2}
    elif g==pair[0,e]:
        if a==0:
            yield 0,{1:1}
            yield 2,W[g][2]
        if a==2:
            yield 0,{0:1}
            yield 1,W[g][2]
    elif a==0:yield 2,{7:1}
def parts(x,i):return {j//2:v for j,v in x.items() if j%2==i}
def direct(e,x,y):
    assert len(y)==count(e)
    a,b=parts(x,0),parts(x,1)
    p=[parts(z,0) for z in y];u=[parts(z,1) for z in y]
    if e==11:
        v=y[0].copy()
        plus(v,1,y[1])
        assert v==x
    elif e==0:
        v=p[0].copy()
        plus(v,2,{j+3:z for j,z in p[1].items()})
        assert v==b
    elif e==1:assert u[0]==scale({j+3:z for j,z in a.items()},2)
    else:
        w=W[pair[0,e]][2]
        assert p[1]==parts(times(w,p[0]),0)
        assert p[2]==parts(times(w,u[0]),0)
        v=a.copy()
        plus(v,-1,u[0]);plus(v,-1,p[1])
        assert u[2]=={j+3:z for j,z in v.items()}
for (e,f),g in pair.items():
    for E in (e,f):
        assert g in groups[E]
        for i,x in enumerate(W[g]):
            out=[{} for _ in range(count(E))]
            for j,y in local(E,g,i):out[j]=y
            direct(E,x,out)
            assert all(not y or y in W[g] or y==scale(W[g][2],2) for y in out)
print('pairs, local responses',len(pair),len(pair)*6)
assert build(25,W,groups)[0] is None

# Fixed additional outputs are scalar combinations of the base slots.
# Order on the wire is coordinate first, then candidate.
def mixing(P,e):
    k=count(e)
    M=[tuple(int(i==j) for i in range(k)) if j<k else
       tuple((1+2*(j*(2*e+1+6*i)+43*e+127*i))%MOD for i in range(k))
       for j in range(P)]
    return M
def stacked(M):
    return [int.from_bytes(b''.join(z.to_bytes(5,'little') for z in v),'little') for v in zip(*M)]
def header(e,m,P,seq,case,old,new,stage,code):
    key=(case<<26)|(old<<13)|new
    tag=(stage<<10)|code
    frame=pack('<4H3Q',1,e,m,P,seq,key,tag)
    version,ee,mm,pp,ss,k,v=unpack('<4H3Q',frame)
    assert (version,ee,mm,pp,ss)==(1,e,m,P,seq)
    assert (k>>26,(k>>13)&8191,k&8191,v>>10,v&1023)==(case,old,new,stage,code)
    return frame

from itertools import product
for inputs in product((0,11),(27,51),(4,1024),(0,2**64-1),(0,1023),(0,8191),(0,8191),range(4)):
    for code in (0,inputs[2]-1):
        assert len(header(*inputs,code))==32

def transfer(e,x,y,l,p,seq,P,m,M,S):
    N=2*m
    j=((seq>>2)|((seq&3)<<8))%P
    def head(stage,code=0):
        old=(3*seq+7)%8192
        return header(e,m,P,seq,seq%1024,old,(old+1)%8192,stage,code)
    def words(v):return pack('<%dH'%len(v),*v)
    req=head(0)+words([x.get(i,0) for i in range(N)])
    raw=bytearray(2*P*N)
    # 40-bit lanes are sufficient for three products of 16-bit values.
    for i in range(N):
        A,B,C=([v.get(i,0) for v in y]+[0]*3)[:3]
        u=sum(Z*t for Z,t in zip(S,(A,B,C))).to_bytes(5*P,'little')
        block=memoryview(raw)[2*P*i:2*P*(i+1)]
        block[::2],block[1::2]=u[::5],u[1::5]
        chk=unpack('<%dH'%P,block)
        if len(y)==1:assert all(t==a*A%MOD for t,(a,) in zip(chk,M))
        if len(y)==2:assert all(t==(a*A+b*B)%MOD for t,(a,b) in zip(chk,M))
        if len(y)==3:assert all(t==(a*A+b*B+c*C)%MOD for t,(a,b,c) in zip(chk,M))
    msg=head(1)+raw
    pick=head(2,j)+words(l+p)
    a,b={},{}
    for i in range(N):
        j0=32+2*(P*i+j)
        z=int.from_bytes(msg[j0:j0+2],'little')
        if z:(a,b)[i%2][i//2]=z
    state={2*i:v for i,v in a.items()}|{2*i+1:v for i,v in b.items()}
    z=[0]+[((l[i]+a.get(i,0))*(p[i]+b.get(i,0))-l[i]*p[i])%MOD for i in range(m)]
    reply=head(3)+words(z)
    return sum(map(len,(req,msg,pick,reply))),state,j

def batch(P,m):
    step,its=build(m-1,W,groups)
    U,alpha,B=step
    N=2*m
    T=[prepare(e,B[e],alpha,count(e),local) for e in range(12)]
    for e,Y in enumerate(B):
        for g,a,z in Y:
            x=times(W[g][a],z[0])
            out=apply(T[e],encode(U,alpha,x))
            direct(e,x,out)
            for v in out:encode(U,alpha,v)
    J=inverse([[b.get(i,0) for i in range(N)] for b in U])
    M=[mixing(P,e) for e in range(12)]
    S=[stacked(v) for v in M]
    size=nz=0
    used=[set() for _ in range(12)]
    for i in range(1024):
        e=i%12
        # Fill the entire invariant module, including late dates.
        z=[(rng.randrange(MOD)<<a)%MOD for a in alpha]
        x={j:v for j,row in enumerate(J) if (v:=sum(a*b for a,b in zip(z,row))%MOD)}
        if i<4:x={i%2:1}
        out=apply(T[e],encode(U,alpha,x))
        direct(e,x,out)
        l=[rng.randrange(MOD) for j in range(m)]
        p=[rng.randrange(MOD) for j in range(m)]
        n,st,pick=transfer(e,x,out,l,p,i,P,m,M[e],S[e])
        used[e].add(pick)
        encode(U,alpha,st)
        size+=n
        nz+=bool(st and max(st)//2==m-1)
    assert len(set.union(*used))==P
    assert min(map(len,used))==min(P,85)
    assert size==1024*(128+2*N*(P+2)+2*(m+1))
    print('batch P days, cuts, bytes, selected at last date',P,m+1,its,size,nz,flush=True)
for P,m in [(4,27),(4,51),(1024,27),(1024,51)]:batch(P,m)

def test(name,h,n,c0,T,groups,probes):
    global D,height,MOD,c,q
    D,height,MOD,c=n,h,1<<h,c0
    results=[]
    for q,r in probes:
        a,lo=build(r-1,T,groups)
        b,hi=build(r,T,groups)
        assert a is None and b is not None,(name,q,r,lo,hi,bool(a),bool(b))
        results.append((q,r,lo,hi))
    print(name,results)

test('field,1',1,1,3,[[{0:1},{i:1}] for i in (2,3)],[[0],[1]],[(0,5),(6,6)])
test('field,2',1,2,3,[[{0:1},{1:1},{6:1}]],[[0],[0]],[(0,3),(6,9)])
test('mod 4,1',2,1,2,[[{0:1},{i:a}] for i,a in [(1,1),(2,1),(2,2)]],
     [[0],[1],[2]],[(0,5),(4,6)])
w=[[{0:1},{1:1},x] for x in ({4:1},{4:1,5:2},{4:1,3:1})]
test('mod 4, triangle',2,2,2,w,[[0,1],[0,2],[1,2]],[(i,i+3) for i in (0,1,2,3,4,6)])
w,g,_=local_basis()
test('16-bit,11',16,2,3,w,g,[(3,26),(8,29),(19,40)])
```

```text
cuts 276 264 length 600
closed bases 594
runs 9216
dense build, pair tables, cuts, rows, bytes, decoded checks 66 264 2592 355860 1024
pairs, local responses 66 396
batch P days, cuts, bytes, selected at last date 4 28 264 851968 316
batch P days, cuts, bytes, selected at last date 4 52 264 1490944 314
batch P days, cuts, bytes, selected at last date 1024 28 264 113655808 499
batch P days, cuts, bytes, selected at last date 1024 52 264 214564864 492
field,1 [(0, 5, 2, 0), (6, 6, 0, 0)]
field,2 [(0, 3, 1, 5), (6, 9, 1, 3)]
mod 4,1 [(0, 5, 4, 2), (4, 6, 1, 2)]
mod 4, triangle [(0, 3, 7, 6), (1, 4, 4, 5), (2, 5, 5, 5), (3, 6, 5, 5), (4, 7, 5, 5), (6, 9, 5, 5)]
16-bit,11 [(3, 26, 265, 264), (8, 29, 260, 264), (19, 40, 260, 264)]
```

</details>

<a id="same-release"></a>
### 17.7　同じ移管で何を一つずつ変えられるか

[開予想] **H2 の検査。** 経路が決まると、どの区画で訂正が発生し得るかが変わる。
三部門は各 1,024 件の表の一括を提出する。確定前に各部門が自分の許可で独立に
選び直しても、どの案件にも実際に動く区画が一つは残らなければならない。
その**移管した旧区画と実際の行先**を指定して日次の訂正が来る。
動かなければこの訂正は発生しない。経路を決める際に、担当させたくない区画を
避けることもできる。ただし元の提出は常に選び直せる。

[開予想] 訂正の仕様を提出に先立って登録し、§17.3 のように一括内で共用する。
どの版にも適用できる表や固定のプログラムは購入済みの作業域に置ける。
提出を読んでから選び直しに使える全情報は、訂正の部品や引数を経由しても
[§12.7–9](evidence/G-144-cycles-07-12.md#primary-choice) の配布枠に含める。
各部門が判定する新候補自体は手元にあるが、元案の控えを各部門が持ち続ける運用には
下界を使わない。例えば $V$ を採るときは、提出前に $V$ を所有することを決め、
従来の $A,B$ を審査後に組み合わせて $V$ を無償で配ることはできない。
確定後の発行は §17.5 で別に課金する。従って両方の保証があれば、
先に許可を配り、選び直した版を一つ確定し、旧区画から確定版の行先を引き、
該当する一件に登録済みの発行を使えばよい。
表の参照は直結、振替表付き、再配分器までの累積、出口までの累積で順に 3、5、4、5 回。
二版の経路表等 992 MiB と作業域、検査 $100\cdot1024\cdot8192$ 表操作以内の手当ても残す。

[紙上証明済み・査読通過] **逆向き。** 任意の一つの集計器を固定すれば、許可に含めるべき提出も、
独立に選び直せる組への制約も変わらない。従って (12.7) の情報下限はそのまま要る。
逆に全区画が動く提出を一つ選び、そのままの三表を選び直す。このとき任意の一つの案件の
一つの旧区画で、任意の認定済み集計器の任意の単位入力から訂正を始められる。
他の案件の入力を零に固定し、それらの出力や経路表を一緒に計算しても、
一件に対する履歴戦略の一つになる。他の区画の値でこの区画の訂正を相殺した場合は
このキーに対する (13.1) を満たさない。従って (17.1) の必要性は経路の選び方にも残る。
移管のない組も認めて訂正を省く設計や、複数キーの合計だけを公開する設計には使えない。

[有限計算で支持された予想] **A だけを動かす。** 三者の全部の候補、許可、情報と審査費、
確定する経路を変えない。§17.1 の $t+2t^3$ を $t+4t^3$ に替える。
局所の条件を強めて全 55 対の**最小**半径を順に並べても一致する。
ところが全体では 26 と 24 になる。読取り後の報告を含めると当日込み 28 日と 26 日であり、
例えば残り 26 日の時点で一方だけ引き受けられる。§17.2 の二通りの検算の
係数を変えた行に、全対の列と全体の値を載せた。係数の違いはどの部門の許可からも読めない。

[紙上証明済み・査読通過] **B だけを動かす。** 集計器の全式と、経路が同じ場合の全てのキーの
発行・読取り・日数を保ち、直結から $U,V,P$ に替える。ここでの $P=CBA$ は
出口の累積表であり、§17.3 の候補数の枠とは区別する。公開する実変換の三つ組は
$(U,VU^{-1},PV^{-1})$ で全単射になる。出口だけで $P$ を検査できる。
直結では一件でも、提出によらない同じ許可だけでは足りない。
三部門の各々への射影はどんな表も含むから、三つとも全てを許し、
全区画を戻す組も通すことになる。半数以上が動く提出だけでも射影は変わらない。
どの一件の訂正の全履歴を与えてもこの区別は復元できない。
さらに通常枠での成否までを分けるのが B である。これは設計の二つの測定の独立性で、
二命題の論理的独立性は主張しない。

[開予想] **実際に選ぶ案。** 同じ発行単位を一括の全てに採用する場合、
一部門 1,056 バイトで比較する。条件を満たす選択肢で更新可能な範囲を短くし、
設定表の審査数を少なくする。無条件で実装のある案と不可能と分かった案の間を未決とした。

| 配布と日数 | 無条件 | A のみ | B のみ | 両方 |
| --- | --- | --- | --- | --- |
| 直結・部門内のラッパーまたは振替表、四週 | 未決 | 未決 | 不可 | 不可 |
| 同じ分担、八週 | 未決 | 未決 | 不可 | 不可 |
| $U,V,C$ または $U,V,P$、四週 | 未決 | 可 | 未決 | 可 |
| 同じ分担、八週 | 可 | 可 | 可 | 可 |

[開予想] 512 件を一度ずつ振り直すとき、両方なら **四週と $U,V,C$** を採る。
一括全件が同じ分担の四案では審査は 1,536 件。直結は少なくとも 1,024 件、
振替表 $T$ は 513 件で済むが、この配布枠を守れない。
$U,V,P$ は 2,560 件である。案件ごとに異なる分担を提出前に固定できるなら
[§12.16](evidence/G-144-cycles-07-12.md#mix-10) の 563 件の移行と振替表の併用で
1,076 件にできる。B なら [§14.22](evidence/G-144-cycles-07-12.md#orthogonal)
の下界も保たれる。移行が少なくとも 50 案件、管理を移す表が少なくとも 54 枚。
50 案件なら 90 枚以上であり、両最小値を同時には取れない。混在の最適値は開いている。

[開予想] **狭い適用範囲。** 提出で半数以上が動く案件だけの一括に
1,024–1,109 バイトを用意した場合にこの比較ができる。下端が最小予算だとはいわない。
それ以外の提出には 4,128 バイトを毎回確保する。
一部門 1,946 バイト以上なら振替表で配れるので、例えば 2,080 バイトなら
四案では振替表を選ぶ。A の四週での一律保証はこの場合も未決である。
A または B が他の入力で偽だとしても、表の未決欄が全て逆になるわけではない。

<a id="reach-13"></a>
### 17.8　何を仮定すると、どの問いが動くか

[開予想] **A の問い。** [n1029 の (19) と (101)](../../docs/note/n1029_locality_of_irreversible_change.md)
にある、全知と先読みなしの費用の差が破れる状況を調べる。
[§13.14](evidence/G-144-cycles-07-12.md#ordered) の局所試験で有界性を判定できる範囲でも、
部品の試験に合わせて幾らの定数を予約すれば足りるかは残っていた。
ここでの $t$ は n1029 の位置 $z$、期は別に $n$ である。読取りの指定を、次期に
一つだけが 1 となる指示 $\epsilon_j(n+1)$ とすれば
$x_{n+1}=\sum_j\epsilon_j(n+1)y_{n,j}$。
[§13.19](evidence/G-144-cycles-07-12.md#local-response) の通り、
二元体で最初だけ $y_{0,2}-y_{0,1}=1$、$y_{0,1}=g_0$ と置き、
$\epsilon_2(1)=\beta$ なら $x_1=g_0+\beta$。その後 $z$ 倍を繰り返せば
(101) の破綻を生む二履歴となる。これは有限幅の試験に落ちる。
各期の発行全体が修復 $h_n$ に当たり、(16.13) の $B(w)$ は同じ履歴での
最小費用であるから、(19) の $A_N$ 側に対応する。

[開予想] 先に将来の読取りまで一つ決めてから、その読取り専用の実装を作ることはできない。
今回の (16.13) は、履歴で変わる全知の費用を先に引いた後でも、段ごとの
**一律の発行半径そのもの**が現れるという等式である。

- 無条件には各段の単位入力に §15.8 の上限、§15.17 の下限があり、
  §16.8 で先に広がった入力の追加費用も取れる。体、一成分、幅一の主イデアル環、
  三層までの環では §§15–16 の正確な値が使える。
- A なら残る任意の可換 Artin 局所環、多成分の各段についても、
  (16.10)–(16.13) で有限半径での一律保証の成否と、何期から最悪差が一定になるかの上限を得る。
  例えば 16 ビット・二成分・幅 3 の翌日訂正までで、全要求数での差の最良定数を
  $[27,51]$ の下端に決定する。12 要求までなら §17.3 の実装も付く。
  各次元で実際に発行するものは今の変更に対する修復で、選び損ねたときの後続の修復も、
  同じ履歴を知った人が節約する日数も、元の位置で課金している。
- 一般の Noether 環で要求数をいくらでも増やしてよい場合は、
  一軸で有限な一律上限があることと Artin 性が同値になる（§§15.8、15.17 と有限直積）。
  軸以外の合流を含める場合、係数が Artin 局所環なら §16.4 の次元と係数の有限性による
  判定になる。有限直積では零でない成分ごとに適用する。
  整数でも要求数を固定すれば三要求の §15.21 があり、任意の数の要求の
  正確な上限や、非可換な移動での成長次数までは出ない。
  任意の未知文脈での静的な交換比較 [A13](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md)
  も別に残る。

[開予想] **B の問い。** 目標の設定 B が指定する
[n1033 §§7.1–4 の X1](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md)
を、同じ辞書、候補名、全部門の選び直し、件数と群に関する元の極限で測る。
[n1040 第 4 問](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) の短い記述にある
$\log_2(5)/9$ と $1/3$ の二数は、この目標の $\log q$ 単位の共通率とは異なる。
ここで決めると予想するのは次の量である。

- 三角形の共通率の既知の下限 $1/2$ は無条件で $11/21$ まで上がった（付録 (11.8)）。
  [B](evidence/G-144-cycles-07-12.md#trace-cost) なら $2/3$、総和は 2 になり、
  [§12.6](evidence/G-144-cycles-07-12.md#x1-odd) の (12.6) により奇数長の全てで
  全体の率に対する面が定まり、他の面と合わせて領域が出る。
  有限件の段階から許可の重複を制限せず、各者が再使用する各項に課金する。
- 部門の候補を、変更箇所とそこでの値を含む一つの Atom と見る。位置付きの禁止を
  全て除いた後の関係に直接試験を置くので、禁止の個数が等しくても差が出る。
  (11.3) の群表現の直交性を使えない
  [整数の三次式](evidence/G-144-cycles-07-12.md#integer-trace) でも下界は増える。
  B1 の分類や、交差変更の局所証明書に長さの下限を与えたとはいわない。

[開予想] **鋭さ。** A で試験する $D$ 要求のうち、ある一組だけを試験しなければ、
その組に $D$ 個の座標を順に回る移動を一つずつ与え、一辺だけ $t$ 倍すればよい。
各移動ではそれ以外の座標を零にし、組外は恒等とする。残る試験の最大半径は 1 以下、
全体は無限である。全座標の単位からの保証に対し、局所試験だけから一つの単位を省くと、
その一座標で $t$ 倍し続ける一要求を見落とす。試験は一手を何度も別々に試すだけでも不足する。
読取りの先取りについては §17.2、同じ段への非線形な帰還は一成分二要求の §16.9、
基準値を減らす場合は §16.10 に小さい反例がある。状態の各座標を日ごとに独立なイデアルの直和に限ると
§17.2 で 26 が 36 になる。B では §12.14 の一文字と二値の反例で、基準分布の積、
モーメント、許可の直積全体での一定値、各者への課金がそれぞれ必要となる。
どちらも、結論を出したい入力から反例だけを除く制約を置かない。

[開予想] **既知の方法との距離。** [§14.25](evidence/G-144-cycles-07-12.md#compare-12)
と [§12.15](evidence/G-144-cycles-07-12.md#integer-trace) に挙げた比較に、次を加える。

1. 制御不変部分空間と安全ゲームの前像反復は固定した系と半径に使える。
   §17.4 の一つの実現の計算にも使う。今回必要なのは、有限の各試験の勝てる空間が
   全て異なってよいときの、全ての規則を通じた最良値である。
   §17.7 の二例では全ての対の最良値を知っても、この一実現での長さは決まらない。
2. 体の場合の §15.8 の正規化は、付値で重みを付けた和を合わせる Helly 型の議論である。
   Gaubert と Meunier の熱帯凸性に関する Helly の定理では、熱帯半環の座標に
   最大と平行移動を使う。ここでは同じ付値列でも異なる方向の列があり、係数の相殺がある。
   定数列を入れ替えて小行列式の付値を制御すると、冪零元を含む列での共通の和まで出る。
   その段階で得る (15.6) は $k$ を固定した後の等号には届かない。
3. イデアルの商と積も単独では既知である。一成分で $L$ が 1 を含むとき、
   $(J:L)L$ は $L$ から $J$ への全準同型の像の和である。
   実際 $s^c L\subset R$ で、$s^c$ を掛けてから 1 の像を使い $s^c$ を消せる。
   ところが多成分では全ての準同型を許せず、同一の係数で全ての読取りを実現する。
   $Z$ が含む全方向の量 $E_D$、その時点で要求ごとに出せる係数の量 $\gamma_D$ を
   混同すると §15.22 で一日の幅から誤る。$J$ を座標ごとに使う方針も §16.11 で破れる。
   二つの量に分けると既に広がった入力、初回に必要な余分な日数、読取りの後の積、
   全知との差に同じ値を使える。しかも (16.3) の右辺は全成分の組合せを調べずに済む。
4. B の三つの行列の跡は既知の行列積の表現である。Finner 型の積分評価なら
   独立な入力を各関数がどれだけ読むかで指数を付けられる。
   [§12.4](evidence/G-144-cycles-07-12.md#trace-cost) の (12.3) は
   三入力を見てからその点で使える許可の重みの最大を取る。重なりのある許可を
   別々に加えれば同じ点を何度も払う。一方、最大の許可一つの測度も実三重積も
   §12.3 の比較で失敗する。辺での添字共有を残した試験が、同じ候補を再利用する許可、
   交差する複数の語と、整数の積の制約でこの損失を除けるかが問われている。

[開予想] **調査の限界。** この比較は上の定理の内容と付録で確かめた定式化の範囲である。
付値環上の凸性、可換環の加群のトレース、切替え制御の文献、
三重積の因数分解と通信量の研究について、網羅的な優先性は調べられていない。

[開予想] **[n1040](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) と
[G-143](G-143-aat-future-equivalence-and-preemptive-choice.md) への照合。**

| 問い | 同じ例で測れること | 届かないこと |
| --- | --- | --- |
| 第 5 問 | 入口の振り直しで直結は $\{A\},\{B,C\}$ を打つ必要があり $B$ を補正すれば達成。従って最小横断数は 2。振替表でも $U,V,C$ でも 1。§17.7 の全 55 数だけからの最悪半径の推定は二例で最大絶対誤差 1 以上 | 任意の局所観測での近似率の限界 |
| 第 6・7 問 | [付録 §12.8](evidence/G-144-cycles-07-12.md#primary-choice) の $U=A,V=BA$ から $B=VU^{-1}$ に戻せる。置換を固定すれば加算座標の変換と逆変換は双対数環上でも通り、最終写像に対する要求の増分 $\Delta E=0$。部門内だけのラッパーは横断数を下げず、$T$ は下げても独立承認には効かない。B なら通常枠では一部門の所有権の変更で両方を解消 | 設定 C の一般の導来ブローアップの存在や最適性 |
| 第 8 問 | 版の確定後は一つの訂正列の間、経路と集計器の版を固定する。切替え前の表・逆表と発行部品も一版ずつ保管。旧版の受付に戻せる。二版とも使用中のとき第三版は受け付けない | 既に発行した値の取消し、継続中の訂正を新しい版に強制移行する費用、世代数無制限の最適計画 |

[紙上証明済み・査読通過] G-143 §29.2 の $\mathcal E$ は、先に値を固定したとき全精度で残りの
正の Law が通れば一つの実現があるという性質である。今回の一段の有限半径では、
任意の有限期間を全分岐に対して通せれば、§16.10 の下降列の停止で一つの戦略が出る。
各枝の全知の解しかなければ、分配の例のように読取り前の一手すら揃わない。

[紙上証明済み・査読通過] G-143 §35.7 の桁損失と今回の違いは、$\Delta=0$ でも試せる。
体上一変数で二要求の残差を $y_i-tM_i x$ とし、入力と両出力を変数にする。
級数で各次数の最小を測ると、出力を残差だけ直して核に入り、
写像は精度を下げないから $d_\omega(u)=\omega(Au)$ である。従って
$\beta_{A,\omega}(n)=n-1$（単位重み、$n\ge1$）、言語の $\lambda(0)=1$。
行列を両方とも $e_1$ から $e_2$ への一方向の移動とすれば半径 1。
二番目だけを逆向きの移動に替えると交互に読んで発散する。
一回の補正で保存できる精度を揃えても、同じ項を繰り返し使えるかが変わる。

<a id="trace-recheck"></a>
### 17.9　同時承認の式も別に壊せるか

[有限計算で支持された予想] B の命題だけから始めた独立の反証側でも
(12.3) に帰着した。全ての局所部分集合のうち、積が許容関係に入るものを列挙する。
同じ集合を重ねて登録しても、その集合を使えるときの番号の確率をまとめてよい。
各点で三者の重みの積が最大の許可を選び、(12.3) の各項を確率に直してから、
各部門の受信分布で重みの二乗を更新する。複数の初期値で最大 55 回の反復。
最後に元のエントロピーの式でも余裕を調べた。全ての局所確率の最大を求めたとはいえない。

[有限計算で支持された予想] **測定の対応。** 行列を一列にした行にそれぞれ
$\sqrt{\mu_i(x_i)}$ を掛けたものを作り、三つの積の跡を $T(x)$ とした。
この行を並べた行列の列が正規直交なら二次モーメントの条件を満たす。
選んだ関係上で偏角が一定、$\log_2|T(x)|^2$ が三つの局所関数の和なら、
一部門で偏角を打ち消して各関数の 2 の冪を正規化すればよい。
現れない文字の重みも正に取れる。こうして $W(x)=|T(x)|^2=\lambda^2\mu(x)$。
(12.3) の項の係数に $W$ を直接使い、(12.1) の余裕は
$\sum_i H(Z_i)+2\sum_x p_X(x)\log_2(p_X(x)/W(x))$ で検査できる。

[有限計算で支持された予想] **追試。** 二値の非空関係 255 個を含む 829 例に加え、
空でない一組の座標上で和の偶奇が一定な 106 例では一様基準で試験を強くした。
該当する座標の数が最大となる組を使う。一つならその値で $\sqrt2$、他は 1、
二つなら $(1,(-1)^x)$ とその縦列、三つなら各 $\operatorname{diag}(1,(-1)^x)$ とし、
二つ目の成分の符号を一か所で偶奇に合わせる。
$\lambda^2$ は順に 2、4、4。ほかに異なる行列の大きさ、穴をあけた関係、
複素数の位相、複写される片側の割合が $10^{-15}$ の場合も使った。
違反の検出は余裕が $-10^{-8}$ を下回ることとした。偏角の一致、直交性、
局所関数の解も浮動小数点であり、等号の証明には用いない。

<details>
<summary>許可を点ごとに選ぶ９３５例の検査</summary>

[有限計算で支持された予想] 乱数の種は 14413。入力数、点と許可の組数、複数の許可を持つ点が二つ以上ある入力数、(12.3) の最大測定値、(12.1) の最小余裕、重なる入力に限った最大値（該当なしは零）を出す。

```python
# Independent stress test with seed 14413.
import itertools as it
from random import Random
from math import sqrt, log2, cos, sin, pi
from collections import defaultdict
rnd = Random(14413)
near = 1e-10
def norm2(v):
    return sqrt(sum(x*x for x in v))
def normalize(v):
    s=norm2(v)
    return tuple(x/s for x in v)
def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]
def had(A, j,k, theta=pi/4, phase=1):
    s,c=sin(theta),cos(theta)
    a,b=A[j],A[k]
    A[j]=[c*x+phase*s*y for x,y in zip(a,b)]
    A[k]=[c*y-phase.conjugate()*s*x for x,y in zip(a,b)]
def tensor(A,B,C,dims):
    h,i,j=dims
    T={}
    for xi,(a,b,c) in enumerate(it.product(A,B,C)):
        ix=(xi//len(B)//len(C),xi//len(C)%len(B),xi%len(C))
        e=sum(a[u*i+v]*b[v*j+w]*c[w*h+u] for u in range(h) for v in range(i) for w in range(j))
        if abs(e)>near:T[ix]=e
    return T
def spectral(A):
    # maximum column Gram distance from identity. Calls use isometric columns
    return max(abs(sum(r[x].conjugate()*r[y] for r in A)-(x==y)) for x in range(len(A[0])) for y in range(len(A[0])))
def level(T,R):
    # Factor abs(T)^2 on every coordinate axis over the chosen positive entries.
    # Scaling to actual distributions mu_i uses these log2 weights and lambda.
    names = sorted({(i,x) for e in R for i,x in enumerate(e)})
    rows = {}
    coeff = {}
    for e in R:
        eq=[float(e[i]==x) for i,x in names]+[log2(abs(T[e])**2)]
        for v in sorted(rows):
            if abs(eq[v])>1e-9:eq=[b-eq[v]*a for b,a in zip(eq,rows[v])]
        piv=next((j for j,b in enumerate(eq[:-1]) if abs(b)>1e-9),None)
        if piv is None:
            if abs(eq[-1])>1e-8:return False
        else:rows[piv]=[a/eq[piv] for a in eq]
    return True
def bits(S):
    return [j for j in range(S.bit_length()) if S>>j & 1]
def subs(S):
    b=S
    while b:
        yield b
        b=(b-1)&S
def allboxes(E):
    # process a point, enumerate only its possible boxes from its coordinate fibres
    fibre=[defaultdict(int) for i in range(3)]
    for e in E:
        for i in range(3):fibre[i][e[:i]+e[i+1:]] |= 1<<e[i]
    options={}
    for e in E:
        axes=[fibre[i][e[:i]+e[i+1:]] for i in range(3)]
        covered=[]
        for z in it.product(*(subs(s) for s in axes)):
            if all((z[i]& (1<<e[i])) and min(bits(z[i]))==e[i] for i in range(3)):
                box=tuple(it.product(*(bits(s) for s in z)))
                if all(x in E for x in box):
                    for x in box:options.setdefault(x,[]).append(z)
    return options
def H(v):
    return sum(-p*log2(p) for p in v if p)
def direct(W,D,w):
    # Convert winning weights to a joint law. Verify original entropy deficit.
    assigned=[]
    for e,xs in D.items():
        z=max(xs,key=lambda z:w[0][z[0]]*w[1][z[1]]*w[2][z[2]])
        v=W[e]*w[0][z[0]]*w[1][z[1]]*w[2][z[2]]
        if v:assigned.append((v,z,e))
    s=sum(v for v,z,e in assigned)
    Z=[defaultdict(float) for _ in range(3)]
    d=0
    for v,z,e in assigned:
        p=v/s
        d+=p*log2(p/W[e])
        for i,a in enumerate(z):Z[i][a]+=p
    return s,2*d+sum(H(t.values()) for t in Z)
def run(W, nstarts=8):
    D=allboxes(W)
    if not D:return None
    axes=[sorted({z[i] for zz in D.values() for z in zz}) for i in range(3)]
    best=0
    total=0
    for k in range(nstarts):
        # Full set of nonempty subsets as possible Zi. Each allowed tuple is scored.
        w=[]
        for axis in axes:
            if k==0:arr=[int(b.bit_count()==1) for b in axis]
            elif k==1:arr=[b.bit_count()**3 for b in axis]
            elif k==2:arr=[1]*len(axis)
            else:
                a=rnd.uniform(-2,4)
                arr=[rnd.expovariate(1)*b.bit_count()**a for b in axis]
            w.append(dict(zip(axis,normalize(arr))))
        old=0
        for loop in range(55):
            u,v,t=w
            scores=[defaultdict(float) for _ in range(3)]
            score=0.
            for e,zs in D.items():
                prob,a,b,c=max((u.get(a,0)*v.get(b,0)*t.get(c,0),a,b,c) for a,b,c in zs)
                val=prob*W[e]
                if val:
                    score+=val
                    scores[0][a]+=val
                    scores[1][b]+=val
                    scores[2][c]+=val
            total+=1
            if score>best:
                best=score
                wbest=w
            if score-old<1e-12:break
            old=score
            w=[{a:sqrt(g.get(a,0)/score) for a in axis} for g,axis in zip(scores,axes)]
    s,deficit=direct(W,D,wbest)
    assert abs(s-best)<1e-7 and deficit< -2*log2(s)+1e-7
    if deficit< -1e-8:
        print('COUNTEREXAMPLE',deficit,W,wbest,flush=True)
        raise ValueError()
    return best,deficit,total,sum(len(v) for v in D.values()),sum(len(v)>1 for v in D.values())
summary=defaultdict(lambda:[0,0,0,0,0.,1e100,0.,None])
def add(name,W,nstarts=8):
    if not W:return
    score,deficit,total,choices,noverlap=run(W,nstarts)
    row=summary[name]
    row[0]+=1;row[1]+=total;row[2]+=choices;row[3]+=int(noverlap>=2)
    row[4]=max(row[4],score);row[5]=min(row[5],deficit)
    if noverlap>=2 and score>row[6]:row[6]=score;row[7]=W
def report():
    for name,row in sorted(summary.items()):
        print(name,row[0],row[2],row[3],round(row[4],6),round(row[5],6)+0.,round(row[6],6))
def sweep():
    # cases with all positive entries of one common phase and factorable magnitudes
    for mode in ('split','Walsh','rotation','complex','isometry','rectangular'):
        for trial in range(90):
            dims=(1,2,3) if mode=='rectangular' else (2,2,2)
            M=[]
            for i in range(3):
                n=dims[i]*dims[(i+1)%3]
                A=eye(n)
                if mode=='isometry':A.extend([[0]*n for j in range(2)])
                for j in range({'split':rnd.randint(1,4),'Walsh':4,'rotation':9,'complex':4,'isometry':3,'rectangular':4}[mode]):
                    if mode=='Walsh':a,b=[(0,1),(2,3),(0,2),(1,3)][j]
                    elif mode=='isometry' and j<2:a,b=rnd.randrange(n),n+j
                    else:a,b=rnd.sample(range(len(A)),2)
                    had(A,a,b,theta=(rnd.uniform(0,pi) if mode in ('rotation','isometry') else pi/4),phase=(rnd.choice((1j,-1j,1,-1)) if mode=='complex' else rnd.choice((1,-1))))
                if mode=='Walsh':
                    A=[[v*rnd.choice((1,)) for v in a] for a in A]
                    mask=[rnd.choice([1,-1]) for j in range(n)]
                    A=[[x*y for x,y in zip(a,mask)] for a in A]
                A=[[x*s for x in a] for a,s in zip(A,[rnd.choice([1,-1]) for a in A])]
                assert spectral(A)<near
                M.append(A)
            T=tensor(*M,dims)
            assert abs(sum(abs(x)**2 for x in T.values())-dims[0]*dims[1]*dims[2])<near
            groups=defaultdict(list)
            for x,a in T.items():
                z=a/abs(a)
                groups[round(z.real,7),round(z.imag,7)].append(x)
            E=max(groups.values(),key=lambda R:sum(abs(T[x])**2 for x in R))
            levels=defaultdict(list)
            for x in E:levels[round(abs(T[x]),9)].append(x)
            R=max(levels.values(),key=lambda R:sum(abs(T[x])**2 for x in R))
            E.sort(key=lambda x:-abs(T[x]))
            S=[]
            for x in E:
                if level(T,S+[x]):S.append(x)
            if len(S)>len(R):R=S
            assert level(T,R)
            add(mode,{x:abs(T[x])**2 for x in R},7)
def structured():
    # Matrix units and exactly duplicated columns, including dependent and asymmetric cases.
    for dims in ((1,1,1),(1,2,3),(2,2,2),(2,3,5),(3,3,3),(4,4,4)):
        T=tensor(*(eye(dims[i]*dims[(i+1)%3]) for i in range(3)),dims)
        add('units',{x:1. for x in T})
    for eps in (.5,1e-3,1e-9,1e-15):
        M=[]
        for i in range(3):
            A=eye(4)
            A.extend([[0]*4 for j in range(4)])
            for j in range(4):
                A[j][j]=sqrt(1-eps)
                A[j+4][j]=sqrt(eps)
            assert spectral(A)<near
            M.append(A)

        W={(u+4*a,v+4*b,w+4*c):eps**(a+b+c)*(1-eps)**(3-a-b-c)
            for u,v,w in tensor(eye(4),eye(4),eye(4),(2,2,2)) for a,b,c in it.product((0,1),repeat=3)}
        add('duplicates',W)
        for j in range(3):
            S={e:y for e,y in W.items() if sum(v>=4 for v in e)<=j}
            add('punctured',S)
    # Uniform scalar channels: remove one corner, parity or star union.
    for n in (2,3,4):
        U={x:n**-3 for x in it.product(range(n),repeat=3)}
        for test in (lambda x:all(x),lambda x:sum(x)%2,lambda x:sum(y>0 for y in x)>=2,lambda x:len(set(x))==1):
            add('scalar',{x:y for x,y in U.items() if not test(x)})
def allbinary():
    # 255 restrictions of the constant scalar test on 3 uniform bits.
    for n in range(256):
        W={x:1/8 for j,x in enumerate(it.product(range(2),repeat=3)) if n>>j&1}
        add('binary',W,5)
        if not W:continue
        L=max(m.bit_count() for m in range(8) if
              len({sum(e[i] for i in bits(m))%2 for e in W})==1)
        if L:
            state=rnd.getstate()
            add('binary_parity',{e:(2 if L==1 else 4)/8 for e in W},5)
            rnd.setstate(state)

for fn in (structured,allbinary,sweep):
    fn()
print('family cases incidences overlapping best_score min_slack best_on_nonsingletons')
report()
```

```text
family cases incidences overlapping best_score min_slack best_on_nonsingletons
Walsh 90 5766 80 1.0 0.0 1.0
binary 255 2952 221 1.0 0.0 1.0
binary_parity 106 552 72 1.0 0.0 1.0
complex 90 883 56 1.0 0.0 1.0
duplicates 4 2048 4 1.0 0.0 1.0
isometry 90 16095 90 1.0 0.0 1.0
punctured 12 1536 8 1.0 0.0 1.0
rectangular 90 3093 89 1.0 0.0 1.0
rotation 90 1864 90 0.974345 0.074991 0.974345
scalar 12 14271 11 0.5 2.0 0.5
split 90 4021 90 1.0 0.0 1.0
units 6 136 0 1.0 0.0 0.0
```

</details>

[有限計算で支持された予想] **重なりと逆符号を同時に残す場合。** 各部門で $2\times2$ の行列単位四つから
二つを順序付きで選び、その和と差をそれぞれ新しい文字に足す。元の二つの重みは各
$1-2\epsilon$、新しい二文字は各 $\epsilon$、ほかは 1 とする。
これらの行列を $E_i$、重みを $m_i$、各部門の重みの和を $M_i$ とすれば、
$\mu_i=m_i/M_i,\ W_i=\sqrt{M_i}E_i$。和と差で交差項が消える。
元の積 $\operatorname{tr}(E_1 E_2 E_3)=1$ の全点を取れば、
(12.3) の係数 $\lambda^2\mu$ はその点の重みの積である。
順序付き $12^3$ 組を添字の入替えと巡回で 76 組に整理し、六つの比率で測った。
同じ文字を含む異なる許可の両方に結果の分布で $10^{-10}$ 超の確率がある場合を
別に集計した。許可の全列挙は関係を固定して行い、確率の取り方は多始点探索である。

<details>
<summary>和と差、二つずつの符号、重みの六通りを検査</summary>

[有限計算で支持された予想] モーメントと許容関係は整数で検査。比率の分子・分母、最大スコア、最小余裕、上の重なりがあるときの最大スコアを小数点以下 6 桁に丸めて出す。

```python
# Independent stress test with seed 14413.
import itertools as it
from random import Random
from math import sqrt, log2, cos, sin, pi
from collections import defaultdict
rnd = Random(14413)
near = 1e-10
def norm2(v):
    return sqrt(sum(x*x for x in v))
def normalize(v):
    s=norm2(v)
    return tuple(x/s for x in v)
def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]
def had(A, j,k, theta=pi/4, phase=1):
    s,c=sin(theta),cos(theta)
    a,b=A[j],A[k]
    A[j]=[c*x+phase*s*y for x,y in zip(a,b)]
    A[k]=[c*y-phase.conjugate()*s*x for x,y in zip(a,b)]
def tensor(A,B,C,dims):
    h,i,j=dims
    T={}
    for xi,(a,b,c) in enumerate(it.product(A,B,C)):
        ix=(xi//len(B)//len(C),xi//len(C)%len(B),xi%len(C))
        e=sum(a[u*i+v]*b[v*j+w]*c[w*h+u] for u in range(h) for v in range(i) for w in range(j))
        if abs(e)>near:T[ix]=e
    return T
def bits(S):
    return [j for j in range(S.bit_length()) if S>>j & 1]
def subs(S):
    b=S
    while b:
        yield b
        b=(b-1)&S
def allboxes(E):
    # process a point, enumerate only its possible boxes from its coordinate fibres
    fibre=[defaultdict(int) for i in range(3)]
    for e in E:
        for i in range(3):fibre[i][e[:i]+e[i+1:]] |= 1<<e[i]
    options={}
    for e in E:
        axes=[fibre[i][e[:i]+e[i+1:]] for i in range(3)]
        covered=[]
        for z in it.product(*(subs(s) for s in axes)):
            if all((z[i]& (1<<e[i])) and min(bits(z[i]))==e[i] for i in range(3)):
                box=tuple(it.product(*(bits(s) for s in z)))
                if all(x in E for x in box):
                    for x in box:options.setdefault(x,[]).append(z)
    return options
def H(v):
    return sum(-p*log2(p) for p in v if p)
def direct(W,D,w):
    # Convert winning weights to a joint law. Verify original entropy deficit.
    assigned=[]
    for e,xs in D.items():
        _,a,b,c=max((w[0][a]*w[1][b]*w[2][c],a,b,c) for a,b,c in xs)
        z=(a,b,c)
        v=W[e]*w[0][z[0]]*w[1][z[1]]*w[2][z[2]]
        if v:assigned.append((v,z,e))
    s=sum(v for v,z,e in assigned)
    Z=[defaultdict(float) for _ in range(3)]
    d=0
    for v,z,e in assigned:
        p=v/s
        d+=p*log2(p/W[e])
        for i,a in enumerate(z):Z[i][a]+=p
    return s,2*d+sum(H(t.values()) for t in Z)

from math import prod

def dilute(pair, n=4):
    a,b=pair
    A=eye(n)
    A.extend([[int(j==a)+s*int(j==b) for j in range(n)] for s in [1,-1]])
    return A

def mass(pair,u,d,n=4):
    q=[d-2*u*int(j in pair) for j in range(n)]+[u,u]
    A=dilute(pair,n)
    assert all(t>0 for t in q)
    assert all(sum(row[i]*row[j]*p for row,p in zip(A,q))==d*int(i==j) for i in range(n) for j in range(n))
    return q

def opt(D,W,v0,nstep):
    # select all possible eligible boxes at each point, no pre-pruning
    u,v,t=v0
    best=0
    used=0
    for _ in range(nstep):
        totals=[[0.] * len(s) for s in (u,v,t)]
        S=0.
        for e,zs in D:
            r,a,b,c=max((u[a]*v[b]*t[c],a,b,c) for a,b,c in zs)
            r*=W[e]; S+=r
            totals[0][a]+=r; totals[1][b]+=r; totals[2][c]+=r
        used+=1
        if S<best+1e-13:break
        best=S
        st=(u,v,t)
        u,v,t=([sqrt(x/S) for x in y] for y in totals)
    return best,st,used
def attacks():
    n=4
    pairs=list(it.permutations(range(n),2))
    # Mod out the three shared basis swaps and cyclic permutations.
    def canonical(P):
        for z in it.product((0,1),repeat=3):
            Q=tuple(tuple(a^(2*z[i]+z[(i+1)%3]) for a in p) for i,p in enumerate(P))
            for j in range(3):
                if Q[j:]+Q[:j]<P:return False
        return True
    counts=defaultdict(int)
    bestscore=defaultdict(float)
    bestmixed=defaultdict(float)
    minslack=defaultdict(lambda:1e99)
    for P in it.product(pairs,repeat=3):
        counts['raw']+=1
        if not canonical(P):continue
        counts['orbit']+=1
        mats=[dilute(p) for p in P]
        R={x for x,v in tensor(*mats,(2,2,2)).items() if v==1}
        D=allboxes(R)
        assert len(D)==len(R)
        counts['incidences']+=sum(len(q) for q in D.values())
        items=sorted(D.items())

        # Winner labels for every old matrix unit and its superposition extensions.
        unit={0:1,1:2,2:4,3:8}
        starter=[[0.]*64 for i in range(3)]
        for i,(a,b) in enumerate(P):
            for j in range(4):
                idx=unit[j]+(48 if j==a else 16 if j==b else 0)
                starter[i][idx]=.5
        allw=[[1. if j in (1,2,4,8) else 0. for j in range(64)] for i in range(3)]
        for u,d in [(1,10**12),(1,100),(1,6),(1,3),(49,100),(499999,10**6)]:
            rows=[mass(pair,u,d) for pair in P]
            # R has raw trace exactly 1, mu_i(j)=row[j]/sum(row).
            # W_i(j)=sqrt(sum(row)/d)*A_i(j); then lambda^2=prod(sum(row)/d)
            W={e:prod(q[x] for x,q in zip(e,rows))/d**3 for e in R}
            scores=[]
            for k in range(6):
                if k==0:v0=starter
                elif k==1:v0=[normalize(row) for row in allw]
                elif k==2:v0=[[1./8]*64 for i in range(3)]
                else:
                    v0=[]
                    for i in range(3):
                        unknown=rnd.uniform(-1.5,2.5)
                        v0.append(normalize([rnd.expovariate(1)*(1+j.bit_count())**unknown for j in range(64)]))
                score,st,used=opt(items,W,v0,70)
                counts['iter']+=used
                counts['starts']+=1
                mass_used=[[0.]*64 for i in range(3)]
                for x,zs in items:
                    f,a,b,c=max((st[0][a]*st[1][b]*st[2][c],a,b,c) for a,b,c in zs)
                    for i,idx in enumerate((a,b,c)):
                        mass_used[i][idx]+=f*W[x]/score
                mixed=any(any(s[a]>1e-10 and s[b]>1e-10 and a&b for a,b in it.combinations(range(64),2)) for s in mass_used)
                if mixed:
                    counts['mixed']+=1
                    bestmixed[u,d]=max(bestmixed[u,d],score)
                scores.append((score,k))
                val,gap=direct(W,D,st)
                assert abs(val-score)<1e-8 and gap<-2*log2(val)+1e-7
                if gap< -1e-8:raise ValueError((P,u,d,score,gap,st))
                bestscore[u,d]=max(bestscore[u,d],score)
                minslack[u,d]=min(minslack[u,d],gap)
            counts['instances']+=1
    print({k:v for k,v in counts.items() if k not in ('mixed','iter')})
    for u,d in bestscore.keys():
        print(u,d,round(bestscore[u,d],6),round(minslack[u,d],6)+0.,round(bestmixed[u,d],6))

attacks()
```

```text
{'raw': 1728, 'orbit': 76, 'incidences': 54370, 'starts': 2736, 'instances': 456}
1 1000000000000 1.0 0.0 1.0
1 100 0.99954 0.001311 0.99954
1 6 1.0 0.0 1.0
1 3 1.0 0.0 1.0
49 100 1.0 0.0 1.0
499999 1000000 1.0 0.0 1.0
```

</details>

<a id="local-trace"></a>
#### 17.9.1　一部門の許可だけで足りる場合

[紙上証明済み・査読通過] **反証側の観察からの拡張。** 二部門で文字ごとに行列単位と単点の許可を使うと、
残る部門で同じ文字を複数の許可に使っても、行列単位の添字ごとに寄与を合わせられる。
ここから単点と行列単位の制限を外す。
[付録 (12.3)](evidence/G-144-cycles-07-12.md#trace-cost) で一部門を選び、第 2 とする。
各部門で $p_{ia}=\mu_i(B_i(a))>0$ の許可だけを取り、次を作る。
$$
 V_i(x)=\sqrt{\mu_i(x)}\,W_i(x),\qquad
 c_{ia}(x)=\mathbf1_{B_i(a)}(x)\mu_i(x)/p_{ia},\qquad
 C_{ia}=\sum_x\sqrt{c_{ia}(x)}\,V_i(x).
$$
$D_b=C_{2b}$ として、二つの単位ベクトルで測る量を置く。
$$
 \theta_2^2=\max_{\|r\|=\|s\|=1}
      \sum_b\|D_b^*r\|^2\|D_b s\|^2.                                      \tag{17.4}
$$
**(12.3) の左辺は常に $\theta_2$ 以下。** 従って一部門で $\theta_i\le1$ なら B が成立する。
他の二部門の行列の階数や許可の重なりには追加の制限がない。

[紙上証明済み・査読通過] **証明。** 第 2 の番号 $b$ を固定する。ほかの部門を $x,z$ とし、
許された組 $(a,b,c)$ で $x\in B_1(a),z\in B_3(c)$ となるものを取る。
許された直積の全点で跡が同じだから
$$
 \begin{aligned}
  T&=\lambda\sqrt{\mu_1(x)p_{2b}\mu_3(z)}\\
   &=\sqrt{c_{1a}(x)}\,\operatorname{tr}(C_{1a}D_b V_3(z))\\
   &=\sqrt{c_{3c}(z)}\,\operatorname{tr}(V_1(x)D_b C_{3c}).
 \end{aligned}
$$
各 $x,z$ で $T^2\max\sqrt{q_1(a)q_3(c)}$ を足した値を $S_b$ とする。
選べない点は零。もとの (12.3) の最大を $b$ ごとの和で抑え、第 2 の文字を先に足すと、
左辺は $\sum_b\sqrt{q_2(b)}S_b$ 以下である。

[紙上証明済み・査読通過] $T$ の二つの表示を一つずつ使う。各点で前者には $\sqrt{q_1(a)}$、
後者には $\sqrt{q_3(c)}$ を掛け、それぞれの絶対値をその番号全てにわたる二乗和の
平方根で抑える。$x,z$ に Cauchy–Schwarz を使い、$\sum_x c_{1a}(x)=\sum_z c_{3c}(z)=1$
と、残る $V_3,V_1$ の二次モーメントの制限を使う。行列のノルムは二乗和ノルムとして
$$
 \begin{aligned}
 S_b^2
 &\le\left(\sum_a q_1(a)\|C_{1a}D_b\|_2^2\right)
       \left(\sum_c q_3(c)\|D_b C_{3c}\|_2^2\right)\\
 &=\operatorname{tr}(P D_bD_b^*)\operatorname{tr}(Q D_b^*D_b),\\
 P&=\sum_a q_1(a)C_{1a}^*C_{1a},\qquad Q=\sum_c q_3(c)C_{3c} C_{3c}^* .
 \end{aligned}
$$
各 $\|C_{ia}\|_2\le1$ なので $P,Q$ は跡が 1 以下の半正定値行列である。
両者をスペクトル分解すると (17.4) により $\sum_b S_b^2\le\theta_2^2$。
最後に $b$ について Cauchy–Schwarz を使って結論を得る。
(12.3) から同じ許可での (12.1) への含意に反復は不要である。

[紙上証明済み・査読通過] **二つの帰結。** 第 2 の許可だけ互いに素で $D_b$ の階数が一以下なら、
任意の単位ベクトル $r,s$ で
$$
 \sum_b \|D_b^* r\|^2\|D_b s\|^2
   =\sum_b \|D_b\|_2^2 |r^*D_b s|^2\le1.
$$
最後は互いに素な許可の正規化指示ベクトルの直交性と (11.3) を使った。
また $D_b$ が全て $l$ 次ユニタリ行列の $1/\sqrt l$ 倍なら、
互いに重なっていても $l^2$ 個までなら足りる。単なる二次モーメント条件から
いつも (17.4) が 1 以下になるわけではない。四文字それぞれに単点許可を置き、
$V_2$ を $E_{11},E_{22},(E_{12}+E_{21})/\sqrt2,(E_{12}-E_{21})/\sqrt2$
とすると列は正規直交だが、$r=s=e_1$ で $1+1/4+1/4=3/2$ となる。
三部門を全てこの組にしても、跡が正の同じ値になる関係を選べる。
これは補助評価での損失であり、B の反例ではない。

[有限計算で支持された予想] **どの部門にも重なりがあり、行列が全て階数二の入力。**
$I$ を単位行列、$X$ を二成分の交換、$Z=\operatorname{diag}(1,-1)$、$J=ZX$ とする。
基準は四文字の一様分布。第 1・第 2 は $\sqrt2(I,J,X,Z)$、第 3 は
$(I+J,I-J,X+Z,X-Z)$ を $W_i$ とする。全ての二次モーメントが単位行列で、
$\lambda=4$ の 20 点が許容関係である。文字を零から数えて許可を
$$
  (01,0,23),\qquad (0,01,2),\qquad (0,1,01)
$$
と置く。例えば $01$ は二文字の集合である。第 2 の三つの $D_b$ が上のユニタリの例に当たる。
一方で $(0,0,0)$ と $(1,0,0)$ は部門ごとに共通の許可を持つのに跡が逆符号であり、
§12.10 の位相条件も外れる。許可の有効な直積は六つ、その合併は六点。
四通りの許可を持つ点もある。各部門の三つの振幅 $\sqrt{q_i}$ を $0,1,2,3$ の比で
動かして (12.3) の二乗を直接比較した。ここでの $1/4$ は調べた範囲の最大である。

<details>
<summary>階数二で重なる三者許可と局所の評価</summary>

[有限計算で支持された予想] 実際の行列から第 1・第 2 の共通の倍率を除き、跡 2 の点で検査する。増幅前の内積、行列式、許可の直積、和の二乗を整数または有理数で確認した。

```python
from itertools import product
from collections import Counter
I=(1,0,0,1)
X=(0,1,1,0)
Z=(1,0,0,-1)
J=(0,1,-1,0)
def join(a,b,s):return tuple(x+s*y for x,y in zip(a,b))
def trace(a,b,c):
    return sum(a[2*i+j]*b[2*j+k]*c[2*k+i] for i,j,k in product(range(2),repeat=3))
A=B=[I,J,X,Z]
C=[join(a,b,s) for a,b in [(I,J),(X,Z)] for s in (1,-1)]

from fractions import Fraction as F
def dot(a,b):return sum(x*y for x,y in zip(a,b))
for rows,s in zip([A,B,C],[2,2,4]):
    assert all(dot(a,b)==s*int(a==b) for a,b in product(rows,repeat=2))
    assert all(r[0]*r[3]!=r[1]*r[2] for r in rows)
P=(((0,1),(0,),(2,3)),((0,),(0,1),(2,)),((0,),(1,),(0,1)))
T={(i,j,k):trace(A[i],B[j],C[k]) for i,j,k in product(range(4),repeat=3)}
assert (T[0,0,0],T[1,0,0])==(2,-2)
D={}
for ids in product(range(3),repeat=3):
    box=list(product(*(axis[idx] for axis,idx in zip(P,ids))))
    if all(T[p]==2 for p in box):
        for p in box:D.setdefault(p,[]).append(ids)
print('valid boxes, points, overlap',len(set(t for box in D.values() for t in box)),len(D),max(map(len,D.values())))
assert all({t[i] for box in D.values() for t in box}==set(range(3)) for i in range(3))
for b in P[1]:
    M=tuple(sum(B[j][i] for j in b) for i in range(4))
    assert dot(M[:2],M[:2])==dot(M[2:],M[2:])==len(b)
    assert not dot(M[:2],M[2:])
chi2=F(len(P[1]),4)
amps=sorted(set(tuple(F(v,max(row)) for v in row)
       for row in product(range(4),repeat=3) if max(row)))
hi=F()
for a,b,c in product(amps,repeat=3):
    mass=sum(max(a[i]*b[j]*c[k] for i,j,k in valid) for valid in D.values())/4
    hi=max(hi,mass**2/dot(a,a)/dot(b,b)/dot(c,c))
print('tests, maximum squared, bound',len(amps)**3,hi,chi2)
assert hi<=chi2
```

```text
valid boxes, points, overlap 6 6 4
tests, maximum squared, bound 117649 1/4 3/4
```

</details>

[紙上証明済み・査読通過] **同じ六点での最適値。** 検算に使った比の制限を外しても最大二乗は $1/4$ である。
第 1、第 2、第 3 の非負の単位振幅を $a,b,c$ とし、$w=c_1,\ z=(c_0^2+c_2^2)^{1/2}$ と置く。
(12.3) の左辺の 4 倍は、上の六点を順に足して
$$
 \begin{aligned}
 &\max(a_0 b_0 w,a_1 b_0 w,a_1 b_0 c_2,a_1 b_1 w)\\
 &\quad+a_0 b_0 w+a_1 b_0\max(c_0,c_2)+a_1 b_1 w+2a_2 b_2 w .
 \end{aligned}
$$
$c_0,c_2$ を $z$ で抑える。末項以外の和は次の四行列のいずれかの
$(a_0,a_1)M(b_0,b_1)^{\mathsf T}$ で上から抑えられる。
$$
  \begin{pmatrix}2w&0\\z&w\end{pmatrix},\quad
  \begin{pmatrix}w&0\\w+z&w\end{pmatrix},\quad
  \begin{pmatrix}w&0\\2z&w\end{pmatrix},\quad
  \begin{pmatrix}w&0\\z&2w\end{pmatrix}.
$$
中二つは成分の二乗和が 4 以下。両端は $4I-M^*M$ の跡が非負で
行列式が $4(1-w^2)(3-w^2)$。よって全て作用素ノルムは 2 以下。
末項の係数も $2w\le2$ なので全体で 2 以下。$a_2=b_2=c_1=1$ で等号となる。
一部門だけの評価にはこの例で損失がある。

[有限計算で支持された予想] **(17.4) を別に検査する。** 命題だけを渡した反証側は、
第 2 の許可を固定し、第 1 の一つの許可に対して併用できる第 3 の全ての許可の
和集合で $S_b$ を評価した。逆側にも同じ和集合を使う。各点で選んだ対の領域を片側ずつ
この和集合まで広げれば、上の $P,Q$ による二つの跡の積まで独立にたどれる。
次の 1,159 件中で左辺が正なのは 1,143 件。
全てで二つの跡の積の和と比較し、42 件ではさらに (17.4) の右辺も直接比較した。
巡回置換と長方形の行列単位の 31 件では最後まで等号で、(17.4) を使う係数を一律に縮められない。
両端の二文字の質量比を $h:1$、許可を単点と全体、振幅比を $h:1$、
中央を一文字、全ての行列を 1 とした場合は、二乗の比が $(h^2+1)^2/(h+1)^4$ になる。
$h=10^{60}$ まで確かめた。

<details>
<summary>複素整数での許可の和集合、重複、等号とその近くの検査</summary>

[有限計算で支持された予想] 乱数の種は 14413。入力の各側で文字の質量の和を $m$、正規化前の二次モーメントの最大固有値の上界を $k$ とし、各行列を $\sqrt{m/k}$ 倍する。左辺の二乗と右辺の各評価を第 2 側の $k^2$ 倍で比較する。最後から二列目は左辺が正で二つの跡の積の和まで等号を保つ件数である。

```python
"""Independent check with standard Python.

Raw Gaussian-integer matrices L_x, R_y, H_z have positive integer masses m.
Multiply each raw matrix by sqrt(sum m / k), where k bounds
the largest eigenvalue of sum m vec(W)vec(W)*. q = u^2 / sum u^2.
All square roots cancel after multiplying both sides by k2^2 and clearing
the remaining common denominators. No numerical search over unit vectors:
test a feasible mixed-state lower bound for the RHS, plus exact RHS values
on four families. A failed lower bound would need further investigation.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import Random


def mul(a, b):
    x, y = a
    u, v = b
    return x * u - y * v, x * v + y * u


def cj(a):
    return a[0], -a[1]


def total(g):
    x = y = 0
    for u, v in g:
        x += u
        y += v
    return x, y


@lru_cache(8192)
def mm(A, B):
    assert len(A[0]) == len(B)
    return tuple(tuple(total(mul(a, b) for a, b in zip(row, col))
                       for col in zip(*B)) for row in A)


def dottrace(A, B):
    assert len(A) == len(B[0]) and len(A[0]) == len(B)
    return total(mul(a, b) for row, col in zip(A, zip(*B))
                 for a, b in zip(row, col))


def norm2(A):
    return sum(x*x + y*y for row in A for x, y in row)


def covbound(W, m):
    # Exact Gershgorin upper bound for the covariance, using |z| <= |x| + |y|.
    cols = list(zip(*(sum(A, ()) for A in W)))
    def row(r):
        for s in cols:
            a, b = total(mul((mass, 0), mul(z, cj(t)))
                         for mass, z, t in zip(m, r, s))
            yield abs(a) + abs(b)
    return max(sum(row(r)) for r in cols)


def aggregate(W, m, A):
    return tuple(tuple(total(mul((m[x], 0), W[x][i][j]) for x in A)
                       for j in range(len(W[0][0]))) for i in range(len(W[0])))


def subsets(n):
    return [tuple(i for i in range(n) if mask >> i & 1) for mask in range(1 << n)]


def singleton(n):
    return [(i,) for i in range(n)]


def basis(d, i, e, j):
    # Gauged matrix unit U_d E_ij U_e^*. Columns of U have squared norm d or e.
    def U(n, a, b):
        if n == 4:
            h = a*b
        else:
            assert n > 0 and n & (n - 1) == 0
            h = 2 * bin(a & b).count("1") + a + 3*b
        return ((1, 0), (0, 1), (-1, 0), (0, -1))[h % 4]
    return tuple(tuple(mul(U(d, p, i), cj(U(e, q, j))) for q in range(e))
                 for p in range(d))


def linear(d, e, entries):
    mats = [(v, basis(d, i, e, j)) for (i, j), v in entries.items()]
    return tuple(tuple(total(mul(v, A[p][q]) for v, A in mats) for q in range(e))
                 for p in range(d))


stats = {}


def check(name, W, m, B, u, T, D=None, exact=None, tight=False):
    assert T > 0 and all(min(t) > 0 for t in m)
    k1, k2, k3 = [covbound(X, w) for X, w in zip(W, m)]
    assert min(k1, k2, k3) > 0
    Q1, Q2, Q3 = [sum(a*a for a in U) for U in u]
    assert min(Q1, Q2, Q3) > 0
    mass = [[sum(w[x] for x in s) for s in side] for w, side in zip(m, B)]
    A, E, G = B
    R, S, V = [[aggregate(X, w, s) for s in side]
               for X, w, side in zip(W, m, B)]
    for M, side in zip((k1, k2, k3), (0, 1, 2)):
        assert all(norm2(J) <= M*mass[side][a] for a, J in enumerate((R, S, V)[side]))
    allowed = {(x, y, z) for x, L in enumerate(W[0]) for y, C in enumerate(W[1])
               for z, N in enumerate(W[2]) if dottrace(mm(L, C), N) == (T, 0)}
    if D is None:
        D = [(a, b, c) for a, b, c in product(*(range(len(t)) for t in B))
             if all(p in allowed for p in product(A[a], E[b], G[c]))]
    # Directly enumerate the maximum in the question independently of its bound.
    maxima = {}
    for a, b, c in D:
        v = u[0][a] * u[1][b] * u[2][c]
        for p in product(A[a], E[b], G[c]):
            assert p in allowed
            maxima[p] = max(v, maxima.get(p, 0))
    lhs0 = sum(m[0][x]*m[1][y]*m[2][z]*v for (x, y, z), v in maxima.items())
    lifted = cs = 0
    mixed = F(0)
    for b, mb in enumerate(mass[1]):
        if not mb:
            continue
        pairs = [(a, c) for a, j, c in D if j == b]
        left = [set() for _ in A]
        right = [set() for _ in G]
        section = {}
        for a, c in pairs:
            left[a].update(G[c])
            right[c].update(A[a])
            for xz in product(A[a], G[c]):
                section[xz] = max(section.get(xz, 0), u[0][a]*u[2][c])
        sb = sum(m[0][x]*m[2][z]*v for (x, z), v in section.items())
        lifted += u[1][b]*mb*sb
        cs += mb**2*sb**2
        P = sum(u[0][a]**2 * mass[0][a] * sum(m[2][z] for z in t)
                for a, t in enumerate(left))
        N = sum(u[2][c]**2 * mass[2][c] * sum(m[0][x] for x in t)
                for c, t in enumerate(right))
        assert sb**2 <= P*N
        X = sum(F(u[0][a]**2 * norm2(mm(M, S[b])), mass[0][a])
                for a, M in enumerate(R) if A[a])
        Y = sum(F(u[2][c]**2 * norm2(mm(S[b], M)), mass[2][c])
                for c, M in enumerate(V) if G[c])
        assert T*T*mb*mb*P <= k3*X and T*T*mb*mb*N <= k1*Y
        mixed += F(X*Y, mb**2)
    assert lhs0**2 <= lifted**2 <= Q2*cs
    lhs = F(T**4*lhs0**2, Q1*Q2*Q3*k1**2*k3**2)
    feasible = F(mixed, Q1*Q3*k1*k3)
    assert lhs <= feasible, (name, lhs, feasible)
    if exact is not None:
        assert feasible <= exact, (name, lhs, feasible, exact)
        if tight:
            assert lhs == feasible == exact, (name, lhs, feasible, exact)
    rec = stats.setdefault(name, [0, 0, 0, 0])
    rec[0] += 1
    rec[1] += int(bool(lhs))
    rec[2] += int(lhs == feasible and lhs > 0)
    rec[3] += int(exact is not None)
    return lhs


def all_binary():
    n = 2
    L = [basis(1, 0, n, x) for x in range(n)]
    H = [basis(n, z, 1, 0) for z in range(n)]
    for mask in range(1, 256):
        Y = [linear(n, n, {(x, z): (1, 0) if mask >> (4*y+2*x+z) & 1 else (-1, 2)
                           for x, z in product(range(n), repeat=2)}) for y in range(n)]
        for weights in ([[1, 1, 1, 1]]*3, [[0, 2, 1, 0], [0, 3, 1, 9], [1, 0, 2, 5]],
                        [[0, 1, 10**8, 3], [0, 7, 3, 0], [0, 1, 2, 4]]):
            check("all signed 2x2x2 supports", (L, Y, H), [[1, 1]]*3, [subsets(2)]*3,
                  weights, n*n)
    Y = [linear(n, n, {(x, z): (1, 0) for x, z in product(range(n), repeat=2)})]*2
    for mask in range(256):
        D = [t for i, t in enumerate(product(range(2), repeat=3)) if mask >> i & 1]
        check("all nested-label D", (L, Y, H), [[1, 3], [10**12, 1], [1, 7]],
              [[(0,), (0, 1)]]*3, [[8, 1], [7, 3], [3, 5]], n*n, D)


def equality():
    for n in (1, 2, 4, 8):
        L = [basis(1, 0, n, x) for x in range(n)]
        H = [basis(n, z, 1, 0) for z in range(n)]
        Y = [linear(n, n, {(x, (x+y) % n): (1, 0) for x in range(n)}) for y in range(n)]
        # Raw Y_y Y_y^* = n^2 I, so the unscaled RHS is n^5 for every r,s.
        check("cyclic full rank", (L, Y, H), [[1]*n]*3, [singleton(n)]*3, [[1]*n]*3,
              n*n, exact=n**5, tight=True)
    for d, e, f in product((1, 2, 4), repeat=3):
        W = [[basis(a, i, b, j) for i, j in product(range(a), range(b))]
             for a, b in ((d, e), (e, f), (f, d))]
        m = [[1]*len(side) for side in W]
        # Raw gauged matrix units have singular value sqrt(e*f) and orthogonal
        # directions on each side. The sum of products of squared projections
        # is evaluated over the complete product of orthonormal bases.
        check("rectangular matrix units", W, m, [singleton(len(side)) for side in W],
              m, d*e*f, exact=(e*f)**2, tight=True)


def direct_rhs():
    # Overlapping labels with full support and nonzero weights. The sharp
    # constant is approached to arbitrary accuracy as h grows.
    one = (((1, 0),),)
    for h in (2, 10, 10**3, 10**12, 10**60):
        m = [[h, 1], [1], [h, 1]]
        val = check("nested near equality", [[one, one], [one], [one, one]], m,
                    [[(0,), (0, 1)], [(0,)], [(0,), (0, 1)]], m, 1, exact=1)
        assert val == F((h*h+1)**2, (h+1)**4) < 1
    # Two mutually unbiased bases in C^4 on each side. The middle matrices are
    # rank-one, with noncommuting Gram matrices. sum_i p_i p_i* = 8 I and
    # ||p_i||^2 = 4, so the RHS for raw C_{ij}=p_i p_j* is 16*8^2 = 1024.
    n = 4
    P = [tuple(((2*int(r == x), 0),) for r in range(n)) for x in range(n)]
    P.extend(basis(n, x, 1, 0) for x in range(n))
    L = [tuple(tuple(cj(a) for a in row) for row in zip(*col)) for col in P]
    Y = [mm(p, l) for p, l in product(P, L)]
    W = [L, Y, P]
    m = [[1]*len(side) for side in W]
    for T in (4, 16):
        for h in (1, 10, 10**10):
            B = [singleton(len(side)) for side in W]
            if h > 1:
                for j in (0, 2):
                    B[j] += [(0, 1), (0, 2), (1, 2, 3), (4, 5, 6, 7)]
            u = [[h if i % 3 == 0 else 1 for i in range(len(side))] for side in B]
            val = check("noncommuting frames", W, m, B, u, T, exact=1024)
            assert 0 < val < 1024


def hostile():
    rng = Random(14413)
    for case in range(96):
        n = 2 if case % 2 else 4
        h = 10**(case % 11)
        L = [basis(1, 0, n, x//2) for x in range(2*n)]
        H = [basis(n, z//2, 1, 0) for z in range(2*n)]
        coords = list(product(range(n), repeat=2))
        support = [{(x, (x+y) % n) for x in range(n)} |
                   {xz for xz in coords if rng.randrange(4) == 0} for y in range(n)]
        # Opposite complex junk cancels on paired y labels. All genuine entries
        # stay fixed and positive, even when the discarded part dominates.
        Y = [linear(n, n, {(x, z): (1, 0) if (x, z) in support[y] else
                           (s*h*(1+x+y), s*h*(1+z)) for x, z in coords})
             for y in range(n) for s in (1, -1)]
        labels = [()] + singleton(2*n) + [(2*i, 2*i+1) for i in range(n)]
        B = [labels + [rng.choice(labels[1:]), tuple(range(2*n)),
                       tuple(sorted(rng.sample(range(2*n), n)))] for _ in range(3)]
        u = [[rng.choice([0, 0, 1, 2, 3, h]) for _ in side] for side in B]
        for side in u:
            side[1+2*n] = h
        m = [[rng.choice([1, 1, 2, 3, 10**12]) for _ in range(2*n)] for _ in B]
        if case % 3:
            m[1] = [v for v in m[1][::2] for _ in (1, 2)]
        check("clones, cancellation, skew", (L, Y, H), m, B, u, n*n)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    equality()
    direct_rhs()
    all_binary()
    hostile()
    print("name | total | positive LHS | positive mixed equality | direct RHS checked")
    for name, row in stats.items():
        print(name, *row, sep=" | ")
    print("total", sum(row[0] for row in stats.values()))
```

```text
name | total | positive LHS | positive mixed equality | direct RHS checked
cyclic full rank | 4 | 4 | 4 | 4
rectangular matrix units | 27 | 27 | 27 | 27
nested near equality | 5 | 5 | 0 | 5
noncommuting frames | 6 | 6 | 0 | 6
all signed 2x2x2 supports | 765 | 750 | 0 | 0
all nested-label D | 256 | 255 | 0 | 0
clones, cancellation, skew | 96 | 96 | 0 | 0
total 1159
```

</details>

<a id="round-thirteen"></a>
### 17.10　第 13 回の判定と引継ぎ

[開予想] **差戻しと系譜。** 第 6 回の C への翻訳は波及の数から外した。
第 10 回の B は最大の許可から再使用する許可族へ、第 11 回は履歴全体で使える応答へ、
第 12 回の A は全部門の幅の合計へ進んだ。第 12 回の配備判断は、必要な内訳の数と
最初の探索に有限の現実的な上限がなく差し戻された。
第 13 回では複数の変更が同じ日に入るときの相殺を残した。
一日に残る桁の列 → 離れた日を結ぶ合同 → どの試験にも再分解できる $J$ →
全方向を保つ $Z$ と各要求で同時に使える係数の和 $B_e$ の区別、の順である。

[有限計算で支持された予想] **対立予測の記録。** 事前に置いた比較と結果を対応させる。
「支持」は示した入力と証明済みの範囲に限る。右端の番号は比較を置いたコミットである。

| 問い | 予測の差と検査で残ったもの | 比較 |
| --- | --- | --- |
| 一成分の値で多成分も足りるか | 法 8・幅一の 2 と 3 が分かれた。§15.3 の全三要求の検査と四要求の反例、§15.9 の全次元への式 | `a9234d4b3` |
| 各位置の最低桁だけでよいか | §15.12 の 41、40、39 に対して二進の七層・幅 6 は 38。§15.15 の十一層・幅 6 は二項までの 39 と全列の 40 も異なる | `4fb216e23`、`d59a29f57` |
| 整数の試験は $(n-D+1)c$ で足りるか | 二成分三要求、幅 2 の 4 が 5 で破れ、§15.21 の別の族では 6。法を取るときは三辺全ての全列を使う | `bdffc9801`、`3f05ffabe` |
| 全座標の後に幅を足せるか | §15.22 で二層・幅一の三方向が予想した 1 を超えて 2。$B_e$ の指数は増えない | `3f05ffabe` |
| $\gamma_D$ は桁数分か、一層を分けるか、最後にも方向の損失があるか | 四層・幅一の 4、3、4 に対し 3。§16.3 の新しい九層・幅 4 の入力は 25、発行半径 28。§15.18 の多成分・幅二以上の等号は残る | `a38b4aca0` |
| 一軸、二軸、同じ場所への合流 | 二変数の平面と二直線、有限体と無限体で第一・第三説が破れ、§16.4 の次元と係数による判定。有限体の平面の一成分では $q+2$ | `a38b4aca0` |
| 先に広がった変更 | 同じ位置を使うと 11、11、9 も 6、6、5 も外れ、§16.8 の 6、9、6。§16.12 で一成分は全て決定 | `9dd3ea050` |
| 複数候補をまとめて発行できると下限は消えるか | 三候補の等式だけでも 26。読取り先が決まっていれば 3。§17.6 で 66 対の試験から発行し直し 1,024 件を動かした | `3bdeb2014` |
| B の最大直積、実三重積、三つの添字 | 付録 §§12.2–3 の二反例で第三説が残る。今回も別の反証側が §17.9 で全ての点で許可を選び直した | 第 10 回 |

<a id="review-13"></a>
#### 独立査読

[開予想] **第 13 回の査読範囲。** 構築の履歴を持たない三者が独立に、二つの中心命題の強さと
部分結果の正しさを区別して審査した。表は初回と修正の再確認を反映した判定である。
同一モデルによる独立試行である。別モデルが第 12 回に指摘した配備の問題は今回の検査に含めた。
第 13 回への別モデルの判断は含まない。

| 査読 | A 中心 | A 部分 | B 中心 | B 部分 |
| --- | --- | --- | --- | --- |
| 厳密性・反証 | No major findings | No major findings | No major findings | No major findings |
| 新規性・二問への帰結 | No major findings | No major findings | No major findings | No major findings |
| 工学・採用判断 | No major findings | No major findings | No major findings | No major findings |

[有限計算で支持された予想] **別の測り方と修正。**

- 厳密性では、発行できる列を順に削るほか、加法指標で消える条件を逆から増やした。
  §§15.15、17.2 の法 $2^{15}$ の剰余次数 18、二系列の 26 と 24、
  座標ごとに閉じた場合の 36 を照合した。整数三要求の途中の検査は一辺を制限しており、
  そのままでは下限の証拠にならない。§15.21 は三辺の全ての列に戻している。
  B では付録 §12.5 の不足量、§17.9 の和と差の組と (17.4) を別計算した。
- 波及については n1029 の位置と時刻、同じ履歴における全知の最小費用の対応、
  n1033 の候補名と許可を選び直す順を原文と比較した。§17.8 に対応を補い、
  成長の判定には係数の Artin 性を明示した。X1 では有限件での負担を極限まで残す。
- 工学では入力の長さが違うときに対応する要素だけを照合してしまう不備を直し、
  列・応答・見出しを検査した。二版の全区画の再開に使う 4 GiB と読書きも足した。
  版の選択、引数を渡せる時点、両版の使用中に次の導入を待つ点を明示した。
  1,109 と 1,110 バイトでの下界の違い、混在の必要数と十分数も分けて照合した。

#### 認定の七条件

[開予想] **H2 の対で充足。** 1–4 と 6 は各成分で満たし、5 は二つを別々に変える検査を含む。

| 条件 | A の根拠 | B の根拠 |
| --- | --- | --- |
| 1　反証耐久 | §§15.13–23、16.3–12、17.2。標数、冪零、合流、積、読取りを動かした | 付録 §§12.3–5、12.13–14、§17.9。重なり、位相、三次式、非可換積、偏った分布 |
| 2　一般性と鋭さ | §§16.4、16.9–10、17.8。全単位、要求の組、発行順、積を戻す向きに反例 | 任意の有限関係。基準の積、二次モーメント、一定の跡、全員への課金を外すと破れる |
| 3　部分結果と壁 | §§15.8–9、16.12。§16.11 の全方向を先に揃える方法と座標ごとに閉じる方法が破れる | 付録 (11.8)、(17.4)。付録 §12.5 の記録への集約と一部門の消去はどちらも不足 |
| 4　新規性と統一 | (16.1) の同時に出せる係数で初回、途中、全知との差を測る。既存の方法との比較は §17.8 | 最大の直積と実三重積の両説を退け、許可の再利用を三つの添字のまま測る。調査の範囲は §17.8 |
| 5　既存問題と独立性 | (16.11)–(16.13) の最良定数。許可を保ったまま日数が変わる | X1 の全奇数長。訂正を保ったまま承認に必要な情報が変わる |
| 6　主たる設計判断 | (17.1) と四週で全登録を受ける保証が同値。三候補で下限に届き、全対からの構成は §§17.4–6 | §17.7。振替表で足りるか、管理を動かすか。通常枠と予備枠の両方を購入 |
| 7　独立査読 | 上表の A 二列 | 上表の B 二列 |

#### G-144 §5 の照合

[開予想] **固有要件と横断。** ここでの「充足」は予想を発見する課題に対する判定である。

| 項目 | 判定に使ったもの | 留保 |
| --- | --- | --- |
| 1　一般性 | 充足。位置を持つ変更、名前のある出力、三値以上の Atom、閉路と非単調な Law。§16.9 で同じ位置の非線形再計算、付録 §12.13 で整数の積 | 任意の非線形帰還の有界性は出ない |
| 2　異なる二設定 | 充足。設定 A の先読みなしの修復費と設定 B の X1。§17.8 の二つの原問題で未決の値を予測 | A13 全体、B1 の分類、設定 C の一般解は数えない |
| 3①　接点 | 充足。二要求ずつを検査して発行表を作る。経路は許可を受けた部門ごとに選び直せる。確定した一版で訂正を続ける | 案件ごとの実行例は、今後の全登録の保証を与えない |
| 3②　抽象化 | 充足。公開変換を変えず $\Delta E=0$ の四案で、部門内の付加、最小横断数だけを改善する振替表、所有を替える累積表を分ける | 予算、所属を決める時点と元案の保管の条件は §17.7 |
| 第 5・6・8 問、G-143 | §17.8 の最小横断数、両向きの持ち上げ、二版の退路、全分岐への延長と一回の桁損失を照合 | 混在の最少審査数、任意世代の最適計画は未決 |

[開予想] **停止。** 第 13 回の前進は、同時に使える係数への引上げ、合流の判定、
非線形合成と全知の費用への適用、三候補による実現、一部門による評価である。
二つの一般命題 [A](#gamma) と [B](evidence/G-144-cycles-07-12.md#trace-cost) を
直交する対として確定し、`grand-conjecture-forged` で予想の発見を終える。
証明に進む場合、A では $Z$ の各方向を先に揃えずに一要求の $B_e$ を出すこと、
B ではどの部門でも $\theta_i>1$ のときに複数の許可の重複による損失を取り戻すことが残る。
