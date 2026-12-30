# G-147　局所検査で見落とす費用と整数で最適になる処理件数

[GOAL カード](../goals/G-147-aat-asymptotic-cost-and-arithmetic-batch-gap.md) ・ [第5問・第9問](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) ・ [追跡 Issue #8626](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626)

[開予想] **検討中の問い。** どの環で機械を動かすか、何件を束ねるか、係数を何ビットで持つかを決める前に、局所ごとに作った試作品から何が分かるか。以下のラベルは次のラベルまでの主張と根拠を覆う。紙上の結果と有限検算を分ける。Lean 形式化は行っていない。

[n34]: ../../docs/note/n1034_universal_limits_of_observation_and_change.md
[n35]: ../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md
[n36]: ../../docs/note/n1036_nonlinear_minimal_realization_and_law_discovery.md
[n40]: ../../docs/note/n1040_ten_problems_of_aat_and_shigure.md

<a id="examples"></a>
## 1　同じ観測から分かれる三つの量

[開予想] **第1サイクルの問い。** Atom の値を同時に処理する $b$ 件の間の写像 $X_i\in M_b(D)$ とする。
Law の残差 $\mathcal P=(P_j)$ は定数を単位行列倍と読む非可換多項式の有限個の長方形行列である。
係数は零環でない可換環 $D$ に取る。変更はこれらの写像の置換、観測は指定された評価、抽象化は環準同型による係数の変更とする。
同じ文字は全ての式で共用する。別の本数で試すときは選び直せる。
$\iota_D(M)$ は $M=GH$ と書くときの中間の自由加群の最小階数とし、零行列の幅は零とする。

$$
 r_D(b)=\min_X\sum_j\iota_D(P_j(X)),\qquad
 q_D=\inf_{b\ge1} r_D(b)/b,\qquad
 S_D=\{0\}\cup\{b\ge1:r_D(b)=bq_D\}.
$$

[反証済み no-go] 直和で劣加法性が成り立ち、率の下限は極限、$S_D$ は加法部分モノイドである。
$q_D=0$ なら厳密解がある件数は $S_D$ の正の部分と一致する。$q_D>0$ なら厳密解はない。
一方、局所の試験では場所と商ごとに写像を選び直せる。
この二つの選択を交換してもよいという主張も、率零を有限達成と同一視する主張も、次の例で破れる。

| 舞台と既知の到達点 | 共通に見える値 | 入力ごとの大域的な $r(b)$ |
| --- | --- | --- |
| A　[一文字と四方向][n35]。五方向の一様近似は同ノート定理363・367の先 | 二元体で $F=X^2+X+1$ と $F(X)(X^3+X+1)$ は一件で1、幾何点では0 | 前者は $b\bmod 2$、後者は $\mathbf1_{b=1}$。率は共に0 |
| B　[原点の全次数と場所選択][n35] §5.2、定理246 | $\mathbb F_2[t]_{(t)}$ で $X^2+X+t$ と $tX^2+X+1$ は全ての原点ジェットで一件から0 | 前者は $b\bmod 2$、後者は $b$ |
| C　[非零モノイドの実現][n36] §15.13。逆向きは §2 で扱う | $P=(2X-1)(3X-1)$ と $P(X)(X^2+1)$ は $\mathbb Q,\mathbb R$、全 $\mathbb Z_p$、全有限商で一件から0。整数の一件では1 | 整数では前者が $b$、後者が $b\bmod 2$。前者の最適件数は全件数で、厳密解はない |

[反証済み no-go] [検算前の予測表](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626#issuecomment-8225933926) の H1 の直接的な形は B と C で破れる。
A の二式は次数2と3の既約因子の使い分けである。B では二式とも $z^2+z=t$ に帰着する（後者では $z=tX$）。
無限遠での極の位数から有理解はない。前者のモニックな式にはコンパニオン行列がある。
後者のモニック化では $1/t$ が現れ、局所環上の行列の特性多項式を割れない。実際、モニックな因子の係数は根の整性と整閉性から環に入る。
それでも原点では導関数が1で根が持ち上がる。C では $p=2$ なら $1/3$、他では $1/2$ を使える。中国剰余定理で合成数にも移る。
整数行列 $X$ では $\det(aX-I)\equiv(-1)^b\bmod a$ が $a=2,3$ で成り立つ。

[反証済み no-go] 三例を同時に計算するには、単項イデアル整域 $D$ の分数体 $K$ で非零多項式 $f$ について $\ker f(X)$ を取る。
内的階数は Smith 標準形により $K$ 上の階数である。核は $X$ で安定で、その次元は
$f$ のうちモニック化して $D$ に入る $K$ 上の既約因子の次数の和（重複可）になる。
逆にはコンパニオン行列を並べ、余りには零を置ける。この和のうち $b$ 以下で最大のものを $b$ から引けばよい。
これは [n1036 (15.15)][n36] の整性を含む形である。

[反証済み no-go] **最小性。** 一件の線形連立なら整数では Smith 標準形、原点では離散付値環での同じ分解により、全商で解ければ元の環で解ける。
整数の一変数一式の二次で、実数・全素数冪で解けるが整数根がないとする。
有限分岐木の無限路から全 $\mathbb Z_p$ に根がある。判別式は非負で、非零なら全素数で付値が偶数だから平方である。
二つの有理根の既約分母は共に2以上で互いに素。原始多項式の積を考えると先頭係数の絶対値は6以上であり、$P$ はこの最小値を取る。

[反証済み no-go] **別の二次式。** H2 のうち「率零なら共通の有限次元解が要る」は整数の $[D_1,T]-I$ で破れる。
$1,t,\ldots,t^{b-1}$ 上で微分と切断した $t$ 倍を取ると残差は $-b E_{bb}$ である。跡から零にはならず $r(b)=1$、$q=0$、$S=\{0\}$。
標数 $p$ では $p\mid b$ のときに限って厳密解がある。整数の一文字一式では上の核の議論からこの現象は起きない。
二文字・二次、正の欠損1がそれぞれ最小である。
実際、整数上で残差の成分数を $s>0$ とすれば、全成分の共通核の余次元は $s r(b)$ 以下（最小の代入で取る）。
率零ならある $b$ でこの核は非零である。一文字なら核は不変で、整数格子との交わりへの制限が厳密解になる。
一次式の連立なら共通核の原始ベクトル $v$ と $u v=1$ となる整数行 $u$ を取り、各 $uX_i v$ が一件の厳密解になる。H3 の一般の近似不能性はこの例からは出ない。

[紙上証明済み・査読通過] **残る差。** 一つの代入に共通する単純な部分商を全件数で追跡すればよいだろうか。
単項イデアル整域では、各代入を $K$ 上の組成列に沿って分けられる。
各段の部分空間と $D^b$ の交わりは飽和し、連続する商は有限自由である。
長方形行列でも、上三角の各対角ブロックの階数の和は全階数以下である（各ブロックの非零小行列式を合わせる）。
逆に直和が使えるので、整な不変格子を持つ $K$ 上の単純な組ごとに
「次元と残差階数和」を一組ずつ残すと、和の第一成分を $b$ に固定した第二成分の最小が $r(b)$ である。
この記録では各 $X_i$ が同じ格子を保つ必要がある。また次元をどこまで見ればよいかはまだ分からない。

<a id="integer"></a>
## 2　一つの件数を除いて全て分かっても、最小の最適バッチ件数を決められない

[反証済み no-go] **命題 1（整数観測表の逆問題）。** 任意の $m\ge1$ を固定する。
$J_D=D[u_1,\ldots,u_e]/(u)^3$ とし、操作一つ、全ての語で同一の整数係数斉次二次式行列 $Y$ を返す。
$J_D$ 上の線形状態実現の範囲で、更新・入出力を自由に選べる。[n1036 (15.11)][n36] の最小状態数 $d$ で次が全て与えられても、
$S_d(J_{\mathbb Z},Y)$ の最小生成系を一様に求める手続は存在しない。

* 既知の整数 $c$ が整数上の極限費用である。
  $\mathbb Q,\mathbb R,\mathbb Z_p,\mathbb Q_p$ と零環でない任意の正標数可換環に係数を移すと一件で $c$ を達成する。
* 整数の達成集合は次のどちらかである。$m$ より大きい全ての件数に対する達成方法も既知とする。

$$
 T_m=\{0\}\cup\{b:b\ge m\},\qquad T_{m+1}=\{0\}\cup\{b:b\ge m+1\}.
$$

[反証済み no-go] この約束で $m$ 件での達成は半決定可能で、停止問題と同じ多対一帰着の次数を持つ。
達成時だけを保証しても、幅 $cm$ の実現に必要な整数係数のビット幅には入力から常に計算できる上限がない。
ここで幅の判定は正準単項式基底に展開した入出力・更新の全係数について、
絶対値 $\le 2^{h-1}-1$ とする最小の $h\ge1$ で行う。実行中の値域は別である。

### 2.1　厳密なサイズを決める

[反証済み no-go] **証明。** 任意の整数多項式 $f$ から、次の有限個の単位的 $\mathbb Z$ 代数の直積を作る。
$F$ は各単項式の順を固定した $f$ の持ち上げである。$L$ を $\mathbb Z\langle x_1,\ldots,x_s\rangle/(F)$ とする。

$$
 \mathbb Z[1/2]\ \times\ \mathbb Z[1/3]\ \times\
 M_m(L)\ \times\ \prod_{j=m+1}^{2m+1} M_j(\mathbb Z).
 \tag{1}
$$

[反証済み no-go] これは有限の行列方程式で提示できる。
互いに直交し和が単位の冪等元で成分を分け、各成分内でだけその生成元を使う。
局所化には $aX=e$、行列環には行列単位の積と対角和を課す。
$M_m(L)$ の $11$ 成分にだけ $x_i$ を入れ、定数項は $E_{11}$ 倍とする。
積と和の途中値を文字にすれば連立は二次以下で足りる。

[反証済み no-go] $\mathbb Z^b$ への表現は冪等元の像の直和に分かれ、各像は自由である。
局所化の二成分は、2 または 3 の乗算が正階数自由加群で可逆になれないので使えない。
行列単位の像は対角の各部分を同型にする。従って最後の積からはちょうど $T_{m+1}$ が得られる。
$m+1$ から $2m+1$ の後は $m+1$ を引く帰納法でよい。
残る成分は正なら $m$ の倍数で、ちょうど $m$ のとき $11$ 成分は階数1だから $f=0$ の整数解が必要十分。
それ以外の正の倍数は既に $T_{m+1}$ に入る。各局所では最初の二成分から一件の解を選べ、合成標数では中国剰余定理で合わせられる。
こうして、任意の大きさの行列解を整数のスカラー解へ戻すという仮定を使わず、一件数だけを分離できる。

### 2.2　整数係数から自由な二次の観測表へ

[反証済み no-go] **係数の確認。** [n1034 (75)][n34] の記載範囲は体と一変数 Laurent 環の局所化である。
ここでは同じ構成の等号達成部分を使うため、整数での下降を示す。
一般に、有限個の整数係数の非可換スカラー式 $E$ から、斉次二次の表 $Y$ と $c$ を作り、全 $b$ について
$$
 \iota_{J_{\mathbb Z}}(Y^{\oplus b})\ge cb,\qquad
 \iota_{J_{\mathbb Z}}(Y^{\oplus b})=cb
 \iff E\text{ に } b\text{ 次の整数解がある}                       \tag{2}
$$
とできる。以下では出力用射影を使わず、[n1034 §§14.13–14.14][n34] の記号を簡略化する。

[反証済み no-go] **線形な要求。** 一変数に一つと、各単項式の各出現に一つずつ、入出力の枠を置く。定数項にも恒等写像の枠を置く。
一件分で $p$ 枠、$V=\mathbb Z^{2p}$ とする。各要求は、外部入力 $x$ に対して $F_\lambda x+K_\lambda$ に入るベクトルを記録部分加群 $W'\subset V^{\oplus b}$ から選ぶこと。$F_\lambda$ と $K_\lambda$ は一件分の固定した写像と部分加群を $b$ 回繰り返して使う。
各要求で使わない枠は零にする。

1. 各枠単独で $(x,*)$ を求める。恒等の枠だけは $(x,x)$ を求める。
2. 同じ文字の基準と出現の二枠で同じ入力 $x$、同じ出力を求める。
3. 一式の各単項式で最初に作用する枠の入力を $x$ にし、直前の出力を次の入力にする。最後の出力の係数つき和が零になることを求める。

[反証済み no-go] 3 では全出力を零にして特解が取れる。各式に $+I-I$ を別の恒等二枠として加えておけば、最後の一座標を係数1で解ける。
従って全ての係数変更で同じ特解と同次部分の基底を使える。
1 の要求を全て満たすと各枠にグラフを置ける。それらの直和は周囲で分裂する階数 $pb$ の部分加群である。
$W'$ が階数 $pb$ ならこの直和と一致する。商が自由加群の部分加群で階数零だからである。
そのとき 2 と 3 はちょうど $E$ を課す。

[反証済み no-go] **二次式にする。** 要求数を $a\ge1$、$M=12a$ とする。各要求に独立な $X_i,Y_j$（$1\le i,j\le M$）を取り、
全ての $(i,j)$ と各 $K_\lambda$ の基底元 $v$ に対し、専用の出力座標 $d_{rs}$（$1\le r,s\le9$）を加える。
$x_1=X_i,y_1=Y_j$ とし、残りの $x_r,y_s$ はその組専用とする。専用出力の総和を $J$ とする。
次の一次式の全一覧を $\Pi$、その本数を $p_0$、ここまでの変数の総数を $l$ とする。

$$
 Q_r=\sum_s y_s d_{rs}+\mathbf1_{r=1}Y_j v,\qquad
 P_s=\sum_r x_r d_{rs},\qquad
 \sum_r x_r Q_r-\sum_s y_s P_s=X_iY_jv .
$$

[反証済み no-go] 新しい $n=4(l+1)$ 変数 $z_\alpha$ を取り、
$z_\alpha q$（$q\in\Pi$）と各要求の $X_iY_j F_\lambda e$（$e$ は入力基底）を全て行として並べたものが $Y$ である。
$c=p_0+p$ とする。解があればグラフの直和の基底と $\Pi$ で全行を生成できる。これは任意の係数環で有効な上界である。

[反証済み no-go] **逆向きの見積り。** $D=\mathbb Z$ または体で $Y^{\oplus b}=AC$、中間幅 $r$ とする。
$W$ を $C$ の定数部の行空間の飽和（分数体で張って元の自由加群と交わす）、$W'$ をその $V^{\oplus b}$ への射影とする。
$w,w_0$ を順にその階数、$w_*$ を $W'$ の各剰余体での像の次元の最小、$h$ を $A$ の定数部の階数とする。
$\delta$ は各要求で $V^{\oplus b}/(W'+K_\lambda)$ に残る $F_\lambda$ の像の最少生成元数の和。
このとき
$$
 w_*\ge pb-\delta,\quad
 E'=r-p_0b-w_0\ge0,\quad
 \delta\le (6E'+w_0-w_*)/12.                                      \tag{3}
$$

[反証済み no-go] 最初の式は各単独枠の欠損を使う。$d$ 元生成の像への入力写像を自由加群 $D^d$ に持ち上げると、
核は余次元 $d$ 以下の直和因子を含む。その上で要求を線形に解いたグラフは剰余体でも次元を保つ。
残り二式は [n1034 (80)–(83)][n34] の評価であり、ここで使う環と二次打切りについて要点を示す。

* $\bar V=(V\oplus J)^{\oplus b}/W$ は自由である。$C_0$ の左核を $C_1$ に掛けて $\bar V$ に写した一次式の加群 $T$ は階数 $\le c'=r-w-h$。
  実際 $A_0C_0=0,\ A_0C_1=-A_1C_0$ である。$A_0$ の左核上では $A_1C_0=0$ になるから、
  $W$ で割った後の観測行は一次式と $T$ の積および追加の $h$ 行で生成できる。ここまで定数・一次・二次の係数だけを使った。
* $\Pi$ の像 $P'$ の階数を $p'$、剰余での像の最小次元を $p_*$ とする。専用の8個の $y_s$ を読むと
  $Q$ の関係の係数を $W$ の純粋な $J$ 部分に8通り、互いに異なる座標で単射に写せる。$P$ 側も同様だから、
  $p'\ge p_0b-(w-w_0)/4,\ p_*\ge p_0b-(w-w_*)/4$。飽和により $W$ はどの剰余でも次元 $w$ を保つ。
* $T$ を旧変数と $z$ に射影して $T_X,T_Z$ とし $q=\operatorname{rank}T_Z$ とする。
  $z_\alpha\Pi$ の $np'$ 次元を作るとき、$z$ 同士の積の消去に少なくとも $(n+1)q/2$ 次元を使う。
  同じ出力で $d$ 個の異なる先頭変数に各 $z_\alpha$ を掛けると $nd-\binom d2$ 個の異なる先頭項が出るためである。
  従って $np'\le nc'+lq-(n+1)q/2+h$ で、$E'\ge 3(w-w_0)/4+(1-1/n)h+q/4$。
* $I=P'\cap T_X$ とする。混合項を $z T_X$ で割ると $(P'/I)^{\oplus n}$ は $lq+h$ 元で生成できる加群に入る。
  単項イデアル整域では部分加群の最少生成元数は増えず、同じ有限生成加群の $n$ 重直和では $n$ 倍になる（Smith 標準形）。
  実際 $\mu(N)=\max_{\mathfrak m}\dim_{D/\mathfrak m}(N/\mathfrak mN)$ である。よって $\mu(P'/I)\le(lq+h)/n\le E'$。各剰余で $I$ は周囲に少なくとも $p_*-E'$ 次元を残す。
  従って $u=\mu(T_X/I)\le c'-p_*+E'\le 2E'+(w_0-w_*)/4$。
* 一要求の $X_iY_j$ の係数を $V^{\oplus b}/(W'+K_\lambda)$ に写すと $P'$ の寄与は消える。$X_i,Y_j$ は要求ごとに異なり、同じ要求の $v$ は $K_\lambda$ に入るからである。
  $M^2$ 組の要求の像が $2Mu+h$ 元生成の加群に入るので $M^2\delta\le a(2Mu+h)$。これで (3) を得る。

[反証済み no-go] $r\le cb$ なら $E'\le pb-w_0$ だから $E'+w_0-w_*\le\delta$。
(3) と合わせると $E'=w_0-w_*=\delta=0$。従って $w_0=pb$、$r=cb$ で全要求を満たす。これで (2) が従う。
係数を零環でない任意の環に移したときも、剰余体での下界 $cb$ は残る。

[反証済み no-go] **表への帰結。** 空語での入出力の分解が下界になり、同じ分解と恒等更新が上界を達成する。
従って (1) に (2) を使えば、整数でも $m+1$ 件で率 $c$ が得られ、$S_d$ は主張どおりとなる。
$T_m$ の最小生成系は $m,\dots,2m-1$ である。$m$ 件の達成判定ができれば、任意の整数多項式の整数零点の有無が決まり、
Davis–Putnam–Robinson–Matiyasevich の定理に反する。逆に有限個の入出力係数の列挙で達成は半決定できる。
不達成でも停止する手続で達成時のビット幅に上限を与えられればその箱で入出力の候補が尽きる。更新は恒等に取り直せるから同じ矛盾を得る。
これは $c$ の近似不能性を意味しない。$c$ は初めから与えてある。

[紙上証明済み・査読通過] **既知との差。** A の有限体の二式は [n1036 §15.13 検算3][n36] の再現である。
同節は指定したモノイドから表を作り、同 M8 は欠測のある表に整数解判定を置く。
[n1034 §14.17][n34] では有限体で最終周期を判定できないが、各固定件数は全列挙で決まる。
命題1は全語の値と最終的な全件数での実現を与えたまま、任意の一つの指定件数を未決定にできる。
「最適な件数を一つ出す」なら $m+1$ でよい。固定した有限ビット幅での入出力の存在も有限探索できる。

[開予想] **次の問い。** 残すのは共通の整性と、全ての大きい件数が分かっても一点に残る算術的な差である。
退けたのは場所ごとの最適化と、極限で誤差を消せば有限件で達成できるとの説明である。
次に、最適な件数の違いを一件あたり正の幅の差にまで保てるかを調べる。

<a id="finite"></a>
## 3　有限の実現で一致する変更列を、どこまでの誤差で代用できるか

[開予想] **第2サイクル。** §1 の例では、本数を変えると許される共通の作用も変わった。
逆から、全ての有限実現に共通する等式が、近似実現にどれだけ残るかを測る。
ここでは可逆な操作を扱う。有限表示 $P=\langle S\mid R\rangle$ で、有限商の核の共通部分を $K(P)$ とする。
零でない有限長加群 $V$ 上で各生成元を可逆写像 $T_s$ に取り、

$$
 d(A,B)=\ell(\operatorname{im}(A-B))/\ell(V),\qquad
 \delta_P(T)=\sum_{r\in R}d(r(T),1)
$$

とする。$\ell$ は加群の長さである。体なら通常の規格化階数、$\mathbb Z/p^a$ 上の自由加群では像の位数の底 $p$ の対数を全長で割ったもの。
任意の単位的可換環でこの距離は三角不等式を満たし、可逆写像の左右からの合成で変わらない。
各場所では別の $T$ を許す。ある場所での $\delta$ と出力の比較には同じ $T$ を使う。

[開予想] **予想 G。** $P$ から有限表示 $Q$ と語で指定した準同型 $j:P\to Q$ を一様に構成でき、次を同時に満たせる。

1. $P$ のどの有限商への写像も、ある $Q$ の有限商内の $j(P)$ の像を経由する。
2. $P,L$ から常に停止して計算できる整数 $C\ge1$ があり、長さ $L$ 以下の $w\in K(P)$ に対し
   $d(j(w)(T),1)\le C\delta_Q(T)$。全ての上記 $V$ と代入 $T$ に共通である。

[開予想] $C$ を求める入力に $w\in K(P)$ の確認は含めない。
従って最初に $Q$ を作り、その後で何を観測するかを何度でも選べる。$j$ の単射性は要求しない。
1 は旧系で区別できるものを新系でも区別できるという条件である。

| [事前の三説](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626#issuecomment-8226188161) | 元の操作・関係 | 旧操作の間の有限個の関係を補う | 新しい操作と関係を入れる |
| --- | --- | --- | --- |
| I　そのまま制御 | 可 | 可 | 可 |
| II　関係だけで制御 | 不可もある | 必ず可 | 可 |
| III　予想 G の方法が必要になる | 不可もある | なお不可もある | 必ず可と予想 |
| 以下の一族での判別 | 不可 | 不可 | 可 |

### 3.1　いくつ関係を加えても残るずれ

[反証済み no-go] **命題 2。** $P=\langle x,u\mid ux^2u^{-1}=x^3\rangle$ とする。
$K(P)$ の任意の有限個の語を関係に加えても、残るある語 $w\in K(P)$ について、
全関係の違反階数の和を有界に保ちつつ、$w$ の恒等からの差の階数を $n-O(1)$ にできる。
ここで $n=6m$ は増やす本数。整数の置換行列だけで全ての体と全ての $\mathbb Z/p^h$ に同時に通用する。

[反証済み no-go] **どの語が残るか。** $x_i=u^ixu^{-i}$ とする。有限群では $x$ の位数が 6 と互いに素になる。
従って $u$ は巡回部分群上で $3/2$ 倍として働き、$[x,x_i]\in K(P)$。
一般の語は $x_i$ の冪の積と末尾の $u^h$ に書け、$K(P)$ に入る必要十分条件は
$$
 h=0,\qquad \sum_i e_i(3/2)^i=0,                                      \tag{4}
$$
ただし $e_i$ は $x_i$ の指数の和である。必要性は $u$ の任意の有限巡回像と、6 と互いに素な任意の大きな法の巡回群に
$3/2$ 倍が作用する有限半直積で分かる。十分性は任意の有限像で同じ計算ができることによる。

[反証済み no-go] $x\mapsto x^{2^d}, u\mapsto u$ は $P$ の自己準同型 $\theta_d$ を定める。
指定された各語で添字の最大と最小の差以上に $d$ を取る。最小添字を $i_0$ とすれば
$\theta_d(x_i)=x_{i_0}^{\,3^{i-i_0}2^{d-i+i_0}}$ である。
従って指定した全ての語は (4) から $\theta_d$ で実際に単位元になる。
一方
$$
 \theta_d([x,x_{d+1}])=[x^{2^d},(uxu^{-1})^{3^d}].
$$
$y=uxu^{-1}$ とおくと $x^3=y^2$ は $x,y$ と可換である。
$2^d\equiv\pm1\bmod3$、$3^d\equiv1\bmod2$ なので、右辺は $[x,y]$ またはその逆の共役になる。
群の中で等しい二語の距離は元の関係の違反の定数倍以下である。
実際、差の語は関係と逆関係の共役の有限積であり、積の長さを使える。
よって次の $x,u$ に $\theta_d$ を代入すれば主張を得る。定数は追加した語に依存してよい。

[反証済み no-go] **基になる置換。** $0,\ldots,n-1$ で $T$ を一つ進める巡回、$r=2,3$ に対し
$$
 D_r(i)=r(i\bmod(n/r))+\lfloor i/(n/r)\rfloor
$$
とする。$S$ は 3 の倍数だけを $+3\bmod n$ で動かし、他は固定する。
$A=D_2,\ B=S D_3,\ X=T,\ U=BA^{-1}$ と取る。積は右から作用させる。
$D_r T$ と $T^r D_r$ が違うのは $r$ 列それぞれの末端だけ。$S$ は $T^3$ と可換である。
従って $UX^2$ と $X^3U$ の違反は高々5列である。

[反証済み no-go] **ずれの下界。** $U_0=D_3D_2^{-1}$ とする。
$D_r$ は最後の点を固定し、残りでは $n-1$ を法とする $r$ 倍である。
$T$ を最後の点を除く巡回とその点の恒等の直和に替えると二列だけ変わる。
従って $Y_0=U_0 T U_0^{-1}$ は定数個の例外を除き、前半で $3m+1$、後半で $-3m+2$ の平行移動となる。
実際 $2(3m+1)\equiv3\bmod(n-1)$ である。自然な列順ではこの二つの移動の切替えでしか $T$ と食い違わない。

[反証済み no-go] $Y=UXU^{-1}=S Y_0 S^{-1}$ は、両半区間の端から定数だけ離れたところで、
元の移動量 $c$ に対して $s=i\bmod3$ に応じた $e_s=3(\mathbf1_{s+c\equiv0\bmod3}-\mathbf1_{s=0})$ を余分に進む。
各半区間で三つの $e_s$ は $-3,0,3$ の並べ替えである。
従って $(XY)^{-1}YX$ はその内部で $e_{s+1}-e_s$ だけ進む（添字は法3）。
実際、$i+e_{s+1}-e_s$ は同じ剰余類にあり、$XY$ に入れると $YX(i)$ になる。
これは各半区間・各剰余類で一定の零でない移動である。内部だけで閉じる巡回はない。
半区間の端付近の例外は定数個なので巡回数も有界になる。
長さ $j$ の巡回と恒等の差の Smith 標準形は単位 $j-1$ 個と零一つであり、
従って差の階数は $n-O(1)$。任意の零でない有限長加群を $n$ 個並べた場合にも同じ比を得る。

[有限計算で支持された予想] **予測と違った点。** 最初の昇順の詰め直しでは $D_2,D_3$ が可換になった。
[変更した入力](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626#issuecomment-8226207076) では一列の開始位置だけを一つずらした。
$n=14400$ で元の違反階数は共に3、最初の交換子の差は2と14398。
追加の距離 $d=3$ で旧検査の最大は56、次の差は14396。3倍と5倍では $n=36000,d=3$ で214と24110になった。
全 $n$ で差が厳密に $n-2$ という主張には使わない。

### 3.2　別の二通りの反証と最小性

[有限計算で支持された予想] **反証担当の独立検算。** $[y,x]=yxy^{-1}x^{-1}$ とし、(4) と Britton 簡約を別々に計算した。
自由簡約した長さ1から7に (4) を満たして $P$ で非自明な語はなく、8では16語。従って $[x_1,x]$ は最短の一つである。
$\mathbb F_2$ では次元2、元の違反階数1で既に出力差2。次元1では交換子は消える。
$n=6k+2$ の置換 $A=D_2,\,B(i)=3i\bmod n$ では、$k=1,2,7,31,127,511,2047$ で違反が1、出力差が $4k+2$。
添字幅0から6の追加検査の後にも次の語で差を検出した。

[反証済み no-go] **最大の増幅。** 任意の偶数 $n=2m\ge2$ で一つの違反の階数を1、出力差を $n$ にできる。
$\mathbb Q(t)$ で $X$ の対角を $r_i,-r_i+t$ の対とする。$r_i=m+3+i$、$0\le i<m$ とし、対角を順に $\lambda_i$ と書く。
$U_{ij}=1/(\lambda_i^3-\lambda_j^2)$ は可逆で、$X^3U-UX^2$ は全成分が1である。

[反証済み no-go] $U$ の各対の第二列を「第二列から第一列を引き $t$ で割った列」に替えたものを $V$ とする。
$t=0$ で分母は零にならない。実際 $(m+3)^3>(2m+2)^2$。
Cauchy の行列式公式で、元の行列式の零点は二乗の各対が一致することからちょうど $m$ 重で、$V(0)$ は可逆。
$K=(tUXU^{-1})|_{t=0}$ はその基底で各対に上右成分 $-2r_i$ だけの行列を持つ。
従って核と像は共に $V(0)$ の各第一列の張る空間 $W$ である。

[反証済み no-go] $D=X(0)$ とすると $W\oplus DW$ が全体になる。実際、行ごとに $\prod_i(z^3-r_i^2)$ を掛ければ
第一列群は $z^3$ の次数 $m-1$ 以下の基底の $z=\pm r_i$ での評価である。
$DW$ と合わせると指数 $3j,3j+1\ (0\le j<m)$。偶奇を分ければそれぞれ $m$ 項で、正の異なる $m$ 点で消える非零の線形結合は
Descartes の符号則によりない。ゆえに $DKv=KDv$ なら $Kv=0,Dv\in W$、従って $v=0$。
$DK-KD$ は可逆であり、$[UXU^{-1},X]-I$ の階数は $n$ となる。
混合標数での有限個の特殊化については付録で別に測る。

### 3.3　操作の追加が効く理由

[紙上証明済み・査読通過] **命題 3（予想 G の一族）。** $p,q\ge2$ は互いに素とし、$P=\langle x,u\mid ux^pu^{-1}=x^q\rangle$ とする。
次で予想 G の二条件が成り立つ。
$$
 Q=\langle x,a,b\mid axa^{-1}=x^p,\quad bxb^{-1}=x^q,\quad ab=ba\rangle,
 \qquad j(x)=x,\quad j(u)=ba^{-1}.                                    \tag{5}
$$

[紙上証明済み・査読通過] まず任意の有限像で $x$ の位数 $N$ は $pq$ と互いに素である。
$u$ の位数と法 $N$ での $p,q$ の乗法位数の公倍数を $s$ とする（$N=1$ では $u$ の位数だけでよい）。
巡回群 $C_N$ に $C_s^2$ がそれぞれ $p,q$ 倍で作用する半直積を取る。
$x,ba^{-1}$ の生成する部分群は $C_N\rtimes C_s$ であり、元の有限像へ写せる。従って1を得る。

[紙上証明済み・査読通過] 次に $w\in K(P)$ とする。(4) の $3/2$ を $q/p$ に替えた条件が成り立つ。
$j(w)$ の各 $x$ の共役は、共役に使う $a,b$ の指数の各最小値を原点とすれば、一つの元の非負整数冪で表せる。
実際、最小値を $h,k$ として $a^h b^k x b^{-k}a^{-h}$ を使うと、指数対 $(i,j)$ の共役はその $p^{i-h}q^{j-k}$ 乗である。
(4) によりこれらは逆向きの出現も含めて積が単位になる。
長さ $L$ 以下の全語について (4) を有理数で検査し、通るものについて (5) の関係の共役積表示を列挙すれば全て見つかる。
その積の長さの最大と1の大きい方で2を満たす。これで全ての有限長加群に対する有効な評価を得る。

[反証済み no-go] **条件を一つ外す。** $p=2,q=3$ で操作を増やさなければ命題2。
増やしても $ab=ba$ を外せば、同じ $A,B$ で二つのべきの違反は有界だが $[x,uxu^{-1}]$ の出力差はほぼ全体になる。
有限商の保持を外せば、全操作を単位元にしてしまえば全ての式の差を消せる。
これは例えば $x$ の位数5の有限像を失う。全有限商という仮定を観測から外すと、その観測を分ける有限像の正則置換で
$\delta=0$ かつ正の出力差を得る。

[反証済み no-go] **この証明で残る壁。** (5) の戦略を全入力で行い、$K(P)$ の全てを実際に $Q$ で単位元にできるとする。
すると $w\in K(P)$ は $Q$ での証明の列挙、逆は $P$ の有限商の列挙で決まる。
これは [n1035 §39.6][n35] でも用いる Slobodskoi の有限群の普遍理論の決定不能性に反する。普遍文の否定を、等式の連言と不等式の連言の有限選言にする。
一つの連言では等式を関係にして各不等式について別々に有限商を取れれば、直積で同時に満たせるからである。
従ってこの戦略の一様化は不可能である。さらに $Q$ の非単位元を全て漸近的な置換作用で分離できるように取る方針も破れる。実際、有限商保持により $\ker j\subset K(P)$ である。
関係の違反点の割合が零に向かい非単位元が正の割合の点を動かす近似があれば、違反の階数は違反点数以下、出力の階数は移動点数の半分以上になる。
G の比較は逆の包含をも強いる。これも上の決定手続になってしまう。
従って G が成り立てば、出力には sofic でない群を要する。以上は強化の反証であり G 自体は残る。

<a id="g-gap"></a>
## 4　有限の観測と大域の費用との比較

[開予想] **G の帰結。** 有限表示 $P$ と観測語 $v$ を受け取る。
自由な生成元 $t$ を加え、$w=[v,t]$ を使う。$v$ がある有限像で非自明なら、その有限群を正則置換で表し、
一点を足し、その点と動かされる点の互換を $t$ に取れば $w$ も非自明である。
逆は明らかである。$w$ を使う利点は、可逆な一件の実現では必ず消えることである。
この拡大した表示に G を適用する。

[開予想] $Q$ の各生成元と形式的な逆を二つの新しい文字にし、両順の逆の式と関係式からなるリストを $E$、
$j(w)$ の行列を $W$ とする。全ての行列は大きさ $b$、代入時には一切制約しない。
$h$ を関係語の長さの和、$l$ を $j(w)$ の長さ、$C$ を G の定数とし、
$D_0=C(1+h)+l$ と置く。$w\in K$ のとき、任意の体で
$$
 \operatorname{rk}(W-I)\le D_0 \sum_{e\in E}\operatorname{rk} e .          \tag{6}
$$

[開予想] 実際、形式逆の組 $X,Y$ に対し $r=\operatorname{rk}(YX-I)$ とおく。
$X$ を $\ker(YX-I)$ 上は保って可逆に延ばし、$Y$ を真の逆に替える。
一方は核、他方はその像で一致するのでそれぞれ変更階数は $r$ 以下。各語の差は出現数を重みとする和で抑えられる。
よって関係の和は元の残差和の $1+h$ 倍以下、出力の差は $l$ 倍以下となり G が使える。
整数では同じ代入の有理化に (6) を使える。修正した行列の整性は要らない。

[開予想] 新しい独立な端点 $A_i,B_i$ と目標行列 $F$ を用い、一件に直した費用の分子を
$$
 H=M\sum_{e\in E}\iota(e)+
     \iota\left(F-\sum_{i=1}^3 A_i(W-I)B_i\right),\qquad M=3D_0+1        \tag{7}
$$
とする。$M$ は同一の残差を $M$ 回数えることでも実現できる。
$F$ は $b$ 次正方行列で、$E,W,A_i,B_i$ と共有しない未知文字を含んでもよい。次の二つの現象が同じ $E,W$ で起きる。

* **$v$ が有限像で残る。** $Q$ の有限像で $j(w)$ が非自明になる。正則置換の $W$ は長さ $s\ge2$ の巡回の和。
  各巡回で $\lfloor s/2\rfloor$ 本の端を共有しない有向辺を取る。
  行を終点、列を始点に限ると $W-I$ から単位行列が取れる。
  合計が $b/3$ 以上なので、三つの部分置換対で $I_b$ を作れる。最後の出力側に $F$ を掛ければ任意の $F$ を作れて $H=0$ となる。
  これは全ての環に同時に通用する。$F=I$ なら係数は0と1でよい。
* **$v$ が全有限像で消える。** 体と整数では (6) と三角不等式から $H\ge\iota(F)+\sum_e\iota(e)$。
  恒等な群作用と零の端点で $H=\iota(F)$。どの本数であっても $F$ の最小費用がそのまま残る。

[開予想] **設定 A。** $F=I$ なら任意の固定有限体で最適率が0と1に分かれる。
もし (92) の一様近似があれば精度 $1/3$ で有限群の普遍理論が決まる。
従って G は (92) の否定を含意し、[n1035 定理329・363と結び1][n35] を採れば、固定した各有限体で
三列五方向の近似も不可能で、下界の完全性の含意 $a=3\Rightarrow h=3$ にも反例を要する。
特定のグラフをここで同定したわけではない。

[開予想] **設定 C。** $F=(2Z-I)(3Z'-I)$ とすると、$Z,Z'$ を独立に選び直しても整数では常に有理階数 $b$。
実数・有理数・全 $\mathbb Z_p$ と任意の正標数可換環では恒等な群作用のまま $F=0$ にできる。
従って整数では「一件から全件数で率1」と「一件は1、ある有限件数で率0」が分かれ、局所は全て一件から0である。
一件で費用0なら全逆関係が成立し、$w$ が交換子であることに反する。一件で費用1は恒等な作用で取れる。
後者での有限達成には $Z=Z'=0$ が使える。
この同じ $F$ を使う入力の体での値だけでは、二つの整数費用の区別はつかない。§2 の一件数の決定不能性も正の分離幅を与えない。

[開予想] **関数環と局所試験。** 同じ式で2と3を $t,t-1$ に替える。
任意の体上の $k[t,t_2,\ldots,t_d]$ では、各因子の行列式を $t=0,1$ で別々に読めば、
積が分数体上で正則になる。各局所環では少なくとも片方の係数が単元で $F=0$ にできる。
従って大域の二値性が残り、各局所・各次数では常に零である。下界には (6) を分数体で使う。
これは (91) が要求する同じ記録の行の次数の決定とは別の問いである。

[開予想] **定数の役割。** (7) の全ての重みを1にした費用を $H_1$ とする。$H_1\le H\le M H_1$ なので、
$H_1$ でも消える側の率は0、残る側の誤差率は少なくとも $1/M$ である。これは入力から決まる分離幅であり、各式の件数に対する価格の調整を必要としない。
G の計算可能性を外し、未知の定数だけを仮定すると、この幅を近似手続に指定できない。

[反証済み no-go] **別の証明方針。** 近似した代入の部分列から厳密な作用を取り、有限の商で検出し直す案を試す。
命題2の追加前の列（$d=0$）で、正規化した階数距離が零に向かう列を同一視すれば、関係は厳密に成立する。
しかし $[x,uxu^{-1}]$ は恒等からの距離1で、どの有限商でも単位元である。
従って極限の作用から有限商を取り戻す一手は誤る。
この例は追加操作のない場合を反証し、追加を許す G を反証しない。
[n1035 §39.6][n35] の全ての積を同時に量化する方法は有限個の式を作る段階を欠く。
ここでの難所は、全ての将来の等式に効くように操作を一度だけ追加し、かつ有限の区別をそのまま残すことである。

[反証済み no-go] **有限指数での拡大も破れる（厳密性査読の指摘）。** 命題2の $P$ では、G の両条件の下で $H=j(P)$ を
$Q$ の有限指数 $k$ の部分群に取れないと分かる。実際、そのとき $H$ は Reidemeister–Schreier 法で有限表示される。
生成元を $j(S)$ に替えれば $\ker j$ は有限個の語で正規生成され、それぞれ $K(P)$ に入る。
命題2の置換でこれらを近似する。剰余類の代表 $t_1=1,\ldots,t_k$ に対し、$Q$ の各生成元 $s$ について
$s t_i=t_{\sigma_s(i)}h_{s,i}$ と書き、$h_{s,i}$ を表す $H$ の語で $i$ 番の組から $\sigma_s(i)$ 番の組へ送る。
$Q$ の各関係は各組で $H$ の固定した恒等語なので、違反階数は有界。
しかし命題2の残る語の $j$ による像は、第一組で元の残る語と有界階数しか違わない。
出力差の下極限は少なくとも $1/k$ となる。新しい操作を入れても有限指数では足りない。

[反証済み no-go] **G を外して残ること。** $F=(2Z-I)(3Z'-I)$ とする。整数での費用がある件数で厳密に零になるかだけなら、
$Q=P*\langle t\rangle,\ j=\mathrm{id}$ として有限像の有無と同値になる。
一方向は同じ三つの端点を使う。逆に $F$ は整数で分数体上正則だから、費用零なら $W-I\ne0$。
非零成分を消さない素数で還元すれば有限像が得られる。G を要するのは正の費用を許した場合の下界である。
例えば $v=[x,uxu^{-1}]$ とし、命題2の置換でその各巡回を逆転する $t$ を使うと $W=v^2$ は巡回数が有界。
長さ $s$ の巡回には端を共有しない辺を $\lfloor s/2\rfloor$ 本取れ、合計は $b/2-O(1)$ となる。
従って大きい $b=6m$ では端点で $F=I$ を作れ、$H_1/b\le 3/b$（検算した列、一般には $5/b$ 以下）となる。
この $v$ は全有限像で消えるにもかかわらず、元の式での誤差率の下限は零である。

[開予想] **引継ぎ。** 元の文字での有限関係追加を退け、有限像を保つ操作の追加と (6) の価格の比較を残す。
可逆な語だけで測る G から、非可逆な操作、非線形な残差と更新、非平坦な係数変更を含む一般の実装費用に進めるか。
特に長さで測る像と、実装の自由な行数が一致しない場合を次に判別する。

### 第1回の査読と照合

[紙上証明済み・査読通過] 三者は構築時の履歴を引き継がず、中心候補と部分結果を別々に審査した。

| 査読 | 中心候補 | 部分結果 |
| --- | --- | --- |
| 厳密性 | Major findings。H1・H2 の試した形は反証。H3 には率の分離がない | No major findings。(3) の降下と核による再計算を確認 |
| 新規性と一般性 | Major findings。A の (92) と B の (91) にはまだ届かない | No major findings。C の逆問題を任意の一件数に固定 |
| 工学 | Major findings。最適な件数を何か一つ選ぶだけなら $m+1$ でよい | No major findings。線形状態実現での最小件数と係数格納幅に適用 |

[反証済み no-go] 軽微な指摘に従い、厳密解がなく最適率も未達なら両集合の正部分が空になり得ることを区別した。
例えば整数で $I,[D_1,T]-I$ なら $r(b)=b+1$ である。
この時点の7条件は、1・2は候補失敗、3・4は部分結果のみ、5・6は C の一部、7は中心差し戻し。
固有要件では 1 の一般化と 2 の二領域への波及、3 の両判断について中心予想に依存する保証が残る。

### 第2回の査読と照合

[開予想] **G は採らず、残る問題を変える。** 独立に3者が §§3–4 を審査した。部分結果の判定には、G を仮定した場合の推論の検査を含む。

| 査読 | 中心 G | 部分結果 |
| --- | --- | --- |
| 厳密性 | No major findings。ただし肯定例は全て $\ker j=K(P)$ | No major findings。有限指数の壁を追加。§4 の $F$ の独立性と、極限に使う列を明記 |
| 新規性と一般性 | Major findings。非可逆 Law と非平坦変更での内的階数、C の観測表の達成集合が残る | No major findings。A の (92) への条件付き帰結、旧文字だけでは足りないことを確認 |
| 工学 | Major findings。厳密解の有無は G に依存しない。正の許容幅と運用費が必要 | No major findings。式ごとの数学的費用に限定すれば分離が効く |

[開予想] 条件1は可逆な場合のみ生存、2は未達、3は命題2–3と二つの強化の反証、4は操作を増やす必要性まで、
5は A のみ、6は償却を打ち切る限界のみ、7は部分通過。
固有1では $D=\mathbb Z/p^a$ 上の $p^{a-1}I$ の長さの比 $1/a$ と幅の比1が食い違う。
固有2は整数観測表での全件数の比較、固有3は共用や分岐を含めた二つの採用判断へ進む。

<details>
<summary>第1回の有限検算　単純因子と整数条件</summary>

[有限計算で支持された予想] ここで照合するのは各式の有限例。Python 3.12 の標準ライブラリで各ブロックを個別に実行する。先に二元体の行列を全列挙し、二式の最小階数を比べる。B は全ジェットを次数14まで検査する。C は2次の整数行列の係数を $-4$ から4まで動かし、二式それぞれで特異になる個数を数える。最後は切断微分の残差と (1) のサイズの和を検査する。次の独立検算は原点と整数で実際に積と行列式を作る。最後の行は $m=1$ での別の式 $[A,B]C=P(A)F(X)$ を試す。整数一件では $f=0$ と同値で、二件以上では符号つき置換行列になる交換子を使い $C$ で右辺を実現できる。巨大な二次式の表そのものの全列挙や決定不能性の実験的確認は行っていない。

```python
from itertools import product

def rk(rows):
    piv = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in piv:
                piv[i] = x
                break
            x ^= piv[i]
    return len(piv)

for b in range(1, 5):
    best = [b, b]
    for M in product(range(1 << b), repeat=b):
        def f(x):
            z = 0
            for i, y in enumerate(M):
                if x >> i & 1:
                    z ^= y
            return z
        A = [f(x) ^ x ^ (1 << i) for i, x in enumerate(M)]
        B = [f(f(f(x))) ^ f(x) ^ x for x in A]
        best = list(map(min, best, [rk(A), rk(B)]))
    print("A", b, best)
    assert best == [b % 2, int(b == 1)]

for N in range(1, 15):
    def sq(x):
        return sum(((x >> i) & 1) << (2*i) for i in range(N))
    mask = (1 << N) - 1
    roots = [sum((pol(sq(x), x) & mask) == 0 for x in range(1 << N))
             for pol in (lambda s,x: s ^ x ^ 2, lambda s,x: 2*s ^ x ^ 1)]
    assert roots == [2, 1]
print("B", N, roots)

for m in range(2, 257):
    assert any((2*x-1)*(3*x-1) % m == 0 for x in range(m))
votes = [0, 0]
for a,b,c,d in product(range(-4,5), repeat=4):
    t, u = a+d, a*d-b*c
    p = (4*u-2*t+1)*(9*u-3*t+1)
    q = p*((u-1)**2 + t*t)
    votes[0] += p == 0
    votes[1] += q == 0
print("C", m, votes)
assert votes[0] == 0 < votes[1]

for n in range(1, 41):
    for i,j in product(range(n), repeat=2):
        dt = (i+1)*int(i == j and i+1 < n)
        td = i*int(i == j)
        assert dt-td-int(i == j) == -n*int(i == j == n-1)
print("Weyl", n)

def targets(m, allow):
    D = set(range(m+1, 2*m+2))
    if allow:
        D.add(m)
    S = {0}
    for b in range(1, 101):
        if any(b-d in S for d in D):
            S.add(b)
    return S
for m in range(1, 31):
    assert targets(m, True) ^ targets(m, False) == {m}
    assert targets(m, False) == {0} | set(range(m+1, 101))
print("sizes", m, 100)
```

```text
A 1 [1, 1]
A 2 [0, 0]
A 3 [1, 0]
A 4 [0, 0]
B 14 [2, 1]
C 256 [0, 10]
Weyl 40
sizes 30 100
```

```python
from itertools import product, permutations
from math import prod, isqrt

def eye(n):
    return {(i, i): 1 for i in range(n)}

def add(*terms):
    out = {}
    for coef, mat in terms:
        for pos, x in mat.items():
            out[pos] = out.get(pos, 0) + coef*x
    return {pos: x for pos, x in out.items() if x}

def mul(a, b):
    byrow = {}
    for (k, j), v in b.items():
        byrow.setdefault(k, []).append((j, v))
    out = {}
    for (i, k), u in a.items():
        for j, v in byrow.get(k, []):
            out[i, j] = out.get((i, j), 0) + u*v
    return {pos: x for pos, x in out.items() if x}

def comm(a, b):
    return add((1,mul(a,b)), (-1,mul(b,a)))

def transpose(a):
    return {(j,i): x for (i,j),x in a.items()}

def g(a, I):
    return mul(add((2,a),(-1,I)), add((3,a),(-1,I)))

def det(a, n):
    return sum((-1)**sum(pi[i] > pi[j] for i in range(n) for j in range(i+1,n))
               * prod(a.get((i,j),0) for i,j in enumerate(pi)) for pi in permutations(range(n)))

primes = [p for p in range(2,200) if all(p%d for d in range(2,isqrt(p)+1))]
for p in primes:
    old = 0
    for k in range(1,33):
        m = p**k
        a = pow(3 if p==2 else 2, -1, m)
        assert (2*a-1)*(3*a-1)%m == 0 and (a-old)%(m//p) == 0
        old = a
print('1Z: compatible prime powers p<=199, k<=32:',len(primes)*32)
for m in range(1,10001):
    two = m & -m
    odd = m//two
    a = pow(3,-1,two)
    a += two * ((1-2*a)*pow(2*two,-1,odd)%odd)
    assert (2*a-1)*(3*a-1)%m == 0
print('1Z: composite and prime moduli checked: 1..10000')
for n, h in [(1,32),(2,8),(3,1)]:
    inds = tuple(product(range(n),repeat=2))
    I = eye(n)
    total = 0
    for xs in product(range(-h,h+1), repeat=n*n):
        a = dict(zip(inds,xs))
        assert det(g(a,I),n) != 0
        total += 1
    print('1Z: b=%d, entries +/-%d: full rank %d/%d'%(n,h,total,total))

for p in (2,3,5,7,11,13):
    c = [1]
    for k in range(1,64):
        c.append(sum(c[j]*c[k-1-j] for j in range(k))%p)
    res = [0]*(2*len(c))
    res[0] = 1
    for i, u in enumerate(c):
        res[i] -= u
        for j, v in enumerate(c):
            res[i+j+1] += u*v
    assert all(x%p==0 for x in res[:len(c)])
    assert res[-1]%p or any(x%p for x in res[len(c):])
print('1local: p=2,3,5,7,11,13; all prefixes k=1..64 solved')
# Polynomials over F2 stored by coefficient bits (addition is XOR).
def times(u, v):
    z=0
    while u:
        if u&1:
            z ^= v
        u >>= 1
        v <<= 1
    return z
full = quotient_zero = quotient_singular = 0
for a,b,c,d in product(range(16), repeat=4):
    u = ((times(a,a)^times(b,c))<<1)^a^1
    v = (times(a^d,b)<<1)^b
    w = (times(a^d,c)<<1)^c
    z = ((times(d,d)^times(b,c))<<1)^d^1
    delta = times(u,z)^times(v,w)
    assert delta != 0
    full += 1
    quotient_zero += int(((u|v|w|z)&15)==0)
    quotient_singular += int((delta&15)==0)
print('1local: F2[t], b=2, deg<4: full rank',full,'; mod t^4, residual=0',quotient_zero,'det=0',quotient_singular)

modcounts = {}
for n in range(1,513):
    D = {(i-1,i):i for i in range(1,n)}
    T = {(i,i-1):1 for i in range(1,n)}
    res = add((1,comm(D,T)),(-1,eye(n)))
    assert res == {(n-1,n-1):-n}
    for p in (2,3,5,7,11):
        solves = all(v%p==0 for v in res.values())
        assert solves == (n%p==0)
        modcounts[p] = modcounts.get(p,0)+int(solves)
print('2: b=1..512 residual=-b E_bb; exact reductions mod p:',modcounts)

values = (0,1,-1,19,-17**2,2**127-1)
checks=0
for n in range(2,513):
    A = {(i,i+1):1 for i in range(n-1)}
    B = {(n-1,0):1, **{(i,i+1):1 for i in range(0,n-1,2)}}
    U = comm(A,B)
    I = eye(n)
    pred = {(n-2,0):1,(n-1,1):-1,**{(i,i+2):(-1)**(i+1) for i in range(n-2)}}
    assert U==pred and mul(U,transpose(U))==mul(transpose(U),U)==I
    G = g(A,I)
    for v in values:
        rhs = add((v,G))
        C = mul(transpose(U),rhs)
        assert mul(U,C)==rhs
        assert max(map(abs,C.values()),default=0)<=6*abs(v)
        checks += 1
print('3: b=2..512, f(0) in',values,'passed',checks)
```

```text
1Z: compatible prime powers p<=199, k<=32: 1472
1Z: composite and prime moduli checked: 1..10000
1Z: b=1, entries +/-32: full rank 65/65
1Z: b=2, entries +/-8: full rank 83521/83521
1Z: b=3, entries +/-1: full rank 19683/19683
1local: p=2,3,5,7,11,13; all prefixes k=1..64 solved
1local: F2[t], b=2, deg<4: full rank 65536 ; mod t^4, residual=0 1 det=0 6016
2: b=1..512 residual=-b E_bb; exact reductions mod p: {2: 256, 3: 170, 5: 102, 7: 73, 11: 46}
3: b=2..512, f(0) in (0, 1, -1, 19, -289, 170141183460469231731687303715884105727) passed 3066
```

</details>

<details>
<summary>第1回の独立検算　共通核・行列単位・二次式の行の復元</summary>

[有限計算で支持された予想] §1 の最小値を核の個数から検査し、ジェットの持ち上げ木も別に調べる。(1) の $m=b=2$ では行列単位と隅の作用を全成分 $[-2,2]$ で試す。隅に限らないと $X^2=-I$ を誤って許す。(2) の $2X=aI$ は各要求の代表の変数対で係数の相殺を直接調べる。$a$ が奇数のときは有理数で復元し、分母が残ることを確かめる。最後の行では整数の一枠で特殊化の損を測る。

```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd

# A. Count the vectors in the kernels of F and (X^3+X+1)F.
def add2(*vectors):
    return tuple(sum(t) % 2 for t in zip(*vectors))

for n in range(1, 5):
    V = tuple(product((0, 1), repeat=n))
    best = [n, n]
    for M in product(V, repeat=n):
        def act(v):
            return tuple(sum(a*b for a, b in zip(u, v)) % 2 for u in M)
        counts = [0, 0]
        for x in V:
            t = act(x)
            y = add2(x, t, act(t))
            counts[0] += not any(y)
            r = act(y)
            counts[1] += not any(add2(y, r, act(act(r))))
        for i, count in enumerate(counts):
            assert count == 1 << (count.bit_length()-1)
            best[i] = min(best[i], n+1-count.bit_length())
        if best == [0, 0]:  # Both universal lower bounds reached.
            break
    assert best == [n % 2, int(n == 1)]
    print('A kernels', n, best)

# B. Lift all compatible roots in F2[t]/(t^k), one coefficient at a time.
for s in (0, 1):  # t^s X^2 + X + t^(1-s)
    roots = [0]
    for k in range(1, 81):
        nxt = []
        for x in roots:
            for q in (x, x + (1 << (k-1))):
                v = [(q >> j) & 1 for j in range(k)]
                if all((v[j] + int(j == 1-s) +
                        (v[(j-s)//2] if j >= s and j % 2 == s else 0)) % 2 == 0
                       for j in range(k)):
                    nxt.append(q)
        roots = nxt
        assert len(roots) == 2-s
    print('B lifts', s, k, len(roots))

# C. The integer root test is exhaustive since a nonzero root divides c
# when c is nonzero, and c=0 already gives a root at zero.
seen = []
for a in range(1, 7):
    for b, c in product(range(-12, 13), repeat=2):
        if any(a*x*x+b*x+c == 0 for x in range(-13, 14)):
            continue
        if all(any((a*x*x+b*x+c) % d == 0 for x in range(d)) for d in range(2, 121)):
            seen.append((a, b, c))
assert min(t[0] for t in seen) == 6 and (6, -5, 1) in seen
print('C minimum, survivors', min(t[0] for t in seen), len(seen))

# (1). For b=m=2 enumerate E12=U and E21=V, then E11=UV.
def mm(a, b):
    x, y, z, w = a
    p, q, r, s = b
    return x*p+y*r, x*q+y*s, z*p+w*r, z*q+w*s

def plus(a, b):
    return tuple(x+y for x, y in zip(a, b))

def scale(s, a):
    return tuple(s*x for x in a)

zero, one = (0,)*4, (1, 0, 0, 1)
box = list(product(range(-2, 3), repeat=4))
pairs = [(u, v, mm(u, v)) for u in box if mm(u, u) == zero
         for v in box if mm(v, v) == zero and plus(mm(u, v), mm(v, u)) == one]
corners = {e for u, v, e in pairs}
counts = Counter()
for e in corners:
    for z in box:
        if mm(e, z) == mm(z, e) == z:
            for sign in (-1, 1):
                counts[sign] += mm(z, z) == scale(sign, e)
i = (0, -1, 1, 0)
assert (len(pairs), len(corners), counts[-1], counts[1]) == (20, 10, 0, 20)
assert mm(i, i) == scale(-1, one)
print('M2 pairs, corners, roots of -e, +e', len(pairs), len(corners), counts[-1], counts[1])

# (2). Test one X_i,Y_j pair per request by symmetry, for 2X-aI.
# Slots are X, its occurrence, I, +I, -I. Coordinates are numbered from 0.
def lin(*pairs):
    out = Counter()
    for s, vec in pairs:
        for k, v in vec.items():
            out[k] += s*v
    return {k:v for k, v in out.items() if v}

def unit(j):
    return {j:1}

def shift(t, x):
    return {(x, k):v for k, v in t.items()}

def mult(t, x):
    return {(tuple(sorted((x, y))), k):v for (y, k), v in t.items()}

def xy(t):
    return mult(shift(t, 2), 1)

arrays = requests = 0
for a in (1, 2, 4, -3):
    z = Fraction(a, 2)
    gs = [lin((1, unit(2*i)), (z if i < 2 else 1, unit(2*i+1))) for i in range(5)]
    # Each request gives a particular vector f, a basis of K, its coefficients and g in W'.
    req = [(unit(i), [unit(i+1)], [z], gs[i//2]) for i in (0, 2)]
    req += [(gs[i], [], [], gs[i]) for i in (2, 3, 4)]
    req += [(lin((1, unit(0)), (1, unit(2))), [lin((1, unit(1)), (1, unit(3)))],
             [z], lin((1, gs[0]), (1, gs[1])))]
    req += [(lin(*[(1, unit(i)) for i in (2, 4, 6, 8)]),
             [lin((1, unit(i)), (s, unit(9))) for i, s in [(3, 2), (5, -a), (7, 1)]],
             [z, 1, 1], lin(*[(1, gs[i]) for i in (1, 2, 3, 4)]))]
    for f, ks, coef, g in req:
        assert lin((1, f), *zip(coef, ks)) == g
        parts = []
        for u, v in enumerate(ks):
            X = [1] + [100*u+k for k in range(3, 11)]
            Y = [2] + [100*u+k for k in range(11, 19)]
            def d(r, s):
                return unit(10+81*u+9*r+s)
            Q = [lin(*[(1, shift(d(r, s), Y[s])) for s in range(9)],
                     (int(r == 0), shift(v, 2))) for r in range(9)]
            P = [lin(*[(1, shift(d(r, s), X[r])) for r in range(9)]) for s in range(9)]
            diff = lin(*[(1, mult(t, x)) for t, x in zip(Q, X)],
                       *[(-1, mult(t, y)) for t, y in zip(P, Y)])
            assert diff == xy(v)
            parts.append(diff)
            arrays += 1
        assert lin((1, xy(g)), *zip([-x for x in coef], parts)) == xy(f)
        requests += 1
    assert (z.denominator == 1) == (a % 2 == 0)
assert (requests, arrays) == (28, 24)
print('quadratic rows, private arrays', requests, arrays)

# (3). W' = Z(a,b), with demands (1,*) and (2,1).
# A nonzero image of a cyclic input needs exactly one generator.
loss = Counter()
for a, b in product(range(-15, 16), repeat=2):
    w0 = int(a != 0 or b != 0)
    star = int(gcd(a, b) == 1)
    d1 = int(abs(a) != 1)
    d2 = int(not any((a*x, b*x) == (2, 1) for x in range(-3, 4)))
    assert star >= 1-d1-d2 and d1+d2 > 0
    loss[w0-star] += 1
print('w0-w* = 0, 1', loss[0], loss[1])
```

```text
A kernels 1 [1, 1]
A kernels 2 [0, 0]
A kernels 3 [1, 0]
A kernels 4 [0, 0]
B lifts 0 80 2
B lifts 1 80 1
C minimum, survivors 6 26
M2 pairs, corners, roots of -e, +e 20 10 0 20
quadratic rows, private arrays 28 24
w0-w* = 0, 1 577 384
```

</details>

<details>
<summary>第2回の二つの独立した検算（Python 3、標準ライブラリ）</summary>

[有限計算で支持された予想] 前半は置換の巡回数、後半は語の計算、別の置換、Cauchy 行列、有限商の拡大と自己同型群全体での調査。後半の $W_i$ は $[x_i,x]$。混合標数では像の長さを分子で表示する。最後の5種類では同じ加群の可逆な三つ組を全列挙し $i=1,2,3$ で出力差と関係誤差の比を測る。

```python
def times(a,b):
    return tuple(a[i] for i in b)

def inv(a):
    out = [0]*len(a)
    for j,i in enumerate(a):
        out[i] = j
    return tuple(out)

def power(x,k):
    out = tuple(range(len(x)))
    while k:
        if k & 1:
            out = times(out,x)
        x, k = times(x,x), k//2
    return out

def rank_diff(x,y):
    p = times(x, inv(y))
    todo, cycles = set(range(len(p))), 0
    while todo:
        i = todo.pop()
        cycles += 1
        i = p[i]
        while i in todo:
            todo.remove(i)
            i = p[i]
    return len(x)-cycles

def trial(p,q,m,d,turn=1):
    n = p*q*m
    t = tuple((i+1)%n for i in range(n))
    def turns(r):
        return tuple(r*(i%(n//r))+i//(n//r) for i in range(n))
    a = turns(p)
    b = tuple(q*((i+turn*int(i<p*m))%(p*m))+i//(p*m) for i in range(n))
    u = times(b,inv(a))
    def err(y,r):
        return rank_diff(times(y,t),times(power(t,r),y))
    split = err(a,p), err(b,q), rank_diff(times(a,b),times(b,a))
    x = power(t, p**d)
    rel = rank_diff(times(u,power(x,p)),times(power(x,q),u))
    z, obs = x, []
    for _ in range(d+1):
        z = times(times(u,z),inv(u))
        obs.append(rank_diff(times(x,z), times(z,x)))
    return n, split, rel, obs

for p,q in ((2,3),(3,5)):
    for m in (2,7,40,400,2400):
        n, sp, rel, obs = trial(p,q,m,0,0)
        assert sp[-1] == 0 and obs == [2]
        vals = []
        for d in range(4):
            n, sp, rel, obs = trial(p,q,m,d)
            assert rel <= (p+q)*p**d
            if (p,q) == (2,3):
                assert rel <= 3*2**d and obs[-1] >= n-4
            vals.append((rel, max(obs[:-1], default=0), obs[-1]))
        print(p,q,n,sp,vals)

# 合成標数の二つのせん断を全て比較する
from itertools import product
for k in (4,8,9):
    pairs = list(product(range(k), repeat=2))
    # 二つのせん断 A,B に対する AB-I, BA-I の像の大きさ
    for s,t in pairs:
        def cnt(x,y):
            return len({((x*i+s*j)%k,(t*i+y*j)%k) for i,j in pairs})
        assert cnt(s*t,0) == cnt(0,s*t)
    print("mixed", k, len(pairs), len({(2*i%k,2*j%k) for i,j in pairs}))
```

```text
2 3 12 (1, 2, 4) [(3, 0, 10), (6, 6, 8), (8, 10, 8), (8, 10, 8)]
2 3 42 (1, 2, 14) [(3, 0, 40), (6, 6, 38), (12, 16, 38), (22, 36, 38)]
2 3 240 (1, 2, 80) [(3, 0, 238), (6, 6, 238), (12, 16, 238), (24, 56, 236)]
2 3 2400 (1, 2, 800) [(3, 0, 2398), (6, 6, 2398), (12, 16, 2398), (24, 56, 2396)]
2 3 14400 (1, 2, 4800) [(3, 0, 14398), (6, 6, 14398), (12, 16, 14398), (24, 56, 14396)]
3 5 30 (2, 4, 8) [(6, 0, 20), (16, 10, 22), (22, 24, 26), (16, 26, 24)]
3 5 105 (2, 4, 28) [(6, 0, 74), (18, 10, 74), (50, 42, 88), (84, 98, 98)]
3 5 600 (2, 4, 160) [(6, 0, 438), (18, 10, 404), (54, 42, 462), (162, 208, 490)]
3 5 6000 (2, 4, 1600) [(6, 0, 4398), (18, 10, 4004), (54, 42, 4422), (162, 214, 4102)]
3 5 36000 (2, 4, 9600) [(6, 0, 26398), (18, 10, 24002), (54, 42, 26420), (162, 214, 24110)]
mixed 4 16 4
mixed 8 64 16
mixed 9 81 81
```

```python
from fractions import Fraction
from itertools import product
from math import gcd

def mul(a,b):
    return tuple(a[i] for i in b)

def inv(a):
    b=[0]*len(a)
    for i,j in enumerate(a):
        b[j]=i
    return tuple(b)

def ppow(a,k):
    if k<0:
        return ppow(inv(a),-k)
    z=tuple(range(len(a)))
    while k:
        if k&1:
            z=mul(z,a)
        a=mul(a,a)
        k//=2
    return z

def conj(a,b):
    return mul(mul(a,b),inv(a))

def comm(a,b):
    return mul(conj(a,b),inv(b))

def prm_rank(a):
    seen=bytearray(len(a))
    r=len(a)
    for j in range(len(a)):
        if not seen[j]:
            r-=1
            while not seen[j]:
                seen[j]=1
                j=a[j]
    return r

def pd(a,b):
    return prm_rank(mul(a,inv(b)))

def reduced(w,n):
    if len(w)==n:
        yield w
    else:
        for a in 'xXuU':
            if not w or a!=w[-1].swapcase():
                yield from reduced(w+a,n)

def affine_trace(w):
    h=0
    powers=[]
    for a in w:
        if a in 'uU':
            h+=1 if a=='u' else -1
        else:
            powers.append((h,1 if a=='x' else -1))
    return h,powers

def affine_zero(w):
    h,v=affine_trace(w)
    return h==0 and sum(e*Fraction(3,2)**i for i,e in v)==0

def britton_identity(w):
    # Alternating powers x^z[0] u^s[0] x^z[1] ... u^s[-1] x^z[-1].
    z=[0]
    s=[]
    for a in w:
        if a in 'xX':
            z[-1]+=1 if a=='x' else -1
            continue
        t=1 if a=='u' else -1
        divisor=2 if t==-1 else 3
        if s and s[-1]==-t and z[-1]%divisor==0:
            s.pop()
            v=z.pop()
            z[-1]+=(v//divisor)*(5-divisor)
        else:
            s.append(t)
            z.append(0)
    return not s and z==[0]

def word_checks():
    counts=[]
    first=[]
    for n in range(1,9):
        candidates=[w for w in reduced('',n) if affine_zero(w) and not britton_identity(w)]
        counts.append(len(candidates))
        if candidates and not first:
            first=candidates
    assert not any(counts[:7]) and 'uxUxuXUX' in first
    print('minimal |w|: counts of affine-zero, Britton-nontrivial, lengths 1..8',counts)

def pm_family(k):
    n=6*k+2
    m=n//2
    x=tuple(range(1,n))+(0,)
    a=tuple(2*(j%m)+j//m for j in range(n))
    b=tuple(3*j%n for j in range(n))
    u=mul(b,inv(a))
    return x,a,b,u

def permutation_checks():
    print('permutation n: P defect, W1, Q defects (alpha,beta,gamma)')
    for k in (1,2,7,31,127,511,2047):
        x,a,b,u=pm_family(k)
        n=len(x)
        m=n//2
        h=2*k+1
        y=conj(u,x)
        w=comm(y,x)
        r=pd(conj(u,ppow(x,2)),ppow(x,3))
        qr=(pd(conj(a,x),ppow(x,2)),pd(conj(b,x),ppow(x,3)),prm_rank(comm(a,b)))
        assert r==1 and qr==(1,0,4*k)
        cyc=list(range(h+1))+list(range(m+h-1,m-1,-1))
        model=list(range(n))
        for i,j in zip(cyc,cyc[1:]+cyc[:1]):
            model[i]=j
        assert conj(inv(b),w)==tuple(model) and prm_rank(w)==2*h
        print(n,r,prm_rank(w),qr)

def eval_at_heights(x,u,trace):
    v=tuple(range(len(x)))
    xs={1:x,-1:inv(x)}
    up={i:ppow(u,i) for i,_ in trace}
    for h,e in trace:
        v=mul(v,conj(up[h],xs[e]))
    return v

def commword(a,b):
    return a+b+a[::-1].swapcase()+b[::-1].swapcase()

def residual_checks():
    # Include every W_i through level l and a mixed word with negative heights.
    print('added-relator l: n, R rank, sum added ranks, W_(l+1) rank, rigorous lower bound')
    for l in range(7):
        for k in (7,61,2047):
            x,_,_,u=pm_family(k)
            n=len(x)
            z=ppow(x,2**l)
            err=pd(conj(u,ppow(z,2)),ppow(z,3))
            assert err<=2**l
            e=lambda i: 2**(l-i)*(3**i-2**i)
            added=[]
            for i in range(1,l+1):
                wi=comm(conj(ppow(u,i),z),z)
                assert prm_rank(wi)<=2*e(i)
                added.append(prm_rank(wi))
            if l:
                q=l//2
                mixed=commword('U'*q+'x'+'u'*q+'xx','u'*(l-q)+'X'+'U'*(l-q)+'x')
                _,trace=affine_trace(mixed)
                assert affine_zero(mixed)
                rank_mixed=prm_rank(eval_at_heights(z,u,trace))
                assert rank_mixed<=sum(e(h+q) for h,_ in trace)
                added.append(rank_mixed)
            surviving=prm_rank(comm(conj(ppow(u,l+1),z),z))
            loss=2*e(l)+(3**l-1)+2*abs((2**l-(-1)**l)//3)
            lower=4*k+2-loss
            assert abs(surviving-(4*k+2))<=loss
            if k==2047:
                print(l,n,err,sum(added),surviving,lower)

def matmul(a,b,q):
    cols=tuple(zip(*b))
    return [[sum(x*y for x,y in zip(row,col))%q for col in cols] for row in a]

def sub(a,b,q):
    return [[(x-y)%q for x,y in zip(row,col)] for row,col in zip(a,b)]

def diag(v):
    return [[x if i==j else 0 for j in range(len(v))] for i,x in enumerate(v)]

def inverse_matrix(a,p,e):
    n=len(a)
    q=p**e
    b=[r[:]+s for r,s in zip(a,diag([1]*n))]
    for j in range(n):
        i=next(i for i in range(j,n) if b[i][j]%p)
        b[i],b[j]=b[j],b[i]
        unit=pow(b[j][j],-1,q)
        b[j]=[x*unit%q for x in b[j]]
        for i in range(n):
            if i!=j and b[i][j]:
                r=b[i][j]
                b[i]=[(x-r*y)%q for x,y in zip(b[i],b[j])]
    return [r[n:] for r in b]

def image_length(a,p,e):
    # Elementary row/column reduction over Z/p^e. At each step choose
    # the least p-adic order, normalize, then discard the cleared row/col.
    a=[r[:] for r in a]
    q=p**e
    length=0
    while a:
        unit,i,j=min((gcd(x,q),i,j) for i,row in enumerate(a) for j,x in enumerate(row))
        if unit==q:
            break
        length+=e
        v=unit
        while v>1:
            v//=p
            length-=1
        row=a.pop(i)
        scale=pow(row[j]//unit,-1,q)
        row=[x*scale%q for x in row]
        for r in a:
            factor=r[j]//unit
            r[:]=[(x-factor*y)%q for x,y in zip(r,row)]
            r.pop(j)
    return length

def matrix_checks():
    # Independent smallest module with ratio >1. Length 1 is impossible:
    # automorphisms of a simple module over a commutative ring commute.
    p=2
    x=[[0,1],[1,0]]
    u=[[1,1],[0,1]]
    y=matmul(matmul(u,x,p),u,p)
    assert image_length(sub(matmul(y,y,p),x,p),p,1)==1
    assert image_length(sub(matmul(x,y,p),matmul(y,x,p),p),p,1)==2
    print('minimal length 2 over F2: defect 1, W1 rank 2')
    print('Cauchy cases (p,e): tested dimensions, (defect length, W1 length) at largest n')
    for p,e,ns in ((7,2,[2]),(101,3,[2,4,6,8]),(1009,2,[2,4,6,8,10,12,16,20]),
                   (1000003,1,[2,4,6,8,10,12,16,20,24,28,32,40,48,64])):
        q=p**e
        for n in ns:
            m=n//2
            vals=([2,3] if p==7 else
                  [v%q for i in range(m) for v in (m+3+i,-(m+3+i)+pow(2,-1,q))])
            assert all(gcd(v,p)==1 for v in vals)
            x=diag(vals)
            u=[[pow(a**3-b**2,-1,q) for b in vals] for a in vals]
            ui=inverse_matrix(u,p,e)
            assert matmul(u,ui,q)==diag([1]*n)
            y=matmul(matmul(u,x,q),ui,q)
            r=image_length(sub(matmul(y,y,q),diag([v**3%q for v in vals]),q),p,e)
            w=image_length(sub(matmul(y,x,q),matmul(x,y,q),q),p,e)
            assert (r,w)==(e,e*n)
        print((p,e),ns,(r,w))

def order(a,n):
    x=1%n
    for j in range(1,n+1):
        x=x*a%n
        if x==1%n:
            return j
    raise AssertionError('element is not a unit')

def finite_extension_checks():
    count=0
    largest=0
    for m in range(1,101):
        if gcd(m,6)>1:
            continue
        d=3*pow(2,-1,m)%m
        r=order(2,m)
        for t in range(order(d,m),101,order(d,m)):
            def op(g,h):
                i,j,k=g
                a,b,c=h
                return ((i+pow(2,j,m)*pow(d,k,m)*a)%m,(j+b)%r,(k+c)%t)
            x=(1%m,0,0)
            u=(0,0,1%t)
            a=(0,1%r,0)
            b=op(u,a)
            assert op(a,x)==op(op(x,x),a)
            assert op(b,x)==op(op(op(x,x),x),b)
            assert op(a,b)==op(b,a) and op(u,a)==b
            # Check right multiplication by each F generator on the copy of F.
            for k in range(t):
                dk=pow(d,k,m)
                for i in range(m):
                    h=(i,0,k)
                    assert op(h,x)==((i+dk)%m,0,k)
                    assert op(h,u)==(i,0,(k+1)%t)
            count+=1
            largest=max(largest,m*r*t)
    print('finite extension (a): m,t <= 100, valid pairs and largest H order',count,largest)

def aut_table(p,exponents):
    mods=[p**e for e in exponents]
    points=list(product(*(range(q) for q in mods)))
    index={v:i for i,v in enumerate(points)}
    choices=[[v for v in points if all((m*x)%q==0 for x,q in zip(v,mods))] for m in mods]
    group=[]
    ell=[]
    for columns in product(*choices):
        rows=list(zip(*columns))
        f=tuple(index[tuple(sum(x*y for x,y in zip(r,v))%q for r,q in zip(rows,mods))] for v in points)
        if len(set(f))<len(points):
            continue
        group.append(f)
        diffs={tuple((a-b)%q for a,b,q in zip(points[f[i]],v,mods)) for i,v in enumerate(points)}
        ell.append(next(i for i in range(sum(exponents)+1) if p**i==len(diffs)))
    idx={g:i for i,g in enumerate(group)}
    mm=[[idx[mul(g,h)] for h in group] for g in group]
    ii=[idx[inv(g)] for g in group]
    return mm,ii,ell

def finite_module_checks():
    # Exhaustive triples, including nonfree, nonsemisimple modules.
    print('Q checks (p, exponents): |Aut|, triples, exact, peak W_i/delta for i=1..3')
    for p,exp in ((2,(1,1)),(3,(1,1)),(2,(2,1)),(2,(2,2)),(3,(2,1))):
        mm,ii,ell=aut_table(p,exp)
        ix=range(len(mm))
        def conj_idx(g,h):
            return mm[mm[g][h]][ii[g]]
        def distance(a,b):
            return ell[mm[a][ii[b]]]
        def comm_length(g,h):
            return distance(conj_idx(g,h),h)
        gamma=[[comm_length(a,b) for b in ix] for a in ix]
        maxratio=[Fraction(0) for _ in range(3)]
        exact=0
        for x in ix:
            x2=mm[x][x]
            x3=mm[x2][x]
            alpha=[distance(conj_idx(a,x),x2) for a in ix]
            beta=[distance(conj_idx(b,x),x3) for b in ix]
            ww=[]
            for d in ix:
                y=x
                lens=[]
                for _ in range(3):
                    y=conj_idx(d,y)
                    lens.append(gamma[y][x])
                ww.append(lens)
            for a in ix:
                al=alpha[a]
                ai=ii[a]
                ga=gamma[a]
                for b in ix:
                    be=beta[b]
                    g=ga[b]
                    z=al+be+g
                    vals=ww[mm[b][ai]]
                    assert vals[0]<=2*al+2*be+4*g
                    assert vals[1]<=6*al+8*be+12*g
                    assert vals[2]<=14*al+26*be+24*g
                    if z==0:
                        exact+=1
                        assert not any(vals)
                    elif any(vals):
                        for i,v in enumerate(vals):
                            if v*maxratio[i].denominator>z*maxratio[i].numerator:
                                maxratio[i]=Fraction(v,z)
        print((p,exp),len(ix),len(ix)**3,exact,tuple(map(str,maxratio)))

def main():
    if not __debug__:
        raise RuntimeError('Run without -O to keep checks enabled')
    word_checks()
    permutation_checks()
    residual_checks()
    matrix_checks()
    finite_extension_checks()
    finite_module_checks()
    print('PASS')

if __name__=='__main__':
    main()
```

```text
minimal |w|: counts of affine-zero, Britton-nontrivial, lengths 1..8 [0, 0, 0, 0, 0, 0, 0, 16]
permutation n: P defect, W1, Q defects (alpha,beta,gamma)
8 1 6 (1, 0, 4)
14 1 10 (1, 0, 8)
44 1 30 (1, 0, 28)
188 1 126 (1, 0, 124)
764 1 510 (1, 0, 508)
3068 1 2046 (1, 0, 2044)
12284 1 8190 (1, 0, 8188)
added-relator l: n, R rank, sum added ranks, W_(l+1) rank, rigorous lower bound
0 12284 1 0 8190 8190
1 12284 2 4 8188 8184
2 12284 4 20 8198 8170
3 12284 8 96 8206 8120
4 12284 16 352 8280 7970
5 12284 32 1288 8410 7504
6 12284 64 4244 8998 6090
minimal length 2 over F2: defect 1, W1 rank 2
Cauchy cases (p,e): tested dimensions, (defect length, W1 length) at largest n
(7, 2) [2] (2, 4)
(101, 3) [2, 4, 6, 8] (3, 24)
(1009, 2) [2, 4, 6, 8, 10, 12, 16, 20] (2, 40)
(1000003, 1) [2, 4, 6, 8, 10, 12, 16, 20, 24, 28, 32, 40, 48, 64] (1, 64)
finite extension (a): m,t <= 100, valid pairs and largest H order 426 558092
Q checks (p, exponents): |Aut|, triples, exact, peak W_i/delta for i=1..3
(2, (1, 1)) 6 216 18 ('2', '2', '2')
(3, (1, 1)) 48 110592 384 ('2', '2', '2')
(2, (2, 1)) 8 512 40 ('0', '0', '0')
(2, (2, 2)) 96 884736 1344 ('2', '2', '2')
(3, (2, 1)) 108 1259712 2160 ('2', '2', '2')
PASS
```

</details>

<details>
<summary>第2回の厳密性査読での再計測（Python 3、標準ライブラリ）</summary>

[有限計算で支持された予想] 列消去、分数上のブロック行列、双対数上の全可逆三つ組、形式逆の延長、三組の端点、指数2の拡大を検算した。この拡大では追加の位数2の元が $x$ を逆にし $u$ を固定する。末尾は巡回を逆転する $t$ と端点の検査。

```python
from itertools import product
from fractions import Fraction
from math import prod

# Column elimination over F2, including permutation differences.
def rank(cols):
    piv = {}
    for x in cols:
        while x and (k := x.bit_length()) in piv:
            x ^= piv[k]
        if x:
            piv[k] = x
    return len(piv)

def perm_test(n, d):
    def u(j):
        i = j//2 + (j%2)*(n//2)
        c, r = divmod(i, n//3)
        return 3*((r+(c==0))%(n//3)) + c
    def dist(f,g):
        return rank((1 << f(j)) ^ (1 << g(j)) for j in range(n))
    h = 2**d
    defect = dist(lambda j:u((j+2*h)%n),lambda j:(u(j)+3*h)%n)
    y = [(j+h)%n for j in range(n)]
    obs = []
    for i in range(d+1):
        z = [0]*n
        for j in range(n):
            z[u(j)] = u(y[j])
        y = z
        obs.append(dist(lambda j:y[(j+h)%n],lambda j:(y[j]+h)%n))
    return defect,obs
for n in (12,42,240,2400):
    print('F2 columns',n,[perm_test(n,d) for d in (0,1,2,3)])

# At t=1/2, take x_i=2 lambda_i. Clear Cauchy denominators by row.
# det[[U, XU],[UX,XUX]] = det(U)^2 det([X,UXU^-1]_add).
def nonsing(mat):
    a = [r[:] for r in mat]
    old = 1
    while a:
        k = next((j for j,r in enumerate(a) if r[0]),None)
        if k is None:
            return False
        row = a.pop(k)
        a = [[(row[0]*x-r[0]*y)//old for x,y in zip(r[1:],row[1:])] for r in a]
        old = row[0]
    return True
for m in range(1,8):
    x = [v for i in range(m+3,2*m+3) for v in (2*i,1-2*i)]
    u = []
    for v in x:
        den = [v**3-2*w**2 for w in x]
        z = prod(den)
        assert z
        u.append([z//a for a in den])
    assert nonsing(u)
    assert nonsing([[a*w**j for a,w in zip(row,x)] +
                    [v*a*w**j for a,w in zip(row,x)] for j in (0,1) for v,row in zip(x,u)])
print('Cauchy Q, t=1/2, defect 1 and full output rank',list(range(2,15,2)))

# Aut of (F2[eps]/eps^2)^2 as binary matrices commuting with eps.
# Multiplication by eps takes coordinates 0,1 to 2,3.
G = [(i,j,4*(i%4),4*(j%4)) for i,j in product(range(16),repeat=2)
     if rank((i,j,4*(i%4),4*(j%4)))==4]
I = (1,2,4,8)
def mul(a,b):
    return tuple(a[0]*(v&1)^a[1]*((v>>1)&1)^a[2]*((v>>2)&1)^a[3]*(v>>3) for v in b)
def dist(a,b):
    return rank(x^y for x,y in zip(a,b))
op = {(a,b):mul(a,b) for a in G for b in G}
inv = {a:b for a,b in op if op[a,b]==I}
com = {(a,b):dist(op[a,b],op[b,a]) for a,b in op}
def conj(a,b):
    return op[op[a,b],inv[a]]
peak = [Fraction(0)]*3
exact = 0
for x in G:
    x2 = op[x,x]
    x3 = op[x2,x]
    alpha = {a:dist(op[a,x],op[x2,a]) for a in G}
    beta = {b:dist(op[b,x],op[x3,b]) for b in G}
    out = {}
    for d in G:
        y = x
        out[d] = []
        for i in (1,2,3):
            y = conj(d,y)
            out[d].append(com[x,y])
    for a,b in op:
        h,k,l = alpha[a],beta[b],com[a,b]
        z = h+k+l
        exact += z==0
        for i,v in enumerate(out[op[b,inv[a]]],1):
            assert v <= 2*(2**i-1)*h+(3**i-1)*k+2*i*(i+1)*l
            if z and v*peak[i-1].denominator > z*peak[i-1].numerator:
                peak[i-1] = Fraction(v,z)
print('dual F2, triples, exact, max ratios',len(G)**3,exact,list(map(str,peak)))

# Direct extension check in (6), all matrix pairs over F3.
pts = list(product(range(3),repeat=2))
maps = [tuple(((a*i+b*j)%3,(c*i+d*j)%3) for i,j in pts)
        for a,b,c,d in product(range(3),repeat=4)]
gl = [t for t in maps if len(set(t))==9]
for x,y in product(maps,repeat=2):
    fixed = [i for i in range(9) if y[pts.index(x[i])]==pts[i]]
    t = next(t for t in gl if all(t[i]==x[i] for i in fixed))
    assert all(y[pts.index(t[i])]==pts[i] for i in fixed)
print('F3 inverse pairs',len(maps)**2)

# (7) Verify the integer matrix, including 3-cycles.
for n in range(2,18):
    f = [[i*i-2*j+1 for j in range(n)] for i in range(n)]
    total = [[0]*n for _ in range(n)]
    h = n//2
    for r in range(3):
        for j in range(min(h,n-r*h)):
            for k in range(min(h,n-r*h)):
                val = int((2*k+1)%n==2*j+1)-int(2*k==2*j+1)
                for i in range(n):
                    total[i][r*h+k] += f[i][r*h+j]*val
    assert total==f
print('integer endpoints, n = 2..17, PASS')

# Induce to BS(2,3) semidirect C2. The involution sends x to x^-1, u to u.
for n in (12,42,240,2400):
    pts = list(range(2*n))
    def u(j):
        b,k = divmod(j,n)
        i = k//2+(k%2)*(n//2)
        c,r = divmod(i,n//3)
        return b*n+3*((r+(c==0))%(n//3))+c
    def x(j):
        b,k = divmod(j,n)
        return b*n+(k+1-2*b)%n
    def z(j):
        return (j+n)%(2*n)
    y = {u(j):u(x(j)) for j in pts}
    def rnk(f,g):
        return rank((1<<f(j))^(1<<g(j)) for j in pts)
    errs = (rnk(lambda j:u(x(x(j))),lambda j:x(x(x(u(j))))),
            rnk(lambda j:z(z(j)),lambda j:j),
            rnk(lambda j:z(x(z(x(j)))),lambda j:j),
            rnk(lambda j:z(u(j)),lambda j:u(z(j))))
    val = rnk(lambda j:x(y[j]),lambda j:y[x(j)])
    assert errs==(6,0,0,0) and val==2*n-4
    print('index 2',2*n,errs,val)
    # On the first coset use v=xy(yx)^-1 and reverse each cycle.
    v = {y[x(j)]:x(y[j]) for j in range(n)}
    vi = {b:a for a,b in v.items()}
    t = {}
    for i in range(n):
        j = k = i
        while j not in t:
            t[j] = k
            j,k = v[j],vi[k]
    w = [v[t[vi[t[i]]]] for i in range(n)]
    assert w==[v[v[i]] for i in range(n)]
    # Greedy matching in forward orbit order, avoiding loops.
    seen,used = set(),set()
    for j in range(n):
        while j not in seen:
            seen.add(j)
            if j!=w[j] and j not in used and w[j] not in used:
                used.update((j,w[j]))
            j = w[j]
    assert 3*len(used)//2>=n
    print('without G, n, disjoint edges',n,len(used)//2)
```

```text
F2 columns 12 [(3, [10]), (6, [6, 8]), (8, [10, 10, 8]), (8, [10, 10, 8, 8])]
F2 columns 42 [(3, [40]), (6, [6, 38]), (12, [10, 16, 38]), (22, [22, 32, 36, 38])]
F2 columns 240 [(3, [238]), (6, [6, 238]), (12, [10, 16, 238]), (24, [22, 34, 56, 236])]
F2 columns 2400 [(3, [2398]), (6, [6, 2398]), (12, [10, 16, 2398]), (24, [22, 34, 56, 2396])]
Cauchy Q, t=1/2, defect 1 and full output rank [2, 4, 6, 8, 10, 12, 14]
dual F2, triples, exact, max ratios 884736 1344 ['2', '2', '2']
F3 inverse pairs 6561
integer endpoints, n = 2..17, PASS
index 2 24 (6, 0, 0, 0) 20
without G, n, disjoint edges 12 5
index 2 84 (6, 0, 0, 0) 80
without G, n, disjoint edges 42 20
index 2 480 (6, 0, 0, 0) 476
without G, n, disjoint edges 240 120
index 2 4800 (6, 0, 0, 0) 4796
without G, n, disjoint edges 2400 1200
```

</details>
