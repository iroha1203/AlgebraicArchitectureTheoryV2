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
