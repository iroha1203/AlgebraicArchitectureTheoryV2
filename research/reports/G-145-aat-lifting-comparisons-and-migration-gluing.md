# G-145　変更の持ち上げをどれだけ測れば、移行先との比較まで復元できるか

[GOAL](../goals/G-145-aat-lifting-comparisons-and-migration-gluing.md) ・
[n1040 第6問と第8問](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) ・
[比較の持ち上げ（n1038）](../../docs/note/n1038_irreversible_translation_and_multiary_partial_quotients.md) ・
[移行経路の貼り合わせ（n1039）](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md)

> 同じ名前変更を左右で別々に実装する。**何通り変更を戻せるかを、その積まで指定して測る。**
> 測った表を正規化すると、抽象仕様に必要な実装の最小規模が残る。
> 左右の表を掛けて足すと、引き渡し後の自己同型群を測った値になる。

$G'$ は交換子群、$Z(G)$ は中心、$q(G)=|G/Z(G)|$。
$C_d=\mathbb Z/d$、$\mathbf F_p=C_p$ と書く。有限群の直積には $\times$、同じ群への二射のファイバー積には $\times_P$ を使う。
証拠の表示は各見出し直後から次の表示まで、その下の主張・証明・適用例を含む。
紙上の結果と計算の照合を扱う。Lean の形式化状況は変更しない。

<a id="inputs"></a>

## 1　何を先に決めるか

[反証済み no-go] **局所の成功から全体の成功は出ない。**

| 舞台 | 先に固定するものと選び直せるもの | 同じ観測を返す二例 | 既知の到達点と残る問い |
| --- | --- | --- | --- |
| A　抽象仕様 | 開発者が可視変更とその積を指定する。実装者は各変更の代表を一度だけ選び、全合流に共用する | n1038 §7 の $Q_8$ の二例はどちらも変更を単独で8通り戻せ、核の可換化後は同じ。合成を保つ切断は4本と0本 | [第9章](../../docs/aat/algebraic_geometric_theory/part_3/chapter_9_quotients_symmetry_and_lifts.md) 問題9.18。非可換核での存在・全切断・再同定と、表示を替えたときの輸送 |
| B　比較まで含めた移行 | 左右は相手を知らずに候補と試験を用意する。接続後に費用最小の案を全て選び、同点間の比較の合成も戻す | n1039 N12 と、そこで照合を常に不一致にした表。価格、ピーク、類数、群の位数が同じでも、前者には接頭辞の一致、後者には左だけの情報が残る | N15 の正則な長方形分割。§18.11 の一箇所ずつの反復で全体の無限階数を見つけられるか |
| C　資源と退路 | 運用者は容量と復旧規則を先に決める。復旧の手順は到達状態を見て選べる。既に確保した枠は返すまで他で使えない | n1039 D2 の三部品で各隣接対の必要ピークはどちらの順でも1。処理から替えると全体は2、入口から順なら1 | 一資源の D5 は解決済み。再生資源の返却時点と、各時点からの退路の保存がさらに必要 |

A の二項操作でも、$A$ の代表を $0,1$ から選ぶとき、$(A,B)$ が $0$ を、$(B,A)$ が $1$ を強制する。
n1038 冒頭の二行目を $0$ に替えれば同じ商で切断ができる。比較を一つずつ新しく選べる試験はここで情報を失う。
同じ理由で、n1039 Q13、W31 の最適値や固定代表の自己同型だけからは、別の代表に運ぶ射まで決まらない。

[開予想] **本稿で測る変化。** Atom に、可視名、内部の対応、各時点の資源、許した変更を記録する。
Law は積・可換な正方形・同期・資源の確保と返却を指定する。実現はこれらを満たす全体の割当である。
変更を忘れる抽象化を有限群の準同型で書くのは、比較可能な一つの実現の自己同型に制限したときである。
一方向の移行、候補の選択、合流で別の案へ移ることは外側の経路とその groupoid に残す。
特に、復旧の可否を群の逆元で代用しない。

<a id="response"></a>

## 2　同じ表で実装と移行を測る

[紙上証明済み・査読通過] **持ち上げの分布。** 有限群準同型 $s:D\to P$ を一つの実現とする。$D$ は比較を含む詳細な変更、$P$ は共有する可視変更である。
全射を必要とする箇所では明記する。試験 $u:H\to P$ は、一緒に実装しなければならない変更と積を指定する。
任意の有限群 $H$ に対して

$$
 L_D(H,u)=\#\{v:H\to D\mid v\text{ は準同型},\ sv=u\},\qquad
 \pi_D^H(u)=\frac{L_D(H,u)}{|\operatorname{Hom}(H,D)|}.
 \tag{1}
$$

添字 $D$ に $s$ を含める。分母は自明射があるので正である。
$u=\mathrm{id}_P$ の成分が正であることは、合成を保つ切断があることに等しい。
相手 $t:E\to P$ が届いたときは

$$
 \frac{|\operatorname{Hom}(H,D\times_P E)|}
 {|\operatorname{Hom}(H,D)|\,|\operatorname{Hom}(H,E)|}
   =\sum_{u:H\to P}\pi_D^H(u)\pi_E^H(u).
 \tag{2}
$$

左の一射を両射影で読めば右の同じ $u$ での一対となる。自己同型群の**積**を使って、試験が成功する確率と移行の比較を同じ数にした。
正規化で消える片固有の大きさを別に残す必要がある。

### 2.1　分布を変えずに取り去れる部分

$D=D_0\times U$ で $s(U)=1$ となる直積因子 $U$ を取り去る。これ以上取り去れない $P$ 上の群を $D^\circ$ と書く。
核全体を商にする操作と異なり、$D_0$ と可換で独立な部分しか取り去らない。
n1039 §18.1 の記号 $[D]$ は群の同型類、積は直積である。有限群の Krull–Remak–Schmidt 定理により、有限群の同型類のモノイド環は
直既約な非自明群に一変数ずつ置いた有理係数多項式環である。以下でその分数体を使う。

**命題1（実現の最小化と相手による観測）。** 同じ $P$ への二射 $D,E$ について次は同値である。

1. 全ての有限 $H$ で $\pi_D^H=\pi_E^H$。
2. 全ての相手 $Y\to P$ で $[D\times_P Y]/[D]=[E\times_P Y]/[E]$。
3. $(D\times E,s\,\mathrm{pr}_D)$ と $(D\times E,t\,\mathrm{pr}_E)$ は $P$ 上で同型。
4. $D^\circ\simeq E^\circ$ が $P$ 上で成り立つ。

2 の相手は $D,E$ の二つだけでよい。1 でも $|H|\le |D||E|$ までで足りる。
従って全射の分布を保存する最小核位数は

$$
                  \kappa(s)=|D^\circ|/|P|.                    \tag{3}
$$

**証明。** 2 の二試験で分母を払って、同型な群への準同型数を取る。(2) により分布の差は二つの分布それぞれと直交する。
差のノルムが零だから1が出る。1 の分母を払った等式は3の両群への $P$ 上の準同型数の一致である。
射をその核 $N\triangleleft H$ で分ける。$N\le\ker u$ であり、$N\ne1$ の寄与は小さい $H/N$ からの単射数で決まる。
位数で帰納すると単射数も等しい。片方自身を試験にして同じ位数への単射を得る。これで3である。

$P$ 上の同型 $A\times U\simeq B\times V$ があり、$A,B$ はともにこれ以上除けず、$U,V$ は可視像が自明とする。
包含と射影で $a:A\to B,b:B\to A$ を得る。$ba$ は $A$ の共役と可換する自己準同型である。
実際、各直積射影は同じ全体群の中で共役と可換し、その合成を $A$ に制限すればよい。
この性質を持つ自己準同型を以下で正規と呼ぶ。有限群上の正規自己準同型 $f$ では、十分大きい冪で
$\ker f^n$ と $\operatorname{im} f^n$ が安定し、交わりは自明で、両者が正規なので直積となる（Fitting 分解）。
$ba$ は可視像を保つため、この核を取り去れる。従って核は自明。$ab$ も同様で $a$ は同型となる。
3 に適用して4を得る。この議論は $D^\circ$ の選び方によらないことも示す。4から2は $U,V$ を両辺で約すだけである。□

ここには探索の循環がない。積表から相補な正規部分群を探す方法と、外部の試験で最小値を強制する方法は独立している。
$P$ の表示を変える同型で印を移しても (3) は同じである。中間の引き渡しを何段足しても、合成後の (1) を全て保てば (3) より小さな核を持つ全体実現にはならない。
測っているのは**合成後に共存する比較の核**である。n1038 §61.1 の各型の最大核 $\max_i|J_i|$ は別の最小化であり、(3) をそのまま $F_\infty$ の下界には使えない。

### 2.2　問題9.18 に戻す。切断とその間の射

[第9章 §§9.4–9.7](../../docs/aat/algebraic_geometric_theory/part_3/chapter_9_quotients_symmetry_and_lifts.md) の可逆 protocol で、可視部分群を $P$ とする。
定理9.12 の根での方程式で各持ち上げを求め、積 (9.12) を使い $D=\pi^{-1}(P)$ を取る。
像が $P$ を覆わなければ切断はない。覆えば、$K=\ker s$ による共役を射とする持ち上げの groupoid は

$$
 \operatorname{Lift}_D(u)//K
 \simeq
 \bigl(\operatorname{Lift}_{D^\circ}(u)//\ker s^\circ\bigr)
 \times\bigl(\operatorname{Hom}(H,U)//U\bigr).
 \tag{4}
$$

ここで $\operatorname{Lift}$ は (1) の集合である。対象と矢の両方で直積分解し、共役と積を成分ごとに読むと得られる。
(1) が同じなら可否と最小核は共通である。全比較を戻すには $[D]$ も保存する。すると $[U]=[D]/[D^\circ]$ が決まる。
具体名で戻すには元の分解同型も保持する。例えば $D=P$ と $P\times C_2$ は全分布が等しく、切断の自己同型群が違う。

**原始入力からの構成。** 非可換核でも $H$ の生成元の像を $s^\circ$ の各ファイバーから取り、関係語を単位元にする。
全ての組を保持し、二組の像を同時に移す全ての核元を射とする。一つの移動 $b$ があれば、その全体は $b$ と出発側の像の中心化群との積になる。
$U$ 側は同じ処理を一度だけ独立に行う。これで (4) の恒等、逆、合成が戻る。
さらに $H$ の全ての $u$ に対して**実装の同じ部分**を共用でき、有限な他実装と二試験で比較できる。
単に切断方程式の解を一つ列挙する場合には、この最小性や共用範囲は得られない。

**自然性。** 生成元・関係語の追加消去は、その表示する群上の準同型の制限と復元で処理する。
試験の変更 $H'\to H$ は前合成、$P$ 上の実装の同型は後合成、核元はその同型で移す。
例えば辺 $e$ の途中に頂点を置き $T_e=T_{2,e}T_{1,e}$ とする。可視群の作用ごとに辺を細分し、新頂点と新辺は元の辺に従って動かす。
旧持ち上げ $a$ から途中の値は $T_{1,ge}a_{\mathrm{src}(e)}T_{1,e}^{-1}$ に強制され、後半の式は旧辺の式となる。
制限と延長は逆で積も保つ。従って核と再同定を含め、細分を繰り返しても輸送は合成する。
分解を選び直す場合は一度 $D$ へ戻してから移す。個々の直積因子を自然に選べるとは仮定しない。

この主張が扱うのは、固定した表示を越えて**どの有限の可視変更群から引き戻しても**同じ実装で応答できるかという問題9.18 の部分である。
グラフに新しい可視対称性を導入する任意の表示変更では新しい射影を作り直す必要がある。
n1038 §26 の作用の制限、§58 の固定可視群に対する逆実現判定、§60.95 の自由な逆実現の決定不能性と区別する。

### 2.3　単独の仕様から合流図式へ

有限圏 $T$ 上の有限群の図式と自然変換に替えても命題1は成り立つ。
試験も図式 $H$ と自然変換 $u:H\to P$ に替える。核を部分図式として分け、
$\prod_{i\in T}|H_i|$ で帰納すれば単射の議論がそのまま使える。同型になる単射は各点で全単射である。
Fitting 分解では有限個の点で共通に十分大きい冪を取る。像と核は部分図式となり、自然な直積分解を得る。
従って最小実現が全点で同時に最小になる。図式版の2では $[\,]$ も図式の同型類とし、
分数の等号は交差して掛けた後の同型と読む。分母の消去を仮定する必要がない。

この拡張では、点別に最小化してから射を探す方法との差が現れる。
二本の射 $0\to1$ を持つ圏上で $D=(C_2^2\rightrightarrows C_2)$ の二射を $y$ と $x+y$、
$P=(C_2\rightrightarrows1)$、可視像を $x$ と自明射に取る。
点別なら核を全て除ける。図式では $0$ に残すべき部分が $x=1$ を含むため、$1$ で少なくとも一射の像が非零。
従って $1$ の群全体を残す。取り去れる $0$ の部分は両射の核の交わりに入るので自明。
両方で核位数2が必要となる。各射単独で切断があり、二射を同時に課すと $H=P,u=\mathrm{id}$ で切断が存在しない。

<a id="interval"></a>

## 3　左右のどの変更が出会うか

[開予想] **同じ継ぎ目を二方向から測る。** $s:D\twoheadrightarrow C_p$ とする。$r_j:C_{p^j}\to C_p$ は剰余とし、

$$
 a(D)=\max\{j\ge1\mid s=r_j l,\ l:D\to C_{p^j}\},\qquad
 b(D)=\min\{j\ge1\mid s(z)=1,\ z\in Z(D),\ z^{p^j}=1\}
 \tag{5}
$$

と置く。該当する中心元がなければ $b=\infty$。$a$ は可換化 $D_{\rm ab}$ の中で1へ行く元の最小 $p$ 冪位数の指数に等しい。
実際、可換化を巡回群に分け、$s$ が読んでいる $p$ 成分の最小の長さを取ればよい。その成分で1へ行く生成元を選び、他の生成元からその倍数を引くと $s$ はその一成分の剰余になる。
従って $a\le b$。$a=b$ なら $D$ の巡回群への持ち上げを中心元が分裂させ、$C_{p^a}$ だけを残せる。

$W_j(H)=\operatorname{im}(\operatorname{Hom}(H,C_{p^j})\to\operatorname{Hom}(H,C_p))$、$W_\infty=0$ とする。
(1) の台は $W_a$ に含まれ、$W_b$ の平行移動で分布が変わらない。後者は中心元への準同型を掛けて全単射を作ればよい。
そこで左右で

$$
 h=\max(a(X),a(Y)),\qquad k=\min(b(X),b(Y))
$$

を取る。$h<k$ では $W_h$ に制限して正規化し、$W_k$ の剰余類ごとに平均する。
この操作を**実装の群そのもの**に施すと

$$
 T_{h,k}D=(D\times_{C_p}C_{p^h})\times C_{p^k},\qquad
 (d,c,e)\longmapsto s(d)+r_k(e),\qquad D_*=(T_{h,k}D)^\circ .
 \tag{6}
$$

$k=\infty$ の最終因子は常に自明群として省く。実際、$c$ の持ち上げ数は零でない限り一定で、最後の独立な $e$ は一様分布を足す。
$W_h/W_k$ は相手の条件を加味して初めて必要になる比較を表す。$D_*$ にも $a=h,b=k$ が成り立つ。
以下の証明で、(6) が相手に見せる成分を分離しきることを示す。

### 3.1　判別入力

[反証済み no-go] H1・H2・H3 は広い方向を表す。表ではそのうち
[検算前に固定した三つの命題](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8594#issuecomment-8182773470)
に限って勝敗をつける。いずれも、処理後に $\,^\circ$ を取り、両側の位数が非有界なら無限階数、それ以外は有限と予測した。

$H_n$ は n1039 N16 の $n\ge2$ 座標の鎖とする。$a\in\mathbf F_p^n,c\in\mathbf F_p^{n-1}$ に対して
$(a,c)(b,d)=(a+b,(c_i+d_i+a_i b_{i+1})_i)$ とし、端の一座標を公開する。
$D_{j,n}=H_n\times_{C_p} C_{p^j}$ とする。$\oplus$ は直積からの二つの標識の和を表す。
$B_m$ は $H_m$ の末端の交換子 $z$ と $D_{2,2}$ の $(1,p)$ を同一視した中心積とし、後者の標識を使う。
$m,n$ を独立に動かす。

| 入力 $(X,Y)$ | H1　引き戻しのみ | H3　中心の和のみ | H2　両方 | 実際 |
| --- | --- | --- | --- | --- |
| $D_{3,m}\oplus H_2,\ H_n\oplus C_{p^3}$ | 無限 | 有限 | 有限 | 階数1 |
| $B_m,\ D_{2,n}$ | 有限 | 無限 | 有限 | 階数1 |
| $D_{3,m}\oplus H_2,\ H_n\oplus C_{p^4}$ | 無限 | 無限 | 無限 | 無限 |

**第一行。** 左の巡回座標を右の巡回座標から引くと、$D_{3,m}$ を独立に外せる。
$H_2$ が固定なので直積の同型で階数1が出る。これは n1039 N18 の引き算を別の桁で試したものである。
**第二行。** 右の $C_{p^2}$ 座標を $t$ とする。$B_m$ の代表を $(g,(q,c))$ と書くと $c=t+p d$。
$(g z^d,q,t)$ に取り直せば、代表によらず積を保つ。従って $H_m$ が独立に外れ、残りは右だけで決まる。
$B_m$ は $H_m$ の最後の一段で同じ中心積を取って作れる。前の段への射はその交換子で零だからである。
どちらも任意長の正則な片で実現できる。

**見落とす成分。** $H_m$ の中心商の隣接二座標への射影は、互いに可換な二部分群で全体を生成すれば一方が全平面、他方が零になる。
直線と直交するのは同じ直線だけだからである。隣の平面とは座標が共通なので鎖の全座標が一方に入る。
$D_{j,m}$ でも同じで、中心は交換子と端の持ち上げの $p$ 乗で生成される。従って中心に入る直積因子は自分の $p$ 乗で生成され、自明である。
$B_m$ では二本の鎖の非中心部分を分ければ、後者の指定生成元の持ち上げの $p$ 乗が前者の交換子 $z$ と重なる。
付け足せる中心元は $p$ 乗で消える。これは直積に反し、中心も交換子で尽くされるため $B_m$ は直既約である。
第一行では両側の鎖が単独では標識から外れず、第二行では両側の中心の像が零である。これがそれぞれ一方向の説明の反例になる。

**第三行。** $h=1,k=4$。$D_{3,m}$ の端の生成元は位数 $p^3$、$H_n$ の端は位数 $p$。付け足した巡回群の元でこれらの標識を打ち消すには位数 $p^4$ が要る。
従って (6) の後も両鎖とも外れない。厳密には、標識が零の直積因子に鎖の中心商が入るなら、その因子への射影を端の生成元に施す。
他の鎖の射影は中心に入り、巡回座標の剰余も零になるため標識は1のままで、矛盾する。ここでは各非可換鎖がどの直積分解でも一方に丸ごと載る上の議論を使った。
無限階数は次の定理による。

### 3.2　引き渡しで一つに結ばれる直既約因子

[紙上証明済み・査読通過] **定理2（素数位数の共有群）。** 左右でそれぞれ $(a,b)$ が一定な、指数に共通の上限がある有限群の非空な族を取る。
正則性も長さの上限も要らない。行列は $M(X,Y)=[X\times_{C_p}Y]$ とする。

- $h\ge k$ なら階数1。
- $h<k$ なら、無限階数であるための必要十分条件は、左右でそれぞれ $|D_*|$ が非有界なことである。
  さらに $X_*\times_{C_p}Y_*$ の非可換直既約因子はちょうど一つで、その中心商の位数は
  $q(X_*)q(Y_*)$（$k<\infty$）、または $q(X_*)q(Y_*)/p$（$k=\infty$）である。

**証明。** $a(X)\ge b(Y)$ なら $X$ の標識が $Z(Y)$ に持ち上がる。これを $Y$ から引けば $X\times\ker s_Y$ になる。
逆向きも同じである。$h\ge k$ で両方に当たらなければ、一方で $a=b$ だからその側は固定された巡回群と標識が零の直積因子に分かれる。

以下 $h<k$ とする。$X,Y$ のファイバー積の共通の射は、どちらかを使って $C_{p^h}$ に持ち上がる。
従って両側に (6) の引き戻しを加えると、全体には $C_{p^{h-1}}$ が二つ直積される。
$k<\infty$ なら一方の中心から位数 $p^k$ の元が1に写る。引き戻しでもこの元に巡回座標1を組み合わせられる。
最後の二つの巡回座標の差をこの中心元に移すと、さらに $C_{p^k}$ が二つ直積される。
この操作の前後で変化するのは行・列の非零因子だけである。(5) の $a=h$ は引き戻しの可換化で位数 $p^h$ の組を取ればよい。
実際、巡回群への全射のファイバー積では交換子群が両交換子群の直積となる。理由は次段落に記す。
$b=k$ も中心から従う。いずれの値も標識が零の因子を除く操作で変わらない。

**非可換因子の一意性。** ここから $X_*,Y_*$ を $A,B$ とし、$G=A\times_{C_p} B$ の共通の標識を $\sigma$ とする。
全射 $s_A$ について $[\ker s_A,A]=A'$ である。左辺で割ると中心と一元で生成されるからである。
$(x,1)$（$x\in\ker s_A$）と任意の $(a,b)\in G$ の交換子を取り、逆側でも取れば $G'=A'\times B'$。
従って可換化は可換化のファイバー積である。両側の $C_{p^h}$ の生成元を組にすると $a(G)=h$ が分かる。
$A,B$ は $a<b$ だから非可換である。

$e$ を $G$ の任意の直積射影（値を再び $G$ に入れる）とする。$\ker s_A\times1$ は $e$ で $B$ の中心に射影される。
実際 $\mathrm{pr}_B e(x,1)$ は $e(G)$ の $B$ 成分とは正規性から可換であり、補因子の $B$ 成分とも可換である。
逆側も同様である。従って
$$
              \sigma e\equiv \lambda_e\sigma\pmod {W_k(G)}
              \quad\text{となる一意な }\lambda_e\in\mathbf F_p
              \text{ がある。}                                      \tag{7}
$$
詳しくは、$A_{\rm ab}=A_0\times C_{p^h}$、$B_{\rm ab}=B_0\times C_{p^h}$ と (5) のように選ぶ。
$G_{\rm ab}$ は $A_0,B_0$、巡回座標の対角 $(1,1)$、差 $(p,0)$ の直積である。
$A_0$ 上では $e$ の $B$ 成分が $B$ の中心に入る。これは $A'$ を殺すので $A_0$ 上で定義され、そこから標識を読む写像は $C_{p^k}$ まで持ち上がる。
$B_0$ も同様。差の因子では位数が $p^{h-1}$ 以下なので標識は零となる。$k=\infty$ ならこれらは全て零である。
対角だけが残り、$h<k$ なのでその係数は一意である。

準同型の前合成は $W_k$ を保つ。直既約分解の各射影に (7) を使うと、冪等性から係数は0か1、相異なる二射影の合成から同時に1にはなれない。
全ての射影を掛け合わせると恒等なので、ちょうど一つが1になる。

**係数0の因子は可換。** $\lambda_e=0$ とし、$\sigma e$ を $w:G\to C_{p^k}$ に持ち上げる。$k=\infty$ では $w=0$ とする。
$\alpha=\mathrm{pr}_A e$ は $1\times B'$ を殺す。従って $\alpha,w$ は $A\times_{C_p} B_{\rm ab}$ を通り、
$B_{\rm ab}$ の上の巡回直因子に制限して $A\times_{C_p} C_{p^h}$ 上の写像 $\alpha_0,w_0$ を得る。
$T_{h,k}A$ 上で

$$
       (a,c,d)\longmapsto
       \bigl(\alpha_0(a,c),\, w_0(a,c)\bmod p^h,\,-w_0(a,c)\bigr)
       \tag{8}
$$

を取る。無限の場合の第二座標は零、第三座標は省く。これは積を保ち、標識が零で、共役と可換する。
最後の性質は、共役する元の $(a,c)$ を $G$ に持ち上げて $e$ の正規性を使い、余分な座標が可換であることによる。
また $e$ は $A'\times1$ を自身の中に送る。ここで (8) は $e$ のその制限と同じ冪等写像である。

一方 $T_{h,k}A$ は $A$ と標識が零の可換群との直積である。
$A$ の $h$ 段への持ち上げで引き戻しを分け、最後の標識は中心への持ち上げで消せるためである。
命題1より、標識が零の任意の直積因子は可換である。実際、補因子からさらに除ききると $A$ に戻り、交換子群の位数を全て使う。
よって (8) の安定像は可換で、ある冪は交換子群を殺す。冪等性から $e$ は $A'\times1$ で既に自明である。
$B$ 側も同じなので $e(G)$ は可換となる。これで非可換因子が一つと分かった。
$Z(G)=Z(A)\times_{C_p}Z(B)$ であることは両射影の全射性から従い、中心商の式が出る。

**位数から階数へ。** 指数と $q(D)$ が有界であれば、固定された有限群 $P$ 上の $D^\circ$ の位数も有界である。
中心剰余類の代表で生成した $J$ は $D=JZ(D)$ を満たし、$[J:J\cap Z(D)]$ は有界。
Schreier の補題で $J\cap Z(D)$ の生成元数が有界となり、指数から $|J|$ が有界になる。
$Z(D)$ を素数冪位数の巡回群に分け、同じ位数で、$J\cap Z(D)$ の全元からの射影が同じものは、座標を引き算して一つに集める。
残りで $P$ への像が同じ生成元も差を取る。有限種類を残し、他は標識が零の独立な中心直積因子になる。

従って片側の $|D_*|$ が有界なら標識付きの同型類が有限で、行または列の因子を外せば有限階数。
両側とも非有界なら $q(A),q(B)$ がそれぞれ狭義に増す列を選べる。
任意の正方部分で非可換直既約因子の中心商が最大になるのは右下だけである。
その因子の変数の係数は、右下の可換因子の単項式と、右下を除いた小行列式との積となる。帰納して全ての大きさで非零となる。□

<a id="automaton"></a>

## 4　中間群を固定せず、長さを決めずに最小核を読む

[紙上証明済み・査読通過] **定理3（有限表から作る列）。** 一文字は有限群 $E_i$ と、左右の有限群 $P_{i-1},P_i$ への二つの全射である。
二射の組の全射性は課さない。文字の種類は有限とする。隣接値を一致させた群
$$
 G=E_1\times_{P_1}\cdots\times_{P_{l-1}} E_l
$$
の右端への射を $s:G\to P_l$ とする。全ての位置への射影は全射である。外端の自明群、恒等射、逆からの読みも許す。
許可語は正則で、公開語から各位置の表を決める関数のグラフは同期して正則でよい。
列は任意長であり、$E_i$ の可解性、核の可換性、$P_i$ の素数位数を仮定しない。

1. 語から $|G^\circ|$ をちょうど受理実行数として返す有限オートマトンが構成できる。特に (3) の有界性が決まる。
2. 非有界なら、ある許可語列 $uv^i w$（$v\ne\epsilon,\ i\ge0$）で $\log|G^\circ|$ が少なくとも一次で増す。
3. n1039 §18.11 の候補Ⅱの逆向きが従う。継ぎ目が $C_p$ であれば、片内の共有群が他の有限群でもよい。

**狙い。** 一位置ずつの群を直積に分けても、接続後の直積分解にはならない。
全長での直積射影を、各位置での共役と積の条件から取り出す。
以後「正則」は、列に元や部分群からの値を一文字ずつ添えた関係についても用いる。
射影・補集合・同期積は有限オートマトンで計算できるので、添えた列への存在量化・全称量化が使える。
共通の指数の倍数を $N=\operatorname{lcm}_E\exp E$ と置く。

### 4.1　端への全射で、中心にしか届かない部分を縮める

**補題3a。** 左片 $L\twoheadrightarrow P$ の核を $K$ とし、$B(L)=L/[K,L]$ を取る。
これは $P$ の中心拡大で、$P$ 上
$$
               B(L)=B_0\times U
$$
と分けられる。$|B_0|$ は $N,|P|$ だけで有界、$U$ は核内の可換群である。
実際、単位を保つ集合切断の積のずれは高々 $|P|^2$ 個の核元である。
中心核を素数冪位数の巡回群に分け、同じ位数で全ずれの射影が同じ座標は、引き算して一つだけ残す。
切断と残した座標で $B_0$ を作ればよい。

一文字 $E$ を加え、新しい右端について $B$ を取ると
$$
          B(L\times_P E)= B(B(L)\times_P E).
          \tag{9}
$$
新しい核と全体の交換子には $[K,L]\times1$ が含まれる。これで割った後、新しい核の像は新しい核そのものである。
外した $U$ はその後も核内の独立な中心因子であり続ける。従って $B_0$ と、入力された元のそこへの像を、有限状態で更新できる。
分解と座標を有限表ごとに一つ固定する。逆側からも同じ手順が使える。

特に $g\in G'$ は正則である。捨てた座標で一度でも非零なら入らない。
全て零なら最後に残った群の交換子群に入るか調べる。各商で割った部分は全体の交換子群に入り、
直積因子として捨てた部分は交換子群への所属に零座標を要求するので、両方向とも正確である。

### 4.2　全長にわたる射影を持ち上げる

**補題3b。** 正規自己準同型 $f:G\to G$ の各位置での中心を法とする作用は、可能なもの全体が正則である。
$s f=1$ を同時に課しても、指定した有限本の $g\in G'$ で $f(g)$ の値を指定してもよい。

**局所の候補。** $G=L\times_P E\times_Q R$ と一位置 $E$ を切り出す。
$f_E=\mathrm{pr}_E f$ は $f_E(yxy^{-1})=y_E f_E(x)y_E^{-1}$ を満たす。
中央への射影の核は $f_E$ で $Z(E)$ に入る。実際、正規性を、核の元で他の元を共役する場合と、
他の元で核の元を共役する場合の両方に使うと、交換子はどちらの順でも自明に写る。
従って $f_E$ は $B(L)\times_P E\times_Q B(R)$ を通る。外した直積因子への制限は中心値なので
$$
 f_E=f_E^0\,\chi_E,\qquad
 f_E^0:B_0(L)\times_P E\times_Q B_0(R)\to E,\qquad
 \chi_E:G\to Z(E).
$$
$f_E^0$ は相対的な共役の式を満たす有限個の準同型から選ぶ。$\chi_E$ は任意の中心値準同型でよい。
この式から、$f_E$ は中心を法として $x_E$ だけで決まり、$Z(E)$ 上の入力も中心に送る。
後者は $x_E$ による共役が自明なら $f_E(x)$ も全ての $y_E$ と可換になることによる。
左右の $B_0$ への像は (9) の前向き・後ろ向き走査で読める。

**一斉に選べる補正。** 各位置の $f_i^0$ を文字に添え、隣接する出力の差を $d_i(x)=r_i f_i^0(x)(l_{i+1} f_{i+1}^0(x))^{-1}$ と置く。
ここで $r_i,l_i$ は右・左への射である。全 $x$ で $d_i(x)\in Z(P_i)$ が必要で、成立すれば $d_i$ は準同型である。
$s f=1$ を課すときは最後に $r_l f_l^0$ と単位を比べる。
中心座標の差を逆順に取る写像を
$\delta:\prod Z(E_i)\to\prod Z(P_i)$、$\delta(z)_i=l_{i+1}(z_{i+1})r_i(z_i)^{-1}$ とする。最後の指定では左の項を1とする。
各一段の全射性によりこれは定義できる。$A[m]$ は $m$ 乗で消える部分である。
全ての位置をつなぐ補正 $\delta\chi=d$ の存在は
$$
    \forall m\mid N,\ \forall x\in G,\qquad
    x^m\in G'\ \Longrightarrow\
       d(x)\in\delta\left(\prod_i Z(E_i)[m]\right)                 \tag{10}
$$
と同値である。必要性は可換化を通ることから従う。十分性は $G_{\rm ab}$ の各巡回直因子の生成元に対し、
その位数を $m$ として (10) で像を選んでから、一つの準同型に延ばせばよい。
ここが各 $x$ ごとの選択を一回の整合選択に戻せる理由である。
(9) と各文字の表から (10) は正則になる。$G'$ 上では $\chi$ が自明なので、指定した値の検査も $f_i^0$ だけで済む。□

### 4.3　全ての長さで、取り去った因子の大きさを復元する

$G=U\times D$、$s(U)=1$、$D=G^\circ$ となる分解を証明にだけ使う。
次の二つの部分群は、一つの分解を選ばずに正則に読める。
$$
\begin{aligned}
 U Z(G)&=\{g\mid \exists f\text{ 正規},\ sf=1,\ f(g)\equiv g\bmod Z(G)\},\\
 U'&=\{g\in G'\mid \exists f\text{ 正規},\ sf=1,\ f(g)=g\}.
\end{aligned}                                                     \tag{11}
$$
左から右は $U$ への射影でよい。右から左には $f(U)$ が $D$ の中心に射影されることを使う。
実際、$u\in U$ による $D$ の共役は自明で、$[f(u),d]=[u,f(d)]$ は $D$ と $U$ の両方に入る
（ここで $[x,y]=x^{-1}y^{-1}xy$）。従って $f(U')$ の $D$ 成分は自明である。
$D$ 上の $\mathrm{pr}_D f|_D$ は正規で、標識を殺す。安定像は取り去れるから自明であり、この写像は冪零となる。
固定される中心剰余類は単位剰余類だけ、固定される元は単位元だけである。これで (11) を得る。
$Z(G)$ は各位置の中心の条件で分かるので、補題3bが使える。

$A=G_{\rm ab}$ を加法で書く。$p^m\mid N$、$m\ge1$ ごとに
$$
 \begin{aligned}
 V_{p,m}(A)&=\operatorname{im}\big(A[p^m]\to A/(pA+A[p^{m-1}])\big),\\
 W_{p,m}&=\{\bar g\in V_{p,m}(A)\mid
             g\in U Z(G)\cap\ker s,\ g^{p^m}\in U'\}
 \end{aligned}
$$
とする。二行目はこの条件を満たす $g$ の像全体である。$V_{p,m}$ は長さがちょうど $m$ の巡回 $p$ 因子を一つずつ数える。
$W_{p,m}=V_{p,m}(U_{\rm ab})$ である。実際、$g=(u,z)$ の $z\in Z(D)\cap\ker s$ は $p^m$ 乗で自明になる。
その像が非零なら、$D_{\rm ab}$ のある $C_{p^m}$ への射影が $z$ を生成元へ送る。
$z$ でその射影を分裂させると、$D$ から除ける中心直積因子ができて矛盾する。逆の包含は $z=1$ でよい。
従って
$$
   |G^\circ|=|G'/U'|\prod_{p^m\mid N,\ m\ge1}
                         |V_{p,m}(A)/W_{p,m}|^m .                \tag{12}
$$
各商の同値関係は (9)–(11)、積、冪、有限個の存在量化で検査できる。
辞書順でより小さい代表があるものを除き、残った代表を受理する決定性オートマトンを作る。
代表の欄を隠し、同じ状態間でも選んだ文字ごとに別の遷移を数え、同期積で (12) を得る。

**非有界の検出。** (11) から $q(G^\circ)=[G:U Z(G)]$ も正則に数えられる。
ここではさらに、各位置で $U Z(G)$ を指定する方法を示す。補題3bで $s f=1$ の正規写像を選び、
各位置の中心商への作用を $\alpha_i$ とする。$\alpha_i^2=\alpha_i$ を全位置で課すと、$\bar f$ は冪等である。
この制限により、一般の $f$ の像に一時的に残る冪零部分を取り除ける。
像は (11) の第一行に含まれ、$U$ への射影で最大が達成される。
相異なる二つの添字列の像の包含は、全入力に対する像の一致先の存在で調べられるので正則である。
最大像を持つ列のうち辞書順最小のもの一つを選ぶ。

これで $U Z(G)$ は、各 $E_i$ における $\alpha_i$ の固定剰余類の逆像に成分を限定した経路群になる。
このような局所部分群の列の位数は、有限状態で正の有理数を掛けて求められる。
左から読んだときに可能な終値の部分群を $S$ とすると、各終値への到達数は射の核の位数で一定である。
次の局所部分群 $J$ を読むと、$J_0=J\cap l_i^{-1}(S)$、$S_{\rm new}=r_i(J_0)$ と更新し、
終値ごとの数に $|\ker(r_i|_{J_0})|$ を掛ける。初期は全始値に1、最後に $|S|$ を掛ける。
$G$ と $U Z(G)$ の比も同じ方式で得られる。

$q(G^\circ)$ が非有界なら、受理経路上に積が1より大きい閉路がある。さもなければ全閉路を外しても値が減らず、有限個の単純路で抑えられる。
逆にそのような閉路は何度でも繰り返せる。注記を消しても元の許可語で同じ値が得られる。
定理2末尾の有界性と合わせると定理3の1、2が従う。
3には (5) の各値が正則に判定できることを使う。$b$ は中心での冪、
$a$ は $G_{\rm ab}$ 上で小さい位数の元が1へ行くかで決まり、$N$ から有限通りである。
(6) は一段追加すれば実装できる。左右で定理2の判定と定理3第2項の反復を使えば、
無限階数なら左右各一箇所を繰り返す部分行列が無限階数である。
逆は制限だから自明である。従って全ての反復 (N3) が有限階数であること、全体が有限階数であること、
n1039 N15 の正則な有限分割で四群直積同型 (N11) が成り立つことは全て同値になる。□

<a id="design"></a>

## 5　変更要求と復旧試験のどちらを増やすか

[紙上証明済み・査読通過] **一つの設計問題。** 入力キュー、変換処理、出力キューの三部品を移す。
両端に3系統ずつあり、各端で循環的な別名変更ができる。変換処理には再送時の対応を記録する。
その一組の変更群を $U=\mathrm{UT}_3(\mathbf F_3)$ とする。具体的には
$$
       (a,b,c)(i,j,k)=(a+i,b+j,c+k+aj).
$$
例えば記録 $(i,j,k)$ で入力の別名を $a$ だけ回すと、出力側の番号 $j$ に応じて再送番号を $aj$ 補正する。
出力の別名を先に回すか後に回すかでこの補正が変わる。三欄全てを含む左乗法は実際の置換を与える。
二組を持つ変換処理の $D=U^2$ から $P=C_3^2$ への二つの抽象化を比べる。

| $j$ | 可視射 | 個別の別名変更 | $H=P,u=\mathrm{id}$ の持ち上げ | 分布を保つ最小核 |
| --- | --- | --- | --- | --- |
| 0　共用 | $(a_1,b_1)$ | どちらも可 | 0 | 3 |
| 1　分離 | $(a_1,a_2)$ | どちらも可 | 729 | 81 |

**導出。** $U$ の二つの可視座標の交換は $(a,b,c)\mapsto(b,a,ab-c)$ で誘導できる。
因子交換もあるので各端だけへの分布は全 $H$ で等しい。指数3なので全巡回 $H$ の同時分布まで等しい。
共用案で指定された二生成元を交換すると中心が1ずれる。分離案では、同じ組で第一座標が0の側の第二座標を0にすると可換になる。
両組で第二座標に各1個、中心に各2個の自由な値が残るので $3^6$ 通りである。
$U$ は直既約であり、各必須因子の中心商全体は標識が零の直積因子に入らない（§3.1 の平面の議論）。
中心は交換子群だから、中心だけの直積因子もない。命題1からそれぞれ $27/9$ と $729/9$ を得る。
共用案の小さな核は、合流できないことも含めて仕様を再現する費用である。

両端の比較もそれぞれ $U\to C_3$ の第一座標とする。全体への同時持ち上げでは
$D\times_P U^2$ を用いる。$u$ 固定の本数は $0,531441$。
$u$ を全て足すと $142249041,153586449$。各担当からは (1) と分母を受け取り (2) で集計できる。
実装時には採用した一つの切断を全ての合流で使い、別の選択との比較は (4) で残す。

### 5.1　局所の最適表から消える復旧案

進行状態 $(l,m,r)$ の各座標を 0（旧）、1（併用）、2（新版の観察中）とする。
前進は一箇所を1増やし、復旧は1減らす。隣の差は1以下、$m=2$ は $222$ のときだけ許す。
終点の観察中にも復旧を要求する。容量は一時領域 $C$ と再利用するワーカー $B$ の組で、状態の占有量は
$$
        (\#\{i:x_i=1\},\quad [l=2]+[m=1]+[r=2]).
$$
状態を出ると不要分を返す。通常の遷移は両端の占有量の最大でよい。次の追加確保だけを遷移中に課す。

- $s=0$ では端の $2\to1$ の復旧前に変換処理が1枠を余分に確保し、復旧直後に返す。
- $s=1$ では $m$ の $0\to1$ で開始時の占有に2枠を追加してから1枠を返す。端の復旧には既存枠を使う。

設計の価格を $10+2j+s$ とし、同価の全経路を返す。全体保証は「前進が完了でき、許可した前進で到達する**全状態**から復旧辺だけで $000$ へ戻れる」とする。
採用する一経路だけで保証するときは、復旧可能集合に限定してから前進する。どちらでもこの表の結論は同じである。

**必要十分な容量。** 完了には $C\ge2,B\ge3$ が必要である。最初に2になる端は、前の時点で中央とともに1であり、
完了直前の $212$ が3枠を使う。$212$ から中央を先に戻すことはできない。
$s=0$ ならさらに1枠が要る。$C=2$ では例えば
$000,010,110,210,211,212,222$ の順で前進できる。
$B\ge4-s$ なら、到達した任意の前進列を逆にたどれる。
状態で3を超えず、$s=1$ の追加確保は中央が0で両端がまだ2でない時だけだからである。
従って保証には $C\ge2,B\ge4-s$ が必要十分となる。$C=2$ のときは中央を最初の端の直前か直後に入れ、
最初の端を2にしてから他端を替える4経路となる。

[反証済み no-go] **観測を外す。** $C=2,B=3$ で両方式の変換処理単独の最大使用量は2枠、両端は各1枠。
前進だけでは4経路ずつ残るが、追加枠方式の常時復旧可能な完了経路は零である。

| 購入前に行う確認 | 最小価格 | 採用 $(j,s)$ | 何が起きるか |
| --- | ---: | --- | --- |
| 個別変更と前進だけ | 10 | $(0,0)$ | 同時変更も復旧も失敗 |
| 復旧まで | 11 | $(0,1)$ | 変更の順で再送番号が違う |
| 同時変更まで | 12 | $(1,0)$ | 混在状態 $212$ で復旧不能 |
| 同時変更と復旧の両方 | 13 | $(1,1)$ | 4経路とも要件を満たす |

ここでは直交する二条件がある。比較群を固定して復旧だけを変えられ、資源表を固定して持ち上げだけを変えられる。
片方を他方の関数にする強い H1 はこの四隅で破れる。もう1枠を確保できるなら価格12でもよい。
局所の価格とピークで13の案を落とすとこの選択はできない。

### 5.2　同じ変更を任意長のサービス列で使う

[開予想] **長さを入力する前に決められること。** 複数の変換処理を直列接続する。
各手順の終わりで一時領域とワーカーを返し、端の循環的な対応だけを次へ渡す。
観察の終了後も逆順で以前の段へ戻せるよう、必要な対応と方式を保持する。
手順の列には正則な運用制限を置く。継ぎ目を表す記号を含む一列への制限は、
決定性有限オートマトンが継ぎ目を読んだ直後の状態で分ける。各部分で左の許可語と右の許可語の全ての対が許される。固定容量ごとの局所状態と追加確保を検査し、
復旧辺の逆到達集合を作り、前進の到達集合の包含を確認する。全体の再使用条件の下では、
現在の段を戻してから直前の段へ戻れるので、長さによらず同じ容量でよい。
局所段内で左右が非同期に進み、手順の継ぎ目を越える際は前の段の観察完了を待つ。
実行順・方式・公開した候補名を比較が保つとし、同じ列内の各段の自己同型と両端への射は上の表で与える。
接続同型は各射の全射性により片端から順に調整でき、日程を固定した一つの同型類の自己同型群はファイバー積になる。

共用の処理は $H_n$ の鎖を延ばし、分離の処理は左右を切る。各端で継ぎ目から最初の分離までの共用段数を数える。
共用段数が $l$ なら、最初の分離段の継ぎ目側の $U$、分離段がなければ外端の $U$ を含めて $m=l+2$ 座標となる。
比較の分布を保つ核位数は $|H_m|/3=3^{2m-2}$。
$s$ のどちらを採用できるかで利用可能な候補を先に絞り、命題1で左右別に必要な核を求める。
同じ非空の部分で両側の $m$ が非有界なら定理2で比較群の行列は無限階数となる。
全ての部分で少なくとも片側の $m$ を抑えれば有限試験になる。
この場合には短い側で残る長さと、独立に外れた群の積を渡す方法がある。
端での変更を単独で指定する場合と、全ての段で両端を独立に変更したい場合も区別できる。
後者では共用段を一つ通すだけで §5 の切断が失敗する。

[反証済み no-go] **左右を別々に見ると誤る例。** 共用を $A$、分離を $S$、引き渡しを $\#$ とする。
$A^+\#S$ と $S\#A^+$ だけを許可し、それ以外を零とする。左右双方で $m$ は非有界でも、非零成分は $S$ の一行と一列に限られる。
$S,A$ の二行二列の反対角が非零であり、階数はちょうど2である。$A^+\#A^+$ も許せばこの部分だけで無限階数になる。
実際の手順を残すときは、選択した切断の安定化群と、切断を指定する前の手順の自己同型群も区別する。
分離案の729本では、各組で一方の指定元が第一座標1を持つため、核内で可換なのは両組の中心だけである。
安定化群の位数は9、核共役で81軌道になる。上の鎖の計算は切断を指定する前の群について行った。

[紙上証明済み・査読通過] 一つの試験とは相手の公開手順一本に対する返答である。
一般の返答 $F$ に有限階数 $r$ があれば、実際の $r$ 行 $I$ と $r$ 列 $J$ を選び
$$
             F(x,y)=F(x,J)F(I,J)^{-1}F(I,y)                     \tag{13}
$$
とする。これが n1039 N4 の固定係数の積和による最小試験数である。零行列では試験は要らない。
返答のビット数、設計で必要な (3)、復旧のための枠数は異なる量である。
有限の全体モデルが届けばモデル検査でも上の小例は解ける。
定理3が扱うのは、相手や長さの決定前に、固定本数の返答で足りるかを判定し、
同じ抽象仕様を保つ限り細分で消せない全体の比較費用を求める問題である。

<a id="tests"></a>

## 6　有限検算と反証の範囲

[有限計算で支持された予想] 以下は Python 3.12 の標準ライブラリだけを使う。各コード欄を独立に標準入力から実行する。
出力は整数・有理数である。有限の一致を無限列の有界性の論拠には使わない。

### 6.1　判別入力の三行を別の観測で区別する

§3.1 の第一・第三行で、試験群の $d$ 個の生成元に $p^3$ 乗が1、隣り合う交換子は独立な中心の $p$ 元、
ほかの交換子は1という関係を課す。可換化は $C_{p^3}^d$ になる。
$U=\mathrm{UT}_3(\mathbf F_p)$ への準同型で二つの公開座標を $x,y\in\mathbf F_p^d$ にすると、
非隣接位置の小行列式が全て零であることだけが必要十分で、中心座標は自由である。
条件の行列を $A$ とし、鎖 $H_m$ の端の重み $A^{m-1}\mathbf1$ を使う。
生成元ごとに $C_{p^3}$ の剰余には全て持ち上がり、$C_{p^4}$ の剰余には零しか持ち上がらない。
左側に $H_2$ の重みを畳み込み、右側でこの二つの場合を比べて (2) を計算する。
出力の小行列式は、共通の正の倍率と行・列別の正の倍率を省いた左上二次の値である。
第二行では、剰余 $u$ の和の繰り上がりが直積の座標変換で消えることを全組で検査する。
端以外の座標は両経路で同じ積を取るため検査から外せる。

<details>
<summary>三つの素数、長さ2から4までの積と正確な階数</summary>

```python
from itertools import product
from fractions import Fraction

def rank(A):
    M = [list(map(Fraction, row)) for row in A]
    r = 0
    for j in range(len(M[0])):
        t = next((k for k in range(r, len(M)) if M[k][j]), None)
        if t is None:
            continue
        M[r], M[t] = M[t], M[r]
        for k in range(r+1, len(M)):
            q = M[k][j]/M[r][j]
            M[k] = [x-q*y for x, y in zip(M[k], M[r])]
        r += 1
    return r

# The source has h generators of order p**3, independent central
# commutators of order p for adjacent pairs only.
def probe(p,h,r):
    V = list(product(range(p),repeat=h))
    edges = [(i,j) for j in range(h) for i in range(j-1)]
    def ok(x,y):
        return all((x[i]*y[j]-x[j]*y[i])%p==0 for i,j in edges)
    A = [[j for j,y in enumerate(V) if ok(x,y)] for x in V]
    fs = [[1]*len(V)]
    for i in range(r):
        fs.append([sum(fs[-1][j] for j in row) for row in A])
    def sub(x,y):
        return sum(((a-b)%p)*p**(h-i-1) for i,(a,b) in enumerate(zip(x,y)))
    # Left and right are short paths, the left adds one independent H_2.
    L = [[sum(v[j]*fs[1][sub(x,y)] for j,y in enumerate(V)) for x in V]
         for v in fs[1:]]
    R = fs[1:]
    for k in (3,4):
        Q = [[sum(w)]*len(V) if k==3 else w for w in R]
        B = [[sum(a*b for a,b in zip(v,w)) for w in Q] for v in L]
        print('carry',p,h,k,'rank',rank(B),'minor',B[0][0]*B[1][1]-B[0][1]*B[1][0])

for args in [(2,5,2),(2,7,3),(3,5,2),(5,3,2)]:
    probe(*args)

# Center of H_m glued to the extra p-part of D_{2,2}.
# (a,b,z) is an H_m element compressed to its last two visible entries
# and last commutator. (u,v,w) are the visible Q=H_2 component and its center.
# Compare both products including the coordinate t of D_{2,n}.
def carry(p):
    F = range(p)
    inputs = list(product(F,repeat=5)) # a,b,u,v,d with t=u+p*d
    def shear(x,y):
        a,b,u,v,d = x
        A,B,U,V,D = y
        c = (u+U)//p
        # product then subtract the high digit of t
        z = (a*B+c-(d+D+c))%p
        # subtract first, then multiply in H_m
        assert z == (a*B-d-D)%p
        assert ((u+U)%p+p*((d+D+c)%p)) == (u+p*d+U+p*D)%(p*p)
        return c
    print('central product',p,len(inputs)**2,sum(shear(x,y) for x,y in product(inputs,repeat=2)))

for p in (2,3):
    carry(p)
```

標準出力

```text
carry 2 5 3 rank 1 minor 0
carry 2 5 4 rank 2 minor 126280597504
carry 2 7 3 rank 1 minor 0
carry 2 7 4 rank 3 minor 1888898772594688
carry 3 5 3 rank 1 minor 0
carry 3 5 4 rank 2 minor 378939289799337984
carry 5 3 3 rank 1 minor 0
carry 5 3 4 rank 2 minor 2718750000000000000
central product 2 1024 256
central product 3 59049 19683
```

</details>

### 6.2　最小核を二つの方法で求める

自明群・巡回群・二面体群・四元数群・交代群とその一部の直積を含む27個の群で、
全ての正規部分群 $K$ への商 $G\to G/K$ を試す。全ての相補対から直接求めた最小値と、
正規自己準同型を生成元像から全列挙した (11)、(12) を比較する。標識が零の商と非可換な商も含む。

<details>
<summary>239個の商、1229本の正規自己準同型</summary>

```python
from itertools import product, permutations, combinations


def cyclic(n):
    return list(range(n)), lambda x,y:(x+y)%n

def dihedral(n):
    return (list(product(range(n),range(2))),
            lambda x,y:((x[0]+(-1)**x[1]*y[0])%n,x[1]^y[1]))

def quaternion():
    return (list(product(range(4),range(2))),
            lambda x,y:((x[0]+(-1)**x[1]*y[0]+2*x[1]*y[1])%4,x[1]^y[1]))

def alt4():
    return ([a for a in permutations(range(4))
             if sum(x>y for x,y in combinations(a,2))%2==0],
            lambda a,b:tuple(a[j] for j in b))

def pair(A,B):
    return (list(product(A[0],B[0])),
            lambda x,y:(A[1](x[0],y[0]),B[1](x[1],y[1])))

def test(group):
    G,mul=group
    e=G[0]
    def join(A,B):
        return {mul(x,y) for x,y in product(A,B)}
    def span(S):
        L={e}
        while not join(L,S)<=L:
            L |= join(L,S)
        return L
    def power(g,k):
        a=e
        for _ in range(k):
            a=mul(a,g)
        return a
    inv={x:next(y for y in G if mul(x,y)==e) for x in G}
    conj=lambda x,y:mul(mul(x,y),inv[x])
    Z={x for x in G if all(conj(x,y)==y for y in G)}
    def derived(A):
        return span({mul(conj(x,y),inv[y]) for x,y in product(A,repeat=2)})
    gp=derived(G)
    sub=[{e}]
    for S in sub:
        for x in G:
            if x in S: continue
            V=span(S|{x})
            if V not in sub: sub.append(V)
    normal=[S for S in sub if all(conj(x,y) in S for x,y in product(G,S))]
    splits=[(U,V) for U,V in product(normal,repeat=2)
            if U&V=={e} and len(U)*len(V)==len(G)]
    gens=[]
    for x in G:
        if x not in span(set(gens)):
            gens.append(x)
    maps=[]
    for vals in product(G,repeat=len(gens)):
        f={e:e}
        todo=[e]
        for x in todo:
            for u,v in zip(gens,vals):
                y=mul(x,u)
                if y not in f:
                    f[y]=mul(f[x],v)
                    todo.append(y)
        if all(f[mul(x,u)]==mul(f[x],v) and
               f[conj(u,x)]==conj(u,f[x])
               for x in G for u,v in zip(gens,vals)):
            maps.append(f)
    for K in normal:              # s is the quotient map G -> G/K
        eligible=[f for f in maps if set(f.values())<=K]
        H={x for x in G if any(mul(f[x],inv[x]) in Z for f in eligible)}
        U1={x for x in gp if any(f[x]==x for f in eligible)}
        U,V=min(((U,V) for U,V in splits if U<=K),key=lambda uv:len(uv[1]))
        assert H==join(U,Z) and U1==derived(U)
        size=len(gp)//len(U1)
        for p in (2,3,5,7):
            j,t=1,p
            while len(G)%t==0:
                denom=join({power(x,p) for x in G},
                           {x for x in G if power(x,t//p) in gp})
                vm={x for x in G if power(x,t) in gp}
                wm={x for x in H&K if power(x,t) in U1}
                a,b=len(join(vm,denom)),len(join(wm,denom))
                assert a%b==0,(G,K,vm,wm,denom)
                size*=(a//b)**j
                j,t=j+1,t*p
        assert size==len(V)
    return len(normal),len(maps)

groups=([cyclic(n) for n in (1,2,3,4,6,8,9,12)] +
        [dihedral(n) for n in (3,4,5,6,8)]+[quaternion(),alt4()]+
        [pair(A,cyclic(n)) for A in (cyclic(4),dihedral(3),dihedral(4),quaternion())
         for n in (2,3,4)])
print('groups, quotients, normal endomorphisms',len(groups),
      *map(sum,zip(*(test(G) for G in groups))))
for x,y in product(range(2),repeat=2):
    assert not (x==1 and y==0 and (x+y)%2==0)
```

標準出力

```text
groups, quotients, normal endomorphisms 27 239 1229
```

</details>

### 6.3　キューの移行を全探索する

二つの実装で全ての可換な生成元対を数え、接続後の本数は6変数の交代式から別に数える。
後者は中心の4座標について、二生成元の像に $3^8$ 通りを掛ける。
容量 $0\le C\le4,\ 0\le B\le5$ と全27状態を調べる。出力中の `bad` は到達できて復旧できない状態である。
`ok` の経路数だけを使う価格比較は、試した容量 $(2,3)$ で全到達点への保証と一致する。

<details>
<summary>準同型数、全体の比較、価格と復旧可能性</summary>

```python
from collections import Counter
from itertools import product
from fractions import Fraction

F = range(3)
U = list(product(F, repeat=3))
D = list(product(U, repeat=2))
def mul(x,y):
    a,b,c = x
    A,B,C = y
    return (a+A)%3,(b+B)%3,(c+C+a*B)%3
def read(x,j):
    return x[0][0], x[0][1] if j==0 else x[1][0]
def commute(x,y):
    return all(mul(a,b)==mul(b,a) for a,b in zip(x,y))
assert all(mul(mul(x,x),x)==U[0] for x in U)
Z = [x for x in U if all(mul(x,y)==mul(y,x) for y in U)]
assert all(read(x,j)==(0,0) for x in product(Z,repeat=2) for j in range(2))
T = [Counter(),Counter()]
for x,y in product(D,repeat=2):
    if commute(x,y):
        for j in range(2):
            T[j][read(x,j),read(y,j)] += 1
def marginal(t,k):
    r = Counter()
    for (x,y),n in t.items():
        r[x[k],y[k]] += n
    return r
assert all(marginal(T[0],k)==marginal(T[1],k) for k in range(2))
assert Counter(read(x,0) for x in D) == Counter(read(x,1) for x in D)
I = (1,0),(0,1)
print('joint, marginal', [len(t) for t in T], sorted(marginal(T[0],0).values()))
# Direct check on the quotient by the four hidden central coordinates.
V = list(product(F,repeat=6))
def admissible(v,w,j):
    return all((v[a]*w[b]-v[b]*w[a])%3==0
               for a,b in [(0,1),(2,3),(0,4),(1+j,5)])
for j,t in enumerate(T):
    n, m = sum(t.values()), sum(T[1].values())
    glued = sum(k*T[1][u] for u,k in t.items())
    hits = t[I]*T[1][I]
    total = fixed = 0
    for v,w in product(V,repeat=2):
        if admissible(v,w,j):
            total += 3**8
            if (v[0],v[1+j],w[0],w[1+j])==(1,0,0,1):
                fixed += 3**8
    assert (total,fixed)==(glued,hits)
    print('separate',j,'Homs',n,'id',t[I],Fraction(t[I],n),
          'glued',glued,'id',hits,'dot',Fraction(glued,n*m))

O, G = (0,0,0),(2,2,2)
def load(x):
    l,m,r=x
    return x.count(1), int(l==2)+int(r==2)+int(m==1)
def test(stream,c,b):
    states = {x for x in product(range(3),repeat=3)
              if max(abs(x[0]-x[1]),abs(x[2]-x[1]))<=1 and
                 (x[1]<2 or x==G) and load(x)[0]<=c and load(x)[1]<=b}
    forward,undo = [],[]
    for x,y in product(states,repeat=2):
        k = [i for i in range(3) if y[i]!=x[i]]
        if len(k)!=1 or y[k[0]]!=x[k[0]]+1:
            continue
        i=k[0]
        if not (stream and i==1 and x[i]==0 and load(x)[1]+2>b):
            forward.append((x,y))
        if not (not stream and i!=1 and y[i]==2 and load(y)[1]+1>b):
            undo.append((y,x))
    def reachable(edges):
        seen = {O}
        for _ in states:
            seen |= {y for x,y in edges if x in seen}
        return seen
    seen = reachable(forward)
    safe = reachable([(y,x) for x,y in undo])
    paths = Counter({O:1})
    ok = paths.copy()
    for x,y in sorted(forward,key=lambda z:sum(z[0])):
        paths[y] += paths[x]
        if y in safe:
            ok[y] += ok[x]
    assert bool(paths[G])==(G in seen)
    return paths[G],ok[G],sorted(seen-safe)
for s in range(2):
    for c,b in product(range(5),range(6)):
        n,m,bad = test(s,c,b)
        assert bool(n)==(c>=2 and b>=3)
        assert bool(m)==(c>=2 and b>=4-s)
        if n: assert (not bad)==(b>=4-s)
    for b in [3,4]:
        print('stream',s,'limits',2,b,'forward safe bad',test(s,2,b))
for compare,undo in product(range(2),repeat=2):
    candidates = [(10+2*j+s,j,s) for j,s in product(range(2),repeat=2)
                  if (not compare or T[j][I]) and test(s,2,3)[undo]]
    print('joint rollback',compare,undo,'cost separate stream',min(candidates))
```

標準出力

```text
joint, marginal [33, 81] [8019, 8019, 8019, 8019, 8019, 8019, 8019, 8019, 24057]
separate 0 Homs 88209 id 0 0 glued 142249041 id 0 dot 73/3993
separate 1 Homs 88209 id 729 1/121 glued 153586449 id 531441 dot 289/14641
stream 0 limits 2 3 forward safe bad (4, 0, [(2, 1, 2), (2, 2, 2)])
stream 0 limits 2 4 forward safe bad (4, 4, [])
stream 1 limits 2 3 forward safe bad (4, 4, [])
stream 1 limits 2 4 forward safe bad (4, 4, [])
joint rollback 0 0 cost separate stream (10, 0, 0)
joint rollback 0 1 cost separate stream (11, 0, 1)
joint rollback 1 0 cost separate stream (12, 1, 0)
joint rollback 1 1 cost separate stream (13, 1, 1)
```

</details>

### 6.4　共役と積を保つ補正が本当に選べるか

各位置への共役を保つ準同型を生成元像から全列挙し、中心を法とする像が同じ候補をまとめる。
(10) では各元の可換化での位数を使えば、その倍数の検査も従う。
代表を任意に一組取ってこの判定をし、全組のどれかが一致するかと照合する。
共有群に $C_2,C_2^2,\mathfrak S_3$ を含めた。出力は共有群位数、全体位数、候補の組数、可能な組数、
最初の代表が合わず中心補正で回復した組数の順である。

<details>
<summary>非可換な共有群を含む9個の引き渡し</summary>

```python
from itertools import product

# Generator images of each coordinate homomorphism from G to the local group.
# Only keep maps commuting with conjugation by G.
def test(L,R,P,s,t):
    def data(A):
        X,m=A
        inv={x:next(y for y in X if m(x,y)==X[0]) for x in X}
        C={x for x in X if all(m(x,y)==m(y,x) for y in X)}
        return X,m,inv,C
    X,l,li,Z=data(L)
    Y,r,ri,W=data(R)
    U,p,pi,V=data(P)
    assert set(map(s,X))==set(map(t,Y))==set(U)
    assert all(s(l(x,z))==p(s(x),s(z)) for x,z in product(X,repeat=2))
    assert all(t(r(y,z))==p(t(y),t(z)) for y,z in product(Y,repeat=2))
    G=[(x,y) for x,y in product(X,Y) if s(x)==t(y)]
    def mul(g,h): return l(g[0],h[0]),r(g[1],h[1])
    inv={g:(li[g[0]],ri[g[1]]) for g in G}
    def span(A):
        out=[G[0]]
        for x in out:
            for z in A:
                y=mul(x,z)
                if y not in out: out.append(y)
        return out
    gens=[]
    for g in G:
        if g not in span(gens): gens.append(g)
    comm=span({mul(mul(a,b),inv[mul(b,a)]) for a,b in product(G,repeat=2)})
    def power(m,x,d):
        y=x
        for _ in range(d-1): y=m(x,y)
        return y
    orders={g:next(i for i in range(1,len(G)+1)
                   if power(mul,g,i) in comm) for g in G}
    def images(j,A):
        Q,op,iv,C=data(A)
        out={}
        for v in product(Q,repeat=len(gens)):
            vals={G[0]:Q[0]}
            todo=[G[0]]
            for x in todo:
                for g,y in zip(gens,v):
                    a=mul(x,g)
                    if a not in vals:
                        vals[a]=op(vals[x],y)
                        todo.append(a)
            if all(vals[mul(x,g)]==op(vals[x],y) and
                   vals[mul(mul(g,x),inv[g])]==op(op(g[j],vals[x]),iv[g[j]])
                   for x in G for g,y in zip(gens,v)):
                key=tuple(min(op(c,y) for c in C) for y in v)
                out.setdefault(key,[]).append(vals)
        return out
    A,B=images(0,L),images(1,R)
    def delta(x,y):return p(t(y),pi[s(x)])
    allowed={m:{delta(x,y) for x,y in product(Z,W)
                if power(l,x,m)==X[0] and power(r,y,m)==Y[0]}
             for m in set(orders.values())}
    checks=passed=adjusted=0
    for a,b in product(A.values(),B.values()):
        d={g:delta(a[0][g],b[0][g]) for g in G}
        # Replacing d by its inverse leaves the subgroup test unchanged.
        criterion=all(d[g] in allowed[orders[g]] for g in G)
        actual=any(all(s(f[g])==t(h[g]) for g in gens)
                   for f,h in product(a,b))
        assert actual==criterion
        checks+=1
        passed+=actual
        adjusted+=actual and any(d[g]!=U[0] for g in G)
    print(len(U),len(G),checks,passed,adjusted)

def cyclic(n):
    return list(range(n)),lambda i,j:(i+j)%n
def met(m,d=0):
    return (list(product(range(m),range(2))),
            lambda x,y:((x[0]+(-1)**x[1]*y[0]+d*x[1]*y[1])%m,x[1]^y[1]))
def coord(i): return lambda z:z[i]%2
def mod(v): return lambda z:z%v
for m in (2,4,8):
    test(met(4),cyclic(m),cyclic(2),coord(0),mod(2))
for G in (met(3),met(4),met(4,2),met(6)):
    test(G,met(4),cyclic(2),coord(1),coord(0))
test(met(4),met(4,2),met(2),lambda x:(x[0]%2,x[1]),lambda x:(x[0]%2,x[1]))
test(met(6),met(6,3),met(3),lambda x:(x[0]%3,x[1]),lambda x:(x[0]%3,x[1]))
```

標準出力

```text
2 8 2 2 1
2 16 2 2 1
2 32 2 2 1
2 24 4 2 0
2 32 4 2 0
2 32 4 2 0
2 48 4 2 0
4 16 4 2 0
6 24 4 2 0
```

</details>

### 6.5　独立の反証試験。直積分解を積表から探す

定理2の核心は $h<k$ で**どちらにも独立な大きい部分があるだけでは足りず、残った非可換因子が一つになる**点である。
独立の実装を一つのコードにまとめた。$p=2,3,5,7$ で巡回群、半直積、非分裂拡大、交代群・対称群、
複数の中心座標を持つ冪零群、直積とファイバー積を使う。
標識の先頭非零係数は1にする。同じ入力群内で (5)、最小部分の位数、核の元の位数の度数表の列、核の中心の位数が一致する場合は
最初の標識だけを残す。この間引きは同型判定ではない。
組は重複を許す無順序対とする。元のファイバー積または縮約後の位数が2304を超える組、
縮約後の中心商の計算値が650を超える組は `skip` とし、別に指定した極端例で上限を上げる。

中心商の元を、中心化群が真に大きい元の積で書ける限り分解する。
二つの非中心部分に分かれる元なら、各射影成分で中心化群が真に大きくなる。
従って残る生成元はどの分解でも片方だけに入り、非可換な二元は必ず同じ側に入る。
この条件で候補を作り、Cayley グラフの全辺に沿って中心補正の合同式を解く。
これとは独立に、位数81以下の指定入力では全正規部分群の相補対を列挙して照合する。
群を直接分けた検査と、積の同型の必要条件（指定した冪で消える元の個数が群全体と中心で等しいこと）の検査は区別する。
後者だけで同型とは結論しない。反復表では一方に符号射を両端に持つ $\mathfrak S_3$、他方に独立な二射を持つ位数8の二面体群を使う。

<details>
<summary>正規部分群・中心剰余類・接続後の直既約性。全検査には数分を要する</summary>

```python
"""Independent finite marked group checks, Python 3. No dependencies.

Carrier 0..n-1, identity 0. All groups are generated constructively, not from
a table of isomorphism types. Small multiplication tables are precomputed.
"""
from collections import Counter
from functools import cached_property,cache
from itertools import product, permutations
from math import gcd, inf,prod

@cache
def prime_power(n):
    if n==1: return None
    for q in range(2,n+1):
        if n%q==0:
            d=0
            while n%q==0: d+=1; n//=q
            return (q,d) if n==1 else None

def solve(rows,nvars,N):
    """Solve linear congruences mod a prime power. Last column is RHS."""
    rows=list(set(tuple(x%N for x in r) for r in rows))
    def reduce(rows,r):
        pivot=None
        for row in rows:
            if not any(row[:-1]):
                if row[-1]: return
                continue
            for j,x in enumerate(row[:-1]):
                if x:
                    g=gcd(x,N)
                    if pivot is None or g<pivot[0]: pivot=(g,row,j)
                    if g==1: break
            if pivot[0]==1: break
        if pivot is None: return (0,)*r
        g,row,j=pivot
        if row[-1]%g: return
        u=pow(row[j]//g,-1,N)
        v=tuple(u*x%N for x in row[:j]+row[j+1:])
        new=set()
        for w in rows:
            t=w[j]//g
            new.add(tuple((a-t*b)%N for a,b in zip(w[:j]+w[j+1:],v)))
        y=reduce(new,r-1)
        if y is None: return
        z=(v[-1]-sum(a*b for a,b in zip(v,y)))%N
        assert z%g==0
        return y[:j]+(z//g,)+y[j:]
    y=reduce(rows,nvars)
    if y is not None:
        assert all((sum(a*b for a,b in zip(row,y))-row[-1])%N==0 for row in rows)
    return y

def powers(G,g,n):
    x=0
    for _ in range(n):
        yield x
        x=G.mul(x,g)

def closure(op,gens):
    out=[0]; seen={0}
    for x in out:
        for g in gens:
            y=op(x,g)
            if y not in seen: out.append(y);seen.add(y)
    return seen

class Group:
    def __init__(self,n,mul,label):
        self.n=n; self.R=range(n); self.label=label
        if n<=100:
            self.table=tuple(tuple(mul(i,j) for j in self.R) for i in self.R)
            self.mul=lambda x,y:self.table[x][y]
        else:
            self.mul=mul
    def power(self,g,a):
        ans=0
        while a:
            if a&1: ans=self.mul(ans,g)
            a>>=1
            if a: g=self.mul(g,g)
        return ans
    @cached_property
    def ordinv(self):
        inv=[]; ords=[]
        op=self.mul
        for g in self.R:
            x=0; order=1
            while (y:=op(x,g)):
                x=y; order+=1
                assert order<=self.n
            inv.append(x); ords.append(order)
        return ords,inv
    @property
    def ord(self): return self.ordinv[0]
    @property
    def inv(self): return self.ordinv[1]
    @cached_property
    def gens(self):
        gens=[]; span={0}
        for x in self.R:
            if x not in span:
                gens.append(x);span=closure(self.mul,gens)
                if len(span)==self.n: break
        return tuple(gens)
    @cached_property
    def Z(self):
        op=self.mul
        return tuple(x for x in self.R if all(op(x,g)==op(g,x) for g in self.gens))
    @cached_property
    def cosets(self):
        reps=[]; proj=[None]*self.n
        for x in self.R:
            if proj[x] is not None: continue
            for z in self.Z: proj[self.mul(x,z)]=len(reps)
            reps.append(x)
        assert len(reps)*len(self.Z)==self.n
        return tuple(reps),tuple(proj)
    @cached_property
    def bfs(self):
        """Words on generators and their integer count vectors."""
        r=len(self.gens); words=[None]*self.n; tree=[]; chain=[0]
        words[0]=(0,)*r
        for x in chain:
            for j,g in enumerate(self.gens):
                y=self.mul(x,g)
                if words[y] is not None: continue
                words[y]=tuple(n+(i==j) for i,n in enumerate(words[x]))
                chain.append(y); tree.append((x,j,y))
        assert len(chain)==self.n
        return words,tree
    def edges(self):
        words=self.bfs[0]
        for x in self.R:
            for j,g in enumerate(self.gens):
                y=self.mul(x,g)
                yield x,j,y,tuple(a-b-(i==j) for i,(a,b) in enumerate(zip(words[y],words[x])))
    @cached_property
    def rel(self): return {r for x,j,y,r in self.edges() if any(r)}
    @cached_property
    def zbasis(self):
        """Explicit decomposition of the center into cyclic prime powers."""
        Z=self.Z; seen={0}; basis=[]
        for g in sorted(Z,key=self.ord.__getitem__,reverse=True):
            m=self.ord[g]; pp=prime_power(m)
            if g in seen or not pp: continue
            q,d=pp
            if self.power(g,m//q) in seen: continue
            basis.append((g,m))
            seen={self.mul(x,h) for x in seen for h in powers(self,g,m)}
        assert len(seen)==len(Z)
        return basis
    def central_coordinates(self,s,p):
        """At most one cyclic coordinate sees the mark."""
        basis=list(self.zbasis); active=None
        if s is not None and any(s[z] for z in self.Z):
            m,j=min((m,j) for j,(g,m) in enumerate(basis) if s[g])
            z=self.power(basis[j][0],pow(s[basis[j][0]],-1,p))
            basis=[(z,m) if i==j else (self.mul(g,self.power(z,(-s[g])%m)),l)
                   for i,(g,l) in enumerate(basis)]
            active=j
        d={0:()}
        for g,m in basis:
            d={self.mul(x,h):v+(i,) for x,v in d.items() for i,h in enumerate(powers(self,g,m))}
        assert len(d)==len(self.Z)==prod(m for g,m in basis)
        if s is not None: assert all(s[z]==(0 if active is None else v[active]%p) for z,v in d.items())
        return basis,d,active
    def subgroup(self,S,label=''):
        arr=sorted(S); idx={x:i for i,x in enumerate(arr)}
        assert arr[0]==0
        return Group(len(arr),lambda i,j:idx[self.mul(arr[i],arr[j])],label or self.label+'|'), arr
    def cocycle_blocks(self):
        """Partition G/Z into candidate components of a direct product.

        If x in G/Z has a nonzero image on both sides of a direct product
        splitting, it is a product of two elements with strictly larger
        centralizers (commutation is tested in G). Hence elements not generated
        by such elements are pure in every splitting. They generate by descent.
        Noncommuting pure elements must be assigned to the same side.
        """
        reps,pr=self.cosets; q=len(reps)
        op=lambda i,j:pr[self.mul(reps[i],reps[j])]
        commuting=[sum(1<<j for j,b in enumerate(reps) if self.mul(a,b)==self.mul(b,a)) for a in reps]
        atoms=[]
        for i in sorted(range(1,q),key=lambda i:-commuting[i].bit_count()):
            c=commuting[i]
            larger=[j for j in atoms if commuting[j]!=c and commuting[j]&c==c]
            if not larger or i not in closure(op,larger): atoms.append(i)
        assert len(closure(op,atoms))==q
        todo=set(atoms); blocks=[]
        while todo:
            block=[todo.pop()]
            for i in block:
                for j in tuple(todo):
                    if not (commuting[i]>>j)&1:
                        block.append(j); todo.remove(j)
            blocks.append(block)
        return blocks,op
    @cached_property
    def blocks(self): return self.cocycle_blocks()
    def projections(self,marked=False):
        """Enumerate every nontrivial direct projection on G/Z compatible
        with commutation in G. For unmarked splits only one side is needed."""
        blocks,op=self.blocks
        if not blocks or (len(blocks)<2 and not marked): return
        reps,pr=self.cosets
        for mask in range(1,(1<<(len(blocks)-(not marked)))):
            left=[a for j,L in enumerate(blocks) if mask>>j&1 for a in L]
            right=[a for j,L in enumerate(blocks) if not mask>>j&1 for a in L]
            A=closure(op,left);B=closure(op,right)
            if len(A)*len(B)!=len(reps): continue
            split={op(a,b):a for a in A for b in B}
            assert len(split)==len(reps)
            yield tuple(reps[split[pr[g]]] for g in self.gens)
    def lift_projection(self,img,s=None,p=None):
        """Lift images modulo the center to a hom by central adjustments."""
        basis,coord,active=self.central_coordinates(s,p)
        r=len(self.gens); op=self.mul
        f=[0]*self.n
        for x,j,y in self.bfs[1]: f[y]=op(f[x],img[j])
        rel={(v,coord[op(op(f[x],img[j]),self.inv[f[y]])]) for x,j,y,v in self.edges()}
        img=list(img)
        for i,(g,m) in enumerate(basis):
            rows=[v+(a[i],) for v,a in rel]
            if i==active:
                for j,u in enumerate(img):
                    rows.append(tuple((m//p)*(a==j) for a in range(r))+(-(m//p)*s[u],))
            val=solve(rows,r,m)
            if val is None: return
            img=[op(u,self.power(g,t)) for u,t in zip(img,val)]
        if s is not None and any(s[x] for x in img): return
        for x,j,y in self.bfs[1]: f[y]=op(f[x],img[j])
        assert all(op(f[x],img[j])==f[op(x,g)] for x in self.R for j,g in enumerate(self.gens))
        assert all(op(u,v)==op(v,u) for u in img for v in [op(self.inv[t],g) for t,g in zip(img,self.gens)])
        # The stable image/kernel of a normal endomorphism split G.
        fn=f
        while True:
            sq=[fn[x] for x in fn]
            if len(set(sq))==len(set(fn)): break
            fn=sq
        K=[x for x in self.R if fn[x]==0]; I=set(fn)
        assert len(I)*len(K)==self.n and I.intersection(K)=={0}
        assert 1<len(I)<self.n
        if s is not None: assert not any(s[x] for x in I)
        return K,I
    def central_split(self,s):
        """Find a cyclic mark-zero direct factor by an explicit retraction."""
        words=self.bfs[0]; seen=set()
        for z in self.Z:
            if s[z]: continue
            m=self.ord[z]; pp=prime_power(m)
            if pp is None: continue
            q,d=pp
            v=tuple(x%q for x in words[z])
            if not any(v) or (m,v) in seen: continue
            seen.add((m,v))
            rows=[r+(0,) for r in self.rel]+[words[z]+(1,)]
            val=solve(rows,len(self.gens),m)
            if val is None: continue
            K=[x for x,w in enumerate(words) if sum(a*b for a,b in zip(w,val))%m==0]
            assert len(K)*m==self.n
            return K
    def split(self,s=None,p=None):
        for img in self.projections(s is not None):
            if s is not None and not any(s[z] for z in self.Z) and any(s[g] for g in img): continue
            out=self.lift_projection(img,s,p)
            if out is not None: return out
    def invariants(self):
        """Element order counts and central order counts as divisor tests."""
        return tuple(sum(self.ord[x] and n%self.ord[x]==0 for x in S)
                     for S in [self.R,self.Z] for n in [2,3,4,5,6,8,9,12,16,25,27,32,81,243,0])

class Mark:
    def __init__(self,G,p,s):
        self.G=G; self.p=p; self.s=tuple(s)
        assert set(s)==set(range(p))
        assert all((s[x]+s[g])%p==s[G.mul(x,g)] for x in G.R for g in G.gens)
    @cached_property
    def ab(self):
        G,p,s=self.G,self.p,self.s; r=len(G.gens)
        b=min((pp[1] for x in G.Z if s[x] and (pp:=prime_power(G.ord[x])) and pp[0]==p),default=inf)
        a=1
        while G.n%(p**(a+1))==0:
            N=p**(a+1)
            rows=[v+(0,) for v in G.rel]
            rows+=[tuple((N//p)*(j==i) for i in range(r))+((N//p)*s[g],) for j,g in enumerate(G.gens)]
            if solve(rows,r,N) is None: break
            a+=1
        assert a<=b
        return a,b
    def restrict(self,K):
        H,arr=self.G.subgroup(K)
        return Mark(H,self.p,[self.s[x] for x in arr])
    @cached_property
    def core(self):
        if (K:=self.G.central_split(self.s)) is not None: D=self.restrict(K)
        elif (P:=self.G.split(self.s,self.p)) is not None: D=self.restrict(P[0])
        else: return self
        assert D.ab==self.ab and D.G.n<self.G.n
        return D.core
    @cached_property
    def ker(self): return self.G.subgroup([x for x in self.G.R if not self.s[x]])[0]
    def star0(self,h,k):
        assert self.ab[0]<=h<k<=self.ab[1]
        A=fiber(self,cyclic_mark(self.p,h))
        if k!=inf: A=direct(A,cyclic_mark(self.p,k))
        assert A.ab==(h,k)
        return A
    def star(self,h,k): return self.star0(h,k).core
    def __repr__(self):
        return f'{self.G.label}#{self.G.n}:{self.p}:{tuple(self.s[x] for x in self.G.gens)}:{self.ab}'

def marks(G,p):
    r=len(G.gens)
    for v in product(range(p),repeat=r):
        if next((x for x in v if x),0)!=1: continue
        if any(sum(a*b for a,b in zip(row,v))%p for row in G.rel): continue
        yield Mark(G,p,[sum(a*b for a,b in zip(row,v))%p for row in G.bfs[0]])

def paired(A,B,fibered):
    assert A.p==B.p
    p=A.p; G=A.G; H=B.G
    rows=[[y for y in H.R if B.s[y]==i] for i in range(p)] if fibered else [H.R]*p
    arr=[(x,y) for x in G.R for y in rows[A.s[x]]]
    idx={a:i for i,a in enumerate(arr)}
    def mul(i,j):
        x,y=arr[i];u,v=arr[j]
        return idx[G.mul(x,u),H.mul(y,v)]
    C=Group(len(arr),mul,'('+G.label+('*' if fibered else 'x')+H.label+')')
    return Mark(C,p,[(A.s[x] if fibered else (A.s[x]+B.s[y])%p) for x,y in arr])

def fiber(A,B): return paired(A,B,True)
def direct(A,B): return paired(A,B,False)

def cyclic(n): return Group(n,lambda a,b:(a+b)%n,'C'+str(n))
def cyclic_mark(p,e): return Mark(cyclic(p**e),p,[x%p for x in range(p**e)])
def metacyclic(m,n,a,c=0):
    assert pow(a,n,m)==1 and (a-1)*c%m==0
    def op(x,y):
        j,i=divmod(x,m); k,r=divmod(y,m)
        return (j+k)%n*m+(i+pow(a,j,m)*r+(j+k)//n*c)%m
    return Group(m*n,op,f'M({m},{n},{a},{c})')
def symmetric(n,even=False):
    arr=[x for x in permutations(range(n)) if not even or
         sum(y<z for i,z in enumerate(x) for y in x[i+1:])%2==0]
    idx={a:i for i,a in enumerate(arr)}
    return Group(len(arr),lambda i,j:idx[tuple(arr[i][a] for a in arr[j])],('A' if even else 'S')+str(n))
def class2(p,d,exponents,powmat,comm):
    """V=(C_p)^d, W=product C_(p^e). Carries and brackets in W."""
    mod=[p**e for e in exponents]; t=len(mod)
    arr=list(product(*[range(a) for a in [p]*d+mod]))
    idx={a:i for i,a in enumerate(arr)}
    def op(x,y):
        a,b=arr[x],arr[y]
        v=tuple((i+j)%p for i,j in zip(a[:d],b[:d]))
        w=[i+j for i,j in zip(a[d:],b[d:])]
        for i in range(d):
            if a[i]+b[i]>=p:
                for j in range(t): w[j]+=powmat[i][j]
        for (i,j),u in comm.items():
            for k in range(t): w[k]+=a[i]*b[j]*u[k]*(mod[k]//p)
        return idx[v+tuple(i%m for i,m in zip(w,mod))]
    return Group(len(arr),op,f'L({p},{d},{exponents},{powmat},{comm})')

"""Reproducible finite checks. Run python3 suite.py [base|extreme|audit]."""

from itertools import combinations_with_replacement


def ztwist(p,e=2,c=0):
    return class2(p,2,[e],[[c],[0]],{(0,1):[1]})
def heis(p):
    return ztwist(p,1)
def choose(G,p,ab=None,j=0):
    L=[M for M in marks(G,p) if ab is None or M.ab==ab]
    assert L,(G.label,p,ab)
    return L[j]
def worlds(p):
    if p==2:
        L=[cyclic(2),cyclic(4),cyclic(8),cyclic(16),
           symmetric(3),symmetric(4),metacyclic(4,2,-1),metacyclic(4,2,-1,2),
           metacyclic(5,2,-1),metacyclic(6,2,-1),metacyclic(7,2,-1),
           metacyclic(8,2,-1),metacyclic(8,2,-1,4),metacyclic(8,2,3),metacyclic(8,2,5),
           metacyclic(4,4,-1),metacyclic(3,4,-1),metacyclic(5,4,2),metacyclic(3,8,-1),
           metacyclic(8,4,3),metacyclic(16,2,9),ztwist(2),ztwist(2,2,2),ztwist(2,3),ztwist(2,3,2),
           class2(2,3,[1,1],[[0,0],[1,1],[0,1]],{(0,1):[1,0],(1,2):[0,1]}),
           class2(2,4,[1],[[0],[0],[0],[0]],{(0,1):[1],(2,3):[1]}),
           class2(2,4,[2],[[0],[2],[0],[0]],{(0,1):[1],(2,3):[1]}),
           class2(2,3,[1,2],[[1,0],[0,2],[0,0]],{(0,1):[1,0],(0,2):[0,1]})]
        D=choose(L[6],p);Q=choose(L[7],p);S=choose(L[4],p)
        L+= [direct(D,Q).G,direct(S,D).G,direct(D,cyclic_mark(2,2)).G,
             direct(S,cyclic_mark(2,2)).G,fiber(D,Q).G,fiber(S,D).G]
    elif p==3:
        L=[cyclic(3),cyclic(9),cyclic(27),symmetric(4,True),metacyclic(7,3,2),
           metacyclic(9,3,4),metacyclic(7,9,2),heis(3),ztwist(3),ztwist(3,2,3)]
        L+=[direct(choose(L[3],3),cyclic_mark(3,2)).G]
    elif p==5: L=[cyclic(5),cyclic(25),metacyclic(11,5,3),heis(5),metacyclic(25,5,6)]
    else: L=[cyclic(7),cyclic(49),heis(7)]
    return L

def mult(*seq): return tuple(prod(vals) for vals in zip(*seq))
def div(A,B):
    assert all(x%y==0 for x,y in zip(A,B))
    return tuple(x//y for x,y in zip(A,B))
@cache
def inv(G): return G.invariants()
@cache
def norm(D,h,k):
    T=D.star0(h,k); S=T.core
    assert S.ab==(h,k)
    return S,div(inv(T.G),inv(S.G))
def q(G): return G.n//len(G.Z)
def check(A,B,upper=6000,q_upper=768,verbose=False):
    p=A.p
    a,b=A.ab; c,d=B.ab
    h=max(a,c); k=min(b,d)
    if A.G.n*B.G.n//p>upper: return None
    if h>=k:
        F=fiber(A,B).G
        if a>=d:
            model=mult(inv(A.G),inv(B.ker))
        elif c>=b:
            model=mult(inv(B.G),inv(A.ker))
        elif a==b:
            model=mult(div(inv(A.G),inv(cyclic(p**a))),inv(fiber(cyclic_mark(p,a),B).G))
        else:
            assert c==d
            model=mult(div(inv(B.G),inv(cyclic(p**c))),inv(fiber(A,cyclic_mark(p,c)).G))
        assert model==inv(F),(A,B,model,inv(F))
        return ('rank1',p,h,k,F.n,0,0)
    X,ex=norm(A,h,k); Y,ey=norm(B,h,k)
    qprod=q(X.G)*q(Y.G)//(p if k==inf else 1)
    if X.G.n*Y.G.n//p>upper or qprod>q_upper: return None
    F=fiber(A,B).G
    H=fiber(X,Y).G
    if verbose: print('TEST',A,B,'=>',X.G.n,Y.G.n,'H',H.n,'Q',qprod,flush=True)
    assert q(H)==qprod>1,(A,B,X,Y,q(H),qprod)
    extra=[inv(cyclic(p**(h-1)))]*2 + ([inv(cyclic(p**k))]*2 if k!=inf else [])
    assert mult(inv(F),*extra)==mult(inv(H),ex,ey),(A,B,X,Y)
    failure=H.split()
    assert failure is None,('COUNTEREXAMPLE',A,B,X,Y,len(failure[0]),len(failure[1]))
    return ('nonabel',p,h,k,H.n,q(H),len(H.blocks[0]))

def naive_normals(G):
    """Independent exhaustive normal subgroup enumeration for tiny groups."""
    op=G.mul
    cc=set()
    for g in G.R:
        cc.add(tuple(sorted({op(op(x,g),G.inv[x]) for x in G.R})))
    gens=[()]; out=[frozenset({0})]; seen=set(out)
    for i,h in enumerate(gens):
        for c in cc:
            if c[0] in out[i]: continue
            u=h+c
            K=frozenset(closure(op,u))
            if K in seen: continue
            seen.add(K); gens.append(u); out.append(K)
    return out

def audit():
    nall=nmarks=0
    for p in (2,3):
        for G in worlds(p):
            if G.n>81: continue
            normals=naive_normals(G)
            splits=[(U,V) for U in normals for V in normals if len(U)*len(V)==G.n and U&V=={0}]
            assert bool(G.split())==any(not U.issubset(G.Z) and not V.issubset(G.Z) for U,V in splits)
            nall+=1
            for M in marks(G,p):
                minimal=min(len(V) for U,V in splits if not any(M.s[x] for x in U))
                assert minimal==M.core.G.n,(M,minimal,M.core)
                nmarks+=1
    print('Naive audit normal subgroups and minimal marked core sizes:',nall,'groups',nmarks,'marks')

def alphabet():
    P=symmetric(3); I=heis(2); T=ztwist(2); C=metacyclic(2,2,1)
    M=metacyclic(4,2,1)
    u=choose(P,2).s
    x,y=[N.s for N in list(marks(I,2))[:2]]
    z=choose(T,2,(1,2)).s
    t=choose(T,2,(1,inf)).s
    a,b=[N.s for N in list(marks(C,2))[:2]]
    h=choose(M,2,(2,2)).s
    l=choose(M,2,(1,1)).s
    return {'P':(P,u,u),'I':(I,x,y),'A':(C,a,b),'T':(T,z,t),'B':(T,t,z),
            'C':(M,h,l),'E':(M,l,h)}
S=alphabet()

def chain(word):
    tup=[S[x] for x in word]
    arr=[()]
    for i,(g,s,t) in enumerate(tup):
        arr=[v+(a,) for v in arr for a in g.R if i==0 or tup[i-1][2][v[-1]]==s[a]]
    idx={a:i for i,a in enumerate(arr)}
    def mul(i,j):
        return idx[tuple(T[0].mul(x,y) for T,x,y in zip(tup,arr[i],arr[j]))]
    G=Group(len(arr),mul,word)
    return Mark(G,2,[tup[0][1][a[0]] for a in arr]),arr

def matrix():
    cols=[chain('I'*i)[0] for i in range(1,4)]
    rows=[chain('P'*j)[0] for j in range(1,4)]
    Q=[]
    for A in rows:
        row=[]
        for B in cols:
            r=check(A,B,upper=5000,q_upper=500)
            assert r and r[0]=='nonabel'
            row.append(r[5])
        Q.append(row)
    assert len({v for row in Q for v in row})==9
    print('P^i by I^j: central quotient orders, one nonabelian indecomposable per cell',Q,flush=True)

def base(p):
    pool=[]
    for G in worlds(p):
        done=set()
        for M in marks(G,p):
            key=(M.ab,M.core.G.n,tuple(Counter(M.ker.ord).items()),len(M.ker.Z))
            if M.ab[0]==M.ab[1]:
                assert M.core.G.n==p**M.ab[0]
            if key not in done:
                done.add(key)
                pool.append(M)
    counts=Counter()
    for A,B in combinations_with_replacement(pool,2):
        val=check(A,B,upper=2304,q_upper=650)
        counts[val[0] if val else 'skip']+=1
    print('p',p,'representatives',len(pool),sorted(counts.items()))

def stress():
    examples=[]
    for h in (1,2,3):
        X=choose(metacyclic(3,2**h,-1),2,(h,inf))
        for Y in (choose(ztwist(2,h+1),2,(1,h+1)),
                  direct(choose(heis(2),2),cyclic_mark(2,h+1))):
            v=check(X,Y,upper=100000,q_upper=650)
            assert v and v[0]=='nonabel'
            examples.append(v[2:6])
    print('extremes (h,k,size,q)',examples)

audit()
matrix()
for p in (2,3,5,7):
    base(p)
stress()
```

標準出力

```text
Naive audit normal subgroups and minimal marked core sizes: 45 groups 219 marks
P^i by I^j: central quotient orders, one nonabelian indecomposable per cell [[12, 24, 48], [36, 72, 144], [108, 216, 432]]
p 2 representatives 88 [('nonabel', 2821), ('rank1', 720), ('skip', 375)]
p 3 representatives 19 [('nonabel', 60), ('rank1', 66), ('skip', 64)]
p 5 representatives 7 [('nonabel', 5), ('rank1', 13), ('skip', 10)]
p 7 representatives 3 [('rank1', 4), ('skip', 2)]
extremes (h,k,size,q) [(1, 2, 192, 24), (1, 2, 384, 24), (2, 3, 3072, 24), (2, 3, 6144, 24), (3, 4, 49152, 24), (3, 4, 98304, 24)]
```

</details>

<a id="outlook"></a>

## 7　残る強化

[開予想] **どの情報を小さな実装の試験から取り出せるか。** 定理2では、両側から生き残る比較が一つに集まるため、
非可換直既約因子を変数にすれば積の相殺を調べられる。ここから二つの問いが生じる。

1. 共有群を任意の有限群にし、同じ価格の候補が一つの公開手順に多数あっても、
   どの部分が同じ直既約因子に入るかを全長で読み、左右一箇所の反復で判定できるか。
2. 無限階数のとき、群の同型判定を用いず、必要な階数に比例するビット数の群を変更要求とする (1) だけで、その階数を検出できるか。

**残す結果と退けた説明。** 単独の (3) を相手に合わせて (6) に取り直す。
引き戻しだけ、中心だけの二説明では §3.1 の対を分離できない。
定理3では合成の関係式そのものを持ち上げて、元の表に書かれていない直積因子を見つける。
次の判別点は、複数の可視変更が異なる因子を読むときに、両側から大きく見えるという条件だけで足りるかである。

### 7.1　第一の判別の査読と引継ぎ

[有限計算で支持された予想] **査読時の反例の再現。** §5.2 の禁止対を零にした行列と、
$A^+\#A^+$ で $[H_t]$ に $1/t$ を代入した行列の階数を比べる。共用段の独立な因子は行と列から除いた。
前者は自明群からの準同型数で評価した。

<details>
<summary>左右の長さ上限と二つの階数（有理数での消去）</summary>

```python
from fractions import Fraction as Q

def rank(M):
    A = [[Q(x) for x in row] for row in M]
    r = 0
    for j in range(len(A[0])):
        k = next((i for i in range(r, len(A)) if A[i][j]), None)
        if k is None:
            continue
        A[r], A[k] = A[k], A[r]
        for i in range(r+1, len(A)):
            a = A[i][j] / A[r][j]
            A[i] = [u-a*v for u,v in zip(A[i], A[r])]
        r += 1
    return r

# 左右の独立な因子を消去。長さ l の共用列と外端で H_(l+2)。
# 各 H_t は直既約で位数が相異なるため、変数ごとに評価できる。
for n in (1,2,4,8,16,32):
    base = [[int((i==0)!=(j==0)) for j in range(n+1)] for i in range(n+1)]
    # H_t の変数に 1/t を代入。継ぎ目で一座標を共有する。
    pair = [[Q(1,i+j+3) for j in range(1,n+1)] for i in range(1,n+1)]
    assert (rank(base),rank(pair)) == (2,n)
    print(n,rank(base),rank(pair))
```

標準出力

```text
1 2 1
2 2 2
4 2 4
8 2 8
16 2 16
32 2 32
```

</details>

[紙上証明済み・査読通過] **サイクル1の範囲。** §3 の二つの操作と §4 の全長に対する検査により、
入力としての $C_p$ 一回接続で候補Ⅱ修正版を得た。次表の中心は定理2・3、部分は §§1–2、5–6 とする。

| 独立査読 | 中心 | 部分 | G-145 の認定に残ったこと |
| --- | --- | --- | --- |
| 厳密性・反証 | No major findings | No major findings | 行列式の係数の可換因子、有限階数の側の同値を明記。3種類の証明の手順を積表から別に検査 |
| 新規性・波及 | No major findings | No major findings | **Major**。B に対する定理だけであり、A の既知の §3.3 を越える適用が必要 |
| 工学 | No major findings | **Major** | §5.2 の左右別の非有界性に反例。継ぎ目の状態で分ける修正を加えた。新しい定理が購入を変える例も必要 |

[開予想] **判定と次の問い。** 条件1（多世界）は B で通過。2（一般性）は複数変更、
3（証明の壁）は強化後の命題、4（新規性）は外部照合、5（波及）は A、6（工学）は新しい判断、
7（査読）は上記の指摘が残る。大予想の認定は保留する。

- 残す結果は、試験の分布 $\to$ 最小実現 $\to$ 相手による二操作 $\to$ 同じ非可換因子の成長、という関係である。
- 退けたのは、個々の最小核と左右別の長さだけで接続の費用が決まるという説明である。
- 次に、**一個の比較をどれだけの規模で同時に指定すれば、複数変更を持ち上げる実装の差と、同じ因子の成長を検出できるか**を判別する。

