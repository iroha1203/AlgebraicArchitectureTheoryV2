# G-145　変更の持ち上げをどれだけ測れば、移行先との比較まで復元できるか

[GOAL](../goals/G-145-aat-lifting-comparisons-and-migration-gluing.md) ・
[n1040 第6問と第8問](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) ・
[比較の持ち上げ（n1038）](../../docs/note/n1038_irreversible_translation_and_multiary_partial_quotients.md) ・
[移行経路の貼り合わせ（n1039）](../../docs/note/n1039_dynamic_support_profiles_and_optimal_path_gluing.md)

> 同じ名前変更を左右で別々に実装する。**何通り変更を戻せるかを、その積まで指定して測る。**
> 測った表を正規化すると、抽象仕様に必要な実装の最小規模が残る。
> 左右の表を掛けて足すと、引き渡し後の自己同型群を測った値になる。

[開予想] **第二の候補。比較が引き渡しの両側にどれほど残るかを、一個の変更試験で測る。**
[再検討した理由](#review2) は、この試験の構成を知らなくても §15 の購入判断まで決まることである。
任意の有限群で一度引き渡す任意長の移行を考える。必要な相手の試験本数に上限がない場合、
目標を $r$ 本とすれば、長さが $r$ に比例する手順と、有限種類の部品を高々定数倍の $r^2$ 段つないだ一つの試験で
その必要性が分かると予想する。長さに依存しない資源の予約や、比較を保つ正の和も含める。
第6問では、同じ試験が抽象化の背後で必要になる再同定の規模を測る。

| 読みたい問い | 最初に読む箇所 | 次の論点 |
| --- | --- | --- |
| 予想は正確には何か | [§11 予想9](#main) | [§12 成立する範囲](#local)、[§13 試みた三つの証明](#obstacles) |
| 合流と変更の積を保存できるか | [§10 表示変更と複製](#protocol) | [§2 最小実現](#response)、[§4 全長での計算](#automaton) |
| いつ固定本数で貼り合わせられるか | [§8 一つの因子への作用](#factors) | [§3 素数位数の接続](#interval)、[§9 候補の和](#positive) |
| 何を発注し、何枠を確保するか | [§15 保守方式の選択](#choice) | [§5 変更と復旧](#design)、[§14 一般の入力](#resources) |
| 検算と適用範囲はどこか | [§6](#tests) と [§16](#checks2) の再現手順 | [§17 先行結果と横断チェック](#scope) |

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

[紙上証明済み・査読通過] **同じ継ぎ目を二方向から測る。** $s:D\twoheadrightarrow C_p$ とする。$r_j:C_{p^j}\to C_p$ は剰余とし、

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

[紙上証明済み・査読通過] **長さを入力する前に決められること。** 複数の変換処理を直列接続する。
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

## 7　最初の判別で残った二つの問い

[開予想] **どの情報を小さな実装の試験から取り出せるか。** 定理2では、両側から生き残る比較が一つに集まるため、
非可換直既約因子を変数にすれば積の相殺を調べられる。ここから二つの問いが生じる。

1. 共有群を任意の有限群にし、同じ価格の候補が一つの公開手順に多数あっても、
   どの部分が同じ直既約因子に入るかを全長で読み、左右一箇所の反復で判定できるか。
2. 無限階数のとき、群の同型判定を用いず、必要な階数に比例するビット数の群を変更要求とする (1) だけで、その階数を検出できるか。

第一問は [§§8–9](#factors) で肯定的に解く。第二問は [§11.2](#main) の位数6の部品で破れ、二乗という新しい尺度につながる。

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

<a id="factors"></a>

## 8　複数の変更を引き渡すときに、同じ因子を追う

[紙上証明済み・査読通過] **定理4（任意の有限群での一回の引き渡し）。** 定理3の列を左右で独立に取り、切り替え位置の群を任意の有限群 $P$ とする。
n1039 §18.10 の各片の入力について、$G_{xy}=L_x\times_P R_y$ とする。以下の3条件は同値であり、判定できる。

1. $[G_{xy}]$ は無限階数である。
2. 許可語 $uv^i w$ と $u'v'^j w'$（全 $i,j\ge0$、$v,v'$ は非空）を選んで、この制限だけで無限階数となる。
3. $G_{xy}$ の一つの非可換直既約因子 $F$ が、左右両方に同時にいくらでも大きい像を持つ。
   正確には、各 $M$ に対してある $x,y,F$ で
$$
 \min\{|\operatorname{im}(F\to L_x/Z(L_x))|,\,
        |\operatorname{im}(F\to R_y/Z(R_y))|\}> M.
 \tag{14}
$$

左右で別の因子を選んではいけない。指数上限や接続前の直積分解を追加で入力する必要はない。
証明ではまず、全体の分解を知る前に (14) を有限状態で調べる。
次に、一方が小さいなら他方の大きな部分の同型類を変えずに残せることを示す。

### 8.1　因子の中心商への作用を識別する

$G$ を左右をつないだ一列と見る。$Z(G)=G\cap\prod Z(E_i)$ である。
直積射影は正規なので、各 $E_i/Z(E_i)$ で自己準同型を誘導する。
この文字ごとの写像の列を**射影の記録**とする。記録は $G/Z(G)$ 上の作用を決め、
各位置への全射性により逆も成立する。

正規自己準同型であって記録が冪等なものは、安定する冪を取れば同じ記録の直積射影になる。
実際、有限群の写像の冪の列は最終的に周期的で、十分大きな周期の倍数を取れば冪等になる。
従って可能な記録全体は補題3bと有限表の冪等性判定で正則である。

**記録の最小単位。** 一つの直既約分解 $G=\prod F_i$ を取る。正規自己準同型 $e$ が異なる因子の間に送る値は中心に入る。
従って $G/Z(G)$ 上では各因子の中で働く。直積射影なら、
$F_i$ への制限と射影の合成は正規であり、有限直既約群上では自己同型または冪零である。
中心商上で冪等でもあるから、作用は恒等または零となる。
よって記録は非可換直既約因子の部分集合と一対一に対応する。
記録の包含は両射影の合成が小さい方に一致すること、各一因子は零でない極小の記録で検出できる。
極小の記録の集合は最初の直既約分解に依存しない。対応する因子自体も、一方から他方へ射影して戻すと中心商上で恒等となる。
直既約性と Fitting 分解で往復とも自己同型だから、両因子は同型である。

特に、どの記録が非可換直既約因子一つに当たるかは、より小さい非零記録の存在を射影してから補集合を取れば正則である。
左と右の記録を別の文字に付ける。片側にある非零記録が決まると同じ語対での対応先は高々一つである。
異なる二因子の直積射影の合成は自明で、片側に同じ非零の冪等作用を残すことはできないためである。

### 8.2　有限個の長方形上で左右の記録を対応付ける

両側に非零の記録を残す因子だけを扱う。該当する一つの記録を添えた語対の言語は、決定性オートマトンで読める。
継ぎ目での状態で分けると、注記付きの左の語と注記付きの右の語の直積の有限非交和になる。
一つの状態、一つの左の語に二つの異なる左注記があれば、任意の同じ受理右注記をつないで前節の一意性に反する。
左右を交換しても同じである。空の直積は除く。従って両側に現れる因子は、その個数も一様に有界となる。

注記を忘れた各言語で左右をさらに分けると、各長方形で有効な状態の集合が一定になる。
そこでの各状態を $j$ とし、該当する因子 $F_j$ の左右の中心商への像を $A_j(x),B_j(y)$ とする。
記録の左半分は $L_x/Z(L_x)$ の自己準同型を誘導し、その像が $A_j(x)$ である。
なぜなら $G\to L_x$ は全射で、直積射影の出力を中心を法として各位置で読んだからである。
左右の像の位数は §4.3 と同じ有限状態の積で計算できる。分母として、各位置で記録の像が単位となる元に制限した群の位数を取ればよい。

さらに
$$
       |A_j(x)|\,|B_j(y)|/|P|
               \le q(F_j)\le |A_j(x)|\,|B_j(y)|.               \tag{15}
$$
実際、$G/Z(G)$ は左右の中心商の直積に指数 $|P|$ 以下で入る。
左右の記録の写像をその直積全体に施すと、全体の像は $A_j\times B_j$、部分群の像は $F_j/Z(F_j)$ となる。

### 8.3　片側が小さいとき、他方が大きくても分離できる理由

**一方の像の位数が有界な因子。** 例えば $|B_j(y)|$ が有界とする。
$R_y$ で $B_j(y)$ の逆像を $D_y$ とし、$P$ への射を制限する。全射である必要はない。
$q(D_y)\le |B_j(y)|$ である。従って定理2の末尾の議論で $D_y^\circ$ の位数が有界となる。
ここで $P$ だけを残すと、因子に射影して戻す写像が正規であるとはまだ言えない。
そこで $B_j(y)$ を有限個の代表群の一つ $B$ に同定し、**二つの射をまとめて**
$D_y\to P\times B$ として取り直す。この標識でも同じ有界性が成り立つ。
右を $B$ とこの最小実現の標識付き同型類で有限分割すれば、同じ部分の $D_y,D_{y'}$ の間には
$P$ と $B$ の値をどちらも保つ準同型が双方向にある。

左を固定したまま $F_j(x,y)$ を $L_x\times_P D_y$ に入れ、右だけをその準同型で替え、
$G_{xy'}$ から $F_j(x,y')$ へ射影する。最後の射影は、左右の中心商で既に記録の像に入っている対を動かさない。
戻りも同じ方法で作る。従って往復は両中心商で恒等、すなわち $F_j/Z(F_j)$ で恒等である。
各元を中心元だけ動かす自己準同型は正規であり、非可換直既約群上でこの往復は冪零にならない。
両方で自己同型だから元の因子は同型となる。右を有限分割した後、この因子は左だけの関数になった。

**片側だけの因子。** 左だけなら上で $B=1,D_y=Z(R_y)$ とする。どの左の記録が有効かは、
右の無注記（零記録）の語が受理に導く状態の集合だけで決まる。
この集合でも右を有限分割すれば、一斉に同じ左の因子が残る。個数が増えてもよい。

**可換直既約因子。** ここだけは中心商で検出できない。有限群 $G$ に含まれる巡回直因子 $C_{p^m}$ の重複度は
$$
 e_{p,m}(G)=\log_p|\operatorname{im}( Z(G)[p^m]\to G_{\rm ab}/p^m G_{\rm ab},
                              \ z\mapsto p^{m-1}\bar z )|.        \tag{16}
$$
直積に関して加法的で、巡回素数冪群で直接確かめられる。非可換直既約群で像が非零なら、
$z$ が位数 $p^m$ の巡回直因子を分裂させてしまう。§4.3 の $V_{p,m}$ と同じ検査である。

(16) の分子に当たる $Z(G)[p^m]$ と、その中で像が零になる部分群は正則に指定できる。
後者の条件は、ある $x\in G$ について $z^{p^{m-1}}x^{-p^m}\in G'$ であり、(9) が使える。
一般に正則に指定される部分群 $S_{xy}$ の位数は、正則な有限分割の後で左だけと右だけの関数の積となる。
実際、左への射影の位数と、左を単位に固定したときの位数を掛ければよい。
射影に許される列は右側でどれかの注記により受理まで進める状態の集合を知れば決まる。
左を単位にした場合の右側は、その左を読んだ直後の一状態を知れば決まる。
この二つの有限情報で分割する。従って (16) の指数は左右の関数の和に分かれる。
必要なら各長方形で一方の最小値を引いて他方に足し、両方を非負整数にできる。
使う素数冪は $N$ の約数だけである。

**実際に分割を計算する。** 非可換因子に使った $B$ と $D_y^\circ$ の同型類による有限分割にも手順を与える。
$B$ の位数上限は §4.3 の積の閉路を調べ、有界な場合は単純路の最大から計算できる。
$B$ の各元は $R_y$ の列のうち中心を法として辞書順最小のもので表せる。
全代表をその順で番号付けし、積表を同期して検査する。このため $D_y$ への所属と $P\times B$ への射の値は正則である。

定理2末尾の構成で $|D_y^\circ|$ の有効な上限 $M$ が出る。
具体的には $q(D_y)\le b$ なら $J$ の生成元は $b$ 個以下、$J\cap Z(D_y)$ の生成元は $b^2+1$ 個以下だから、
$|J|\le b N^{b^2+1}$。各素数冪位数 $d\mid N$ について、
中心の巡回座標は $d^{|J|}+|P\times B|$ 個残せば十分である。
この上限で全ての群と射を列挙し、命題1により $|H|\le M^2$ の試験の有限個の値で最小実現を識別できる。
各 $H,u$ での分子・分母は、全ての $H$ の元の像を同期して読んだときの受理数であり、有理数重みの有限機械で計算できる。

最後に、分母が正で比が有限値なら、その各値の逆像は正則である（n1039 §18.10.2）。
理由は、分母を払ったそれぞれの等式が機械の到達行に対する線形式であり、
到達行全体を含む最小の有限個の部分空間の和集合が各文字で閉じることによる。
最小性には有限和集合の降鎖条件を使う。各部分空間は有限個の真部分空間で覆えないので、
次元の大きい方から包含極大な成分数を数えればよい。一成分が二つの値の等式に入れば、
その成分で分母は零となるため対象語の終状態にならない。
ここで存在だけに頼る必要もない。正則な分割と各部分の候補群を列挙し、
有限個の等式を各部分で検証する。等式の検証は差を取った線形表現で到達行の張る空間の基底を増やし、
終端列が基底上で零かを調べれば停止する。正しい分割が存在するからこの探索も停止する。

従って (14) が成立しなければ、有限個の正則な長方形に分け、全直既約因子を重複度込みで
行だけと列だけの関数に分けられる。どの非空長方形も階数1である。
各部分で実際の基準語を一つずつ選べば (N11) と (13) による試験が構成できる。
この本数は上界である。最小本数は行列の階数であり、分割数が常に最小とは言えない。

### 8.4　両側から大きいとき、同じ二つの反復が任意階数を検出する

(14) は、§8.2 のいずれかの長方形のいずれかの $j$ で、$|A_j|$ と $|B_j|$ がそれぞれ非有界であることに等しい。
左右で積が1より大きい閉路を選べばよいので、この条件は判定できる。
この両閉路を独立に繰り返す。全ての有効な $j$ の記録と有限状態の積を同時に追ってから閉路を選ぶ。
一語対にある複数の記録は各々一意なので、元の語に戻した後もそれぞれの値は同じである。

ここで、片側が有界な因子、片側だけの因子、可換因子は §8.3 で行・列因子として取り除ける。
有限分割の一組へ無限部分列を取ればよい。残りはいずれも両側で指数的に増える。
反復回数を $i,j$ として残る各因子 $t$ で
$\log |A_t|=a_t+\lambda_t i,\ \log |B_t|=b_t+\mu_t j$ と書ける。
少なくとも一つで $\lambda_t,\mu_t>0$。片側の傾きが零のものも §8.3 により外しておく。
従って
$$
       \max_t(\lambda_t+\mu_t)>\max_t\{\lambda_t,\mu_t\}.
$$
左右で同じ反復回数を選び、有限分割で同じ長方形に入る無限部分列を取る。
その中で次の回数を十分大きくすれば、(15) により新しい右下成分には、
旧部分および同じ行・列の他の成分のどの因子より大きい中心商を持つ直既約因子がある。
その変数を含むのは右下だけなので行列式が非零になる。これを反復して2を得る。
2から1は制限、1から3は §8.3 の対偶である。□

<a id="positive"></a>

## 9　同じ価格で実行できる多数の候補を足す

[紙上証明済み・査読通過] **定理5（正の和）。** 公開語 $x$ に対して、同じ長さの内部記録 $\xi$ を全て取る。
許される $(x,\xi)$ の関係は正則とする。$\xi$ には手順・候補名・各位置で使う有限表の選択を含めてよい。
右側も同様に $(y,\eta)$ を取る。有限個の型ごとに両側の記録を独立に組み合わせ、
各組を一つの同型類として数える。接合時の有限個の分岐は型に含める。異なる同型類間に射を足さない。
費用は型ごとに左右別の非負整数の和とし、重みは正の有理数の積でよい。
固定した資源上限や実測ピークを適用した後も、これらの正則性と分離があるとする。
$$
 F(x,y)=\sum_{\xi,\eta} a_\xi b_\eta z^{c_\xi+d_\eta}
                       [L_\xi\times_P R_\eta].                   \tag{17}
$$
添字に型と公開語を含めた。位数や価格の上限を語長に独立には課さない。

(17) の無限階数、公開語の左右一箇所ずつの反復での無限階数、
およびある型の内部記録での (14) は同値である。
従って、最小費用を取る前に合成する n1039 (N1) の有限試験可能性をこの範囲で判定できる。
価格ごとに候補を数える場合は $a_\xi=b_\eta=1$ でよい。

**上からの評価。** (14) がどの型にもなければ、定理4で内部記録の行列は有限階数。
行と列の関数の積の有限和に書いてから片ごとに足せばよい。
逆向きには、安易に一つの内部記録を選んではいけない。
公開語は内部のどれを使ったかを教えてくれず、行列式の展開では項が消える可能性がある。

### 9.1　一因子を数えれば打ち消しの影響を抑えられる

重みを正にしたまま $z=1$ にしても (17) の三条件は同値である。さらに (14) のとき、
**ある固定の反復対で、各側の反復回数 $0,\ldots,n-1$ の行列の階数は $n-O(1)$ 以上**になる。
ここでは最初から $z=1$ にする。特殊化は階数を上げないから、元の (17) にも同じ下界が成り立つ。

非可換直既約因子 $J$ の変数を $1+t\,e_{q(J)}$ に、可換因子を1に送る。$t,e_2,e_3,\ldots$ は独立な不定元とする。
得た行列を $F_t$ とし、その一次係数を
$$
 D(x,y) = \sum_{\xi,\eta} a_\xi b_\eta
                 \sum_{J\text{ 非可換直既約}} e_{q(J)}               \tag{18}
$$
と書く。一組の接続群の中で同型な因子も重複度の数だけ数える。

任意の有限部分行列で、型の数を $b$ とすれば
$$
 \operatorname{rank} D
 \ \le\ \operatorname{rank} F_t+\operatorname{rank} F_0
 \ \le\ \operatorname{rank} (F|_{z=1})+b.                           \tag{19}
$$
実際、$(F_t-F_0)/t$ は多項式であり、$t=0$ にしたときの階数は小行列式により元の階数以下である。
$F_0$ は型ごとに左右独立な重みの総和の積を足したものである。
(13) に直接代入すると分母が零になり得るが、(19) ではこの危険がない。

(18) から、片側だけの因子と、§8.2 の各長方形で片側の像の位数が有界な因子の寄与を引いたものを $D_+$ とする。
引く分は §8.3 の有限分割上で片側だけの関数となる。重みを掛けて内部語について片側ずつ合計しても、階数はある定数 $b'$ 以下である。
この議論は、内部のどの案を選ぶか公開語からは分からない場合にも使える。

### 9.2　どれだけ速く大きな比較が見えるか

$D_+$ に残る各型・各長方形・各因子の組を $j$ とする。
$\log |A_j|,\log |B_j|$ の一文字当たりの最大閉路平均をそれぞれ $\alpha_j,\beta_j$ とする。
受理に使える閉路だけを取り、記録付きの語で計算する。各最大は単純閉路で達成され、どちらも正である。
閉路を除けば長さが有界なため、(15) より、対応する全ての $e_d$ に
$$
          \log d\le \alpha_j |x|+\beta_j |y|+C_0                     \tag{20}
$$
が成り立つ。有限個の組で同じ $C_0$ を使える。

$\alpha_j+\beta_j$ が最大の組を一つ取り、この和を $\gamma$ とする。左右でそれぞれ最大の閉路を選ぶ。
両長の公倍数 $l$ を一周期とし、選んだ閉路を繰り返して公開語へ戻す。
長方形なので左右独立に実行できる。語長は $l i+c,\ l k+c'$ と書ける。
$i=k$ でのこの組には $\log d\ge \gamma l i-C_1$ を満たす項が実在する。
他の候補による寄与も全て正なので、その $e_d$ は消えない。

$\rho=\min_j\{\alpha_j,\beta_j\}>0$ とする。周期をさらに共通の定数倍にし、
$\rho l>C_1+C_0+\max_j(\alpha_j c+\beta_j c')$ とする。
反復回数が両方 $i$ 以下で、少なくとも一方が $i-1$ 以下なら、(20) により $\log d<\gamma l i-C_1$ である。
従って右下にしか現れない変数がある。階数1の出発点では項の存在を使い、
順にこの変数の係数を取れば $D_+$ の $n$ 次行列式が全て非零と分かる。
(19) より $F|_{z=1}$ の同じ部分の階数は $n-b-b'$ 以上である。これで定理5を得た。□

[反証済み no-go] **どの制限が要るか。** 負の重みを自由にすると同じ候補に正負を付けて零にできる。
最小価格だけ先に残すと、価格1の大きい因子が価格0の自明群で隠れる。
一つの引き渡しを左右の記号の同時読みの無制限な反復に替えると n1039 N12 が成立する。
この場合には (14) に使った独立な正則言語の組に分けられず、一箇所反復から全行列の有限階数は出ない。

**許可語の正則性だけを外す。** 一文字 $\mathfrak S_3\to C_2$ の符号を全ての段で共有し、
両側とも $2^k$ 段だけを許す。§11.2 の直既約性と右下の変数で (14) も無限階数も残る。
ところがどの非空の固定反復でも、回数 $0,\ldots,Cr$ のうち許可される行は高々 $O(\log r)$ 本である。
禁止対に零を返しても (31) は成立しない。許可長の穴が原因であり、文字の群は一種類で足りる。

**文字の有限性だけを外す。** 一段の選択として全ての剰余 $C_{p^i}\to C_p$ を許す（$i\ge1$）。
左右の選択を独立とし、制御は各側一文字を読むだけとする。
$i\ge j$ のとき $(1,1),(0,p)$ で接続群が $C_{p^i}\times C_{p^{j-1}}$ に分かれる。
行・列の元の群を割ると成分は $[C_{p^{k-1}}]/[C_{p^k}]$、$k=\min(i,j)$ である。
後ろから隣接行の差を取れば三角で対角が全て非零となる。可換群だけで無限階数だから (14) は必要条件でなくなる。
任意の固定有限部品の試験では指数に上限があり、十分大きい $i$ では $H\to C_{p^i}$ は全て可視像零になる。
従って (30) で得る階数にも一様上限がある。

<a id="protocol"></a>

## 10　仕様の表示を替え、同じ処理を複製すると、どの変更が可能になるか

[紙上証明済み・査読通過] **問題9.18 の入力をそのまま使う。** まず名前付きグラフの各辺に逆を付け、経路 Law と逆の関係で割った groupoid を $\Pi$ とする。
状態は関手 $X:\Pi\to\mathrm{FinSet}$、可視変更は $\Pi$ 上に作用する群 $P$ である。
$g\in P$ の持ち上げは $a_g:X\Rightarrow X\circ g$ という自然同型であり、
$a_{gh,x}=a_{g,hx}a_{h,x}$ を満たすように一斉に選ぶ。再同定は全頂点でこの選択を移す自然同型である。
以下の計算手順ではグラフ、状態、$P$ を有限とする。$\Pi$ の射集合を有限と仮定しない。
経路で結ばれた全状態の軌道は、与えられた辺とその逆だけで計算できる。

**定理6（軌道の個数で解く整合選択）。** $X$ を一つの状態から全ての経路で移れる範囲に分ける。
すなわち、対象をまたいで状態を直和に集め、辺の両向きの作用による連結成分ごとに一つの部分関手を作る。
各部分関手を推移的と呼ぶ。次のデータだけで、全持ち上げとその間の射が構成できる。

1. 推移的な同型型の $P$ 軌道ごとに、各型の出現数は等しくなければならない。現れない型も零として数える。
   代表を $Y$、共通の出現数を $m$、型を保つ可視部分群を $T\le P$ とする。
2. 代表一個だけから $D=\{(g,a)\mid g\in T,\ a:Y\simeq Y\circ g\}$ を第9章の積で作り、
   $s:D\twoheadrightarrow T,\ K=\ker s$ とする。$s$ が単射になる部分群 $S\le D$ を $D$ 共役で分ける。
   各共役類について
$$
      A=s(S),\qquad d_S=[T:A],\qquad
      R_S=N_D(S)/S \ \xrightarrow{\;\bar s\;}\ N_T(A)/A           \tag{21}
$$
   を記録する。ここで $N$ は正規化群である。
3. 代表ごとに独立に、次の非負整数解を**全て**取る。
$$
          \sum_{[S]} d_S n_S=m,\qquad
          \operatorname{Aut}=\prod_{[S]} (R_S\wr\mathfrak S_{n_S}).   \tag{22}
$$
   一解が再同定を除いた一選択である。自己同型は右の群で、同じ型の間の置換と各軌道の再同定を合わせた輪積を使う。
   代表をまたぐときは各結果を直積する。特に必要な最小の正の個数は $\min_S d_S$ である。

**証明。** 整合した持ち上げがあれば可視変更は推移成分を置換し、同じ軌道の型は等しい回数だけ現れる。
代表の型の成分全体への $T$ の持ち上げを一つ選べば、他の型へは $P/T$ の代表ごとに成分の対応と同型を取り、そこへ運んで構成できる。
具体的に、型 $b$ へ運ぶ元 $h_b$ とその移動 $t_b$ を一つずつ固定し、代表のところは恒等とする。
型 $b$ での $p$ の移動を $t_{pb}\,a_{h_{pb}^{-1}ph_b}\,t_b^{-1}$ とする。隣り合う $t$ が消えるので積を保つ。
任意の解は自分の $h_b$ での移動を使えばこの形である。
二解間の射も、代表上の射を両解の $h_b$ の移動で挟めば全ての型へ一意に延びる。これで groupoid 同値を得る。

従って $Y$ の同型な $m$ 個のコピーだけで考える。番号集合を $I$ とし、
$T$ が番号上に作用し、$g$ による $x\to gx$ の移動に $s(\ell(g,x))=g$ となる $\ell(g,x)\in D$ を付ける。
求める式は $\ell(gh,x)=\ell(g,hx)\ell(h,x)$ である。核による再同定では番号の置換も許す。
一つの番号軌道で基点を選び、$I_0=T/A$ とする。基点を保つ移動は $A$ の切断 $\tau$ で、
$S=\tau(A)$ が2の部分群である。$r_x A=x,\ s(u_x)=r_x$ を基点では単位元として選ぶと
$$
                 \ell(g,x)=u_{gx}\,\tau(r_{gx}^{-1}g r_x)\,u_x^{-1}.
                 \tag{23}
$$
これも全解を与える。使う $r_x$ を固定したとき、与えられた解からは $u_x=\ell(r_x,A)$ を取ればよい。
基点とその上の同型を変えると $S$ は $D$ 共役で動き、任意のその共役が起きる。

積の向きも確かめておく。この軌道の各番号に、基点からそこまでの移動を核による変更も含めて全て置き、
基点での $S$ による前合成を同一視すると、$D/S\to T/A$ を得る。
各ファイバーは $K$ の左作用で自由推移的である。$D$ の左作用は番号と移動の全対応を記録する。
実際、$u_x S$ を取れば $d u_x S=k u_{s(d)x}S$ を満たす $k$ が一意で、
$d^{-1}k u_{s(d)x}S=u_x S$ から $k^{-1}d=\ell(s(d),x)$ となる。
番号の対応 $x\mapsto x'$ と再同定の成分 $a_x\in K$ があるとする。
$D$ 集合の間で $k u_x S\mapsto k a_x^{-1}u'_{x'} S'$ と送る。
上の $k$ の表示を使うと、この写像の $D$ 同変性は
$a_{gx}\ell(g,x)=\ell'(g,x')a_x$ と番号の同変性に一致する。
逆に $K$ の自由推移性から、各ファイバーでこの形が一意に決まる。
従って番号と状態の再同定はこの $D$ 集合の同型と一対一である。
自己同型を $nS$ による右からの逆乗算 $dS\mapsto dn^{-1}S$ と書けば積が保たれ、
番号上では $s(n)$ による右からの逆乗算となる。これで (21) の群と射を得る。
最後に等しい軌道間の全ての置換を許すと (22) である。□

**選択を個別の名前に戻す。** 代表の型では再同定を行う群全体が $K\wr\mathfrak S_m$ であり、
各解の軌道の大きさは $|K|^m m!/|\operatorname{Aut}|$ となる。各軌道上で基準の移動を保管すれば、
二解間の射は基準解の自己同型をその移動で挟んだもの全体である。特に選択数は
$$
 |K|^m m!\,[z^m]\exp\left(\sum_{[S]}z^{d_S}/|R_S|\right).         \tag{24}
$$
全ての $m$ に同じ有限表を使える。一個ずつ全自己同型を列挙する方法や、
n1038 §3.2 の各全体核に対する外部自己同型の持ち上げを、複製数を増やすたびに解き直す必要はない。
実装が複数の推移型を既に持つ場合には**複製する前の状態に直接**1–3を適用する。
空の状態関手では空積の一解となる。

### 10.1　経路の表示変更に対する必要十分条件

[紙上証明済み・査読通過] **定理7（どの表示変更が整合選択と再同定を保存するか）。**
経路と Law を変える関手 $U:\Pi'\to\Pi$ に沿って、状態の自然同型 $\eta:X'\simeq XU$ と、
各可視変更について自然な経路同型
$$
 \theta_{g,x}:U(gx)\longrightarrow gU(x),\qquad
 \theta_{gh,x}=g\theta_{h,x}\circ\theta_{g,hx},\quad\theta_{1,x}=1
 \tag{25}
$$
を与える。$U$ が同値であること、辺を定義で追加したこと、あるいは全ての可視変更が持ち上がることを要求しない。
可視群そのものを変えるときは、指定した準同型 $P'\to P$ で元の作用を引き戻して $P'$ 上で比較する。
以下で $P$ はこうして比較するときの可視群を指す。

$D,D'$ をそれぞれ**全体**の持ち上げの群、$I,I'\le P$ を像、$K,K'$ を核とする。$g$ の移動の制限
$$
   (\Phi a)_{g,x}=\eta_{gx}^{-1} X(\theta_{g,x}^{-1})\,a_{g,Ux}\,\eta_x
   \tag{26}
$$
は $P$ 上の準同型 $D\to D'$ を与える。従って $I\le I'$。
比較したい観測に応じて次の三つの判定を使い分ける。

| 保存を求める全範囲 | (26) が各解 groupoid の同値を与える必要十分条件 |
| --- | --- |
| 全ての可視部分群 $Q\le P$ の整合選択 | $K\to K'$ が同型で、$D'$ で同じ位数の元へ戻せる全ての $g\in I'$ が $I$ に入る |
| 任意の有限群 $H$ と変更要求 $u:H\to P$ | $K\to K'$ が同型で $I=I'$ |
| 全ての $Q\le P$、全ての個数の一括複製 | 同じく $K\to K'$ が同型で $I=I'$ |

一括複製とは、各移動で全状態に共通のコピー番号の置換を使い、コピーごとに元の移動を一つ行うことである。
一つの推移型一個から出発する場合は可逆な辺だけでこの性質が従う。複数型で番号全体を連動させるときはこれを Law に置く。
番号は再同定でも一括で置換できる。実装の群は $D^{\times_P m}\rtimes\mathfrak S_m$ となる。

**証明。** (26) の二つの移動を合成し、$a$ の自然性を使って中間の経路を移すと、(25) により元の積の制限となる。
再同定をこの準同型で送れば、その合成も保つ。二回の表示変更は二つの $\eta$ と $\theta$ を順に合成したものに一致する。
$U$ が同値なら関手を制限する操作は自然同型の集合上で全単射なので $\Phi$ は同型である。

三行とも、まず $Q=1$ または $H=1$、複製は1個で、ただ一対象の自己同型群を比べると $K\to K'$ が同型でなければならない。
これは比較の本数の一致だけでは足りない。以後この同型を仮定する。
$\Phi$ は単射で、$I$ 上では各非空ファイバーが核の torsor だから $D$ を $D'|_I$ に同定する。
第一行で $g\notin I$ が同じ位数に戻れば $\langle g\rangle$ で新しい切断がある。
逆に $Q$ の切断があれば各 $g\in Q$ に対して同位数の持ち上げがある。従って条件の下では $Q\le I$ となり、
各選択と再同定が一意に戻る。第二行で $g\in I'\setminus I$ があれば、$g$ に写る任意の元で生成された巡回群を $H$ とすればよい。
第三行は同じ $g$ に対し $Q=\langle g\rangle$ をコピー上で自由推移的に動かせば (23) が使える。
逆に $I=I'$ なら $\Phi$ は同型で、(23) の全ての値と番号がそのまま対応する。□

**最初に違いが出る複製数。** 核は既に同型とする。全ての $Q$ と $m\le M$ に対する第三行の検査には、
次の整数が $M$ を超えるか調べればよい。空の最小値を無限とする。
$$
  \min_{g\in I'\setminus I}\ \
    \min_{\substack{d\mid o(g)\\
      \exists v\in D',\ s'(v)=g^d,\ v^{o(g)/d}=1}} d .             \tag{27}
$$
実際、初めて変わる $Q$ に $g\notin I$ があれば $\langle g\rangle$ に制限し、番号の一軌道にさらに制限できる。
長さ $d$ の軌道の安定部分群は $\langle g^d\rangle$ なので、(23) はまさに (27) の条件である。
逆にその一軌道だけで差が付く。従って個数の上限を決めない場合の表示の比較を、原始グラフの根と巡回群からの試験で判定できる。

**上限に達する族。** $P=C_{p^a}$、$D'=C_{p^{a+1}}$ を剰余で写し、$D$ を $pP$ 上の逆像とする。
どの非自明な部分群も $D'$ で切断を持たない。第一行では差が出ず、(27) は $p^a$ となる。
これを表だけの例にしないため、$D'$ に n1038 §9.1 の右乗法グラフを使う。
元のグラフに、$P/pP$ で添字を付けた孤立した頂点と各二つのループを加える。
零剰余の頂点だけ状態を一点、他を三点とし、後者のループを互換と三巡回とする。
$P$ は剰余を移しループの二つの名前を保つ。三点上の二置換の共通中心化群は自明だから
核は変わらず、可視像は $pP$ に減る。追加した部分を忘れる制限が求める $\Phi$ である。
両群に同じ非可換群を直積しても、射は第一成分を通すのでこの差は保たれる。

[反証済み no-go] **(25) の各 $g$ の同型だけでは足りない。** $K=C_2\times\mathfrak S_3$ の第一因子の生成元を $z$ とする。
二頂点 $x,y\in\mathbf F_2$ の間に $t\in K$ ごとの辺 $(x,y,t)$ を置き、状態 $K$ に右乗法 $k\mapsto kt$ で作用させる。
合成を右乗法の積にする Law を課す。可視の対合は両端に1を足し、辺の $t$ を $z^{j(x+y)}t$ にする（$j=0,1$）。
二作用は同じグラフで各可視元別には自然同型である。実際、二つの対合の間に成分 $z^x$ を取れる。
しかし二回の比較が $z$ を残す。持ち上げは頂点 $x$ の状態を $k\mapsto b k z^{jx}$ とし、
二乗は $b^2 z^j$ の左乗法となる。従って切断は8本と0本である。

### 10.2　同じ個数で移れるのに引き渡せない場合

[紙上証明済み・査読通過] **非可換核の判別。** [第二の事前予測](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8594#issuecomment-8183410434)
の $D_8\times\mathfrak S_3,\ Q_8\times\mathfrak S_3$ を取る。$D_8$ は位数8の二面体群とし、$P=C_2^2$ に第一因子の中心商で写す。
核は同じ $C_2\times\mathfrak S_3$ で、どちらも一個では切断できない。
右乗法表示では全状態が一つの推移型なので、(22) はコピー番号を特別に規定しなくても使える。

二面体群の回転を $r$、反射を $f$ とする。
$\langle\bar r\rangle$ 上では同じ位数に戻らない。残る二直線ではそれぞれ反射二つが共役で移り合い、
第二因子の選択は単位と互換に分かれる。従って各直線で2型、(21) の群は $C_2\times\mathfrak S_3$ と $C_2^2$、
その番号への像はともに自明である。これは反射の正規化群がその中心化群 $\langle f,r^2\rangle$ または
$\langle rf,r^2\rangle$ であることから従う。四元数群ではどの直線も持ち上がらない。
両入力とも自由な4点軌道は一型、群は $D$ 自身である。従って

| 原始入力 | 可能な正の個数 | 2個での全選択と類数 | 4個での全選択と類数 |
| --- | --- | ---: | ---: |
| 二面体の側 | 2の倍数 | 192本、4類 | 120960本、11類 |
| 四元数の側 | 4の倍数 | 0本、0類 | 10368本、1類 |

(24) の指数はそれぞれ $\tfrac23 z^2+z^4/48,\ z^4/48$ である。
二面体の側で $P$ の名前を付け替え、許されない直線を3段で異なるものにする。
同じ $P$ 集合を全段に渡すには、その各軌道で同じ安定部分群を使える必要がある。逆にそれで十分である。
各対なら共通の直線が一本残り2個でよい。三段では自由軌道だけになり4個要る。

**再同定を残す理由。** ある番号作用 $I$ に固定した各段の解について、その自己同型群を $R_i$、
番号への射を $R_i\to\Gamma=\operatorname{Aut}_P(I)$ とする。
段間での同定を一辺ごとに $\gamma_{ij}\in\Gamma$ と記録する。射は $r_i\in R_i$ を選び、
$\gamma_{ij}$ を $\bar r_j\gamma_{ij}\bar r_i^{-1}$ に移す。木では番号への写像が全て全射なら、
根から順に同定を単位にできる。残る自己同型は $\bar r_i=\bar r_j$ の全組である。
一方、上の二面体の2点軌道だけを $n$ 段で使えば、各像は自明で $\Gamma=C_2$ だから、
木の同定の全 $2^{n-1}$ 通りが別の類となる。この $n-1$ ビットは**どの類を採ったか**を指定する費用である。
類数だけならべきで表せる。閉路で経路によらない対応を求める場合はさらに一周の積を検査する必要がある。

### 10.3　整合選択から比較の試験へ、比較の試験から整合選択へ

[紙上証明済み・査読通過] **自由軌道での復元。** $s:D\twoheadrightarrow P$ の実現で一括複製を許し、番号を $P$ の自由推移軌道にする。
$S=1$ の (21) は
$$
                   R_1\longrightarrow\operatorname{Aut}_P(P)
                        \quad\simeq\quad D\xrightarrow{s}P.        \tag{28}
$$
従って、**自由軌道一つの整合選択における全再同定と番号への射**から、
元の核と他の全複製数での選択・比較が復元できる。単体で切断がなくても使える。
(23) の任意の基準解でよい。複製の試験で既に同じ番号の付け替えをした二人の間で比較を行うと、(28) のファイバー積になる。
これは、移行で比較を貼り合わせる操作そのものである。

また、番号の再同定 $u:H\to P$ を積まで指定して、詳細で実行できる仕方を核で割って数える。
各軌道に安定化群位数の逆数を付けた合計は
$$
       \sum_{[v]\in\operatorname{Lift}_D(u)/K}\frac{1}{|C_K(v(H))|}
                =\frac{L_D(H,u)}{|K|}.                          \tag{29}
$$
同じ $H$ で全ての $u$ にわたる和で割れば (1) である。従って (3) は、
問題9.18 の解に対して**番号の再同定を同時に要求したときの相対頻度**を保つ最小核である。
元の名前を保たず全群を取り替えてもよく、最小値は実現可能である。
全ての射を同値まで戻したければ (28) の情報が要る。この場合には単位の上の群も保存するので、核の位数を縮めることはできない。
n1038 §16.1 (46) の全数の反転と、(29) を正規化したときの最小化はこの点で分かれる。

**定理8（同じ仕様の全実装を互いに引き渡す検査）。** 定理3の任意長の正則な族を取り、
各許可語 $x$ の実現を $D_x\twoheadrightarrow P$ とする。任意の $x,y$ を相互に接続できるとする。次は同値である。

1. (29) の相対頻度を全ての変更要求で保存できる実装の最小核が一様有界である。
2. $D_x^\circ$ の標識付き同型類が有限種類である。
3. 番号を揃えた自由軌道の解の再同定群 $[D_x\times_P D_y]$ は有限階数である。
4. 一箇所ずつのどんな反復でも、同再同定群の行列は有限階数である。

**証明。** 1と2は (3) と有限性、2から3は行・列の独立な直積因子の除去で従う。3と4の同値は定理4による。
3から1には N15 で左右の正則有限分割の共通細分を取る。同じ部分にある $x,y$ で
$$
  [D_x\times_P D_x]\,[D_y\times_P D_y]
             =[D_x\times_P D_y]^2 .
$$
任意の $H$ からの準同型数で評価し、分母を除けば (2) の二分布について Cauchy–Schwarz の等号が成立する。
両者の総和は1なので分布は等しい。命題1で同じ最小実現となる。□

従って核が非有界なら、定理3で中間層を増やしても消せないビット数がある一箇所の反復で少なくとも線形に増え、
定理5で実際の相手による試験の必要本数もある反復対で少なくとも線形に増える。
実際、定理3の反復に族を限定しても1は偽だから、同じ反復の中で後者の反復対を取れる。
(3) の観測を**単体の可否**まで落としては逆向きは成り立たない。
例えば全ての $D_n=C_3^n\rtimes C_2$ で反転役を選べるが、§11 の通り最小核は $3^n$ である。

### 10.4　別々の仕様を引き渡すときに細分で消せない費用

[紙上証明済み・査読通過] **命題8a。** $G=L\times_P R$ に共通の標識 $\sigma:G\to P$ を付ける。
非可換直既約因子 $F$ が左右の中心商へともに非自明に作用し、その像を $A,B$ とする。
このとき、(29) の相対頻度を保つ**どの**全体実現にも $F$ と同型な直積因子がある。特に
$$
        \kappa(\sigma)\ \ge\ |F|/|P|\
             \ge\ |A|\,|B|/|P|^2 .                               \tag{29a}
$$
さらに、(14) で使う左右の像の位数の対は、各片の正規化された (29) だけで、
両方に非自明に作用する因子について重複度ごとに決まる。

**証明。** 単独で標識が消える非可換直既約因子を $F_0$ とし、その直積射影を $e$ とする。
$f=(x,y)\in F_0$ に対し $(x,1),(1,y)$ はどちらも $G$ に入る。
$f\mapsto e(x,1)$ と $f\mapsto e(1,y)$ は $F_0$ の共役と可換する自己準同型で、その積は恒等である。
前者は右の中心商で自明、後者は左の中心商で自明である。実際、各射影の核は
正規自己準同型でその側の中心に送られる（§4.2）。
従って前者は左右の中心商でそれぞれ恒等と零を誘導する。
両方の像が非自明なら、この自己準同型は冪零でも同型でもない。直既約性と Fitting 分解に反する。

最小実現と除去した部分の直既約分解を取る。§8.1 で、元の $F$ に対応する極小の記録と同じ型の因子が必ず一つある。
両側で非自明だから、上の議論によりこれは除去した部分には入らない。
命題1、(15) で (29a) を得る。
逆に、$L,R$ それぞれから先に除去した部分は $G$ でも片側だけの直積因子になる。
除去後に接続して両側に作用する因子の記録は元の両側にそのまま延びる。
従って両側の最小実現の標識付き同型類から、求める位数の対は全て戻る。
これは各片での (29) の相対頻度から命題1で決まる。□

(14) から §9.2 の反復対を選ぶと、同じ反復回数 $i$ で両側の像の対数がともに一次で増える候補がある。
そのため、同じ手順対で (29a) が全体の核のビット数の一次下界を与える。
正規化の分母を捨てても、各内部候補を別々に保持すれば、(14) を通じて有限試験の**可否**は分かる。
一方で価格別の群そのものの復元には分母側の情報が要る。
全体の最小核が大きいことだけから (14) を結論することはできない。§16 の二軸の入れ替えが反例になる。
これが、左右別々の規模から、同じ比較が両側で行う作用に移った理由である。

<a id="main"></a>

## 11　比較を引き渡す部品から、その不足を検出する試験も組めるか

[開予想] **主張。** 入力は (17) とする。部品は有限群と両端への二つの全射であり、試験の部品にも全く同じ形式を使う。
$F_H$ は (17) の価格変数を1にし、**一個の同じ**有限群 $H$ からの準同型数で全ての群変数を評価した数値行列とする。
各内部語で (1) を使えば
$$
 F_H(x,y)=\sum_{\xi,\eta} a_\xi b_\eta
                  \sum_{u:H\to P} L_{L_\xi}(H,u)L_{R_\eta}(H,u).
 \tag{30}
$$
型ごとに $P$ が違ってもよい。実装の側では (28) への一つの変更要求の形 $H$ を決め、番号上の全ての $u$ を測る。
移行の側では手順 $x,y$ を指定して、同じ $H$ の積を同時に保つ再同定を数える。

**予想9。** 次の三条件は同値である。

1. 固定本数の相手の手順による (13) で、費用と再同定を含む全応答を復元できない。
2. 一つの非可換直既約因子の作用が左右で同時にいくらでも大きくなる。すなわち (14) がある型で成り立つ。
3. 左右それぞれで反復位置を一つ決め、試験部品の有限集合 $\mathcal B$ と定数 $C$ を決められる。
   すると**全ての目標階数** $r\ge1$ に対し、$\mathcal B$ の部品を $Cr^2$ 個以下つないだ一個の $H_r$ があり、
$$
 \operatorname{rank}_{\mathbb Q}
     \left(F_{H_r}(uv^i w,\ u'v'^j w')\right)_{0\le i,j\le Cr}
                   \ \ge\ r .                                   \tag{31}
$$

二つの反復語 $v,v'$ は非空とし、六語・部品の種類とその両端の群・定数は入力だけから一度決める。
試験の列自体は $r$ ごとに選べる。長さは試験群の**構成に使う段数**で、(30) を計算する時間や、群の積表を展開した大きさではない。
$H_r$ の一文字が元のサービスで使われたものと同じであることまでは求めない。
これは存在の主張である。所与の設備で足りるかを決める手順や、一般の入力から部品集合と定数を計算する手順は含まない。
各段の変更の仕方を有限の語彙で指定し、$r$ に応じて新たな種類の Law や大きな引き渡し群を調達しなくて済むかを問う。

**第6問での読み方。** 定理8の族では1を「仕様を満たすために必要な (3) が非有界」と置き換えてよい。
この場合 (30) は Gram 行列の部分である。従って3は、実装の表示をどう変えても残る最小核の増大を、
**同じ変更試験で得た $r$ 本以上の線形独立な持ち上げ分布**から検出できると主張する。
逆に、そのような検出ができれば定理8により核を一様に小さくできない。内積にする前の分布の独立性は (31) から従う。
同じ実装族で行と列の和集合を取れば Gram 行列自体でも確認できる。
例えば $P$ 上で核位数が $k$ 以下の全射の同型類数を $N_P(k)$ とすれば、これは有限表から計算できる。
$r>N_P(k)$ の独立な分布を検出すれば、試した実装の少なくとも一つで (3) が $k$ を超える。
一つの試験に固定すると $\operatorname{Hom}(H,P)$ の元の数が階数の上界となり、全ての $r$ には届かない。

**第8問での読み方。** 異なる仕様の双方に大きな核があっても、それぞれ別の変更にしか作用しなければ (31) は起きない。
(31) が成り立てば $r-1$ 本以下の固定係数の積和では不足する。この結論は価格・分岐・公開候補を戻した (17) にも及ぶ。
ある小行列式が特殊化後も非零だからである。無限階数の**有無**は既に定理5で決まり、
予想で新たに得るものは、限られた種類の試験設備によってその不足を実例で任意の水準まで証明できるという保証である。

### 11.1　試験群の位数だけなら二乗で足りる

[紙上証明済み・査読通過] **定理10。** 条件1と2は同値であり、3から1が従う。さらに3の「$\mathcal B$ の部品を $Cr^2$ 個以下つないだ」を
「$\log_2|H_r|\le Cr^2$ の任意の有限群から選んだ」に替えれば三つとも同値である。
実際には、ある $r$ 個の接続群の直積の**部分群**から選べる。

**証明。** 残るのは2からの構成である。定理5により決めた反復対で $z=1$ とし、
両方の反復回数を $O(r)$ まで動かす。一つの非零な $r$ 次小行列式を展開し、同じ群の項をまとめると
$\sum_T c_T[T]\ne0$ を得る。各 $T$ は長さ $O(r)$ の列の群 $r$ 個の直積なので、$\log_2|T|=O(r^2)$ である。
これらの $T$ とその全部分群を同型を除いて並べる。
行を $H$、列を $T$ とする準同型数の正方行列は、各像 $J$ への全射数、$1/|\operatorname{Aut}(J)|$、
$J$ からの単射数の三行列の積である。部分群で閉じているので像が全て含まれる。
位数順の三角行列と対角行列で各対角は非零なので、ある行で $\sum_T c_T|\operatorname{Hom}(H,T)|\ne0$ となる。
直積に対する乗法性により、**この一行だけで**求める小行列式が非零となる。□

この論法には二つの段階がある。まず正の和の中で一つの非可換因子を数えることで、
必要な手順の長さを一次に抑えた。その後に初めて n1039 N3 型の反転を使った。
$T$ 自身は自明な引き渡し群を挟めば一列にできる。部分群の全てについて同じことを言うには別の論証が要る。

### 11.2　二乗が要る仕組みと、有限種類の部品を使う費用

[紙上証明済み・査読通過] **定理11（反復ごとに同じ変更を保つ場合の鋭い値）。**
相異なる素数 $p,\ell$ を取り、$f$ を $\ell$ を法とする $p$ の乗法位数、$q=p^f$ とする。
$\mathbb F_q$ の乗法群で位数 $\ell$ の $\zeta$ を固定する。
$$
       E_j=(\mathbb F_q^j,+)\rtimes C_\ell,\qquad
       1\in C_\ell\text{ の作用は }\zeta\text{ 倍}.
$$
部品 $E_1$ の両端で同じ $C_\ell$ への射を使い、各側で $i,j\ge1$ 回つなぐ。外端は自明群としてよい。
$G_{ij}=E_{i+j}$ である。$E_j$ は $j>0$ で中心が自明な直既約群である。
実際、非零の可視像を持つ正規部分群は、加法群との交換子でその全体を含む。従って他の直積因子は自明である。
これで (14) と $\kappa(E_j)=q^j$ がともに出る。

$r\ge2$ とし、$T_r=(r-1)(r-2)/2$ と置く。左上 $r$ 行 $r$ 列の数値行列に階数 $r$ を与える試験群の最小位数は
$$
                 \boxed{q^{T_r}\,
                        \ell^{\,\lceil\log_\ell(1+f(r-1))\rceil}} .
                 \tag{32}
$$
固定した有限種類の部品でも予想9が成立し、$r\ge4$ では $E_1$ の端を区切りで自明にするだけで $T_r$ 段で足りる。
ただしどの固定有限集合を選んでも、そこで実現できる試験の $\log |H|$ は (32) の対数より少なくとも $\Omega(r)$ だけ大きい。
この差は $O(r)$ にもできる。

**固有空間による下界。** 有限群 $H$ に対し $U=\operatorname{Hom}(H,C_\ell)$、$K=\bigcap_{u\in U}\ker u$、
$V=H/K$ と置く。$V$ は $\mathbb F_\ell$ 上の空間で $U=V^*$ である。
$\lambda_u=L_{E_1}(H,u)$ とすると
$$
       |\operatorname{Hom}(H,E_{i+j})|=\sum_{u\in U}\lambda_u^{i+j}.
$$
$\lambda_u$ は常に正である。行列は異なる値のべきの列による Gram 行列であり、
Vandermonde 行列式により階数は列数・行数と異なる値の数との最小値となる（左上の長方形で考える）。

持ち上げは $b(xy)=b(x)+\zeta^{u(x)}b(y)$ を満たす $b:H\to\mathbb F_q$ に対応する。
$K$ への制限像の $\mathbb F_q$ 次元を $d_u$ とする。零に制限される $b$ は $V$ 上の同じ式の解であり、
$y$ を全て動かして平均すれば $b(x)=(1-\zeta^{u(x)})c$ となる。従って
$$
       \lambda_u=q^{d_u+[u\ne0]},\qquad
       \sum_{u\in U} d_u \le v_p(|K|).                            \tag{33}
$$
第二式は制限像が $\operatorname{Hom}(K,\mathbb F_q)$ の共役作用の異なる指標の空間に入ることによる。
実際 $b(x k x^{-1})=\zeta^{u(x)}b(k)$。各指標の平均射影で直和になる。
さらに Frobenius により $d_{pu}=d_u$ である。非零指標の軌道は全て長さ $f$ だから、
$r$ 個の異なる値を得るには非零指標で少なくとも $r-1$ 種類の非負整数 $d_u$ が要り、
$v_p(|K|)\ge f T_r,\ |V|\ge 1+f(r-1)$ となる。これは任意の行・列を選ぶ場合にも必要である。

**達成。** (32) の指数次元の $V$ を取り、$V^*$ の非零 Frobenius 軌道を $r-2$ 個選ぶ。
代表を $u_1,\ldots,u_{r-2}$ とし、$V$ が各 $\mathbb F_q^j$ に $\zeta^{u_j}$ を介して作用する半直積
$\big(\bigoplus_{j=1}^{r-2}\mathbb F_q^j\big)\rtimes V$ を $H$ とする。
制限像には各指標と可換する加法写像を全て使える。半直積の $V$ 上で値を零にすれば延長できるためである。
$\mathbb F_q\to\mathbb F_q$ の加法写像は $x^{p^a}$（$0\le a<f$）の $\mathbb F_q$ 線形結合である。
次数から独立で、次元が合う。よって選んだ軌道上では $d_u=j$、残した一軌道以上では $d_u=0$、零指標でも $d_0=0$ となる。
$\lambda_u=1,q,\ldots,q^{r-1}$ が揃う。これで (32) を得る。

$r\ge4$ なら $H=E_1\times E_2\times\cdots\times E_{r-2}$ でもよい。
各座標の指標を使い、二座標で非零の指標を一つ残せるためである。
$r=2,3$ では $C_\ell,\ C_\ell\times E_1$ が使える。
この構成では $|V|$ の対数が $O(r)$ になる。

**固定した部品での追加下界。** $H$ が列の群のとき、$u\ne0,\ d_u>0$ なら、
一つの持ち上げ $H\to E_1$ は全射となる。$K$ から非零の値が来て、$\zeta$ の作用で $\mathbb F_q$ 全体を張るからである。
切り口 $i$ で左だけに支持を持つ部分群を $A_i$、右だけのものを $B_i$ とする。
両者は正規で可換し合う。$u(A_i)\ne0$ なら $A_i$ は $E_1$ 全体に写るので、$B_i$ は自明に写る。
初めて $u(A_i)\ne0$ となる位置 $i$ を選ぶと、$A_{i-1}B_i$ は $u$ で零である。
これは第 $i$ 文字への射影の核そのものだから、$u$ は**一文字だけから来る**。

第 $i$ 文字の群から来る指標の部分空間を $W_i\le U$ とする。
$\dim W_i\le b$ を固定し、$\sum_{j\le i}W_j$ の次元が増えない位置を考える。
$W_i$ のどの元も左の接頭辞 $1,\ldots,i-1$ でも読める。両方で読める準同型は、片側ずつ同じ継ぎ目にある任意の元をつなげるので、継ぎ目を通る。
従って $W_i\subseteq W_{i-1}$（$W_0=0$）である。新しい指標を持つ位置は $\dim V$ 個以下である。
ゆえに
$$
             f(r-2)\le \#\{u\ne0:d_u>0\}
                       \le (\ell^b-1)\dim V .                     \tag{34}
$$
これと (33) から追加の一次の差が出る。$\ell^b=1$ なら大きい階数はそもそも達成できない。□

[反証済み no-go] **一次の試験で常に済むという説。** $(p,\ell)=(3,2)$ の $E_1=\mathfrak S_3$ で既に破れる。
これは非可換群の最小位数である。$(2,3)$ なら $E_1=\mathfrak A_4$、$f=2$ であり、
(32) と (34) は独立の判別入力にも同じ仕組みを与える。
さらに、最小位数の試験をそのまま固定部品で作れるという強化も (34) で破れる。

### 11.3　可視変更を保ち続ける段　分裂しない拡大でも測れる範囲

[紙上証明済み・査読通過] **定理12。** 任意の有限全射 $s:D\to P$ と $K=\ker s$ について、
$D_j=D^{\times_P j}$ とする。$[D_{i+j}]$ が有限階数であるための必要十分条件は
$$
                \exists f:D\to D,\qquad sf=s,\quad[f(D),K]=1 .    \tag{35}
$$
$f$ は準同型とする。成立時は階数1、不成立時は $\kappa(D_j)\ge 2^j$ となる。
さらに $K$ が可換なら、$P$ が何であっても、拡大が分裂しなくても予想9が成り立つ。
ここでは直接の構成を与え、次の §11.4 で非可換核まで広げる。

**証明。** (35) が成り立てば、第一座標 $d$ から作った $f(d)$ を後続の各座標から除き、
$D_j\simeq_P D\times K^{j-1}$ を得る。逆写像が準同型であることは (35) の可換性そのものである。
従って行と列の因子を除くと階数1となる。

成立しない場合、$D_j$ の最小実現への直積射影を $e$、対角を $\Delta:D\to D_j$ とする。
各 $f_i=\mathrm{pr}_i e\Delta$ は可視像を保つので、$[f_i(D),K]$ は自明でない。
$e\Delta(D)$ と第 $i$ 座標だけの $K$ との交換子はその座標だけに支持を持ち、
正規性により最小実現に入り、しかも可視像は自明である。
これらは独立なので下界を得る。定理8で無限階数となる。

$K$ を可換とする。共役で $P$ が $K$ に作用し、(35) の成立は作用が自明なことと同値である。
非自明なら試験群を $H=\prod_{j=1}^r D_j$ とし、$u_j:H\to P$ を第 $j$ ブロックの可視射とする。
$u_j$ は $D$ に持ち上がるので、持ち上げ数は $K$ 値の交差準同型の数である。
他のブロックからの値は第 $j$ ブロックの作用で不変でなければならない。
$D_j=K^{j-1}\rtimes D$（対角切断）により
$$
 L_D(H,u_j)=|Z^1(D,K)|\,a^{j-1}
         \prod_{i\ne j}\bigl(|\operatorname{Hom}(D,K^P)|\, b^{i-1}\bigr),
 \quad
 a=|\operatorname{End}_P(K)|,\quad
 b=|\operatorname{Hom}_P(K,K^P)|.                                \tag{36}
$$
実際、交差準同型は対角での値と、各独立な $K$ からの $P$ 同変準同型に一意に分かれる。
他のブロックでは値域が $K^P$ の通常の準同型になる。
$\mathrm{id}_K$ は $a$ に数えられ $b$ に数えられないので $a>b$ である。
従って $j$ を進めたときの比は $a/b>1$、少なくとも $r$ 個の異なる正の値がある。
§11.2 と同じ Gram 行列で階数 $r$ が出る。必要な部品は端だけを変えた $D$、段数は $r(r+1)/2$ である。□

この計算の役割は、非自明な作用と分裂しない積のずれを含む $P$ をそのまま引き渡せることにある。
§12 では反対に、引き渡し値を自由に更新できる長い列を扱う。

### 11.4　核が非可換でも同じ一段の反復から試験を作る

[紙上証明済み・査読通過] **定理12a。** 定理12の (35) が成り立たなければ、核に仮定を置かずに (31) が成り立つ。
部品として必要なのは $D$ に加え、$K$ のある $D$ 不変な商 $N$ に対する
$N\rtimes D\to D$ を両端に使う一種と、これらの端を自明にしたものである。

**最初の差を作る。** $N$ に $D$ の共役から来る作用を入れ、
$X_i=N^i\rtimes D$ とする（$X_0=D$）。積 $X_0\times X_1$ で、
第 $i$ ブロックの $D$ を通して $P$ に送る射を $u_i$ とする。
ある $N$ で
$$
            L_D(X_0\times X_1,u_1)\ne L_D(X_0\times X_1,u_0)        \tag{36a}
$$
となる。実際、$f:D\to D$ は $sf=s$、$t:D\to K$ は任意とし、両像が可換し合う組を全て取る。
どちらの持ち上げでも、可視側の $D$ に $f$、他方の $D$ に $t$ を割り当てる。
$u_1$ では残る $N$ の像を $C_K(t(D))$ に入れ、$D$ の作用を $f$ による共役とする。
$u_0$ では $C_K(f(D))$ に入れ、作用は $t$ による共役となる。
従って両者の数は、これらの $D$ 作用付き群への同変準同型数を組にわたって足したものである。

全ての $D$ 不変な商 $N$ で等しいなら、さらに不変な核で分けて小さい商から順に引くことで、
$N=K$ からの同変**単射**の総数も等しくなる。左には $f=\mathrm{id}, t=1$ で恒等射がある。
右では (35) の不成立により全ての $C_K(f(D))$ が $K$ より小さい。これが矛盾である。
以後 (36a) の一つの $N$ を使う。

**積に他のブロックを足しても差を保つ。** $D$ の部分群 $A$ ごとに基底 $[A]_D$ を持つ有理数上の空間を用意する。
ここでは $D$ の中での位置を区別する。積を
$$
 [A]_D[B]_D=
 \begin{cases}
   [AB]_D & [A,B]=1,\\
   0 & \text{それ以外}
 \end{cases}
$$
とする。三重積が非零である条件は三つが対ごとに可換し合うことなので、
これは $[1]_D$ を単位とする可換代数となる。次元を $d$、全基底を1に送る線形写像を $\epsilon$ とする。

$X_i$ から $D$ への準同型の像の基底を、$P$ への指定が $u_i$ のとき足したものを $Z_i$、
自明なとき足したものを $T_i$ とする。一ブロックずつの値に対しても $u_i$ の記号を使う。
各 $T_i$ を掛ける行列は部分群の包含順で三角、対角成分は自明射があるから1以上である。従って可逆である。
準同型を直積から取ることは、可換し合う像を取ることに等しい。従って (36a) は
$\epsilon(Z_1T_0-Z_0T_1)\ne0$ となる。

$n\ge2$ を取り、$T=T_2\cdots T_n$ と置く。掛け算の行列の特性多項式は定数項が非零なので、
単位は $T,\ldots,T^d$ の線形結合である。従ってある $1\le e\le d$ で
$$
 \epsilon\big((Z_1T_0-Z_0T_1)T^e\big)\ne0.
$$
試験は $H=X_0\times X_1\times(\prod_{i=2}^n X_i)^e$ とする。
$W=T_0T_1T^e$ と置くと、一ブロックだけから $P$ の値を読む射での持ち上げ数は
$$
             l(i)=\epsilon(W T_i^{-1}Z_i),\qquad 0\le i\le n .     \tag{36b}
$$
この数は射影による持ち上げがあるので正で、$l(0)\ne l(1)$ である。

**一つの値を取る回数は有界。** 固定した $D,N$ のみで決まる、正の実数 $a$ と非負整数 $b$ の有限個の対を使う。
各 $T_i,Z_i$ の各成分は $i^b a^i$ の線形結合になる。
実際、$D$ 部分の写像 $h:D\to D$ を固定し、
$h$ による共役に関して同変な $N\to K$ の像の基底の和を $Y_h$ とする。
$N^i$ での選び方は $Y_h^i$ であり、現れる各部分群 $B$ は $h(D)$ に正規化される。
最後に $[B]_D$ を $[B h(D)]_D$ に線形に移す。この最後の操作は代数の積と区別する。
$sh=1$ の $h$ について足せば $T_i$、$sh=s$ のものについて足せば $Z_i$ となる。
$Y_h$ の掛け算も三角で対角成分は正だから、行列の冪の表示から主張が従う。

任意の実数 $c$ について、$l(i)-c$ に $T_i$ の掛け算の行列式を掛ければ、
余因子表示によりやはりこの形で、使う対の有限集合は $n,e,W,c$ に依存しない。
$l(0)\ne l(1)$ により恒等的に零ではない。
異なる正の底 $a$ で $\sum_a P_a(x)a^x$ とした非零の関数の実零点数は
$\sum_a(1+\deg P_a)-1$ 以下である（零多項式を省く）。
実際、底を一つ選んでその指数関数で割り、対応する次数より一回多く微分すれば、
他項の次数は保たれ、選んだ一項だけが消える。Rolle の定理と項数の帰納法で従う。

従って (36b) の各値を取る整数の個数は定数以下である。
$n$ を $r$ の十分大きな定数倍に取れば $r$ 個の異なる正の値があり、
§11.2 と同じく先頭 $r$ 行 $r$ 列の Gram 行列の階数が $r$ になる。$X_i$ は指定の部品を $i$ 段つないだ群で、
$X_0$ の一段と区切りを含めても全長は $O(r^2)$ である。
例えば $m=|\operatorname{Hom}(N,K)|$ とすると、$Y_h$ の対角は1から $m$、冪での次数は $d-1$ 以下である。
行列式を掛けた後はこれらを $d$ 個掛ければよいから、底は高々 $m^d$ 種類、次数は $d(d-1)$ 以下となる。
従って $n=\max(2,r m^d(1+d(d-1)))$ で十分である。□

<a id="local"></a>

## 12　固定した有限種類から試験を作れるもう一つの範囲

[紙上証明済み・査読通過] **定理13。** (17) の各内部記録で、各文字の群から左右の群の積への射が全射なら予想9が成り立つ。
一様に有界な長さごとにまとめてこの条件が成り立つ場合もよい。
ここでは核の非可換性、同点候補の数、共有群に制限はない。
個別の全射しかない一般の場合に本節の議論をそのまま延ばせない理由も示す。

**証明の方針。** 準同型で中心を法とする大きさを比較する。
行列式の項そのものから出発し、元を核で割る代わりに指定した元を中心に移す。
さらに、どの文字の群にも送れない差を全て消してから局所表を作る。
この順番にすると、割った後の群の表現に大きな中間群が要る問題を避けられる。

### 12.1　非可換直積因子を選び出す

定理10の $\sum_T c_T[T]\ne0$ を取る。各 $T$ は $O(r^2)$ 文字の一列にできる。
一つの手順の末端と次の手順の始端の間では自明な群を使う。
全ての群は一つの有限集合 $\mathcal E$ に属する文字群の直積の部分群である。
次の数を使う。
$$
    J(S,T)=\#\{h:S\to T\mid h^{-1}(Z(h(S)))=Z(S)\}.              \tag{37}
$$
$J(S,T)>0$ なら
$$
      q(S)=[h(S):Z(h(S))]\le[h(S):h(S)\cap Z(T)]\le q(T).
$$
等号なら $T=h(S)Z(T)$ であり、$h$ は中心を中心に送り中心商の同型を誘導する。
逆も成り立つ。従って同じ $q$ の群の間で $J(S,T)>0$ は前順序である。

同じ $q$ のもとで両方向にこのような準同型がある場合、可換直積因子を全て除いた群は同型となる。
実際、両側で非可換直既約因子の積へ制限・射影すると、中心商の同型は保たれる。
往復の自己準同型の十分大きな冪では、安定核は中心に含まれ、安定像との交わりは自明である。
位数を比べればこの二つが全体を生成する。安定核が中心にあるので直積となり、可換直積因子を除いたことから安定核は自明である。
両方の往復が自己同型なので所望の同型を得る。

台の中で $q(S)$ が最大、さらにこの前順序で極大の項 $S$ を選ぶ。
有限可換群 $B$ を足せば、台の全ての $T$ について
$$
         J(S\times B,T)=J(S,T)\,|\operatorname{Hom}(B,Z(T))| .    \tag{38}
$$
小さい $q$ なら両辺零、等号なら追加成分の像は中心に限られるためである。
右辺が非零になる項は非可換因子が全て同じである。
従ってそれらの $T$ は $N$ を文字群の指数の公倍数として
$(|Z(T)[p^e]|)_{p^e\mid N}$ で識別できる。
同じ非可換部分の中心の寄与を割れば、残る可換群の各巡回因子の個数が連続する二次数の差から決まるからである。

各座標は $p$ の冪で $O(r^2)$ 種類の値しか取らない。従って $B$ として各 $C_{p^e}$ をそれぞれ
0個からその座標の値の種類数より一つ少ない個数まで取り、(38) の和を調べる。
全て零なら、各座標で順に Vandermonde 行列を反転して $c_S J(S,S)=0$ となり矛盾する。
従ってある $O(r^2)$ 個の巡回群の直積 $B$ で和は非零である。

(37) で $x\notin Z(S)$ の像が $h(S)$ の中心に入ることは、$[x,S]$ を殺すことと同値である。
包除原理により、ある $X\subseteq S$ に対して
$$
      Q=S/[X,S],\qquad
      \sum_T c_T|\operatorname{Hom}(Q\times B,T)|\ne0 .           \tag{39}
$$
$[X,S]$ はこれらの交換子の正規閉包とする。$B$ はもともと中心にあるのでその成分を指定する必要はない。
$Q$ から全ての $E\in\mathcal E$ への全準同型の核の交わりで $Q$ を割り、$\bar Q$ とする。
各 $T$ はそのような $E$ の直積の部分群だから、(39) で $Q$ を $\bar Q$ に替えても値は変わらない。

### 12.2　中心に移した後の引き渡し群を抑える

$S$ の列の長さを $n$ とする。切り口 $i$ に対し第 $1,\ldots,i$ 文字だけに支持を持つ部分群を $A_i$、
第 $i+1,\ldots,n$ 文字だけのものを $B_i$ と置く。$A_0=B_n=1,\ A_n=B_0=S$ である。
$A_i,B_i$ は可換し合い、積の指数は切り口の群の位数で抑えられる。
$W=[X,S]$ と置くと、共同全射の仮定から、列の長さと $X$ によらず
$$
       [W:(W\cap A_i)(W\cap B_i)]\le C_2                         \tag{40}
$$
となる。実際、各継ぎ目の値を一つだけ動かして他は単位にできる。
従って $S$ は隣の二文字以内に支持を持つ元で生成される。外端に値を持つ場合はそこも同様に扱う。
$W$ はこれらの生成元と $X$ の交換子の正規閉包であり、各交換子もその共役も同じ二文字以内に支持を持つ。
切り口にまたがるものだけを残すと、それらは全て同じ隣接二文字に支持を持つ部分群に入る。
この部分群の位数で (40) を抑えられる。ブロック化した場合にはそのブロックを一文字とする。

$Q$ での像にプライムを付ける。$A_i'\cap B_i'$ の位数は (40) 以下である。
実際 $W\cap A_i B_i$ の $ab$ を $aW=b^{-1}W$ に写せば、この交わりへの全射があり、
その核は $(W\cap A_i)(W\cap B_i)$ である。$[Q:A_i'B_i']$ も一様に有界である。

**局所の選び直し。** 以下、一つの切り口で $A=A_i', B'=B_i'$ と略す。
$Q/AB'$ の代表 $t_s$ を一組固定し、$t_s t_u=a_{su}b_{su}t_{su}$ と書く。
準同型 $\varphi:Q\to E$ ごとに次を残す。

- 終域 $E$、$\varphi(A)$、$\varphi|_{A\cap B'}$。
- 各 $\varphi(t_s)$ と各 $\varphi(a_{su})$。

同じ切り口での可能な記録の数は一様に有界である。これが等しい二射 $\varphi,\psi$ から、
$A$ では $\varphi$、$B'$ では $\psi$ である準同型を作れる。
両制限は交わりで一致し、$\varphi(A)=\psi(A)$ は $\psi(B')$ と可換し合う。
代表の共役との整合は代表像の一致、代表の積との整合はさらに $a_{su}$ の像の一致で従う。
この構成で右側のある元を検出したまま左側の写像を選び直せる。

準同型を、まず終域で、次に $A_0'\subseteq\cdots\subseteq A_n'$ の順に元を列挙したときの値で辞書式に並べる。
全ての $j$ と、$b\in B_j'$ で $\bar Q$ での像が非自明なものの各々について、
$b$ を単位に送らない最小の準同型を $\varphi_{j,b}$ とする。
$j\ge i$ なら $b\in B_i'$ なので、この写像の $A_i'$ での制限は、その切り口で同じ記録を持つ中で辞書順最小である。
そうでなければ左側を選び直せる。従って切り口 $i$ で、$j\ge i$ の全ての $\varphi_{j,b}$ を通じて、
$A_i'$ 上の制限の種類数が一様に抑えられる。

### 12.3　商を有限の文字に戻す

$\bar Q$ 内で
$$
    U_i=\bar A_i\cap\bigcap_{j\ge i,\ b}\ker\bar\varphi_{j,b},
           \qquad V_i=\bar B_i                                    \tag{41}
$$
と置く。ここでバー付きの部分群は $S$ から $\bar Q$ への像である。
$U_i$ は増加、$V_i$ は減少する正規部分群で、$U_i\cap V_i=1$ である。
交わりに非自明な元があれば $j=i$ の一射で検出しているためである。
また $[\bar A_i:U_i]$ は前節の制限の種類数で一様に抑えられる。
従って $[\bar Q:U_i V_i]$ と $[\bar Q:U_{i-1} V_i]$ がともに一様に有界になる。
後者には $A_{i-1}B_i$ が $S$ の第 $i$ 文字への射影の核であることを使う。

そこで文字に $\bar Q/(U_{i-1}V_i)$、切り口に $\bar Q/(U_i V_i)$ を使い、射は商写像とする。
最初の $i$ 文字までのファイバー積は $\bar Q/V_i$ である。実際、
$V_{i-1}\cap U_{i-1}V_i=V_i$ と $V_{i-1}(U_{i-1}V_i)=U_{i-1}V_{i-1}$ より、二商の引き戻しの式で帰納できる。
最後に $V_n=1$、両外端は自明であり、求めていた群 $\bar Q$ が得られる。
位数に上限のある群と射は同型を除き有限種類である。$B$ を自明な接続で足すことで (39) が $O(r^2)$ 段となり、
(31) を満たす。□

定理13の証明が共同全射性を使ったのは (40) の箇所だけである。
(40) 自体を全ての $X$、各切り口について確保できる場合にも同じ結果となる。

### 12.4　隣り合う二変更で積が変わる列では、一次の試験を直接作れる

[紙上証明済み・査読通過] **§3.1 の鎖での独立の証明。** 部品を $\mathrm{UT}_3(\mathbf F_p)$、両端を上三角の隣接二成分とする。
左右でそれぞれ $i,j$ 段をつなぐと群は $H_{i+j+1}$ となる。試験群には同じ種類の $H_h$ を使う。
$H_h$ の非中心の標準生成元の像の二座標を $v,w\in\mathbf F_p^h$ とする。一段への持ち上げ数は $p^h A(v,w)$、ただし
$$
 A(v,w)=
 \mathbf 1\bigl[v_a w_b=v_b w_a\ (|a-b|>1),\
                \text{かつ }p=2\text{ なら各 }v_a w_a=0\bigr].
$$
実際、離れた生成元は可換、隣り合う交換子は独立な中心元である。
各生成元は位数 $p$、二元のときだけ像の二乗に条件がある。
これらの関係と中心交換子の位数で生成元を順に並べられ、得る上限 $p^{2h-1}$ は $|H_h|$ に一致する。
従って他の制約はなく、中心座標に一つずつ自由度がある。

$f_i=A^i\mathbf 1$ とすると、行・列の非零因子を除いた (30) は $\langle f_i,f_j\rangle$ である。
$h\ge 2r+1$ とし、$e_a$ は位置 $a$ の単位ベクトルとする。$1\le t\le r$ で
$$
 f_t(e_t)<f_t(e_{t+1}),\qquad
 f_t(e_a)\text{ は }t+1\le a\le h-t\text{ で一定}.
$$
実際、零でないベクトル間の一歩で、新しい台は元の台から距離1以内にある。
元の台から遠い座標は、元の非零成分との式により零を強制される。
長さ $t$ の歩道を、最初の零ベクトルが現れる前まで一つ右へ平行移動する。
零は全てに隣接するので、その後は動かさない。端から十分離れた出発点間では逆も同じである。
$e_t$ からは単射であり、$e_{t+1},e_t,\ldots,e_1$ が像から漏れる。
これで隣接位置の差を取ると三角行列が得られ、$f_1,\ldots,f_r$ は独立となる。
試験の長さ $2r$ で $r$ 次の Gram 行列が非特異である。

[反証済み no-go] **可換な試験だけでは不足する。** 奇素数で任意の有限可換群から同じ部品へ写す場合、
二つの可視指標が比例するか、一方が零でなければならない。逆にその条件で持ち上がる。
像を一つの直線の逆像に入れれば、そこが指数 $p$ の可換群だからである。
可能な場合の本数は中心値準同型の数で一定である。従って $f_i$ は零か非零かの二値の部分空間に入り、
どれほど大きい可換な試験を選んでも階数は2以下となる。

<a id="obstacles"></a>

## 13　一般の場合に二乗で止まるか　どの証明がどこで止まるか

[反証済み no-go] **第一の試み。行列式に実際に現れた群とその直積因子だけで反転する。**
定理10で $T$ そのものは $O(r^2)$ 段であり、試験として使える。
従って台だけに制限した射数行列が可逆なら、ただちに証明が終わる。
ところが位数16までで、実際に正の和を使った二行二列の行列式ですらこの方法は失敗する。

$M_d$ を $\mathbf F_2^2\times C_d$ に第三座標の加算項 $(d/2)ab'$ を入れた群とする。
$M_2=D_8$、$M_4$ は中心が $C_4$ でその平方が交換子群だから、いずれも直既約である。
後者で可換直因子があれば中心の直積分解を与え、非可換因子が二つあれば位数が足りない。
次の行列は、各成分に固有の型を使い、共有群を自明にして (17) で実現できる。
$$
 \begin{pmatrix}
       8[C_4]+7[M_4] & 12[M_2]+3[C_4^2]\\
       1 & 1
 \end{pmatrix}.
$$
その行列式は非零である。ところが試験を $1,C_4,M_2,M_4,C_4^2$ の順に並べ、
列を $C_4,M_2,M_4,C_4^2$ とした射数は
$$
 \begin{pmatrix}
 1&1&1&1\\4&8&16&16\\4&36&64&16\\8&120&224&64\\16&40&160&256
 \end{pmatrix}.
$$
全行で係数 $(8,-12,7,-3)$ との内積が零である。$H=C_2$ の行 $(2,6,8,4)$ では $-12$ となる。
従って試験を増やす必要がある。これは**試験を台と直積因子だけに決める一手**の反例である。
任意の部分群を追加すれば定理10で足りるが、次の例ではそれらを全て固定部品で作れない。

[反証済み no-go] **第二の試み。必要な中心化の商だけを作り、局所で見えない差を捨てる。**
定理13では、(39) まで行けばあとは $\bar Q$ の文字の大きさだけが問題だった。
全ての非可換な拡大を許すと、同じ一文字の反復からでも、この $\bar Q$ には固定した有限種類で書けないものがある。

奇素数 $p$ を固定し、$B=C_p^3,\ P=C_2\times B$ とする。
$A=\mathbf F_p[B]$ に $B$ は左乗法で、$C_2$ は符号で作用する。
$S_m=A^m\rtimes P$ は $A\rtimes P$ の両端を $P$ として反復した群である。
$A^m$ の任意の $P$ 部分加群 $X$ で、反転により $[X,S_m]=X$ となる。

$U,V$ をそれぞれ $m$ 次元とする。二つの任意の行列 $D,E$ に対し、$M_{D,E}=U\oplus V$ に
$B$ の三生成元を
$$
        (u,v)\longmapsto(u,v+Fu),\qquad F=1,D,E
$$
で作用させ、$C_2$ は全体を反転する。これらは可換し位数は $p$ を割る。
$U$ の基底から $V$ も生成できるため、$M_{D,E}$ は $A^m$ の商である。
$V$ は固定部分であり、一つ目の差の作用で $U$ と $V$ の基底変換が結ばれる。
従って加群同型には $D,E$ の同時相似が必要で、同型類は少なくとも $p^{m^2}$ 個ある。
$M_{D,E}\rtimes P$ の交換子群は $M_{D,E}$ である。群同型が許す作用の変更は $P$ の自己同型を介するから、
群としても少なくとも $p^{m^2}/|\operatorname{Aut}P|$ 個が残る。

しかも全ての $M_{D,E}$ は $A^{2m}$ にも入る。双対基底 $\nu_i$ を取り、
$v$ に各 $\sum_{g\in B}\nu_i(g^{-1}v)g$ を対応させると、単位の係数で単射性が確認でき、両作用を保つ。
よってこれらの半直積は $S_{2m}$ の部分群であり、各射影で文字群に写して既に点を分離できる。
(39) の後の $\bar Q$ への置換では一つも縮まない。

固定有限種類で表せる位数 $\exp(O(m))$ の列の群は、長さを自由にしても $\exp(O(m))$ 種類しかない。
実際、文字の左射を $l_i$ とすれば位数は、最初の左端の位数と全 $|\ker l_i|$ の積である。
核が自明な文字の連続部分は全射の合成一本で置き換えられ、そのような合成も有限種類しかない。
従って $O(m)$ 文字に縮められる。上の個数に反する。

これは**中心化の商の全て、または部分群の全てを試験部品で作る強化**の反証である。
(39) に必要な一つを選べないことは示していない。むしろ反例を生んだ $S_m$ の族自体では、
定理12の (36) により、選び方を変えれば固定した部品で二乗の上限に届く。

[反証済み no-go] **第三の試み。内部の一案の数値試験を公開語にもそのまま使う。**
$\mathfrak S_3$ を使う §11.2 の系で、各段に $C_2$ の恒等射も許す。
長さ $n$ の全てが恒等射のときだけ重みを $(2^n-1)^2$ とし、他は1とする。
片側の総数は $\lambda_u=t$ に対して
$$
                 g_n(t)=(1+t)^n+4^n-2^{n+1}.
$$
$g_n(3)=2g_n(1)$ が全ての $n$ で成り立つ。
$H=C_2$ で $\mathfrak S_3$ だけなら階数2、公開語で足すと階数1になる。
§11.2 の $r$ 個の値がある試験でも最大 $r-1$ になる。正係数が守るのは (18) の形式変数の出現であり、
一つの $H$ による評価後の行列式ではない。

[開予想] **残る一点。** 任意の共有を許し、かつ内部の候補を足した後でも、
定理10の行列式を検出する一つの試験を、同じ有限種類の部品で選べるか。
(32) が試験規模の次数を、(34) が最小位数と構成できる位数の差を測る。
上の三つの失敗のいずれも、この存在主張への反例ではない。

<a id="resources"></a>

## 14　候補、資源、退路を入力から取り込む

[紙上証明済み・査読通過] **定理14（有限表で照合する移行）。** 手順の長さを決めず、左右の公開手順を一度つなぐ。
次の入力に対し、(17) の形式への変換と、全費用・全比較についての有限試験可能性の判定ができる。
特に、最初から一案だけが残ることも、各段の自己同型群から共有群への全射性も入力に要求しない。

- 公開手順 $x\# y$ と同じ長さで、各段の実現と接続・待機・候補の識別子を有限文字で記録する。
  対象であることと、二対象が比較できることが同期して正則である。
  比較は可逆で、公開手順と引き渡し位置を保つ。段に割り当てた非負整数費用の和と各資源の実測ピークも保つ。
  各段の費用は同期して正則に指定された注記を含む有限文字の関数とする。
  引き渡し記号の位置の有限な情報は型に入れる。
- 各対象の自己同型は有限群の元を各位置に一つずつ置いた列で一意に表せ、どの列が許されるかを対象と同期して検査できる。
  積は各位置で取り、文字の群は有限種類である。各位置に余分な情報を持たせて積をこの形にできる場合も含む。
- 固定した設計・容量のもとで、各位置には有限種類の運用状態を置ける。
  許された前進辺と復旧辺、初期・完了・復旧先は、手順に位置と状態を添えて正則に判定する。
  一つの全体状態が一つの位置と有限個の欄で表せることを求める。状態・辺で確保する資源ベクトルは有限表で与え、
  返却前の資源は次の状態に引き継ぐ。局所で全資源を解放する必要はない。
  運用制限は比較で不変とする。
  容量を動かすときは同じ状態・辺・費用表を使い、確保量が上限を超えるかどうかだけを再検査する。

この入力には、各段の内部での複数サービスの非同期な変更、資源を保持したままの引き渡し、
前の段への復旧、有限種類の分岐、比較で区別される同額の候補が入る。
例えば、手順の各時点で移行中の窓に入るサービス数と保持する個体の欄数を固定し、
窓を移す前の予約状態を有限表に置く。手順長と、過去の対応を含む比較群の大きさは有界としない。

### 14.1　いつでも戻せるかを候補の選別に使う

**到達性と予備資源。** 各容量で超過した状態・辺を落とす。前進辺で到達できる集合を $A$、
復旧先から復旧辺を逆にたどった集合を $B$ とする。初期から完了に届き、$A\subseteq B$ であることを検査する。
復旧行動も運用側が自由に選ぶなら $A$ にはそれも含めた到達集合を取る。
いずれも手順全体の正則条件になる。実際、状態の部分集合は各位置に有限個のビットを添えて表せる。
ある集合からの到達は、その集合を含んで辺に沿って閉じた全ての部分集合に属することと同値である。
閉じていないことは端点二つを指定して判定できるので、射影と補集合でこの検査ができる。
復旧可否の判定はこの論法で辺を逆にすればよい。
全状態の保証と、戻せる状態だけを通る一つの完了経路の存在は区別し、後者は $B$ 内の前進で調べる。

容量のうち結果を変えるのは、各欄で表の値をまたぐときだけである。従って現在容量からの追加量の候補を全て列挙し、
指定された各運用で条件を満たす極小ベクトルを残せる。正則な要求集合内の**全て**の公開手順で
**少なくとも一つ**安全な実現を求めるなら、安全な実現を射影して言語の包含を判定する。
特定の候補を先に一つ固定するなら、固定した各設計についてこの包含を調べる。
余分な資源で危険な前進辺が開く場合があるため、容量増加に関する単調性を仮定しない。
例えば始点から完了と別の行き止まりへの二辺があり、前者の往復には1枠、後者の往路には2枠、復旧には3枠が要るとき、
全状態の保証は容量1、2、3の順に真、偽、真になる。

**比較を忘れない引き渡し。** 安全な対象ごとに、同じ公開語にもっと小さい同型な代表がないことを辞書順で検査する。
比較の存在は正則だから、これで一類一回だけを正則に選べる。自己同型群はその代表で取る。
具体名つきで回復するときは、元の対象・射の表と各対象から代表への一つの同型も保管する。
一つの代表の自己同型を掛けて戻せば全ての射とその合成が得られる。

### 14.2　各位置の比較を全射の列にする

固定した代表語の自己同型群を $G\le\prod_{i=1}^n E_i$ とする。
$A_i,B_i$ は §12.2 と同じく切り口の左だけ、右だけに支持を持つ部分群である。
次の切り口と文字を使う。
$$
       P_i=G/(A_i B_i),\qquad
       J_i=G/(A_{i-1}B_i).                                       \tag{42}
$$
両側の商への射はそれぞれ全射である。§12.3 と同じ引き戻しの式により、全ての $J_i$ をつなぐと $G$ に戻る。
このとき $|P_i|$ は自己同型を読む決定性オートマトンの状態数以下である。
実際、$g,h\in G$ の左半分が切り口で同じ状態なら、$g$ の左半分に $h$ の右半分を付けても $G$ に入る。
これを $g,h$ と比べれば $g,h$ は同じ剰余類に入る。さらに $J_i$ は $P_{i-1}\times E_i$ に入る。
両成分が自明になる元がちょうど $A_{i-1}B_i$ だからである。

(42) の積表と射を求める操作も同期して正則である。
位置一つを指定し、元の列を有限本添えて、単位・支持・成分ごとの積、従って各剰余類への所属を検査する。
位数上限が分かったので、各剰余類の辞書順最小代表を小さい順に並べて番号を付け、
積表と前後の商への射が添えた有限表の通りか検査できる。
誤った位置の存在を否定すれば全位置の検査となる。指定した番号付けで同じ語から得る表は一意である。

例えば n1039 V3 の辺代表の自己同型群から両端への射が全射でない場合、
接続の同型の列を対象に含め、各辺の自己同型でその列が移ることを射の条件にする。
自己同型の積は辺ごとの積である。§10.2 のように全射性を欠くと増える類を、
この段階では捨てずに (42) を**各類で**使う。
最後に、内部語と付加した表を読む決定性オートマトンを $\#$ の所で切る。
状態・接続表・ピークなど有限種類の情報で分ければ、許される組は互いに素な長方形の有限和である。
$\#$ 自身は一方の固定の端の表に入れられる。長さ零や一方が空の部分は定数個の行または列で処理する。
各型で費用は左右の和なので (17) となり、定理5を適用できる。□

**決定できることの範囲。** 各価格ごとの全同型類と自己同型群を一度に残す場合に、(13) が固定本数で足りるかが決まる。
足りれば各容量での最安価の全類と群も取り出せる。$z$ の低次の項が候補だからである。
費用が同型を保つだけでは足りない。例えば各語対に一つの実現と自明群を置き、
全語を見てから一段目に $[x=y]$ を課金できると、$1+(z-1)[x=y]$ は無限階数になる。
正の整数の重みを重複する別案と読む場合は、実際の案ごとに別の同型類を与える。
任意の有理重みの集計から個別の名前を復元するとはしない。
また、全価格には足りなくても最小価格だけを特別に符号化すれば足りる場合がある。
任意の二本の長さを同時に繰り返し照合する n1039 N12、個体の保留数に制限のない場合、
どの位置にも任意量の記憶を持つ場合はこの入力を越える。

<a id="choice"></a>

## 15　どの保守方式を購入するか　同じ個数、同じ自己同型数の二案

[紙上証明済み・査読通過] **実装の選択と退路保証を一つの表で判断する。**
三つのサービスが同じ現用・待機スロットを引き継ぐ。各サービス内部の移行は §5.1 の一時領域とワーカーの規則を使う。
今度は別名変更と再送の実装を次の二種類とし、スロット専用ワーカーは全サービスの観察終了まで解放しない。
一時領域は $C=2$、総ワーカーは $B$ とする。

**仕様入力。** 各組の2スロットには二つの可視変更 $P=C_2^2$ が作用する。
その一方はスロット内の変更であり、安定部分群は指定した直線 $A$、番号作用は $P/A$ である。
運用上、両変更と可換する待機系への一斉切り替えを一つ選びたい。
スロットに固定点を持たず、二度適用すれば**記録の対応も含めて**元に戻ることを要求する。
番号を変えるだけなら受理してしまう一回の検査と、対合の積を指定する検査を区別する。
これは待機系の対応の可逆性であり、資源を確保してデータを戻せるかは別に検査する。

### 15.1　同じ局所統計を持つ二つの実装

$D_+=D_8*D_8,\ D_-=Q_8*D_8$ とする。星は二つの中心の生成元を同一視する中心積を表す。
共通の中心元を $z$ とし、第一因子に $a,b$、第二因子に $r,t$ を取る。
$$
 a^2=r^2=z,\quad t^2=1,\quad
 b^2=1\ (+)\ \text{または }z\ (-),\quad
 b a b^{-1}=a^{-1},\quad t r t^{-1}=r^{-1}.
$$
異なる因子からの元は可換である。第一因子の中心商を $P$、$\langle\bar a\rangle$ を $A$ とする。
両方の核は第二因子 $D_8$ である。
元の状態表には §10.1 と同じ右乗法表示を取れる。
例えば $a$ を二度行うと変更番号は戻るが再送の対応に $z$ が残る。
$r$ も同時に行えばこのずれを消せる。

$A$ 上の対合は $ar,ar^{-1}$ の二つで、核共役で移る。
$S=\langle ar\rangle$ とすると (21) は $C_{D_\pm}(ar)/S\to P/A$ である。
中心化群は $a,r,bt$ で生成され、$S$ で割ると $r=a^{-1}$、$bt$ が $a$ を反転する。
$(bt)^2$ により
$$
             R_+=D_8,\qquad R_-=Q_8,\qquad
             R_\pm\twoheadrightarrow C_2
 \quad(\ker=C_4)
$$
となる。どちらも指定した2スロットで $8^2\cdot2!/8=16$ 本の整合選択、一つの類、
8個の再同定、番号の入れ替えに4個の持ち上げを持つ。
しかしその4個の二乗は、$+$ では全て単位、$-$ では全て $z$ である。
これが個数では見落とす障害である。

負の側が一段でもあれば、切り替えは二つの組を交換する必要がある。
組を固定するとその組の上で不可能な対合を求めるからである。従って組数は偶数、スロット数 $m$ は4の倍数でなければならない。
二組をそのまま交換すれば十分であり、正の側も同じ対応を取れる。
全段が正なら一組内の対合を取れるので2個でよい。どの段でも番号の対応は同じものを使う。

### 15.2　持ち越しと再利用を含めた価格

$n\ge3$ 段で、最後だけ $-$ の実装を既存案とする。変更料金3で最後を $+$ に替えられる。
$m$ 個のワーカーを一括確保し、各段で §5.1 の $s_i=0,1$ を選ぶ。段をまたぐ予約はこの $m$ 枠で、
他は観察後に返し、復旧時に再確保する。前進も逆順の復旧も、各段で許可した全ての状態から保証する。
価格は
$$
       m+3[\text{最後を変更}]+\sum_i s_i .
$$
§5.1 から必要十分な条件は、全段で $B-m\ge4-s_i$、復旧を検査しない場合は $B-m\ge3$ である。
予定表を完成させても $m$ 枠は切り替え試験が終わるまで保持する。

| $B$ | 番号だけ検査し復旧を要求 | 対合を要求し復旧を省略 | 対合と復旧をともに要求 |
| --- | --- | --- | --- |
| 7 | 価格2、既存2個 | 価格4、既存4個 | **価格5、変更して2個** |
| 8 | 価格2、既存2個 | 価格4、既存4個 | **価格4、既存4個** |

7枠で既存4個を残すには全段 $s_i=1$ だから価格 $4+n$ となる。8枠なら全段0でよい。
従って価格4のまま既存案を使うための予備は7枠からちょうど1枠である。
2個だけで済ませるには、ワーカーをいくら増やしても再同定の積を直す必要がある。
ここで各段の最小価格だけ、または全段で同じ数の選択があることだけを根拠に候補を切ると、
7枠の最小安全案を失う。

### 15.3　費用を一つ上げると、固定本数の試験で済む

切り替えを選んだ**後**も、保守でその選択を動かさない全ての再同定を求める。
局所の切り替えの取り方は全て残す。同じ手順の同価な日程をまとめて数えてもよい。
手順を $+^i$ と $+^{j-1}-$（変更後は $+^j$）に分け、$i\ge2,\ j\ge1$ の全ての対を許す。
以下はまず各日程で一つの代表を取った群の計算である。

- 全段を $+$ にして2個を使う。対合を一つ固定すると中心化群は $C_2^2\to C_2$ となる。
  異なる反射は二共役類で、どちらも同じ射を持つ。
  接続後は $C_2^{n+1}\to C_2$ で、分布を保つ最小核は1。階数は1である。
- 最後が $-$ で4個を使う。番号上で二組を交換するため、他の段も二組を交換する。
  一段の $R_\pm\wr\mathfrak S_2$ 内で二組を交換する対合は、組間の移動とその逆を取り付けたもので、
  片組で基準を変えれば全て単純な交換に共役である。
  その中心化群は $R_\pm\times C_2$、番号上では $C_2\times C_2$ に全射となる。
  従って接続後の群は $G_n\times C_2$、ここで $G_n$ は $n-1$ 個の $D_8$ と1個の $Q_8$ を
  共通の $C_2$ で引き戻したものである。

$G_n$ の偶側は $C_4^n$、その外の元は全座標を反転し、自身の平方は全て同じ非自明な元 $(1,\ldots,1,z)$ となる（乗法記法）。
中心と交換子群はともに各座標の二乗の積 $C_2^n$ である。
直積分解で両因子に奇側の元があればこの平方が交わりに入り矛盾する。
偶側だけの因子は奇側と可換なので中心に入り、中心が交換子群であることから自明である。
従って $G_n$ は直既約で $|G_n|=2\cdot4^n$ となる。
$G_n\times C_2$ の標識は $G_n$ の奇偶と最後の $C_2$ を独立に見る。
$G_n$ の中心商を含む直積因子は奇側を含み、中心にある非自明な直積因子は最後の $C_2$ に非自明に射影される。
従って (3) は $4^n$ である。

既存の4個案で階数を決めるのは $[G_{i+j}]$ である。
各 $n$ の直既約群が相異なるので、右下にしか現れない変数を取ると全ての大きさで行列式は非零となる。
各段の4通りの日程と、2個の場合の反射の二類を含めても、行と列に非零の係数を掛けるだけである。
よって8枠の下で、全長で比較を固定本数の試験から **(13) の固定係数の積和で** 戻せることも購入条件に入れれば、
**価格4から5に上げて最後を変更する**。この二設計を固定した場合の判断である。
有限の三段の検査だけでは、任意長でのこの差は保証できない。
復号方法を自由に選ぶ場合は、既存4個案でも既知の相手一つと接続して群位数 $4^{i+j+1}$ を読み、
相手の長さを引いて他方の長さを復元できる。この例で差を生むのは、共通の係数で価格別の全候補を合成するという要件である。

**試験そのものを作る。** この二案では (31) を実際に実装できる。
$H=\prod_{h=1}^r G_h$ とし、$u:H\to C_2$ での $D_8,Q_8$ への持ち上げ数を $\lambda_u,\mu_u$ とする。
$G_h$ ブロックの奇偶を読む $u_h$ は $Q_8$ への射を持つので $\mu_{u_h}>0$ である。
また $G_h=C_4^{h-1}\rtimes Q_8$ で、追加座標は $Q_8$ の奇偶により反転する。
$D_8=C_4\rtimes C_2$ への持ち上げ数は (36) と同じ計算で、$h$ を一つ増やすと $4/2=2$ 倍となる。
すなわち自ブロックの追加座標は $C_4$ に4通り、他ブロックの追加座標は固定された $C_2$ に2通り写る。
$\lambda_u$ は常に正で、
$$
             |\operatorname{Hom}(H,G_{i+j})|
                  =\sum_u (\mu_u/\lambda_u)\lambda_u^{i+j}.
$$
少なくとも $r$ 個の異なる正の値に正の重みが付く。$i=2,\ldots,r+1,\ j=1,\ldots,r$ でも
Vandermonde 行列に正の対角行列を挟むので階数 $r$ となる。
必要なのは実際の両方式の群と区切りだけで、試験の長さは $r(r+1)/2$ である。

<a id="checks2"></a>

## 16　第二の判別入力、両側からの検算

[紙上証明済み・査読通過] **同じ二軸で、誰がどの変化を使うか。**
[事前に記録した三説](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8594#issuecomment-8183410434)
の判定をまとめる。表の「一次」「二乗」は必要な階数 $r$ に対する試験規模の上界、二乗が必要な欄では下界も表す。

| 入力 | 左右別の成長説 | 同じ因子の成長説（予想9） | 試験の種類の増大説 | 結果 |
| --- | --- | --- | --- | --- |
| 長い鎖と一段の鎖、同じ順で接続 | 一次 | 二乗以内 | 無限階数 | 一次で足りる |
| 右だけ入れ替える | 一次で任意階数 | 有限階数 | 有限階数 | 階数1 |
| 両対応を正に足す | 一次 | 二乗以内 | 無限階数 | 同じ重みなら一次で足りる |
| $\mathfrak S_3$ の符号を共有 | 一次 | 二乗 | 有限種類では不足 | 二乗、有限種類で達成 |
| $\mathfrak A_4$ の三巡回を共有 | 一次 | 二乗 | 有限種類では不足 | 二乗、有限種類で達成 |

最初の三行は $P=C_p^2$、左右で $H_m\times H_2,\ H_n\times H_2$ を取り、各因子の端を一つ公開する。
右の順序を同じにすると $H_{m+n-1}\times H_3$、入れ替えると $H_{m+1}\times H_{n+1}$ である。
どちらも両片の最小実現には各鎖が残る。入れ替えた場合は長い二本が別々の因子に入る。
同じ重み1で足す場合、§12.4 の試験の数値行列は正定値 Gram 行列の正の定数倍に、
半正定値の階数1の行列を加えたものである。従って階数は落ちない。
これは §13 の第三の試みで任意の正の和について破れた主張との対照である。

[有限計算で支持された予想] 以下の検算は §6 と同じく Python 3.12 の標準ライブラリだけで、
各欄を別々に実行できる。事前の各予測の有限範囲での確認と、予想の構築には使わなかった拡大・比較群での反証試行を含む。
結果から一般の無限階数や予想9は推論していない。

### 16.1　二つの位置の入れ替えと同価格の選択

§12.4 の $v,w$ を全列挙し、歩道数を内積で計算した値と、直接 $i+j$ 歩で計算した値を照合する。
反復長 $1,\ldots,r$、$r=\lfloor(h-1)/2\rfloor$ とし、最終列は同順、交換、両方の階数である。

<details>
<summary>二軸の全試験、三つの標数</summary>

```python
from itertools import product

def rank(M):
    M=[row[:] for row in M]
    r=0
    for j in range(len(M[0])):
        pivot=next((i for i in range(r,len(M)) if M[i][j]),None)
        if pivot is None:
            continue
        M[r],M[pivot]=M[pivot],M[r]
        for i in range(r+1,len(M)):
            a,b=M[i][j],M[r][j]
            M[i]=[x*b-y*a for x,y in zip(M[i],M[r])]
        r+=1
    return r

def test(p,h):
    V=list(product(range(p),repeat=h))
    pos={v:i for i,v in enumerate(V)}
    units=[pos[tuple(int(j==i) for j in range(h))] for i in range(h)]
    pairs=[(i,j) for i in range(h) for j in range(i+2,h)]
    def ok(v,w):
        return ((p!=2 or all(a*b==0 for a,b in zip(v,w))) and
             all((v[i]*w[j]-v[j]*w[i])%p==0 for i,j in pairs))
    A=[[j for j,w in enumerate(V) if ok(v,w)] for v in V]
    r=(h-1)//2
    f=[[1]*len(V)]
    for t in range(2*r):
        f.append([sum(f[-1][w] for w in row) for row in A])
    for t in range(1,r+1):
        assert len({f[t][v] for v in units[t:h-t]})==1
        assert f[t][units[t-1]]<f[t][units[t]]
    I=range(1,r+1)
    # G1 with shared axis, G2 after swapping the axes. Each path edge
    # contributes p**h, a common nonzero row/column scaling.
    def gram(i,j):
        v=sum(f[i+j])
        assert v==sum(x*y for x,y in zip(f[i],f[j]))
        return v
    aligned=[[gram(i,j)*gram(1,1) for j in I] for i in I]
    swapped=[[gram(i,1)*gram(j,1) for j in I] for i in I]
    both=[[aligned[i][j]+swapped[i][j] for j in range(r)] for i in range(r)]
    result=tuple(map(rank,[aligned,swapped,both]))
    assert result==(r,1,r)
    print('p,h',p,h,'diff',[f[i][units[i]]-f[i][units[i-1]] for i in I],
          'ranks',result)
for p,h in [(2,3),(2,5),(2,7),(2,9),(3,3),(3,5),(3,7),(5,3),(5,5)]:
    test(p,h)
```

標準出力

```text
p,h 2 3 diff [2] ranks (1, 1, 1)
p,h 2 5 diff [2, 2] ranks (2, 1, 2)
p,h 2 7 diff [2, 2, 2] ranks (3, 1, 3)
p,h 2 9 diff [2, 2, 2, 2] ranks (4, 1, 4)
p,h 3 3 diff [18] ranks (1, 1, 1)
p,h 3 5 diff [18, 36] ranks (2, 1, 2)
p,h 3 7 diff [18, 36, 72] ranks (3, 1, 3)
p,h 5 3 diff [100] ranks (1, 1, 1)
p,h 5 5 diff [100, 400] ranks (2, 1, 2)
```

</details>

### 16.2　固有空間の次元を使わずに (32) を検算

(32) の構成において $V$ の各生成元と、加法群の各基底元の像を直接列挙する。
冪・可換性・共役の関係を全て検査する。$\mathbf F_4,\mathbf F_8$ はそれぞれ
$X^2+X+1,\ X^3+X+1$ を使う。$(p,\ell)=(2,7)$ も加え、Frobenius が三つずつまとめる場合まで調べる。
出力は位数、$\dim V$、数値階数。最小性は紙上の (33) による。

<details>
<summary>半直積の生成元の全関係と巡回試験</summary>

```python
from itertools import product, combinations
from collections import Counter
from math import prod

# F_p^f on integers 0,...,q-1. For ell=3,7 use F4 and F8.
def configure(p, ell, f):
    q = p**f
    def add(x,y):
        return (x+y)%p if f==1 else x^y
    def scale(x,t):
        if f==1:
            return (x*pow(p-1,t,p))%p
        for _ in range(t%ell):
            x <<= 1
            if x >= q:
                x ^= q+3
        return x
    assert scale(1,ell)==1 and len({scale(1,t) for t in range(ell)})==ell
    return q,add,scale

def dimension(ell,f,r):
    d=0
    while ell**d<1+f*(r-1):
        d+=1
    return d

# Directly count lifts of the generators of the semidirect product.
# No decomposition into eigenspaces used for the counts.
def check(p,ell,f,r):
    q,add,scale = configure(p,ell,f)
    d=dimension(ell,f,r)
    V=list(product(range(ell),repeat=d))
    avail=set(V[1:])
    orbits=[]
    while avail:
        u=min(avail)
        orbits.append(u)
        avail -= {tuple(pow(p,k,ell)*a%ell for a in u) for k in range(f)}
    results=[]
    for single in V:
        # Order and commutation relations for d lifts of basis elements of V.
        count=0
        for t in product(range(q),repeat=d):
            if any(t[i] and not single[i] for i in range(d)):
                continue
            if all(add(t[i],scale(t[j],single[i]))==add(t[j],scale(t[i],single[j]))
                   for i in range(d) for j in range(i)):
                count+=1
        for j,v in enumerate(orbits[:r-2],1):
            # Lift an additive basis of one normal factor, check conjugation.
            mult=0
            for w in product(range(q),repeat=f):
                def val(x):
                    y=0
                    for k in range(f):
                        for _ in range(x//(p**k)%p):
                            y=add(y,w[k])
                    return y
                mult+=all(val(scale(p**k,v[i]))==scale(w[k],single[i])
                          for k in range(f) for i in range(d))
            count*=mult**j
        results.append(count)
    assert sorted(set(results))==[q**j for j in range(r)]
    # Exact Gram determinant by the square of the Vandermonde determinant.
    m=Counter(results)
    det=prod(m[x]*x*x for x in m)*prod((x-y)**2 for x,y in combinations(m,2))
    assert det>0
    return q**((r-1)*(r-2)//2)*ell**d, d, len(m)

for triple in [(3,2,1),(2,3,2),(2,7,3),(5,2,1)]:
    print('p,ell,f',triple, 'r=2..6 (order,d,rank)',
          [check(*triple,r) for r in range(2,7)])

# With H=C_n, for every u count all images of 1 directly in S3,A4,D10.
for p,ell,f in [(3,2,1),(2,3,2),(5,2,1)]:
    q,add,scale=configure(p,ell,f)
    counts=[]
    for n in range(1,3*p*ell+1):
        row=[]
        for t in range(ell):
            if n*t%ell:
                continue
            c=0
            for x in range(q):
                v=0
                for _ in range(n):
                    v=add(scale(v,t),x)
                c+=v==0
            row.append(c)
        counts.append(tuple(sorted(set(row))))
    print('cyclic',q,ell, sorted(set(counts)))
```

標準出力

```text
p,ell,f (3, 2, 1) r=2..6 (order,d,rank) [(2, 1, 2), (12, 2, 3), (108, 2, 4), (5832, 3, 5), (472392, 3, 6)]
p,ell,f (2, 3, 2) r=2..6 (order,d,rank) [(3, 1, 2), (36, 2, 3), (576, 2, 4), (36864, 2, 5), (28311552, 3, 6)]
p,ell,f (2, 7, 3) r=2..6 (order,d,rank) [(7, 1, 2), (56, 1, 3), (25088, 2, 4), (12845056, 2, 5), (52613349376, 2, 6)]
p,ell,f (5, 2, 1) r=2..6 (order,d,rank) [(2, 1, 2), (20, 2, 3), (500, 2, 4), (125000, 3, 5), (78125000, 3, 6)]
cyclic 3 2 [(1,), (1, 3), (3,)]
cyclic 4 3 [(1,), (1, 4), (4,)]
cyclic 5 2 [(1,), (1, 5), (5,)]
```

</details>

### 16.3　表示と複製の比較、危険な枝、費用

§10.2 の二生成元の像を番号の各軌道で選ぶ。全再同定は、番号の移動と基点での核元を全て選んで隣へ伝播し、積を検査する。
(24) の指数関数は使わず、最初の番号を含む軌道を選んで再帰的に数える。§15 の費用は各段で前進・復旧を独立に列挙する。
各購入案の出力は価格、個数、改修の有無、各段の方式である。

<details>
<summary>全選択と再同定、3段での予約と容量</summary>

```python
"""python3.12 check.py. Direct equations on transitive actions."""
from collections import Counter
from itertools import permutations, product
from math import comb, factorial

S = list(permutations(range(3)))
G = list(product(range(4), range(2), S))
one = G[0]
def pi(g):
    return g[0] % 2 + 2*g[1]
fib = [[g for g in G if pi(g) == p] for p in range(4)]

def labels(p, perm):
    # Independent edge labels, subject only to squaring to the identity.
    bases = [i for i,j in enumerate(perm) if i <= j]
    for vals in product(fib[p], repeat=len(bases)):
        d = [None]*len(perm)
        for i,u in zip(bases, vals):
            if perm[i] == i and inv[u] != u:
                break
            d[i], d[perm[i]] = u, inv[u]
        else:
            yield d

def solve(size, a, b):
    # V4 generators 1 and 2 act by XOR with a and b on the orbit.
    X = range(size)
    A, B = ([i^g for i in X] for g in (a,b))
    reps = {}
    count = 0
    for u,v in product(labels(1,A),labels(2,B)):
        if any(M[u[B[i]],v[i]] != M[v[A[i]],u[i]] for i in X):
            continue
        count += 1
        # Compare against each representative by propagating ALL automorphisms
        # of the underlying P-set and the image of one fiber.
        autos = []
        for old in [*reps, None]:
            U,V = old or (u,v)
            for shift, k0 in product(X,fib[0]):
                h = {0:k0}
                for i in X:
                    if i in h:
                        for g,w,W in ((a,u,U),(b,v,V)):
                            h.setdefault(i^g, M[M[W[i^shift],h[i]],inv[w[i]]])
                if all(M[h[i^g],w[i]] == M[W[i^shift],h[i]]
                       for i in X for g,w,W in ((a,u,U),(b,v,V))):
                    autos.append((shift,tuple(h[i] for i in X)))
            if autos:
                break
        if old is None:
            reps[tuple(u),tuple(v)] = (len(autos),len({g for g,_ in autos}))
    # Label the underlying copies in all possible ways.
    assert count == sum(len(fib[0])**size*size//c for c,_ in reps.values())
    return count*factorial(size-1), sorted(reps.values())

def total(t, m):
    # Choose the orbit containing the first labeled copy.
    if m == 0:
        return 1
    return sum(comb(m-1,q-1)*t[q]*total(t,m-q) for q in t if q <= m)

good = {}
for name,quat in (("D8",0),("Q8",1)):
    M = {((x,i,r),(y,j,s)): ((x+(-1)**i*y+2*quat*i*j)%4,i^j,tuple(r[k] for k in s))
         for (x,i,r),(y,j,s) in product(G,repeat=2)}
    inv = {x:y for x,y in M if M[x,y] == one}
    t = Counter()
    good[name] = set()
    for q,a,b in ((1,0,0),(2,0,1),(2,1,0),(2,1,1),(4,1,2)):
        n, types = solve(q,a,b)
        line = (1 if a == 0 else 2 if b == 0 else 3) if q == 2 else None
        print(name,"size",q,"fixed line",line,"labeled",n,"(aut,image)",types)
        if line and n:
            good[name].add(line)
        t[q] += n
    print("all m=1..8", [total(t,m) for m in range(1,9)])
    assert total(t,4) == (10368 if quat else 120960)

# Representation change: edge (x,y,t) under generator of C2 gets z**(j*(x+y))*t.
z = (2,0,S[0])
print("coherence: numbers of C2 sections",
      [sum(M[k,k] == c for k in fib[0]) for c in (one,z)])

# C=2, worker capacity B-m. Recompute safety from the original forward/rollback graph.
def safe(b,s):
    def load(x):
        l,c,r = x
        return (l == 2)+(c == 1)+(r == 2)
    X = {x for x in product(range(3),repeat=3) if x.count(1)<=2 and load(x)<=b
         and all(abs(x[i]-x[1])<=1 for i in (0,2)) and (x[1]!=2 or x==(2,2,2))}
    F,R = set(),set()
    for x,y in product(X,repeat=2):
        d = tuple(v-u for u,v in zip(x,y))
        if sorted(d) != [0,0,1]:
            continue
        i = d.index(1)
        if load(x)+2*(s and i==1 and x[1]==0) <= b:
            F.add((x,y))
        if load(y)+(not s and i!=1 and y[i]==2) <= b:
            R.add((x,y))  # reverse of a possible rollback
    def reach(edges):
        A = {(0,0,0)}
        while A != (B:=A | {v for u,v in edges if u in A}):
            A = B
        return A
    return (2,2,2) in reach(F) and reach(F) <= reach(R)

# Simultaneous relabeling of an aligned tree with three vertices.
for gamma,image in ((range(2),[0]), (range(4),range(4))):
    labels = set(product(gamma,repeat=2))
    classes = set()
    for a,b in labels:
        orbit = {(a^i^j,b^j^k) for i,j,k in product(image,repeat=3)}
        classes.add(min(orbit))
    print("edge-label classes (|Gamma|, |im|, count)",len(gamma),len(image),len(classes))

# First two stages plus, last one minus (upgrade 3), fixed line.
# Each two-slot orbit carries the prescribed P-action; compare by a free C2.
for b in (7,8):
    row = []
    for comparison,rollback in ((False,True),(True,False),(True,True)):
        options = []
        for upgrade in (0,1):
            for m in range(2,b+1,2):
                if comparison and not upgrade and (m//2)%2:
                    continue
                for flags in product((0,1),repeat=3):
                    if (all(safe(b-m,s) for s in flags) if rollback else b-m>=3):
                        options.append((m+sum(flags)+3*upgrade,m,upgrade,flags))
        row.append(min(options,default=None))
    print("central B",b,"no comparison / no rollback / both",row)
```

標準出力

```text
D8 size 1 fixed line None labeled 0 (aut,image) []
D8 size 2 fixed line 1 labeled 0 (aut,image) []
D8 size 2 fixed line 2 labeled 96 (aut,image) [(4, 1), (12, 1)]
D8 size 2 fixed line 3 labeled 96 (aut,image) [(4, 1), (12, 1)]
D8 size 4 fixed line None labeled 10368 (aut,image) [(48, 4)]
all m=1..8 [0, 192, 0, 120960, 0, 136028160, 0, 226715811840]
Q8 size 1 fixed line None labeled 0 (aut,image) []
Q8 size 2 fixed line 1 labeled 0 (aut,image) []
Q8 size 2 fixed line 2 labeled 0 (aut,image) []
Q8 size 2 fixed line 3 labeled 0 (aut,image) []
Q8 size 4 fixed line None labeled 10368 (aut,image) [(48, 4)]
all m=1..8 [0, 0, 0, 10368, 0, 0, 0, 3762339840]
coherence: numbers of C2 sections [8, 0]
edge-label classes (|Gamma|, |im|, count) 2 1 4
edge-label classes (|Gamma|, |im|, count) 4 4 1
central B 7 no comparison / no rollback / both [(2, 2, 0, (0, 0, 0)), (4, 4, 0, (0, 0, 0)), (5, 2, 1, (0, 0, 0))]
central B 8 no comparison / no rollback / both [(2, 2, 0, (0, 0, 0)), (4, 4, 0, (0, 0, 0)), (4, 4, 0, (0, 0, 0))]
```

</details>

中心積は二枚の二次元面の積表から構成した。対合の本数と中心化群から切り替えの検査を行う。
最後の $n=1,2,3$ は各符号を全段同じにしたときの群を直接列挙している。

<details>
<summary>中心積の結合律、商、各比較群</summary>

```python
"""Central products E * D8. Python 3.12. First plane E, second plane D8."""
from itertools import product

G = list(product(range(4),range(4),range(2)))
def mul(x,y):
    a,b,c = x
    p,q,r = y
    return (a^p,b^q,c^r^(minus*((a&1)*(p&1) ^ (a>>1)*(p>>1)))^
            ((a>>1)*(p&1))^((b>>1)*(q&1)))
one,z = G[:2]
K = G[:8]
def cen(T):
    return [g for g in G if all(mul(g,h)==mul(h,g) for h in T)]
for minus in (0,1):
    assert all(mul(x,mul(y,w))==mul(mul(x,y),w) for x,y,w in product(G,repeat=3))
    assert cen(G) == [one,z] and len(cen(K))==8
    I = [[g for g in G if g[0]==p and mul(g,g)==one] for p in range(1,4)]
    print("minus",minus,"lifts squaring to 1",list(map(len,I)),"commuting pairs",
          sum(mul(x,y)==mul(y,x) for x,y in product(*I[:2])))
    # Fix line <3> in P. The two lifts there are conjugate by K.
    a,b = I[-1]
    assert any(mul(k,a)==mul(b,k) for k in K)
    A = {min(g,mul(g,a)) for g in cen([a])}
    def op(x,y):
        h = mul(x,y)
        return min(h,mul(h,a))
    def pi(g):
        return int(g[0] not in (0,3))
    toggles = [g for g in A if pi(g) and op(g,g)==one]
    print("m2 labeled",128//len(A),"aut",len(A),"kernel",sum(not pi(g) for g in A),
          "visible involutions",len(toggles),"centralizer sizes",
          [sum(op(g,h)==op(h,g) for h in A) for g in toggles])
    for n in range(1,4):
        H = [x for x in product(A,repeat=n) if len(set(map(pi,x)))==1]
        def prod(x,y):
            return tuple(map(op,x,y))
        Z = [x for x in H if all(prod(x,y)==prod(y,x) for y in H)]
        sq = {prod(x,x) for x in H}
        print("n",n,"group",len(H),"center",len(Z),"squares=center",sq==set(Z),
              "involutions over 1",sum(pi(x[0]) and prod(x,x)==(one,)*n for x in H))
```

標準出力

```text
minus 0 lifts squaring to 1 [6, 6, 2] commuting pairs 8
m2 labeled 16 aut 8 kernel 4 visible involutions 4 centralizer sizes [4, 4, 4, 4]
n 1 group 8 center 2 squares=center True involutions over 1 4
n 2 group 32 center 4 squares=center True involutions over 1 16
n 3 group 128 center 8 squares=center True involutions over 1 64
minus 1 lifts squaring to 1 [2, 2, 2] commuting pairs 0
m2 labeled 16 aut 8 kernel 4 visible involutions 0 centralizer sizes []
n 1 group 8 center 2 squares=center True involutions over 1 0
n 2 group 32 center 4 squares=center True involutions over 1 0
n 3 group 128 center 8 squares=center True involutions over 1 0
```

</details>

(27) は実際に巡回するコピー上で移動の和を計算する。
§15.3 では輪積内の交換を全列挙し、各 $G_h$ の生成元の像で奇偶を指定して持ち上げを数える。
最後の3行は §14.1 の危険な分岐に対する確認である。

<details>
<summary>表示の識別に要る個数、組交換、指定した持ち上げ、全状態の保証</summary>

```python
from collections import Counter
from itertools import product
from math import gcd, prod

# For a generator in a cyclic visible group, test a cycle from the product
# of the actual edge labels. dp is the set of attainable totals.
for p,h in [(2,1),(2,2),(2,4),(3,1),(3,2),(5,2),(7,1)]:
    n=p**h
    first=None
    for g in range(1,n):
        if not g%p:
            continue
        o=n//gcd(n,g)
        lifted=range(g,n*p,n)
        dp={0}
        for d in range(1,o+1):
            dp={(x+y)%(n*p) for x in dp for y in lifted}
            if o%d==0 and any((a*(o//d))%(n*p)==0 for a in dp):
                first=min(first or n,d)
                break
    assert first==n
    print('cyclic',p,h,'minimum copies',first)

# D8 and Q8 as pairs (rotation, reflection parity).
E=list(product(range(4),range(2)))
W=list(product(E,E,range(2)))
for neg in (0,1):
    def op(x,y):
        i,b=x
        j,c=y
        return ((i+(-1)**b*j+2*neg*b*c)%4,b^c)
    def mul(x,y):
        return (op(x[0],y[x[2]]),op(x[1],y[x[2]^1]),x[2]^y[2])
    a=(E[0],E[0],1)
    central=[x for x in W if mul(a,x)==mul(x,a)]
    swaps=[x for x in W if x[2] and mul(x,x)==W[0]]
    assert all(any(mul(y,a)==mul(x,y) for y in W) for x in swaps)
    assert len(swaps)==8 and set(central)=={(v,v,k) for v,k in product(E,range(2))}
    print('minus',neg,'swaps,centralizer,visible',
          len(swaps),len(central),len({(v[1],w[1],k) for v,w,k in central}))

    # In each source G_h, generate h rotations and a reversing element t.
    # Its square equals the square of the last rotation.
    def candidates(h,parity):
        for t in [(a,parity) for a in range(4)]:
            for rot in product([(a,0) for a in range(4)],repeat=h):
                if op(t,t)!=op(rot[-1],rot[-1]):
                    continue
                if all(op(op(x,t),x)==t for x in rot):
                    yield frozenset(rot+(t,))

    data={(h,k):Counter(candidates(h,k)) for h in range(1,6) for k in (0,1)}
    for r in range(1,6):
        vals=[]
        for j in range(1,r+1):
            total=0
            for X,c in data[j,1].items():
                total+=c*prod(sum(d for Y,d in data[h,0].items()
                                if all(op(x,y)==op(y,x) for x in X for y in Y))
                            for h in range(1,r+1) if h!=j)
            vals.append(total)
        assert all(b==2*a and a>0 for a,b in zip(vals,vals[1:]))
        print('r, selected lift counts',r,vals)

# Recovery at capacities 1,2,3 in the presence of an optional branch.
def reach(arcs):
    q=[0]
    for i in q:
        for x,y in arcs:
            if i==x and y not in q:
                q.append(y)
    return set(q)
for t in (1,2,3):
    F=reach([(0,i) for i in (1,2) if i<=t])
    R=reach([(0,i) for i in (1,2) if 2*i-1<=t])
    print('capacity, reachable, recoverable, guarantee',t,sorted(F),sorted(R),1 in F and F<=R)
```

標準出力

```text
cyclic 2 1 minimum copies 2
cyclic 2 2 minimum copies 4
cyclic 2 4 minimum copies 16
cyclic 3 1 minimum copies 3
cyclic 3 2 minimum copies 9
cyclic 5 2 minimum copies 25
cyclic 7 1 minimum copies 7
minus 0 swaps,centralizer,visible 8 16 4
r, selected lift counts 1 [8]
r, selected lift counts 2 [64, 128]
r, selected lift counts 3 [1024, 2048, 4096]
r, selected lift counts 4 [32768, 65536, 131072, 262144]
r, selected lift counts 5 [2097152, 4194304, 8388608, 16777216, 33554432]
minus 1 swaps,centralizer,visible 8 16 4
r, selected lift counts 1 [8]
r, selected lift counts 2 [64, 128]
r, selected lift counts 3 [1024, 2048, 4096]
r, selected lift counts 4 [32768, 65536, 131072, 262144]
r, selected lift counts 5 [2097152, 4194304, 8388608, 16777216, 33554432]
capacity, reachable, recoverable, guarantee 1 [0, 1] [0, 1] True
capacity, reachable, recoverable, guarantee 2 [0, 1, 2] [0, 1] False
capacity, reachable, recoverable, guarantee 3 [0, 1, 2] [0, 1, 2] True
```

</details>

### 16.4　切り口の再構成と二つの反例

最初は $G=\{(a,b,a)\mid a,b\in\mathfrak S_3,\ \mathrm{sgn}(a)=\mathrm{sgn}(b)\}$ に (42) を使う。
切り口の二群はどちらも $\mathfrak S_3$ となる。
次は二元の鎖 $H_k$ から、整数の下位 $k$ ビットで指定した元の集合 $X$ について $[X,H_k]$ を取る。
$H_2$ への全準同型を生成元で列挙し、(41) の辞書順の再選択、核の交わり、再構成後の位数を確かめる。
最後は $Q_{16}$ の位数8の生成元 $r$ について $r^2$ を中心に入れる。得た $D_8$ から $Q_{16}$ への射は
全ての対合を一つの $C_2$ に送るので、(39) の後の置換で実際に位数が8から4に下がる。

<details>
<summary>非可換な切り口、部分群の指定、辞書順の選択</summary>

```python
from itertools import product, permutations
from math import prod

# Count the path group independently by its cells and seams.
def widths(G,mul,U,V):
    n=len(U)-1
    assert all(U[i]<=U[i+1] and V[i]>=V[i+1] for i in range(n))
    assert all(len(U[i]&V[i])==1 for i in range(n+1))
    for H in U+V:
        assert all(mul(x,y) in H for x,y in product(H,repeat=2))
    ports=[len(G)//(len(a)*len(b)) for a,b in zip(U,V)]
    cells=[len(G)//(len(a)*len(b)) for a,b in zip(U,V[1:])]
    assert ports[0]==ports[-1]==1
    assert prod(cells)==len(G)*prod(ports)
    return cells,ports[1:-1]

T=list(permutations(range(3)))
def parity(p):
    return sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))%2
G=[(a,b,a) for a,b in product(T,repeat=2) if parity(a)==parity(b)]
def permprod(x,y):
    return tuple(tuple(a[k] for k in b) for a,b in zip(x,y))
L=[{g for g in G if g[i:]==G[0][i:]} for i in range(4)]
R=[{g for g in G if g[:i]==G[0][:i]} for i in range(4)]
print('nonabelian seam',len(G),widths(G,permprod,L,R))

# Source H_k, k generators and k-1 center bits. Cell group H_2.
def op(k,x,y):
    return x^y^(((x&(y>>1))&((1<<(k-1))-1))<<k)
def comm(k,x,y):
    return op(k,x,y)^op(k,y,x)

def check(k,X):
    n=k-1
    S=range(2**(2*k-1))
    W={0}
    for x,i in product(X,range(k)):
        W|={a^comm(k,x,1<<i) for a in W}
    def project(g,R):
        return min(op(k,g,x) for x in R)
    def support(g):
        return {i for i in range(n) if (g>>i)&3 or (g>>(k+i))&1}
    L=[{g for g in S if all(j<i for j in support(g))} for i in range(n+1)]
    R=[{g for g in S if all(j>=i for j in support(g))} for i in range(n+1)]
    order=sorted(S,key=lambda x:next(i for i,a in enumerate(L) if x in a))
    maps=[]
    for img in product([x for x in range(8) if op(2,x,x)==0],repeat=k):
        if any(comm(2,img[i],img[j]) for i in range(k) for j in range(i-1)):
            continue
        basis=img+tuple(comm(2,img[i],img[i+1]) for i in range(n))
        h=[0]*len(S)
        for x in S[1:]:
            i=(x&-x).bit_length()-1
            h[x]=op(2,h[x^(1<<i)],basis[i])
        if any(h[x] for x in W):
            continue
        assert all(h[op(k,x,1<<i)]==op(2,h[x],img[i]) for x in S for i in range(k))
        maps.append(h)
    maps.sort(key=lambda h:[h[x] for x in order])
    residue={x for x in S if all(h[x]==0 for h in maps)}
    assert W<=residue
    bar=[project(x,residue) for x in S]
    def mul(x,y):
        return bar[op(k,x,y)]
    B=set(bar)
    U,V=[],[]
    for i in range(n+1):
        # All elements in R[j] (j >= i) are already in R[i].
        fs={next(d for d,h in enumerate(maps) if h[x]) for x in R[i]-residue}
        U.append({bar[x] for x in L[i] if all(maps[d][x]==0 for d in fs)})
        V.append({bar[x] for x in R[i]})
    inter=[len(W)//(len(W&a)*len(W&b)) for a,b in zip(L,R)]
    print('k X |Q| |barQ| #maps max-overlap cells-ports',k,X,
          len(S)//len(W),len(B),len(maps),max(inter),widths(B,mul,U,V))

for k,X in [(2,[]),(3,[5]),(4,[]),(4,[5]),(4,[9]),(4,[15]),(4,[5,10])]:
    check(k,X)

# Q16 with r^8=1, b^2=r^4, b r b^{-1}=r^{-1}. Move r^2 to the center.
def quat(x,y):
    a,i=x
    b,j=y
    return ((a+(-1)**i*b+4*i*j)%8, i^j)
E=list(product(range(8),range(2)))
z=(4,0)
a=(2,0)
assert all(quat(a,x) in (quat(x,a),quat(quat(x,a),z)) for x in E)
assert any(quat(a,x)!=quat(x,a) for x in E)
def power(g,n):
    v=E[0]
    for _ in range(n):
        v=quat(v,g)
    return v
images=[]
for x,y in product(E,repeat=2):
    if power(x,4)==power(y,2)==E[0] and quat(y,x)==quat(power(x,3),y):
        images.append([quat(power(x,i),power(y,j)) for i,j in product(range(4), range(2))])
print('Q16 quotient, maps, residual',8,len(images),len(set(zip(*images))))

```

標準出力

```text
nonabelian seam 18 ([6, 18, 6], [6, 6])
k X |Q| |barQ| #maps max-overlap cells-ports 2 [] 8 8 36 1 ([8], [])
k X |Q| |barQ| #maps max-overlap cells-ports 3 [5] 16 16 136 2 ([4, 16], [4])
k X |Q| |barQ| #maps max-overlap cells-ports 4 [] 128 128 656 1 ([8, 8, 8], [2, 2])
k X |Q| |barQ| #maps max-overlap cells-ports 4 [5] 32 32 528 2 ([4, 16, 4], [4, 2])
k X |Q| |barQ| #maps max-overlap cells-ports 4 [9] 32 32 528 1 ([4, 8, 4], [2, 2])
k X |Q| |barQ| #maps max-overlap cells-ports 4 [15] 16 16 496 1 ([4, 4, 4], [2, 2])
k X |Q| |barQ| #maps max-overlap cells-ports 4 [5, 10] 16 16 496 1 ([4, 4, 4], [2, 2])
Q16 quotient, maps, residual 8 4 4
```

</details>

§13 の射数行列は行ごとに、生成元の全ての像から積を検査した。二つの行列の同時相似も $m=1,2$ で全列挙した。

<details>
<summary>台の上での消去と同時相似の個数</summary>

```python
from itertools import product

# G is listed by a multiplication table and chosen generators.
def table(V,op,gens):
    idx={x:i for i,x in enumerate(V)}
    M=[[idx[op(x,y)] for y in V] for x in V]
    assert all(M[M[x][y]][z]==M[x][M[y][z]]
               for x,y,z in product(range(len(V)),repeat=3))
    return M,[idx[x] for x in gens]

def cyclic(n):
    return table(range(n),lambda x,y:(x+y)%n,[1%n])
def ext(m):
    return table(list(product(range(2),range(2),range(m))),
        lambda x,y:(x[0]^y[0],x[1]^y[1],(x[2]+y[2]+(m//2)*x[0]*y[1])%m),
        [(1,0,0),(0,1,0),(0,0,1)])

def hom(G,H):
    M,gens=G
    N,_=H
    total=0
    for values in product(range(len(N)),repeat=len(gens)):
        seen={0:0}
        todo=[0]
        for x in todo:
            for g,v in zip(gens,values):
                y=M[x][g]
                if y not in seen:
                    seen[y]=N[seen[x]][v]
                    todo.append(y)
        assert len(seen)==len(M)
        total+=all(N[seen[x]][v]==seen[M[x][g]]
                   for x in todo for g,v in zip(gens,values))
    return total
V=table(list(product(range(4),repeat=2)),lambda x,y:tuple((i+j)%4 for i,j in zip(x,y)),
        [(1,0),(0,1)])
G=[cyclic(1),cyclic(4),ext(2),ext(4),V,cyclic(2)]
for i,H in enumerate(G):
    counts=[hom(H,T) for T in G[1:5]]
    delta=sum(x*y for x,y in zip(counts,[8,-12,7,-3]))
    assert delta==(-12 if i==5 else 0)
    print(i,counts,delta)

# M_{D,E}, p=3, dimension 2m. Directly count simultaneous similarity classes.
def multiply(x,y,m):
    return tuple(sum(x[i*m+k]*y[k*m+j] for k in range(m))%3
                 for i,j in product(range(m),repeat=2))
for m in (1,2):
    X=list(product(range(3),repeat=m*m))
    I=tuple(int(i==j) for i,j in product(range(m),repeat=2))
    S=[(g,h) for g,h in product(X,repeat=2) if multiply(g,h,m)==I]
    maps=[{x:multiply(multiply(g,x,m),h,m) for x in X} for g,h in S]
    pairs=set(product(X,repeat=2))
    classes=0
    while pairs:
        x,y=pairs.pop()
        pairs.difference_update((a[x],a[y]) for a in maps)
        classes+=1
    assert classes >= 3**(m*m)
    print('m, |GL|, pairs, orbits, lower',m,len(S),len(X)**2,classes,3**(m*m))
```

標準出力

```text
0 [1, 1, 1, 1] 0
1 [4, 8, 16, 16] 0
2 [4, 36, 64, 16] 0
3 [8, 120, 224, 64] 0
4 [16, 40, 160, 256] 0
5 [2, 6, 8, 4] -12
m, |GL|, pairs, orbits, lower 1 2 9 9 3
m, |GL|, pairs, orbits, lower 2 48 6561 351 81
```

</details>

### 16.5　独立反証の範囲

次の四つの作り方で (30) の階数を調べた。

1. $\mathfrak S_3$ は小さいブロックで直接列挙し、$r=14$ までは (33) から計算。§13 の重みを付けた場合も調べた。
2. 左右でそれぞれ $C_3,C_5$ の反転拡大を使う。試験を両加法群の複数コピーに対する同じ反転の直積とする。
   $C_3$ 側だけを増やした場合と両方を増やした場合を比較した。
3. 可視群を $P=C_2^2$、さらに $Q_8\to C_2^2$ で引き戻した場合を取る。
   左右で $\mathbf F_3,\mathbf F_5$ に別々の符号で作用させる。試験は $k=1,\ldots,m$ に対する
   $(\mathbf F_3^k\oplus\mathbf F_5^k)\rtimes Q_8$ の直積である。
   $C_2^2$ へは二つの符号を独立に選べる。$Q_8$ へは全ブロックで中心に送るか、
   一つのブロックの $Q_8$ を自己同型で送って残りを中心に送る。加法群の奇数部分は自明に写り、
   $Q_8$ の可換化から $C_4$ に全射がないのでこれで尽くす。24自己同型は三つの非零指標を各順列4回ずつ動かす。
   持ち上げ数は各符号と可換する加法写像の次元と、非零符号での補正一個から (33) と同様に計算した。
4. $\mathbf F_3$ の鎖で台による集約を行い、長さ5までは全列挙で照合した。長さ13まで拡張し、各24次の行列を調べた。

非冪零の極端例でも固定部品での達成があり、一般の (31) の反例はこの範囲では得られていない。
同時に、一つの種類の試験だけ、または片側の素数だけでは階数を測り落とす例が出ている。

<details>
<summary>正の重み、二つの素数、四元数による引き戻し、鎖長13まで</summary>

```python
"""G-145 D2 independent checks. Python 3.9+, no external packages."""
from collections import Counter
from itertools import product, permutations
from math import gcd

def rank(a):
    """Exact row reduction over Q, cancelling common factors after every step."""
    a = list(map(list, a))
    r = 0
    for j in range(len(a[0])):
        k = next((k for k in range(r, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        for i in range(r+1, len(a)):
            if a[i][j]:
                g = gcd(a[r][j], a[i][j])
                u, v = a[r][j]//g, a[i][j]//g
                b = [u*x-v*y for x,y in zip(a[i],a[r])]
                g = gcd(*b) or 1
                a[i] = [x//g for x in b]
        r += 1
        if r == len(a):
            break
    return r

def moment(modes, size):
    # Each public length starts at 1. A mode (a,b) contributes a^i b^j.
    return rank([[sum(c*a**i*b**j for (a,b),c in modes.items())
                  for j in range(1,size+1)] for i in range(1,size+1)])

def enumerate_s3(blocks):
    # Source = direct product of G_k = (C3)^k semidirect C2.
    # Enumerate images (x,e) in C3 semidirect C2 of the generators.
    # t_b are the sign generators, u_bh generate the abelian 3-kernels.
    out = Counter()
    d = len(blocks)
    for eps in product(range(2), repeat=d):
        for x in product(range(3),repeat=d):
            if any((1-e)*a for e,a in zip(eps,x)):    # t_b^2 = 1
                continue
            if any((eps[i]*x[j]-eps[j]*x[i])%3       # [t_i,t_j]=1
                   for i in range(d) for j in range(i)):
                continue
            for y in product(range(3), repeat=sum(blocks)):
                start = 0
                for b,k in enumerate(blocks):
                    if any(y[start:start+k]) and any(e!=(b==i) for i,e in enumerate(eps)):
                        break                           # t_i conjugates u_bh
                    start += k
                else:
                    out[eps] += 1
    return out

def diagonal(blocks):
    c = Counter({(1,1):1, (3,3):2**len(blocks)-1-len(blocks)})
    for k in blocks:
        a = 3**(1+k)
        c[a,a] += 1
    return +c

def weighted(blocks,size):
    # At each position choose S3 or C2 (both ports sign or identity).
    # Only the internal all-C2 word has weight (2^n - 1)^2. All others 1.
    # The resulting lift polynomial obeys f_n(3) = 2 f_n(1) at every n.
    modes = diagonal(blocks)
    def f(n,t):
        return (1+t)**n + 4**n - 2**(n+1)
    return rank([[sum(c*f(i,t)*f(j,t) for (t,_),c in modes.items())
                  for j in range(1,size+1)] for i in range(1,size+1)])

def mixed_sign(blocks):
    # The two targets have kernels C3 and C5. Source block sizes are (u,v).
    c = Counter({(1,1):1, (3,5):2**len(blocks)-1-len(blocks)})
    for u,v in blocks:
        c[3**(u+1),5**(v+1)] += 1
    return +c

def q8_or_v4(m,q8):
    # V4 acts through two independent characters. For Q8 pull back along
    # Q8 -> V4. H has m blocks of dimensions (k,k), k=1,...,m.
    if not q8:
        c = Counter()
        # Independent characters, each chosen among 4^m maps H -> C2.
        counts = Counter({0:1, 1:4**m-1-m})
        counts.update(range(2,m+2))
        for i,j in product(counts, repeat=2):
            c[3**i,5**j] += counts[i]*counts[j]
        assert sum(c.values()) == 16**m
        return c
    # Central image, or one surjective block with one of 24 automorphisms.
    c = Counter({(1,1):4**m})
    for k in range(1,m+1):
        for p in permutations(range(3)):
            c[3**(1+k*(p[0]==0)),5**(1+k*(p[1]==1))] += 4**m
    assert sum(c.values()) == 4**m + m*24*4**(m-1)
    return c

def heisenberg_chain(n, size):
    # H has n vertices, [v_i,v_{i+1}] independent central generators, p=3.
    # For two nonzero characters x,y compatibility requires
    # x_i y_j = x_j y_i on every nonedge. Group by support, ignoring signs.
    # All characters with the same support have the same outgoing counts.
    supports = range(1<<n)
    edges = []
    for s in supports:
        near = (1<<n)-1
        for i in range(n):
            if s>>i & 1:
                near &= (1<<(i+1)) | ((1<<i)>>1)
        extra = near & ~s
        # On each component in the induced complement, y/x is constant.
        todo, parts = s, []
        while todo:
            comp = todo & -todo
            while True:
                common = (1<<n)-1
                for i in range(n):
                    if comp>>i & 1:
                        common &= (1<<(i+1)) | ((1<<i)>>1) | (1<<i)
                new = comp | (todo & ~common)
                if comp == new:
                    break
                comp = new
            parts.append(comp)
            todo &= ~comp
        parts.extend(1<<i for i in range(n) if extra>>i & 1)
        row = [(0,1)]
        for block in parts:
            row += [(t|block,2*c) for t,c in row]
        edges.append(row)
    if n<=5:
        # Independent check of support compression by direct enumeration.
        for s in supports:
            x = [(s>>i)&1 for i in range(n)]
            z = Counter(sum(1<<i for i,b in enumerate(y) if b)
                        for y in product(range(3),repeat=n)
                        if all((x[i]*y[j]-x[j]*y[i])%3 == 0
                               for i in range(n) for j in range(i-1)))
            assert z == dict(edges[s])
    # Every edge has a common lift factor 3^n, harmless to rank.
    v, moments = [1]*len(supports), []
    for t in range(2*size+1):
        moments.append(sum((2**bin(s).count('1'))*v[s] for s in supports))
        v = [sum(c*v[j] for j,c in row) for row in edges]
    return rank([[moments[i+j+2] for j in range(size)] for i in range(size)])

if __name__ == '__main__':
    for blocks in [(0,), (0,1), (1,2), (0,1,2), (1,2,3)]:
        brute = enumerate_s3(blocks)
        assert Counter((v,v) for v in brute.values()) == diagonal(blocks)
        print('S3 direct enumeration',blocks,'lift counts',sorted(brute.values()))
    print('r, minimum 3-dimension, test length, S3 rank')
    for r in range(2,15):
        blocks = list(range(0 if r<4 else 1,r-1))
        value = moment(diagonal(blocks),r)
        assert value == r and sum(blocks) == (r-1)*(r-2)//2
        print(r,sum(blocks),sum(max(1,k) for k in blocks),value)
    print('Positive weighting with H=C2, rank at size 20:', weighted([0],20))
    print('m, weighted S3, C3-only test, mixed C3/C5 test, V4, Q8, all using size m+2')
    for m in range(2,11):
        w = weighted(list(range(1,m+1)),m+2)
        a,b = (moment(mixed_sign([(k,k*t) for k in range(1,m+1)]),m+2) for t in (0,1))
        c,d = (moment(q8_or_v4(m,flag),m+2) for flag in (False,True))
        assert (w,a,b,c,d) == (m+1,2,m+2,1,m+2)
        print(m,w,a,b,c,d)
    print('Heisenberg chain test vertices, rank of 24 x 24')
    for n in range(1,14):
        rho = heisenberg_chain(n,24)
        assert rho >= (n-1)//2
        print(n,rho)
```

標準出力

```text
S3 direct enumeration (0,) lift counts [1, 3]
S3 direct enumeration (0, 1) lift counts [1, 3, 3, 9]
S3 direct enumeration (1, 2) lift counts [1, 3, 9, 27]
S3 direct enumeration (0, 1, 2) lift counts [1, 3, 3, 3, 3, 3, 9, 27]
S3 direct enumeration (1, 2, 3) lift counts [1, 3, 3, 3, 3, 9, 27, 81]
r, minimum 3-dimension, test length, S3 rank
2 0 1 2
3 1 2 3
4 3 3 4
5 6 6 5
6 10 10 6
7 15 15 7
8 21 21 8
9 28 28 9
10 36 36 10
11 45 45 11
12 55 55 12
13 66 66 13
14 78 78 14
Positive weighting with H=C2, rank at size 20: 1
m, weighted S3, C3-only test, mixed C3/C5 test, V4, Q8, all using size m+2
2 3 2 4 1 4
3 4 2 5 1 5
4 5 2 6 1 6
5 6 2 7 1 7
6 7 2 8 1 8
7 8 2 9 1 9
8 9 2 10 1 10
9 10 2 11 1 11
10 11 2 12 1 12
Heisenberg chain test vertices, rank of 24 x 24
1 1
2 1
3 2
4 5
5 7
6 8
7 10
8 11
9 13
10 14
11 16
12 17
13 19
```

</details>

### 16.6　非可換核の反復と仮定を外す試験

定理12aで $N=K$ を選ぶ。位数16の二面体群と一般四元数群では回転指数の偶奇、
4文字の対称群では置換の符号を読む。大きさの異なる8個のブロックまでを調べる。
最初の差は半直積で同変性を使う計算と、実際の二重の引き戻しを積表で作り
Cayley グラフの辺に沿って像を延長する計算を照合する。全て $e=1$ で差が見えた。

<details>
<summary>二つの読み方での持ち上げ数と異なる値の個数</summary>

```python
from collections import Counter
from itertools import permutations, product
from functools import lru_cache

def run(title,G,mul,mark):
    one=G[0]
    K=tuple(x for x in G if not mark(x))
    inv={x:next(y for y in G if mul(x,y)==one) for x in G}
    def conj(x,y):
        return mul(mul(x,y),inv[x])
    @lru_cache(None)
    def commute(A,B):
        return all(mul(x,y)==mul(y,x) for x in A for y in B)
    @lru_cache(None)
    def join(A,B):
        return frozenset(mul(x,y) for x in A for y in B)
    # Extend partial maps one new generator at a time.
    def hom(src,allowed,op=mul):
        def extend(a,gens):
            if len(a)==len(src):
                yield a
                return
            x=next(s for s in src if s not in a)
            for y in allowed(x):
                b=dict(a)
                choices=gens+[(x,y)]
                q=[(op(s,x),mul(t,y)) for s,t in a.items()]
                for s,t in q:
                    if s in b:
                        if b[s]!=t:
                            break
                        continue
                    if t not in allowed(s):
                        break
                    b[s]=t
                    q.extend((op(s,u),mul(t,v)) for u,v in choices)
                else:
                    yield from extend(b,choices)
        return list(extend({src[0]:one},[]))
    base=hom(G,lambda g:K)
    lifts=hom(G,lambda g:[x for x in G if mark(x)==mark(g)])
    sub=hom(K,lambda k:K)
    assert not any(commute(frozenset(f.values()),frozenset(K)) for f in lifts)
    def combine(A,B):
        out=Counter()
        for a,i in A.items():
            for b,j in B.items():
                if commute(a,b):
                    out[join(a,b)]+=i*j
        return out
    def array(homs):
        result=[Counter() for i in range(8)]
        for h in homs:
            maps=Counter(frozenset(z.values()) for z in sub if all(
                z[conj(x,k)]==conj(h[x],z[k]) for x in G for k in K))
            curr=Counter({frozenset([one]):1})
            H=frozenset(h.values())
            for row in result:
                for B,w in curr.items():
                    row[join(B,H)]+=w
                curr=combine(curr,maps)
        return result
    T,Z=array(base),array(lifts)
    # Independently test X_0 times X_1 = D times (D x_P D).
    J=[(x,y) for x in G for y in G if mark(x)==mark(y)]
    def direct(marked):
        outer=base if marked else lifts
        choices=lambda g:[x for x in G if mark(x)==marked*mark(g[0])]
        inner=hom(J,choices,lambda a,b:(mul(a[0],b[0]),mul(a[1],b[1])))
        return sum(commute(frozenset(h.values()),frozenset(w.values()))
                   for h in outer for w in inner)
    for n in (1,3,7):
        values=[]
        for i in range(n+1):
            w=Z[i]
            for j in range(n+1):
                if i!=j:
                    w=combine(w,T[j])
            values.append(sum(w.values()))
        if n==1:
            assert values==[direct(False),direct(True)] and values[0]!=values[1]
        print(title,len(K),n,"distinct",len(set(values)),"first two",*values[:2])
for sq in (0,4):
    run("Q16" if sq else "D16",list(product(range(8),range(2))),
        lambda x,y:((x[0]+(-1)**x[1]*y[0]+sq*x[1]*y[1])%8,x[1]^y[1]),
        lambda x:x[0]%2)
run("S4",list(permutations(range(4))),lambda x,y:tuple(x[i] for i in y),
    lambda x:sum(v>w for i,v in enumerate(x) for w in x[i+1:])%2)
```

標準出力

```text
D16 8 1 distinct 2 first two 192 320
D16 8 3 distinct 4 first two 98304 163840
D16 8 7 distinct 8 first two 105553116266496 175921860444160
Q16 8 1 distinct 2 first two 128 256
Q16 8 3 distinct 4 first two 65536 131072
Q16 8 7 distinct 8 first two 70368744177664 140737488355328
S4 12 1 distinct 2 first two 60 156
S4 12 3 distinct 4 first two 96 192
S4 12 7 distinct 8 first two 816 912
```

</details>

§9.2 末の二例について、巡回群の場合は剰余類の対を列挙して各冪で消える数を比べる。
形式変数の一つの評価による階数下界と、位数の小さい巡回群からの射数で評価した階数を併記する。
二の冪の長さについては $1$ から $32$ の初期長と繰り返し幅の全組で調べる。

<details>
<summary>指数を制限しない巡回群と二の冪の長さ</summary>

```python
from itertools import product
from fractions import Fraction

def rank(A):
    A=[[Fraction(t) for t in row] for row in A]
    k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:
            continue
        A[k],A[i]=A[i],A[k]
        for i in range(k+1,len(A)):
            c=A[i][j]/A[k][j]
            A[i]=[u-c*v for u,v in zip(A[i],A[k])]
        k+=1
    return k

for p in [2,3]:
    for i,j in product(range(1,6),repeat=2):
        G=[(a,b) for a,b in product(range(p**i),range(p**j)) if (a-b)%p==0]
        for h in range(6):
            actual=sum(a*p**h%p**i==0 and b*p**h%p**j==0 for a,b in G)
            assert actual==p**(min(h,max(i,j))+min(h,min(i,j)-1))
    I=range(1,10)
    # Assign [C_{p^i}] = 1/(i+1)! to the polynomial variables.
    formal=rank([[1+min(i,j) for i in I] for j in I])
    numeric=[rank([[p**(min(h,max(i,j))+min(h,min(i,j)-1))
                    for i in I] for j in I]) for h in range(1,6)]
    print('p, formal, cyclic tests',p,formal,numeric)
for n in (8,16,32,64,128,256):
    print('repetitions, max. permitted rows',n,
          max(sum((a+i*b).bit_count()==1 for i in range(n+1))
              for a in range(1,33) for b in range(1,33)))
```

標準出力

```text
p, formal, cyclic tests 2 9 [2, 2, 2, 2, 2]
p, formal, cyclic tests 3 9 [2, 2, 2, 2, 2]
repetitions, max. permitted rows 8 4
repetitions, max. permitted rows 16 5
repetitions, max. permitted rows 32 6
repetitions, max. permitted rows 64 7
repetitions, max. permitted rows 128 8
repetitions, max. permitted rows 256 9
```

</details>

<a id="scope"></a>

## 17　どの問いが動くか

[開予想] **第2サイクルの未決部分は (31) の試験の組み立てである。** 同じ持ち上げの分布を片側で読み、両側で掛けて合成し、
その合成を区別する試験自体も、同じ形式の部品で実現できるかを問う。

### 17.1　元の問題に代入したときの差

| 問い | 既知の道具で得ていたこと | 本稿の論証で追加すること | (31) が真なら加わること |
| --- | --- | --- | --- |
| A・問題9.18 | n1038 §§3, 7 の外部作用と中心、定義辺の追加、個々の固定入力での全解 | (21)–(27) で原始入力の成分ごとの変更と表示の制限に対する全解・最初の相違。さらに (28)–(29a) で、全く別の実装に替えても相対頻度が強制する核の下界 | 定理8の全ての非有界な族で、$O(r)$ 段の実装間の $r$ 個の独立な再同定分布を、固定部品の一個の試験で示せる |
| B・n1039 §18.11、付録E 問題E.1 | N15 は有限なら正則分割、N19 は一部の群、V1 は全時間の有限機械 | 任意の共有群の (14)、正則分割の構成、同点でも内部候補の見えない (17) の判定。非全射の比較も (42) で扱える | 実際に必要な相手の試験本数の下界を、全ての群の同型を列挙せず、一つの変更要求の型の数値で示せる。試験部品は求める階数に依存しない |
| C・一時資源と復旧 | 容量ごとの有限状態グラフ、D2、D5、T4–T11 | §14 で任意長の段間に残した位置・有限の予約状態を含む全状態保証と、比較に必要な情報を共に選別。§15 で改修と予備1枠の交換を計算 | 安全な全候補に限定した後の比較の不足にも同じ試験規模を適用できる。退路そのものは独立に調べる |

A の可視射は固定した有限群への集中を意味しない。グラフ・群・作用から選び直し、表示変更に伴う像の縮小や拡大も検査する。
(3) の最小化でも実装側の群と射は全て動かす。ただし比較するための観測と、各試験で指定する可視の意味は揃える。
n1038 §61.1 の比較類だけから可視群まで自由に選び直す問題、§63 の四候補は残る。
B の手順の切り替えは一回である。非同期の全時刻で左右の語を照合する一般系へ拡大すれば N12・N13 が妨げる。
C の許容表の完全二分法や R13 のホモロジー消滅比は主張に含めない。

### 17.2　最も近い既知の方法

- **射数の反転。** Lovász の有限構造の同定、Burnside 環の印、n1038 §16.1、n1039 N3 が (29) と定理10後半に近い。
  大きさを先に抑えたときの全射・単射による反転は既知である。
  正規化後に残る直積因子の最小化、手順長と反転すべき群の規模の対応、固定した局所表から作れる試験への制限を区別した。
- **拡大と複製。** Schreier の因子系、軌道と安定部分群の対応、群作用の誘導、輪積の共役と中心化群を使う。
  Tamanoi の *Generalized orbifold Euler characteristics of symmetric orbifolds and covering spaces* に現れる
  同変主束の分類と同じく、軌道を一つずつ扱って指数関数を得る操作自体は新規性に数えない。
  核の作用が自由な有限 $D$ 集合の分類としての (21)、その自由軌道 (28) 自体も同様である。
  ここで必要なのは分裂しない拡大を含む (21) の番号への射、表示を制限した際の差 (27)、
  一つの軌道から元の比較を復元する (28) と実装の最小化の接続である。
- **群の列と正則性。** Forney・Trott の *The dynamics of group codes: State spaces, trellis diagrams, and canonical encoders*
  の状態空間と (42) は近い。左右の片に支持を持つ群で割る操作、有限オートマトンの閉包性、
  群の Fitting 分解と Krull–Remak–Schmidt 定理は既知の方法である。
  これらだけでは、実行の元の言語から全長の正規な自己準同型を取り出す (9)–(12)、
  直既約因子一つの左右の作用を計算する (14)、商の試験を再び有界な文字に戻す (41) は得られていない。
- **階数と必要な試験。** 可認識級数の Hankel 行列、Freedman・Lovász・Schrijver の
  *Reflection positivity, rank connectivity, and homomorphisms of graphs* における接続行列、
  n1039 N4・N5・N15 が近い。固定された有限状態表現での階数制限や Gram 分解は前提である。
  N10 が示すように個々の試験での有限階数から、群の積を残した応答の有限階数は出ない。
  本稿はどの一因子がその差を作るかを判定し、固定した一つの反復対での $n-O(1)$ と、
  (32) の鋭い必要規模、(34) の固定部品の追加費用を与える。

**照合範囲。** n1038、n1039、第9章、付録E、関連する GOAL とレポートの主張と証明を照合した。
外部の項目は既知の方法との比較である。外部書誌・原論文の再取得はできていない。
とくに非可換群符号の同定、制限した試験群による射数行列の階数、輪積の部分群に値を取る持ち上げの文献全体について
同値な既発表定理の有無は未確認である。世界初という判断はしない。

### 17.3　横断チェック

- **[第3問・G-146](../goals/G-146-aat-degenerate-separation-and-finite-word-bounds.md)。**
  §14 では全状態の退路条件を、候補に添えられる有限個の状態集合のビットで決めた。
  無限な整数の零判定や準アフィン生存領域での $\mathrm{AG}\,\mathrm{EF}$ をこの有限表に置き換える段階は与えていない。
- **[第4問・G-144](../goals/G-144-aat-change-containment-and-structural-decoupling.md)。**
  §10.2 の三直線の例では任意の二部門を接続できても三部門一斉には個数を増やす必要がある。
  中間層が (29) を保つなら (29a) は低減できない。中間層で観測自体を替えられる設計や閉路での整合条件を分ける必要がある。
- **第10問・n1039 §17 候補Ⅰ。** (25) は動く表示に比較の合成を要求する。
  各可視元での一致だけでは §10.1 末の反例がある。有限群の表で比較を全て検出できることから、
  非簡約な基底上での比較の全厚みへの延長や運用全体にわたるスタックの有限表示は従わない。
- **[G-143 §§30–31](G-143-aat-future-equivalence-and-preemptive-choice.md)。**
  一ビットが見えるか、合流先で忘れた一辺に沿う比較を戻せるか、という各試験に加え、ここでは同じ再同定を積まで同時に合わせる。
  別々の番号についての可否は §5、§15 の差を落とす。逆に (29) の相対頻度が一致しても
  (4) の独立な群を戻さない限り、名前付き比較を全て運ぶことはできない。

<a id="review2"></a>

## 18　試験の規模から、実際に持ち越す対応へ

[開予想] **予想9の判定。** [第2サイクルの事前予測](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8594#issuecomment-8183410434)
のうち、左右別の成長説は二軸の反転、試験の種類の増大説は符号共有で破れた。
同じ因子の成長説は §16 の反証を通過した。(31) の一般形は解けていない。

| 第2サイクルの独立査読 | 予想9 | 紙上部分結果 | 独立に確かめた点と反映した指摘 |
| --- | --- | --- | --- |
| 厳密性・反証 | No major findings | No major findings | 巡回商での準同型の延長で (32)、(36a)、§13 の行列を再計算。費用の読取りと容量ごとの削除規則を明記 |
| 新規性・波及 | No major findings | No major findings | 正規部分群と対合の計数で §11.2、置換で §15 を検査。軌道分類そのものを既知と明記し、§9.2 の二つの仮定を個別に外した |
| 工学 | No major findings | No major findings | スロット付きの移動、復旧語、混在列の全可視射を別に計算。§15.3 の復号条件と、自由に復号する場合を明記 |

定理12aも三者が別に検査した。これは改訂前の条件での査読である。
[改訂後の自己点検表](../../.codex/skills/conjecture-discovery-loop/references/counterexample-to-conjecture-examples.md)
を用いると、試験の規模を主題に据え続ける理由はなくなる。

| 条件 | この時点での判定 |
| --- | --- |
| 1　多世界 | 通過。§§6、16。標数・分裂性・可換性・資源上限を動かした |
| 2　一般性と鋭さ | §9.2 と §13 の各反例。退路は候補の選別にだけ使い、中心予想での非退化は未確認 |
| 3　証明の壁 | 通過。§§11–12 の部分定理、§13 の三つの失敗 |
| 4　新規性 | 分布の最小化、因子の両側への作用、長さと階数の結び付きが残る。外部照合の限界は §17.2 |
| 5　事前の二課題 | 未達。§10 と §§8–9 の成果はあるが、(31) の一般形を外しても問題9.18 と候補Ⅱへのそれらの結論は変わらない |
| 6　主たる設計判断 | 未達。§15 の価格4と5は (31) の真偽に依存しない。任意の復号も許すと一つの相手で足りる |
| 7　独立査読 | 改訂前の六判定は上表。新しい主張は別に査読を要する |

| G-145 §5 の固有要件 | 得たこと | 残ること |
| --- | --- | --- |
| 1　一般性 | 多ビット、非可換核、候補別価格、多資源・復旧、任意長を扱った | 退路と持ち上げを同じ選択で決める |
| 2　未解決課題への適用 | 問題9.18 で (21)–(27)、候補Ⅱで (14) を導いた | 予想自体から元の二課題に新たな結論が必要 |
| 3　設計と移行 | (3)、§§5、14–15 により表示を保つ最小核、予約と復旧に差が出る | 確保する記憶も費用に含め、採用保証に関わる問いへ進む |

**引継ぎ。** 残すのは (21)–(27) の整合選択と、(14) から (17) に至る判定、(36a) の非可換核の試験である。
退けるのは、証明用の試験を小さくするだけで実装の採否が変わるという説明である。
次に判別するのは、**可視変更に応じて担当や記録を選び直せるとき、合流と全ての比較を保ちながら実際に持ち越す情報はどれだけ小さくできるか**である。
