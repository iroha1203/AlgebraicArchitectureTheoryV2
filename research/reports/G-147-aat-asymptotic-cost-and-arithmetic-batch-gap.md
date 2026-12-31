# G-147　局所検査で見落とす費用と整数で最適になる処理件数

[GOAL カード](../goals/G-147-aat-asymptotic-cost-and-arithmetic-batch-gap.md) ・ [第5問・第9問](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md) ・ [追跡 Issue #8626](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626)

[開予想] **問い。** どの環で機械を動かすか、何件を束ねるか、係数を何ビットで持つかを決める前に、局所ごとに作った試作品から何が分かるか。以下の各ラベルは次のラベルまでの主張と根拠に適用する。T を仮定した帰結にも [開予想] の印を付ける。紙上の結果と有限検算を分ける。Lean 形式化は行っていない。

[n34]: ../../docs/note/n1034_universal_limits_of_observation_and_change.md
[n35]: ../../docs/note/n1035_effective_radii_and_asymptotic_matrix_ranks.md
[n36]: ../../docs/note/n1036_nonlinear_minimal_realization_and_law_discovery.md
[n40]: ../../docs/note/n1040_ten_problems_of_aat_and_shigure.md

<a id="localprice"></a>
## 16　第6回　近傍から見分けられない費用差を求める

[開予想] [三つの予測と検査順](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626#issuecomment-8241819406)。第5回では同時に使える頂点の個数だけを数えると失敗した。同じ入力のまま、各頂点がどの費用で効くかを動かす。これから示す等式で、二者競合において測るべき量は**全局所可解な入力の分数彩色数の上限**に絞られる。

[紙上証明済み・査読通過] **設定 B の観測。** [第11章定理11.8](../../docs/aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md) の修復候補を頂点、包含極小な双対障害の台を辺とする。以下ではこの表が得られた後の読解を扱う。表を列挙する時間が小さいとは仮定しない。逆に、任意の有限な包含極小辺族がここで生じ得る。辺ごとに一座標を取り、欠陥 $`o`$ を全成分1、頂点 $`v`$ の修復像を $`v`$ を含む辺の座標部分空間とすればよい。双対汎関数の台から生じる辺は元の辺の和集合で、各単独の辺も現れる。これは同定を許した修復像を入力とする段階の話である。

[紙上証明済み・査読通過] 有限ハイパーグラフ $`H`$ の頂点数 $`n\gt0`$、辺は空でなく重複なしとする。空辺なら全候補でも修復できない。単価は全頂点で1。費用 $`\tau`$ は全辺に当たる最小の頂点数、$`\tau^*`$ は各頂点を $`[0,1]`$ で選べる分数最小値である。
観測は候補と障害を区別した二部接続グラフの、全ての根での誘導半径 $`R`$ の球の同型類の多重集合とする。同じ球内では頂点の一致を読める。球をまたいで同じ識別子で貼れると半径1で全表を復元でき、この設問は消える。全ての根を使うので、少数の標本からの推定誤差は含まない。

[紙上証明済み・査読通過] $`\mathcal C`$ は次の操作で閉じる非空な族とする。頂点の写像 $`J\to H`$ が各辺上で単射で、その像が $`H`$ の辺なら、$`H\in\mathcal C`$ から $`J\in\mathcal C`$ が従う。候補を複数の場所に分け、競合を一部だけ残せるという意味である。包含極小辺だけを使うときは、行先に包含がなければ元にも真の包含はあり得ない。頂点や辺に固定の種類があり、写像でそれを保つ場合も含められる。

[紙上証明済み・査読通過] **定理22。** $`L_{D,R}`$ を、各候補が高々 $`D`$ 辺に現れ、同じ観測を与える $`\mathcal C`$ の二つの表の間での $`\tau/n`$ の差の絶対値の上限とする。$`w\ge0`$ は頂点費用で、重み付き費用を添字で表す。このとき

```math
 \boxed{\displaystyle
 L(\mathcal C)=\sup_{D\ge1}\lim_{R\to\infty}L_{D,R}
  =\sup_{\substack{H\in\mathcal C\\\sum_v w_v=1,\ w\ge0}}
          \big(\tau_w(H)-\tau^*_w(H)\big).}                           \tag{24}
```

[紙上証明済み・査読通過] 右辺を $`g`$ とすれば、半径 $`2T`$ で見積もりの絶対誤差を $`(g+D/(2\sqrt T))/2`$ 以内にできる。$`g`$ の保証された上界でもよい。従って任意精度で近傍から一様に見積もれるための必要十分条件は、この族が全ての費用で整数最適解を持つ被覆多面体からなること。ここで一様とは各次数上限を先に固定する意味であり、未知の次数への一つの半径ではない。最悪の二入力には誤差の半幅が必要になる。

[紙上証明済み・査読通過] **上界の証明。** $`x\in[0,1]^n`$ 上で次の凸関数を使う。

```math
 F(x)=\sum_v x_v+\sum_e\max\{0,1-\textstyle\sum_{v\in e} x_v\}.
```

[紙上証明済み・査読通過] 最小値は $`\tau^*`$ である。足りない分をその辺の任意の一頂点に足せる。1を超えず、後の辺の不足は増えない。各成分 $`1/2`$ から出発し、成分が1からその位置の不足辺数を引いた値である劣勾配を使う。等号の辺は不足に数えない。これを $`\eta=1/(2D\sqrt T)`$ 倍して引き、各成分を区間へ射影する。各回の $`F/n`$ は二部接続グラフ上で二段ずつ読めば集計できる。初期点を含む $`T`$ 回の最小値を $`u`$ とする。
最適点までの距離の二乗を一回ごとに展開し、射影で増えないことと劣勾配不等式を使って足すと
$`0\le u-\tau^*/n\le (n/4+T\eta^2 nD^2)/(2T\eta n)=D/(2\sqrt T)`$。
従って $`\tau/n`$ は $`[u-D/(2\sqrt T),u+g]`$ にある。同じ球の多重集合ではこの区間が共通なので、中点を使えばよい。

[紙上証明済み・査読通過] **逆方向。** 右辺で任意の有限表 $`H`$ と有理費用を取る。両最小値は費用に連続で、これで十分。分母を払った整数費用を $`a_v`$、総和を $`W`$、$`H`$ の頂点数を $`m`$、分数最適解を $`x_v=l_v/q`$ とする。
各頂点を $`Na_v`$ 個の頂点に分ける。各 $`s`$ 頂点辺から一つずつ複製を取る全ての候補辺を、$`s\ge2`$ なら独立に確率 $`C/N^{s-1}`$ で採用し、単点辺は全て採用する。零費用の頂点に関係する辺は消える。元への写像は各辺上で単射である。
任意の小さい $`\epsilon\gt0`$ に対し、$`C`$ を十分大きく固定する。次の三つを同時に達成できる。

1. 元の各辺について各頂点の複製を $`\epsilon N`$ 個以上ずつ選ぶと、その中に採用辺がある。失敗確率の上界は各辺で $`2^{NW}\exp(-C\epsilon^s N)`$ であり、単点辺では失敗しない。
2. 任意に指定された $`R`$ に対し、長さ $`2R+1`$ 以下の二部接続グラフの単純閉路が $`o(N)`$ 個。長さ $`2t`$ の場合、候補頂点の選択は $`O(N^t)`$、各辺の残りの選択は $`O(N^{s-2})`$、採用確率を掛けると辺ごとに $`O(1/N)`$ となる。閉路内の辺は相異なる。従って期待値は $`R`$ 固定で有界である。
3. 出現数の総和が $`K N`$ 以下。期待値が $`O(N)`$ なので、$`R`$ によらず一定の $`K`$ で違反確率を $`1/4`$ 以下にできる。

[紙上証明済み・査読通過] $`D\gt K/\epsilon`$ を一度決める。出現数が $`D`$ を超える頂点と各短閉路の候補頂点一つを、接する辺ごと削除する。十分大きな $`N`$ なら削除数は $`2\epsilon N`$ 以下。残った表を $`J`$ とする。残った頂点だけで選ぶ限り第1条件は保たれる。独立集合（辺全体を含まない頂点集合）で $`\epsilon N`$ 個以上使った複製の元は $`H`$ の独立集合である。よって
$`\tau(J)\ge N\tau_a(H)-(m+2)\epsilon N`$。

[紙上証明済み・査読通過] $`J`$ の $`q`$ コピーと、次の $`q`$ 枚の被覆を比べる。各頂点を $`q`$ 枚にし、元が $`v`$ ならその最初の $`l_v`$ 枚を選ぶ。各辺も $`q`$ 枚にし、各接続をそれぞれ置換で対応させて、辺の各枚が少なくとも一つの選択に当たるようにする。これは $`\sum_{v\in e} l_v\ge q`$ により、選んだ枚を辺側で巡回的に続けて置き、残りを全単射に延ばせばよい。各接続ごとに選んでよい。どちらも族の条件を満たす。基底の球が木なので、どちらでも根の各複製で同じ誘導球が現れる。後者の費用は高々 $`qN\tau^*_a(H)`$ である。
両者の共通の頂点数は高々 $`qNW`$。差が正のとき、正規化しても $`(\tau_a-\tau^*_a-(m+2)\epsilon)/W`$ 以上が残る。任意の $`R`$ に同じ $`D`$ で通り、最後に $`\epsilon`$ を小さくできる。差が零なら初めから下界は明らかである。$`\square`$

[紙上証明済み・査読通過] **構造条件を外すと。** 三角形だけの非交和の族は全半径で費用が一定だが、右辺は少なくとも $`1/6`$。複製と競合の選び直しを許す条件は逆方向で必要である。費用の分数化だけでなく、見積もりに何を渡すかが (24) で効いている。

<a id="jointprice"></a>
## 17　同じ量が整数の必要枠数を支配する

[紙上証明済み・査読通過] **定理23。** $`\mathcal C`$ が定理22の条件を満たすグラフ族で少なくとも一辺を含むとする。
$`\chi_k(G)`$ を各頂点が相異なる $`k`$ 枠を必要とするときの最小総枠数とする。分数彩色数 $`\chi_f`$ は独立集合に非負の係数を付け、各頂点を総量1以上覆う最小の係数和である。このとき

```math
 \boxed{\displaystyle
 A(\mathcal C)=\sup_{G\in\mathcal C}\chi_f(G)
     =\sup_{G\in\mathcal C}\inf_{k\ge1}\frac{\chi_k(G)}k,
 \qquad L(\mathcal C)=\frac12-\frac1{A(\mathcal C)}.}                  \tag{25}
```

[紙上証明済み・査読通過] 無限大の逆数は0とする。第一の等号は有理最適解の分母を払う通常の分数彩色である。整数の $`k`$ 倍実現の最小容量に一致することは定理21の対角化から従う。ここでは入力ごとに $`k`$ を選べる。全入力共通の最小倍率までは (25) から読めない。

[紙上証明済み・査読通過] 第二の等号を示す。線形計画の双対性で $`\chi_f(G)`$ は非負の総費用1の下で独立集合の最大費用 $`\alpha_w`$ の逆数の最大値に等しい。分数被覆は全頂点 $`1/2`$ でよいから (24) の右辺は $`1/2-1/A`$ 以上。
逆に分数最小頂点被覆の端点は半整数である。実際、成分が0と1の間である頂点に限り、端の和が1の辺で結ぶ。二部連結成分なら両部を逆向きに小さく動かせて端点に反する。残る各成分は奇閉路を含むので全て $`1/2`$ となる。1の頂点を選び、半分の頂点の誘導グラフでは総費用の $`1/A`$ 以上を取れる独立集合を残して他を選べばよい。費用増は半分の頂点の総費用に $`1/2-1/A`$ を掛けた量以下である。$`\square`$

[紙上証明済み・査読通過] **算術への適用。** (22) の必要数を全て1とし、各場所で成功する入力の族を $`\mathcal C_b`$、その値を $`A(b)`$ とする。写像に沿って同じ射影を使えば定理22の条件が成り立つ。
$`b\ge2`$ で $`A(b)\gt b`$ なら、(25) の下界で $`\alpha_w\lt1/b`$ と取れる。このとき比較する二表は**同じ近傍を返し、全局所可解であり、一方は整数で単発可能、他方は全倍率で不可能**ともできる。
実際、分数被覆に全成分 $`1/2`$ を使って二枚の被覆を二部二重被覆にする。こちらは二色でよい。一方、複製した表側の独立率は証明中の損失を小さくすれば $`1/b`$ 未満であり、$`kb`$ 枠で各頂点を $`k`$ 回は覆えない。両表の局所解は元の同じ射影を使える。(25) の差にも任意に近づける。
必要数が混在する定理21の容量5でも、分離した $`w`$ に対して $`\alpha_w\lt\sum w_v r_v/b`$ を同じ複製で保てる。二部の左右で先頭と末尾から $`r_v`$ 枠を使えばよい（各辺で必要数の和は $`b`$ 以下）。失敗側の独立率は $`2/5`$ 未満なので横断率の差は $`1/10`$ を超える。これは混在する場合の最悪差を等号で求めた主張ではない。

[紙上証明済み・査読通過] **定理24（小容量の正確な値）。** 法2の奇ベクトルの直交グラフを $`B_b`$ とする。$`b\ge2`$ で

```math
 A(b)\le\chi_f(B_b)=\chi_1(B_b)
     =U(b)=2^{\lfloor b/2\rfloor}+\mathbf1_{b\ {\rm odd}}.             \tag{26}
```

[紙上証明済み・査読通過] $`2\le b\le7`$ では**全て等号**である。各 $`k\ge1`$ で最悪の総枠数はちょうど $`kU(b)`$ で、近傍から見分けられない差は (25) で $`A=U(b)`$ とした値である。

[紙上証明済み・査読通過] **上界。** 2進で得た各射影の像を法2に落とせば $`B_b`$ へのグラフ準同型となる。
$`b=2m`$ では座標を対にして、各対が等しいベクトルの空間 $`W`$ を取る。$`W=W^\perp`$。奇ベクトルを含む各剰余類 $`x+W`$ の元 $`x+w`$ を $`x\cdot w`$ により二分すれば各組の内積は1である。計 $`2^m`$ 色になる。逆に独立集合の一点 $`x`$ との差は全等方で $`x^\perp`$ 内にあり、その線形包の次元は $`m-1`$ 以下である（非退化な $`2m-1`$ 次元の中で自分の直交補に含まれる）。よって独立数は高々 $`2^{m-1}`$。

[紙上証明済み・査読通過] $`b=2m+1`$ では孤立点 $`\mathbf1`$ を除き、各点から $`\mathbf1`$ を引く。残るのは非退化な交代空間 $`\mathbf1^\perp`$ の非零点であり、独立集合は全等方部分空間の中に入る。大きさは $`2^m-1`$ 以下である。逆に $`K=\mathbb F_{2^m}`$ として $`K^2`$ 上の行列式に体の跡を施した非退化交代形式を使えば、同じ次元なので交代空間は同型である。$`K`$ 直線ごとに一色を使い、孤立点に任意の色を付ければ $`2^m+1`$ 色で済む。両場合とも点数を独立数で割った下界は分数彩色にも効く（奇数のときは孤立点を除いた点数で割り算をする）。

[紙上証明済み・査読通過] **下界。** 容量5までは $`b`$ 頂点のクリークが使える。容量6では、第5回に使わなかった五座標の全符号を足し、大きさ1、3、5の台を持つ直線族 $`X_6`$ にそれぞれ一本あたり $`16,4,1`$ の費用を置く。大きさ1、2、4の台を持つ $`Y_6`$ には $`4,0,1`$ を置く。辺は直交対とする。頂点数は182と156である。総費用は512と144、独立集合の最大費用はそれぞれ64と18になる。

[紙上証明済み・査読通過] 最後の有限補題は [§17 の検算](#check6) で再現する。各台の大きさで符号付き置換が推移的なので、使う最初の種類の一点を固定し、その前の種類を除いて探索する。第一の方法は候補を直交クリークに分割して各最大費用の和で枝を刈る。第二の方法は補グラフで極大クリークを列挙する。既選択の共通隣接集合を未試行 $`P`$ と試行済み $`Z`$ に分け、$`P\cup Z`$ の一点を取る。未報告の極大拡張はこの点自身かその非隣接点を $`P`$ 内から使うので、この分岐だけでよい。両方法とも有理数または整数で判定する。

[紙上証明済み・査読通過] Zhu の分数彩色数の直積定理により、両成分で辺を要求するグラフ $`X_6\times Y_6`$ の分数彩色数は両者の小さい方、従って8以上である。実数と2進では左、奇素数では右の射影が使えるので上界8と一致する。容量7はこの例に全頂点と競合する頂点を一つ足せばよい。新頂点に使う独立集合は他を含められないため分数彩色数も1増える。上界の彩色を $`k`$ 回繰り返せば任意の $`k`$ で主張が従う。$`\square`$

[紙上証明済み・査読通過] **有限規模の意味。** 容量6の上の一例には28,392頂点、28,923,300辺がある。入力の全てを頂点番号各16ビットの辺列とすると約110.3 MiB、8枠の予約表は一枠一ビットで28,392バイトである。これはこの格納形式の量である。この表の検査は各辺のマスクの論理積で済む。7枠で全局所可解な入力全てを引き受ける方針は、必要数を何倍してもこの例で破れる。8枠なら提出された法2の像を一回走査して割り当てられる。全素数の検査そのものを有限時間で終えられると仮定する必要はない。これは無条件の判断であり、以下の未決の予想からの判断に数えない。

### 17.1　容量8で壊れる構成と、法4でも下がらない上界

[開予想] **第6回の候補。** 全ての $`b\ge2`$ で $`A(b)=U(b)`$ か。もし真なら、最悪の局所誤差と全ての整数倍率での最悪の所要枠数が (25) と (26) だけで決まる。実数でも直線の直交グラフに分数彩色数 $`2^{\lfloor b/2\rfloor}`$ 以上の上限を要求する強い主張である。これは通常の頂点彩色の下界だけでは得られない。

[反証済み no-go] **構成を強くした二説。** $`X_b,Y_b`$ を非零成分が $`\pm1`$ で台がそれぞれ奇数、2の冪である全直線の直交グラフとする。各説のうち一様説は $`X_b`$ の台に等しい総費用を置き、台内でも均等に分ける。奇数次の全台はここだけ費用0とする。重み説は台の大きさ別の費用も許す。どちらも $`Y_b`$ は任意の重みを許す。台の大きさごとに推移的なので、双対の重みは平均でこの形にできる。

| 予測 | 容量6の判別 | 追加した判別 |
| --- | --- | --- |
| 一様な剰余類で両方 $`U`$ 以上 | $`X_6`$ の総費用512で独立費用64、$`Y_6`$ も通る | 容量8で $`547/64\gt8`$。棄却 |
| 重みを最適化すれば両方 $`U`$ 以上 | 同じ。非一様にする必要はなかった | 容量8で両方とも16未満。棄却 |
| 容量6で既に $`A\lt U`$ | 直積で $`A(6)=8`$。棄却 | 別の容量で $`A\lt U`$ かは未決 |

[紙上証明済み・査読通過] **有限補題の最小性。** 容量2〜7で $`X_b`$ の台の大きさ1、3、5に $`16,4,1`$（全台を除く）と置き、$`Y_b`$ で5以下は軸のみ、6と7は軸と四座標にそれぞれ $`(4,1),(32,1)`$ を置いた。いずれも最大独立費用は総費用を $`U(b)`$ で割った値以下である。下の反証担当の有限全探索による。従って二説とも強化の最小反例は8である。

[反証済み no-go] **証明方針1の限界。** 容量8で $`I_m`$ を、直線の向きを適切に取ると
$`\sum_{i\le m}x_i\gt m/2+\#\{i\gt m:x_i=-1\}`$ となる直線全体とする。最初の座標群では $`xy\ge x+y-1`$、残りは $`xy\ge\min(x,0)+\min(y,0)`$ なので内積が正である。
$`C`$ は台が最初の一点と残る三つの固定した互いに素な対のうち任意の組との和集合、$`D`$ は最初の一点または残り七点の Fano 平面の直線の八点での補集合とする。ともに全符号を取れる。台の交わりが常に奇数である。
各独立集合を符号付き座標置換で一様に動かし、表の量を配分すると全ての直線が総量1以上覆われる。

| 直線族と台別の本数 | 独立集合の順 | 分数彩色の係数（同じ順） | 総量 |
| --- | --- | --- | --- |
| $`X_8`$、8, 224, 896, 512 | $`I_1,I_3,C,D`$ | $`(9,31,18,5)/4`$ | $`63/4`$ |
| $`Y_8`$、8, 56, 560, 128 | $`I_1,I_3,I_7`$ | $`(88,7,80)/11`$ | $`175/11`$ |

[反証済み no-go] $`X_8`$ の $`I_1`$ だけで台別に1, 21, 35, 7本あり、台ごと総費用1なら $`547/64`$。別の検算でも、二つの球冠と二つの法2の独立集合を使って $`X_8`$ に $`1112/71`$ の上界を得た。球冠はある $`z`$ について $`2(x\cdot z)^2\gt(x\cdot x)(z\cdot z)`$ を満たす直線全体である。直交する二本が同時に入らないことは Bessel の不等式から従う。
二つの族のどの部分グラフを取っても、それらの直積からは $`U(8)`$ を達成できない。これは**小成分の直線族だけによる達成**への反例である。

[紙上証明済み・査読通過] **証明方針2の限界。** $`B_b`$ の全直交をそのまま持ち上げることもできない。法2の五軸と台123、124、125を取る。指定軸を保つと台外の成分は零。第一成分を1にして第二成分を奇数 $`a,b',c`$ とすれば、各二数の積が法4で $`-1`$ となる必要がある。奇数の平方は1なので無理である。これは特定の持ち上げ方の失敗である。しかし法4の許す実現を全てまとめても上界は一切下がらない。

[紙上証明済み・査読通過] **補題25。** $`\mathbb Z/4`$ 上の階数1の対称冪等行列全体の直交グラフの分数彩色数は $`U(b)`$ である。
各像の生成ベクトルを法2での最初の非零位置 $`i`$ で1に規格化する。像は非退化な自由直線で、逆に各奇ベクトル $`x`$ の上の $`x+2u`$（$`u_i=0`$、$`u`$ は法2）の全てが使える。上界は法2から従う。

[紙上証明済み・査読通過] 下界では奇数次の孤立点の上は数えない。独立集合が使う剰余類全体を $`S`$ とし、その誘導グラフでの $`x`$ の次数を $`d_x`$ とする。
隣接する $`y`$ について使った持ち上げを一つ固定すると、選ばれた $`x+2u`$ は全てその持ち上げとの内積が法4で2でなければならない。従って $`u\cdot y`$ は一定。これらの $`y`$ の張る次元を $`t`$ とすると、$`u_i=0`$ への制限でもその階数は変わらない。$`y`$ は $`x^\perp`$ にあり $`e_i`$ はそこにない。$`d_x\le2^t-1`$ なのでこの剰余類内で選べる割合は高々 $`2^{-t}\le1/(d_x+1)`$。
これを $`S`$ で足すと、無作為順で全隣人より先に来る点数の期待値以下であり、従って $`S`$ の独立数以下。法2で使った点数と独立数の比がそのまま下界になる。$`\square`$

[紙上証明済み・査読通過] **混在する必要数の検査。** §15.2 の各基底対の全頂点に1ずつ費用を足す。独立集合は各基底対で高々 $`b`$ 個を使い、等号なら一行か一列である。容量6では $`6\cdot121\cdot16=11616`$ から少なくとも1失う。容量5ではさらに $`T`$ ごとに使った四頂点のクリーク10個の所属頂点に1ずつ、$`q`$ の頂点にも1足す。$`q`$ を選べば基底対かクリークのどこかで1失うから独立費用は高々 $`5\cdot41\cdot14+10=2880`$。一方 $`\sum w_v r_v`$ は14401になる。従って容量5の $`k`$ 倍で実際に必要な枠数は少なくとも $`5k+\lceil k/2880\rceil`$。必要数を1にそろえるとこの余分は消える。

[開予想] **区別すべき点。** 定理22・23は入力の全族に対する双対性で、有限個の場所から $`A`$ を計算する手続きはまだない。補題25は法4までの上界で、二つの構成の失敗は任意の2進直線、任意の実直線の上限を下げる証明にはならない。次の判別では許される直線族を固定しない。

<a id="review6"></a>
### 17.2　第6回の査読、既知との差と引継ぎ

[開予想] **比較範囲。** 定理22には Yoshida の有界次数制約充足問題に対する基本線形計画と定数時間近似、定理23には頂点被覆の乗法的な線形計画ギャップと分数彩色数の関係（Singh）が近い。ここでは写像で引き戻せる族を固定し、不揃いな辺の大きさを許し、**全ての根の誘導球が多重度まで同じ**という観測で正規化加法誤差を測った。高内周化、線形計画、分数彩色、直積の定理自体に新規性は主張しない。これらの先行結果との比較は網羅的ではない。

[開予想] **難しさと取り下げた範囲。** 単位球面上の直交対を含まない可測集合の面積率を $`\mu\gt0`$ とする。実数の各直線の単位代表を一斉に無作為回転し、この集合に入る頂点を取ると各頂点が確率 $`\mu`$ で選ばれる独立集合になる。従って $`A(b)\le1/\mu`$。候補は Witsenhausen の問題に $`\mu\le1/U(b)`$ を要求する。一方で実数や奇素数や高い2冪の試験を外したどの中間族でも、法2の試験を残す限り、候補が真なら同じ値になる。全ての場所が実際に必要になる状況をこの予想だけでは分類できない。

| 独立査読 | 中心 $`A(b)=U(b)`$ | 定理22〜24・補題25 |
| --- | --- | --- |
| 厳密性 | No major findings。容量8の検査が退けた構成と本命を区別 | No major findings。削除後の被覆、量化順、4本の再現を確認 |
| 新規性・一般性 | Major finding。場所の一部を外しても同じになる。必要数の混在と一般の係数変更に未到達 | No major findings。容量6の二つの費用下界と法2による回復を区別 |
| 工学 | Major finding。容量8の最悪の拒否例の規模が定まらない | No major findings。匿名の全近傍と静的な枠に限定。保存量の丸めを修正 |

[開予想] **前進の型は問題横断と構成的反証。** 7条件は1・3で小さい容量の核心を検査、2の一般性と4の独自性が部分的、5は (25) まで、6は主に無条件、7は部分のみ。GOAL §5 の1と3は未達、2は B の横断数と C の射影系で直接つながったが範囲が残る。

* **残す結果**　(24) と (25)、容量7までの正確な値、法4の限界。
* **退けた説明**　符号付きの小成分を全て集めれば足りるという説明。法2での上限を無条件に真値と同一視すること。
* **次に判別する一問**　三者以上の競合で場所ごとに別々の二者が衝突を防ぐ場合、どの局所情報が横断費用と整数の処理枠数の両方を決めるか。

<a id="capacity"></a>
## 15　第5回　同時に使えない資源を整数の枠に置く

[開予想] **出発点。** [第1回の三組](#examples) では各場所で行列を選び直せた。第4回の (18) で整数と局所を分けたのは分母だけだった。ここでは同じ Atom を複数の Law で使うとき、割当てを共有することの効果を測る。例えば各処理が一定の時間枠を確保し、同じデータを書き換える二処理は同じ枠を使えないとする。

[開予想] **仕様。** 容量 $`b\ge1`$、有限単純グラフ $`G`$、各頂点の必要数 $`1\le r_v\le b`$ を固定する。可換環 $`D`$ の上で実現する各 Atom は $`b`$ 次の行列で、Law は

```math
 P_v^2=P_v=P_v^{\mathsf T},\qquad \det(I+zP_v)=(1+z)^{r_v},
 \qquad P_vP_w=0\quad(vw\in E(G)).                                   \tag{22}
```

$`z`$ は不定元で、係数を一致させる。冪等元の像と核は各局所環で自由な直和因子なので、二式目は各点での階数指定である。これは非平坦な商にも移せる。標数が小さいときの跡だけでは代用できない。
実数と各 $`\mathbb Z_p`$ で**別々に**解けることを「全局所可解」と呼ぶ。合同式だけを使う場合、各素数の全冪で解ければ有限分岐の木に一本の無限路があり、同じ条件となる。
$`k`$ 倍では、グラフを保って $`(b,r)`$ を $`(kb,kr)`$ に替え、行列を全面的に選び直す。
整数で可能な倍率と0は直和で加法部分モノイドになる。§1 の**率の最適値**を取る件数とは区別する。

[紙上証明済み・査読通過] **定理21。** (22) で全局所可解でも**どの正の倍率でも整数解がない**例が存在する最小容量は次の通りである。これ未満なら必ず倍率1で整数解があり、これ以上なら各容量で上の現象が起きる。

| 必要数 | 最小容量 | 失敗する例の頂点数の上界（最小容量で） |
| --- | ---: | ---: |
| 任意。1 と 2 だけでも同じ | 5 | 1766 |
| 全て1 | 6 | 3784 |

[紙上証明済み・査読通過] **整数での読み方。** $`P_{ii}=\sum_j P_{ij}^2`$ から対角成分は0か1であり、対角の外は零になる。従って各枠に入る頂点は独立集合で、その補集合が辺を横断する。逆に各頂点をちょうど $`kr_v`$ 回含む $`kb`$ 個の独立集合があれば整数実現である。席を余分に与えておいて後で減らしてもよい。
この同値から、全倍率の失敗は $`r/b`$ が独立集合の指示ベクトルの凸包に入らないことと同値である。有理点を有理係数で書ければ分母を払え、実係数での所属からは一次独立な拡大列 $`(1,\mathbf1_S)`$ に台を減らして有理係数を得る。
従って、ある非負の頂点費用では1枠の最大独立集合の費用が $`\sum_v w_v r_v/b`$ を**真に**下回る。実際、分離超平面の負の係数を零にしても独立集合族が部分集合で閉じるため左の最大は不変である。

### 15.1　小さい容量では法2の結果から戻せる

[紙上証明済み・査読通過] **容量4。** 法2で像は標準内積について非退化、異なる競合頂点の像は直交する。奇数個の1を持つ非零ベクトルを奇ベクトルと呼ぶ。
座標軸 $`e_i`$ に色 $`i`$、補ベクトル $`\mathbf1+e_i`$ に色 $`i+1`$（巡回）を与える。異なる直交する奇ベクトルの色は異なる。これを全非退化部分空間へ延長し、次元だけ色を割り当てる。

* 直線はその奇ベクトルの色、超平面は直交補の色以外、全空間は全色を使う。
* 平面に奇ベクトルがあれば、それと平面内の直交補直線で正規直交基底ができる。その二本が唯一の奇ベクトルなので、その二色を使う。
* 交代平面には直交補平面の二色以外を使う。両方が交代なら全空間が交代になってしまう。

[紙上証明済み・査読通過] 直交する平面二枚で色は重ならない。直線と平面でも、両方の平面が非交代なら直交する奇ベクトルの性質から従い、交代平面とその直交補なら定義から従う。超平面と共存できる非零部分空間は直交補直線だけである。
これで色を整数の枠に使える。より小さい容量は座標部分空間に入れれば余った軸の色は使わない。

[紙上証明済み・査読通過] **容量5の直線。** 位置を $`\mathbb Z/5`$ で数える。軸にはその位置、零の位置が $`i,j`$ の三座標の奇ベクトルには $`(i+j)/2`$ を与える。後者は $`i,j`$ と異なる。二つの異なる三座標が直交するなら零の位置を一つだけ共有するので、色が異なる。全て1のベクトルは奇ベクトルと直交せず何色でもよい。
この二つの小容量の証明には実数も他の素数も要らない。

### 15.2　同じ競合仕様で各素数を通す

[紙上証明済み・査読通過] **各枠の選択。** 有理直線を非零ベクトル $`x`$ で表し、$`L_x=xx^{\mathsf T}/(x^{\mathsf T}x)`$ とする。全体の符号を同一視する。互いに直交する $`b`$ 本を基底と呼ぶ。整数の一つの枠に注目し、選ばれた頂点に印を付ける。必要数の和が $`b`$ のクリークでは、倍率をどう取っても**各枠でちょうど一つ**印が付く。容量を全て使い切るからである。

[紙上証明済み・査読通過] **右の直線族 $`Y`$。** $`b=5,6`$ で全座標軸を取り、先頭4座標と末尾4座標のそれぞれに、台の大きさが2または4で非零成分が $`\pm1`$ の全直線を入れる。軸の基底、二軸をその和と差に替えた基底、四軸を四座標の符号積が一定の四本に替えた基底を取る。どの基底も少なくとも一本の軸を含む。射影の分母は2の冪である。

[紙上証明済み・査読通過] 直交対を同時に選ばず各基底をちょうど一度選ぶことはできない。選んだ軸を含む四座標を一つ取る。外の軸は使えない。選んだ軸と他の各軸の和と差からそれぞれ一本を選ぶ必要がある。それら三本が決める相対符号により、印を付けられる四座標の直線は高々一本となる。しかし符号積の異なる二基底のそれぞれで一本が必要である。

[紙上証明済み・査読通過] **左の直線族 $`X`$。** 軸と、台の大きさが3で非零成分が $`\pm1`$ の全直線を取る。軸の基底に加え、任意の四座標で次の四行を用い、各列の符号を自由に変え、外の軸で補う。行は互いに直交し、どの三座標の直線も現れる。分母は1か3である。

```math
 \begin{pmatrix}0&1&1&1\\-1&0&-1&1\\-1&1&0&-1\\-1&-1&1&0\end{pmatrix}.
```

[紙上証明済み・査読通過] **同時に直交する対を競合辺とする。** まず全ての $`(x,y)\in X\times Y`$ を必要数1で使う。左の任意の指定基底 $`C`$ と右の任意の指定基底 $`D'`$ で、一対一対応の各対はクリークを作る。
従って $`C\times D'`$ 内の印は全一行か全一列である。二つの異なる行かつ異なる列には印を置けず、どの一対一対応にも当たるためである。
固定した $`C`$ で右の二基底が一列を共有すれば、行を選んだとき共有列の印は一つで、隣も同じ行になる。右は軸の基底を介してつながっている。一つも行がなければ、選ばれた列の集合が右の全基底を一度ずつ横断する。直交する二列が選ばれると異なる二行を使って衝突するため、これは右での不可能性に反する。
よって各 $`C`$ で必ず一行、しかもその行は右の全ての直線で選ばれる。選ばれた左の直線にも直交対はない。これで左の各指定基底にちょうど一本の印が付いた。

[紙上証明済み・査読通過] **容量6。** 選んだ軸 $`a`$ 以外の位置 $`i,j`$ に対し、台 $`\{a,i,j\}`$ の四本中の印の数を $`m_{ij}`$ とする。$`a`$ を含まない台は使えない。$`\{a,i,j,h\}`$ 上の列符号について一様に平均すると、残る三行の周辺分布はそれぞれ四本に一様だから

```math
                  m_{ij}+m_{jh}+m_{ih}=4 .                            \tag{23}
```

[紙上証明済み・査読通過] 残る五位置の全三角形で (23) が成立する。二位置 $`h,l`$ を比べると、残り三位置で差 $`m_{ih}-m_{il}`$ の任意の二つの和が零なので全て零である。対称性で全て同じになり、整数で $`4/3`$ は取れない。従ってどの整数の枠も存在し得ない。

[紙上証明済み・査読通過] **容量5。** 左に全成分1の $`q`$ を一つ追加し、右では一本目の軸と組ませる。また三位置 $`T`$ ごとに二次元の頂点を一つ追加する。左は $`T`$ 内で $`q_T=\mathbf1_T`$ に垂直な平面（射影は座標射影から $`L_{q_T}`$ を引く）、右は二本目と三本目の軸の平面である。辺はやはり両側で同時に直交する対の全てとする。

[紙上証明済み・査読通過] 追加した $`q`$ の頂点には少なくとも一枠の印が要る。その枠で前段の行の選択を読み、軸を $`a`$ とする。
$`a\in T`$ なら左が $`q_T`$ と外二軸、右が一本目と四、五本目の軸の順である三頂点は、追加平面と合わせて必要数5のクリークとなる。平面は $`q`$ の頂点と競合し、外二軸の行は空なので $`q_T`$ の行に印がある。従って $`m_{ij}`$ は全て正である。さらに三位置の符号で $`i`$ と $`a`$ が異なると、別の $`h\ne i,j,a`$ について既に選んだ $`q_{\{a,i,h\}}`$ と直交する。$`j`$ も同様である。よって全て $`m_{ij}=1`$ となり、この場合も成り立つ (23) に反する。

[紙上証明済み・査読通過] どちらの容量でも、実数と2進整数で左、奇素数の進整数で右の射影を取れば (22) を満たす。分母に関する選言も逆元を選ぶ変数も Law にはない。各辺で**同じ**二つの処理を直交させる。より大きな容量は増加分だけ全頂点と競合する必要数1の頂点をクリークとして追加する。倍率 $`k`$ でもその分の枠がちょうど除かれ、元の割当てを復元できる。これで定理を得た。$`\square`$

### 15.3　判別結果と格上げ

[反証済み no-go] [三説と判別入力の事前記録](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626#issuecomment-8241633206)。表中の可は倍率1で可、不可は該当する族に全倍率で不可の例があることをいう。法2の検査だけを全局所の成功と取り違えないよう、成功する局所解を有理数で提示した。

| 入力 | 平均説（ある倍率で可） | 一枠説 | 複数枠説 | 実際 |
| --- | --- | --- | --- | --- |
| 4 以下、必要数任意 | いつか可 | 可 | 可 | 可 |
| 5、全て1 | いつか可 | 可 | 可 | 可 |
| 5、1 と 2 | いつか可 | 可 | 不可 | 不可 |
| 6 と 7、全て1 | いつか可 | 不可 | 不可 | 不可 |

[反証済み no-go] **二つの失敗。** ① 2進の平面を直交する二直線に分ける方針は容量3の $`I-L_{\mathbf1}`$ で失敗する。法2の像が交代平面だからである。② 直線の総数を容量で割った値と独立数を比べるだけでは、容量6の左86本を排除できない。位置を0始まりで数えると台 013、024、125、345 の全符号16本は独立で、$`16\gt86/6`$。個数だけでなく異なる基底を同じ枠で使い切る条件が効いた。いずれも途中の強化への反例で、定理21は通った。

[紙上証明済み・査読通過] **独立計測。** [検算](#check5) では一方で対称行列を全列挙し、他方で部分空間を列挙した。大きい側は (23) を使わず基底を全て一度ずつ横断する独立集合を探した。容量5の左45本には15解があるが、追加頂点 $`q`$ の枠で要求される印を含むものは零。反証担当はこれと独立に有理射影64個を選び、軸を指定しなければ13解、最初の軸を指定すると零という別の例を得た。そちらの積では左の階数 $`r`$ に対して右の一基底から $`r`$ 本の集合を割り当てる。直交は両側で要求する。各基底対で必要数の和が容量のクリーク全てに当たる独立集合は、一行全体か、一つの列を含む集合全てに限られることを全数検査した。共有する列が最大階数以上の基底どうしで行を識別でき、右の全基底がこの重なりでつながる。列だけなら階数1の一行から右の各基底を一度ずつ選べる。右の全直交対は基底に含まれ、これは不可能。行なら右に依存せず、隣接する左二頂点には同一右基底で互いに素な集合を割り当てられるので印は重ならない。最初の軸に印のある枠が必要となり矛盾する。主証明はこの追加の有限探索を使わない。

[開予想] **既知との違いと持越し。** 実数上の一様階数なら射影階数で使う直交表現である。右の四座標は Peres の24直線による Kochen–Specker 型の矛盾、整数側の多重彩色と凸包は通常の分数彩色である。これら単独からは全素数で同じ容量を保つ最初の失敗は読めない。定理21は [n1027 問題6.3](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) の整数修復障害のうち (22) の容量に関する分類である。障害群の一般構成、任意の多項式 Law の高さ、(91)・(92) は未解決である。

[開予想] **次の一問。** 定理21で有無は決まった。各場所の直交関係から、任意の費用で失う独立集合の割合、従って最小横断費用と一括処理に足すべき枠数をどこまで鋭く予測できるか。

<a id="review5"></a>
### 15.4　第5回の査読、射程と引継ぎ

[開予想] **先行研究についての留保。** 容量6の直積で分数彩色数が容量を上回ることは、両因子で示せば Zhu, *The fractional version of Hedetniemi's conjecture is true* (2011) からも従う。直積の性質自体を新規と数えない。実射影の規格化した階数と独立集合の凸包の比較も Cabello–Severini–Winter, *Graph-Theoretic Approach to Quantum Correlations* や Ramanathan–Horodecki, *Necessary and Sufficient Condition for State-Independent Contextual Measurement Scenarios* に近い。ここで調べた差は、全素数に同時に通る直線族、混在する階数での一段早い失敗、小容量の戻しである。進整数上の直交表現や Kochen–Specker 型の表現で同一の閾値を報じた先行例の有無は未確認である。

| 独立査読 | 中心としての複数枠説 | 定理21を部分結果として |
| --- | --- | --- |
| 厳密性 | Major finding。主張は解けており、§15.3 の強化の反例は本命を阻む証明の壁には数えられない | No major findings。各対応の二項の交換からも行か列の二択を確認 |
| 新規性・一般性 | Major finding。直積の既知結果と区別が必要。局所読解からの最小横断数には届かない | No major findings。(22) での容量の分類を残す |
| 工学 | Major finding。一般の費用・読解半径に対する予想依存の採否は未達。最初から対角に限ると法2で整数に戻る | No major findings。非対角も許す (22) の範囲と3本の出力を確認 |

[開予想] **前進の型は異常値の発掘と格上げ。** 7条件の1は記録済み、2は部分族、3は部分証明のみ、4は先行との差を限定、5・6・7は未達。GOAL §5 の1は多変数・五方向と一般の Law に未接続、2は C の一部、3①は局所半径が残り、3②は必要数の臨界だけである。全体の完了を主張しない。

* **残す結果**　必要数の混在で初めて容量5に下がる定理21と、基底に共通する行の選択。
* **退けた説明**　反復すれば必ず整数化できる説と、一枠の要求だけ見れば足りる説。
* **次に判別する一問**　全局所で使える向きの数と競合の重なりのどちらが、最悪の追加枠数と局所見積もりの誤差を決めるか。

<a id="check6"></a>
### 第6回の有限検算（§§16–17）

<details>
<summary>独立反証　容量2から7までの探索と8の二つの分数彩色</summary>

```python
"""Python 3.10+ standard library. Exact orthogonality and rational certificates."""
from itertools import combinations
from math import comb
from fractions import Fraction

def lines(b, k):
    for indices in combinations(range(b), k):
        s = sum(1 << i for i in indices)
        for a in range(1 << (k-1)):
            n = sum(1 << i for j,i in enumerate(indices[1:]) if a >> j & 1)
            yield s,n  # support, negative mask. The first nonzero sign is +.

def orth(x,y):
    s,n = x
    t,m = y
    u = s & t
    return u.bit_count() == 2*(u & (n ^ m)).bit_count()

def U(b):
    return (1 << (b//2)) + (b & 1)

def check_field(b):
    # Pairwise dot-1 families lie in x+D with D totally isotropic in
    # nonsingular x^perp. For odd b, equality in dim D <= (b-1)/2
    # forces 1+x in D since D is Lagrangian in the even-weight space.
    # For odd b remove isolated 1. The remaining vertices are transitive
    # by t_a(v)=v+(v.a)a for a even. We check this by a reachability test.
    V = [v for v in range(1, (1 << b)-1) if v.bit_count() & 1]
    seen = {1}
    while True:
        new = seen | {y for x in seen for y in V if (x & y).bit_count()%2 == 0}
        if seen == new:
            break
        seen = new  # An edge xy is taken to y from x by t_(x+y).
    assert len(seen) == len(V)
    d = (b-1)//2
    S = [1+sum(6 << (2*j) for j in range(d) if i >> j & 1)
         for i in range(1 << d)]
    S = [s for s in S if s in V]
    assert len(set(S)) == (1 << d) - (b&1)
    assert all((x & y).bit_count() & 1 for x,y in combinations(S,2))
    assert len(V) == U(b)*len(S)

def dual_check(b, weights):
    # Find whether any independent set exceeds total weight/U(b).
    # Sets with a fixed highest support orbit are symmetric under
    # signed permutations, so only one representative is tried first.
    V = [x for k in sorted(weights, key=lambda k: weights[k]) for x in lines(b,k)]
    W = [weights[s.bit_count()] for s,n in V]
    target = sum(W)//U(b)
    assert sum(W) == target*U(b)
    N = len(V)
    full = (1 << N)-1
    A = [sum(1 << j for j,y in enumerate(V) if orth(x,y)) for x in V]
    B = [full ^ a ^ (1 << i) for i,a in enumerate(A)]
    calls = 0

    def branch(P,w):
        nonlocal calls
        calls += 1
        if w > target:
            raise AssertionError((b,weights,w,target))
        # Greedily partition P into mutually orthogonal cliques.
        # At most one vertex per clique can be used. Prefix sums of
        # the clique maxima bound the weight of every unexplored tail.
        colors = []
        pool = P
        upper = w
        while pool:
            R = pool
            Q = best = 0
            while R:
                bit = R & -R
                i = bit.bit_length()-1
                R &= A[i]
                Q |= bit
                if W[i] > best:
                    best = W[i]
            pool ^= Q
            upper += best
            colors.append((Q,upper))
        for Q,bound in reversed(colors):
            if bound <= target:
                return
            while Q:
                i = Q.bit_length()-1
                Q ^= 1 << i
                P ^= 1 << i
                branch(P & B[i], w + W[i])

    P = full
    while P:
        i = P.bit_length()-1
        k = V[i][0].bit_count()
        branch(P & B[i], W[i])
        P &= ~sum(1 << j for j,(s,n) in enumerate(V) if s.bit_count() == k)
    return target,calls

def positive_family(s,n,m):
    # c=1/2 on the first m coordinates and 0 elsewhere.
    # f(+1)=c, f(0)=-c, f(-1)=-1-c. Then f(a)+f(b)<=ab.
    # Pick either orientation of a line whose sum of f is positive.
    M = (1 << m)-1
    return any(2*((s&M).bit_count()-(t&M).bit_count()-t.bit_count()) > m
               for t in (n,s^n))

def certificate(name,K,coeffs,den):
    N = [comb(8,k) * (1 << (k-1)) for k in K]
    V = [x for k in K for x in lines(8,k)]
    # C uses three disjoint pairs. D is the complement of the seven
    # Fano triples {i,i+1,i+3} on the last seven coordinates, plus e_1.
    C = {1 + sum(6 << (2*j) for j in range(3) if i >> j & 1)
         for i in range(8)}
    D = {1} | {255 ^ sum(2 << ((i+j)%7) for j in (0,1,3)) for i in range(7)}
    groups = [[(s,n) for s,n in V if positive_family(s,n,m)]
              for m in ([1,3] if name=='X' else [1,3,7])]
    if name=='X':
        groups += [[x for x in V if x[0] in masks] for masks in (C,D)]
    profiles = []
    for I in groups:
        assert len(set(I)) == len(I)
        assert all(not orth(x,y) for x,y in combinations(I,2))
        profiles.append([sum(s.bit_count() == k for s,n in I) for k in K])
    # The group of signed permutations is transitive within each
    # support size. Average each independent set over this group.
    assert len(coeffs)==len(profiles)
    cover = [sum(c*p for c,p in zip(coeffs,col)) for col in zip(*profiles)]
    needed = [den*n for n in N]
    assert all(got>=want for got,want in zip(cover,needed))
    bound = Fraction(sum(coeffs),den)
    assert bound < U(8)
    print(name,'b=8, K=',K,'N=',N,'profiles=',profiles)
    print('  coefficients=',coeffs,'/',den,'cover=',cover,'needed=',needed,
          'chi_f <=',bound,'<',U(8))
    if name=='X':
        w = sum(Fraction(v,1 << (k-1)) for k,v in zip(K,profiles[0]))
        total = sum(comb(8,k) for k in K)
        assert w>Fraction(total,U(8))
        print('  equal-support weight of first set =',w,'>',Fraction(total,U(8)))

if __name__=='__main__':
    for b in range(2,9):
        check_field(b)
    print('U(2..8) =',[U(b) for b in range(2,9)])
    certificate('X',[1,3,5,7],[9,31,18,5],4)
    certificate('Y',[1,2,4,8],[88,7,80],11)
    for b in range(2,8):
        wx = {k:1 << (5-k) for k in range(1,b,2)}
        wy = {1:1} if b<=5 else {1:(4 if b==6 else 32),4:1}
        for family,w in [('X',wx),('Y',wy)]:
            maximum,nodes = dual_check(b,w)
            print(f'{family} b={b}, weights={w}, alpha_w <= {maximum}, '
                  f'chi_f >= {U(b)}, nodes={nodes}', flush=True)
```

```text
U(2..8) = [2, 3, 4, 5, 8, 9, 16]
X b=8, K= [1, 3, 5, 7] N= [8, 224, 896, 512] profiles= [[1, 21, 35, 7], [0, 16, 60, 28], [1, 12, 48, 64], [1, 0, 112, 0]]
  coefficients= [9, 31, 18, 5] / 4 cover= [32, 901, 3599, 2083] needed= [32, 896, 3584, 2048] chi_f <= 63/4 < 16
  equal-support weight of first set = 547/64 > 8
Y b=8, K= [1, 2, 4, 8] N= [8, 56, 560, 128] profiles= [[1, 7, 35, 1], [0, 3, 40, 6], [0, 0, 35, 16]]
  coefficients= [88, 7, 80] / 11 cover= [88, 637, 6160, 1410] needed= [88, 616, 6160, 1408] chi_f <= 175/11 < 16
X b=2, weights={1: 16}, alpha_w <= 16, chi_f >= 2, nodes=1
Y b=2, weights={1: 1}, alpha_w <= 1, chi_f >= 2, nodes=1
X b=3, weights={1: 16}, alpha_w <= 16, chi_f >= 3, nodes=1
Y b=3, weights={1: 1}, alpha_w <= 1, chi_f >= 3, nodes=1
X b=4, weights={1: 16, 3: 4}, alpha_w <= 32, chi_f >= 4, nodes=6
Y b=4, weights={1: 1}, alpha_w <= 1, chi_f >= 4, nodes=1
X b=5, weights={1: 16, 3: 4}, alpha_w <= 48, chi_f >= 5, nodes=14
Y b=5, weights={1: 1}, alpha_w <= 1, chi_f >= 5, nodes=1
X b=6, weights={1: 16, 3: 4, 5: 1}, alpha_w <= 64, chi_f >= 8, nodes=18636
Y b=6, weights={1: 4, 4: 1}, alpha_w <= 18, chi_f >= 8, nodes=21046
X b=7, weights={1: 16, 3: 4, 5: 1}, alpha_w <= 112, chi_f >= 9, nodes=315372
Y b=7, weights={1: 32, 4: 1}, alpha_w <= 56, chi_f >= 9, nodes=36628
```

</details>

<details>
<summary>別の方法による検算　極大独立集合と球冠</summary>

```python
from itertools import combinations,product
from fractions import Fraction

def rays(b,L):
    A=[]
    for k in L:
        for T in combinations(range(b),k):
            for d in product((-1,1),repeat=k-1):
                a=[0]*b
                for i,x in zip(T,(1,)+d):
                    a[i]=x
                A.append(tuple(a))
    return A

def ids(P):
    while P:
        a=P&-P
        yield a.bit_length()-1
        P-=a

def pro(b,L):
    V=rays(b,L)
    t=[L.index(sum(map(abs,x))) for x in V]
    orb=[sum(1<<i for i in range(len(V)) if t[i]==r) for r in range(len(L))]
    C=[sum(1<<j for j,y in enumerate(V) if i!=j and sum(p*q for p,q in zip(x,y))) for i,x in enumerate(V)]
    Found={}
    def go(P,Q,X):
        if not P:
            if not X:
                k=tuple((Q&r).bit_count() for r in orb)
                if k not in Found:
                    Found[k]=Q
            return
        pivot=max(ids(P|X),key=lambda i:(C[i]&P).bit_count())
        for i in ids(P&~C[pivot]):
            go(P&C[i],Q|1<<i,X&C[i])
            P^=1<<i
            X|=1<<i
    P=sum(orb)
    for r in orb:
        i=(r&-r).bit_length()-1
        go(P&C[i],1<<i,0)
        P^=r
    M={k:list(ids(Q)) for k,Q in Found.items() if not any(h!=k and all(x>=y for x,y in zip(h,k)) for h in Found)}

    counts=tuple(o.bit_count() for o in orb)
    w=(16,4,1) if L[1]==3 else (4,0,1)
    N=sum(x*y for x,y in zip(counts,w))
    a=max(sum(x*y for x,y in zip(v,w)) for v in M)
    assert N==8*a
    print(b,L,counts,N,a,sorted(M))
    return len(V),sum(len(V)-1-m.bit_count() for m in C)//2

x,e=pro(6,[1,3,5])
y,f=pro(6,[1,2,4])
print("product",x*y,2*e*f)
V=rays(8,[1,3,5,7])
def cap(z):
    return [v for v in V if 2*sum(x*y for x,y in zip(z,v))**2 >
            sum(x*x for x in z)*sum(y*y for y in v)]

C=[16,22,25,31,208,214,217,223]
D=[16,31,117,122,179,188,214,217]
def family(masks):
    return [v for v in V if sum(1<<i for i,x in enumerate(v) if x) in masks]
sets=[family(C),family(D),cap([1]*7+[3]),cap([1]*5+[3]*3)]
counts=[]
for S in sets:
    assert all(sum(x*y for x,y in zip(u,v)) for u,v in combinations(S,2))
    counts.append([sum(sum(map(abs,x))==r for x in S) for r in (1,3,5,7)])
coeff=[2184,640,1152,3808]
assert [sum(a*x for a,x in zip(coeff,col)) for col in zip(*counts)]==[
    497*q for q in (8,224,896,512)]
print("X8",counts,Fraction(sum(coeff),497))
```

```text
6 [1, 3, 5] (6, 80, 96) 512 64 [(0, 10, 16), (0, 11, 10), (0, 12, 4), (0, 13, 3), (0, 16, 0), (1, 8, 16), (1, 9, 7), (1, 10, 5)]
6 [1, 2, 4] (6, 30, 120) 144 18 [(0, 3, 18), (0, 4, 12), (1, 2, 14), (1, 3, 13), (1, 5, 10)]
product 28392 28923300
X8 [[1, 12, 48, 64], [1, 0, 112, 0], [1, 21, 35, 7], [0, 16, 60, 28]] 1112/71
```

</details>

<details>
<summary>候補と障害の誘導球・分数被覆・整数被覆。法4から法64と必要数の混在</summary>

```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

def value(n,E):
    # 最初の未被覆辺から分岐する
    Inc=[sum(1<<j for j,e in enumerate(E) if i in e) for i in range(n)]
    @lru_cache(None)
    def cover(mask):
        if not mask:
            return 0
        j=(mask&-mask).bit_length()-1
        return 1+min(cover(mask&~Inc[i]) for i in E[j])
    return F(cover((1<<len(E))-1),n)

def obs(n,E,R):
    adj=[[] for _ in range(n+len(E))]
    for j,e in enumerate(E,n):
        for v in e:
            adj[v].append(j)
            adj[j].append(v)
    def tree(x):
        seen=set()
        def walk(i,r,p):
            assert i not in seen
            seen.add(i)
            return (i<n,tuple(sorted(walk(j,r-1,i) for j in adj[i] if j!=p)) if r else ())
        return walk(x,R,-1)
    # 二部接続グラフなので同じ深さの頂点間に余分な辺はない
    return Counter(map(tree,range(len(adj))))

def compare(n,E,R):
    ar=len(E[0])
    deg=Counter(v for e in E for v in e)
    assert len(deg)==n and len(set(deg.values()))==1 and all(len(e)==ar for e in E)
    pairs=[]
    for shift in (False,True):
        L=[tuple(u*ar+(a+(j if shift else 0))%ar for j,u in enumerate(e))
           for e in E for a in range(ar)]
        pairs.append((obs(n*ar,L,R),value(n*ar,L)))
    (u,a),(v,b)=pairs
    assert u==v and b==F(1,ar) and a==value(n,E)
    print(n,len(E),ar,R,sum(u.values()),a,b,a-b)
    # 各候補と検査の0/1値から反復式を別計算する
    x=[F(1,2)]*n
    D=deg[0]
    T=64
    eta=F(1,16*D)
    log=[]
    for t in range(T):
        d=[1]*n
        cost=sum(x)
        for e in E:
            v=1-sum(x[i] for i in e)
            if v>0:
                cost+=v
                for i in e: d[i]-=1
        log.append(cost/n)
        x=[max(F(0),min(F(1),xi-eta*di)) for xi,di in zip(x,d)]
    assert b<=min(log)<=b+F(D,16)
    print("LP",b,"best",min(log),"error",min(log)-b)

for n in (3,5,7,9,11):
    compare(n,[(i,(i+1)%n) for i in range(n)],n-1)
compare(4,list(combinations(range(4),3)),1)
compare(7,[tuple((j+i)%7 for i in (0,1,3)) for j in range(7)],2)
compare(9,[tuple(3*x+(m*x+j)%3 for x in range(3))
            for m in range(3) for j in range(3)],2)
```

```text
3 3 2 2 12 2/3 1/2 1/6
LP 1/2 best 1/2 error 0
5 5 2 4 20 3/5 1/2 1/10
LP 1/2 best 1/2 error 0
7 7 2 6 28 4/7 1/2 1/14
LP 1/2 best 1/2 error 0
9 9 2 8 36 5/9 1/2 1/18
LP 1/2 best 1/2 error 0
11 11 2 10 44 6/11 1/2 1/22
LP 1/2 best 1/2 error 0
4 4 3 1 24 1/2 1/3 1/6
LP 1/3 best 1/3 error 0
7 7 3 2 42 3/7 1/3 2/21
LP 1/3 best 1/3 error 0
9 9 3 2 54 1/3 1/3 0
LP 1/3 best 1/3 error 0
```

```python
from itertools import product,combinations
from collections import Counter

# 台の奇偶と法4,8,16。x の最初の奇成分を1に規格化する
def lifts(x,b,power):
    r=1<<power
    first=(x&-x).bit_length()-1
    for v in product(*[[1] if j==first else range(x>>j&1,r,2) for j in range(b)]):
        yield v

for b in (4,5,6,7,8):
    vertices=[x for x in range(1,(1<<b)-1) if x.bit_count()%2]
    for x in vertices:
        for y in vertices:
            if (x&y).bit_count()%2:
                continue
            # y と直交する x の法4での持上げ条件を並べる
            i=(x&-x).bit_length()-1
            assert (y & ~(1<<i))!=0
    counts=[]
    for x in vertices:
        axes=[1<<i for i in range(b) if not (x>>i&1)]
        for t in range(len(axes)+1):
            Y=set(axes[:t])
            P=list(lifts(x,b,2))
            cuts=[v for v in P if all(v[y.bit_length()-1]!=0 for y in Y)]
            assert len(cuts)*(1<<t)==len(P)
        counts.append(len(P))
    print("mod4",b,len(counts),min(counts),max(counts))

# 三つの奇線が共通2座標で直交する条件。軸を同時に固定する。
for k in (1,2,3,4,5,6):
    m=1<<k
    # 最初の座標を1にして残りを a,b,c とする
    triples=[(a,b,c) for a,b,c in product(range(1,m,2),repeat=3)
             if not any((1+x*y)%m for x,y in combinations((a,b,c),2))]
    print("lift",m,len(triples))

# 容量5の基底計数から得る分離費用も確認
for b,l,r in ((5,41,14),(6,121,16)):
    M=b*l*r+10*(b==5)
    W=b*b*l*r+41*(b==5)
    Wr=b*M+(b==5)
    bound=M-(b==6)
    print("mixed" if b==5 else "unit",b,M,W,Wr,bound,Wr-b*bound)
    assert Wr>b*bound
```

```text
mod4 4 8 8 8
mod4 5 15 16 16
mod4 6 32 32 32
mod4 7 63 64 64
mod4 8 128 128 128
lift 2 1
lift 4 0
lift 8 0
lift 16 0
lift 32 0
lift 64 0
mixed 5 2880 14391 14401 2880 1
unit 6 11616 69696 69696 11615 6
```

</details>

<a id="check5"></a>
### 第5回の有限検算（§15）

<details>
<summary>法2の全対称行列と、符号を付けた二つの直線族</summary>

```python
from itertools import combinations, combinations_with_replacement as cwr

def dot(u,v):
    return (u & v).bit_count() % 2

def apply(P,v):
    return sum(dot(x,v) << i for i,x in enumerate(P))

def mats(n):
    ix=list(cwr(range(n),2))
    for bits in range(1 << len(ix)):
        P=[0]*n
        for t,(i,j) in enumerate(ix):
            if bits >> t & 1:
                P[i] |= 1 << j
                P[j] |= 1 << i
        if all(apply(P,v)==v for v in P):
            yield tuple(P),{apply(P,v) for v in range(1<<n)}

def color(x,n):
    if x.bit_count()==1:
        return x
    if n==4:
        return 1<<((15-x).bit_length()%4)
    if x==31:
        return 1
    i,j=[i for i in range(5) if not (x>>i)&1]
    return 1<<((3*(i+j))%5)

def assign(P,V):
    r=len(V).bit_length()-1
    odd=[v for v in V if dot(v,v)]
    if r==4: return 15
    if r==3 or (r==2 and not odd):
        return 15-sum(color(v,4) for v in range(16) if dot(v,v) and not apply(P,v))
    return sum(color(v,4) for v in odd)

for n in (4,5):
    sub=dict(mats(n))
    out={P:assign(P,V) if n==4 else color(next(iter(V-{0})),n)
         for P,V in sub.items() if n==4 or len(V)==2}
    assert all(1<<m.bit_count()==len(sub[P]) for P,m in out.items())
    pairs=[(P,Q) for P,Q in combinations(out,2) if all(apply(P,q)==0 for q in Q)]
    assert all(out[P] & out[Q]==0 for P,Q in pairs)
    print(n,len(sub),len(out),len(pairs))

for n in (4,5,6):
    odd=[v for v in range(1<<n) if dot(v,v)]
    # 前半で固定した彩色によらず、標準基底の色だけ決めて延長する
    def extend(seq,labels):
        if not seq:
            return True
        v=seq[0]
        used={labels[u] for u in labels if not dot(u,v)}
        return any(extend(seq[1:],{**labels,v:i}) for i in range(n) if i not in used)
    print("lines",n,extend([v for v in odd if v.bit_count()>1],{1<<i:i for i in range(n)}))
```

```text
4 38 38 103
5 194 16 60
lines 4 True
lines 5 True
lines 6 False
```

```python
from itertools import combinations,product
from math import gcd

def dot(u,v):
    return sum(x*y for x,y in zip(u,v))

def line(u):
    if next(x for x in u if x)<0:
        return tuple(-x for x in u)
    return tuple(u)

def ray(T,s):
    u=[0]*b
    for i,a in zip(T,s):
        u[i]=a
    return line(u)

def frame(F):
    F=frozenset(F)
    assert len(F)==b and all(not dot(x,y) for x,y in combinations(F,2))
    return F

def make(L):
    out={frame(E)}
    for T in combinations(range(b),4):
        ext=[x for j,x in enumerate(E) if j not in T]
        if L:
            W=((0,1,1,1),(-1,0,-1,1),(-1,1,0,-1),(-1,-1,1,0))
            for d in product((1,-1),repeat=4):
                out.add(frame(ext+[ray(T,[a*c for a,c in zip(h,d)]) for h in W]))
        elif T in (tuple(range(4)),tuple(range(b-4,b))):
            for J in combinations(T,2):
                out.add(frame([x for i,x in enumerate(E) if i not in J]+
                              [ray(J,(1,s)) for s in (1,-1)]))
            for s in (1,-1):
                V=[ray(T,(1,)+d) for d in product((1,-1),repeat=3)
                   if d[0]*d[1]*d[2]==s]
                out.add(frame(ext+V))
    return out

def index(F):
    V=sorted(set.union(*map(set,F)))
    i={x:1<<j for j,x in enumerate(V)}
    masks=[sum(i[x] for x in C) for C in F]
    conflict={i[x]:sum(i[y] for y in V if not dot(x,y)) for x in V}
    def hit(S):
        if any(S&a and S&c for a,c in conflict.items()):
            return 0
        ban=0
        for a,c in conflict.items():
            if a&S:
                ban |= c
        left=[m&~ban for m in masks if not m&S]
        if not left:
            return 1
        m=min(left,key=int.bit_count)
        return sum(hit(S|a) for a in conflict if a&m)
    return i,hit

for b in (5,6,7):
    E=[ray([i],[1]) for i in range(b)]
    X,Y=make(True),make(False)
    assert all(C&set(E) for C in X|Y)
    l,left=index(X)
    r,right=index(Y)
    A=left(0)
    if b==5:
        # 追加した q を選んだ枠で必要になる三座標の射影
        hits=[]
        for j,e in enumerate(E):
            S=l[e]
            for T in combinations(range(5),3):
                if j in T:
                    S |= l[ray(T,(1,1,1))]
            hits.append(left(S))
        print("q",hits)
        assert not any(hits) and A
    else:
        assert not A
    B=right(0)
    assert not B
    print("b | left | right | pairs",b,(len(l),len(X),A),(len(r),len(Y),B),len(l)*len(r)+(11 if b==5 else 0))
    # 片方ずつ分母を調べ、余分な2次元射影も公分母で一緒に検査
    def proj(v):
        return tuple(tuple(x*y for y in v) for x in v),dot(v,v)
    LL=list(map(proj,l))
    RR=list(map(proj,r))
    if b==5:
        LL.append(proj((1,)*5))
        RR.append(proj(E[0]))
        for T in combinations(range(5),3):
            X1,d=proj(ray(T,(1,1,1)))
            H=tuple(tuple(3*int(i==j and i in T)-X1[i][j] for j in range(b)) for i in range(b))
            assert d==3 and all(sum(row)==0 for row in H)
            assert all(dot(row,ray(T,(1,1,1)))==0 for row in H)
            LL.append((H,d))
            RR.append((tuple(tuple(int(i==j and i in (1,2)) for i in range(b)) for j in range(b)),1))
    for m in (2,4,8,9,25,27,49,125,128):
        for P,d in LL if m%2==0 else RR:
            assert gcd(m,d)==1 and sum(P[i][i] for i in range(b)) in (d,2*d)
            assert all((dot(u,v)-d*P[i][j])%m==0 for i,u in enumerate(P) for j,v in enumerate(P))
    print("denoms",sorted({d for P,d in LL}),sorted({d for P,d in RR}))
```

```text
q [0, 0, 0, 0, 0]
b | left | right | pairs 5 (45, 41, 15) (39, 14, 0) 1766
denoms [1, 3, 5] [1, 2, 4]
b | left | right | pairs 6 (86, 121, 0) (44, 16, 0) 3784
denoms [1, 3] [1, 2, 4]
b | left | right | pairs 7 (147, 281, 0) (47, 17, 0) 6909
denoms [1, 3] [1, 2, 4]
```

</details>

<details>
<summary>独立反証　部分空間からの再計算と、別の平面・基底対の全探索</summary>

```python
from itertools import combinations, product
from math import gcd
from collections import Counter

def bits(m):
    while m:
        l=m&-m
        yield l.bit_length()-1
        m-=l

def subsets(b,w):
    return (sum(1<<i for i in X) for X in combinations(range(b),w))

def graph(items,orth):
    A=[0]*len(items)
    for i,j in combinations(range(len(A)),2):
        if orth(items[i],items[j]):
            A[i] |= 1<<j
            A[j] |= 1<<i
    return A

def frames(A,rank,b):
    def walk(U,s,m):
        if not s:
            yield m
            return
        while U:
            i=(U&-U).bit_length()-1
            U ^= 1<<i
            if rank[i]<=s:
                yield from walk(U&A[i],s-rank[i],m|1<<i)
    return list(walk((1<<len(A))-1,b,0))

def states(A,F,force=0):
    """All independent sets meeting every full frame, optionally containing force."""
    allused=0
    for f in F: allused |= f
    def solve(S,blocked):
        while True:
            todo=[f&~blocked for f in F if not f&S]
            if not todo:
                yield S
                return
            q=min(todo,key=int.bit_count)
            if not q: return
            if q&(q-1): break
            S|=q
            blocked|=A[q.bit_length()-1]
        for i in bits(q):
            yield from solve(S|1<<i, blocked|A[i])
    assert force.bit_count()<=1 and allused==(1<<len(A))-1
    yield from solve(force,A[force.bit_length()-1] if force else 0)

def F2(b,maxrank):
    V=range(1<<b)
    orth=[sum(1<<y for y in V if (x&y).bit_count()%2==0) for x in V]
    def perp(W):
        p=(1<<(1<<b))-1
        for x in bits(W): p&=orth[x]
        return p
    L={1}
    W=[]
    for r in range(1,maxrank+1):
        L={w|sum(1<<(x^y) for y in bits(w)) for w in L for x in V if not w>>x&1}
        W+=sorted(w for w in L if w&perp(w)==1)
    P={w:perp(w) for w in W}
    R=[w.bit_count().bit_length()-1 for w in W]
    A=graph(W,lambda w,u: not u&~P[w])
    return W,R,A

def lower():
    for b in range(1,6):
        W,R,A=F2(b,b if b<=4 else 1)
        C=[0]*len(W)
        allc=(1<<b)-1
        for i,(w,r) in enumerate(zip(W,R)):
            if r==1:
                x=w.bit_length()-1
                if x.bit_count()==1: C[i]=x
                elif b==4: C[i]=1<<((allc^x).bit_length()%4)
                elif b==5 and x.bit_count()==3:
                    u,v=bits(allc^x)
                    C[i]=1<<(3*(u+v)%5)
                else: C[i]=1
            else:
                for j,k in combinations(range(i),2):
                    if A[j]>>k&1 and not (W[j]|W[k])&~w and R[j]+R[k]==r:
                        C[i]=C[j]|C[k]
                        break
                if not C[i]:
                    C[i]=allc
                    for j in bits(A[i]):
                        if R[j]==1: C[i]&=~C[j]
            assert C[i].bit_count()==r,(i,b,w,r,C[i])
        assert all(not C[i]&C[j] for i,row in enumerate(A) for j in bits(row))
        print('binary coloring', b,dict(Counter(R)),'edges',sum(x.bit_count() for x in A)//2, 'PASS')
    for b,r in ((5,2),(6,1)):
        W,R,A=F2(b,r)
        F=frames(A,R,b)
        S=list(states(A,F,1<<W.index(3)))
        assert not S
        print('binary obstruction',b,dict(Counter(R)),'frames',len(F),'states[e0]',len(S))

def normalize(d,n):
    g=gcd(d,*n)
    return d//g,tuple(z//g for z in n)

def line(v):
    return normalize(sum(x*x for x in v),[x*y for x in v for y in v])

def subtract(p,q):
    d,u=p
    e,v=q
    return normalize(d*e,[e*x-d*y for x,y in zip(u,v)])

def diag(b,T):
    return 1,tuple(int(i==j and i in T) for i in range(b) for j in range(b))

def signed(b,X,w):
    for T in combinations(X,w):
        for s in product((1,-1), repeat=w-1):
            v=[0]*b
            for i,x in zip(T,(1,)+s): v[i]=x
            yield line(v)

def z5():
    b=5
    V=list(signed(b,range(b),1))+list(signed(b,range(b),3))
    Q=[[2,1,1,1],[-1,2,-1,1],[-1,1,2,-1],[-1,-1,1,2]]
    for s,row in enumerate(Q):
        V.append(line(row+[0]))
        if not s: continue
        n=[1 if x>0 else -1 for x in row]+[1]
        V.append(line(n))
        def H(T):
            return subtract(diag(b,T),line([x if j in T else 0 for j,x in enumerate(n)]))
        t=1+s%3
        h=H([s,t,4])
        j=subtract(subtract(diag(b,range(b)),h),line(n))
        V.extend([H([0,1,2]),H([0,1,3]),h,j])
    return list(dict.fromkeys(V))

def z6():
    return [p for w in (1,3) for p in signed(6,range(6),w)]

def odd(b):
    V=list(signed(b,range(b),1))
    for X in (range(4),range(b-4,b)):
        for w in (2,4): V.extend(signed(b,X,w))
    return list(dict.fromkeys(V))

def check(V,b,twolocal):
    def mul(P,Q):
        d,U=P
        e,W=Q
        return tuple(sum(U[i*b+k]*W[k*b+j] for k in range(b)) for i in range(b) for j in range(b))
    R=[]
    for p in V:
        d,U=p
        assert (d%2==1) if twolocal else (d&(d-1)==0)
        assert all(U[i*b+j]==U[j*b+i] for i in range(b) for j in range(b))
        assert mul(p,p)==tuple(d*x for x in U)
        r,t=divmod(sum(U[::b+1]),d)
        assert not t and r in (1,2)
        R.append(r)
    A=graph(V,lambda p,q:not any(mul(p,q)))
    F=frames(A,R,b)
    S=list(states(A,F,1 if twolocal else 0))
    assert not S
    print('Z2' if twolocal else 'Z[1/2]', b,'ranks',dict(Counter(R)),'denoms',sorted(set(d for d,U in V)), 'edges', sum(x.bit_count() for x in A)//2, 'frames',len(F),'states[e0]' if twolocal else 'states',len(S))
    if twolocal and b==5:
        counts=Counter((s&31).bit_length()-1 for s in states(A,F))
        assert counts==Counter({1:1,2:3,3:3,4:6})
        print('unforced b5 states by axis',sorted(counts.items()))
    if twolocal and b==6:
        D=[p for T in ((0,1,3),(0,2,4),(1,2,5),(3,4,5)) for p in signed(b,T,3)]
        witness=sum(1<<V.index(p) for p in D)
        assert witness.bit_count()==16 and all(not A[i]&witness for i in bits(witness))
        print('b6 independent set',witness.bit_count(),'>',len(V),'/ 6')
    return R,A,F

def local_patterns(b,ranks):
    V=[(i,x) for i,r in enumerate(ranks) for x in subsets(b,r)]
    assert 1 in ranks  # A singleton row detects a global column assignment.
    A=graph(V,lambda u,v:u[0]!=v[0] and not u[1]&v[1])
    F=frames(A,[ranks[i] for i,x in V],b)
    S=set(states(A,F))
    rows={sum(1<<k for k,(i,x) in enumerate(V) if i==j) for j in range(len(ranks))}
    cols={sum(1<<k for k,(i,x) in enumerate(V) if x>>j&1) for j in range(b)}
    assert S==rows|cols and not rows&cols
    for overlap in subsets(b,max(ranks)):
        common=sum(1<<k for k,(i,x) in enumerate(V) if not x&~overlap)
        seen={row&common for row in rows}
        assert len(seen)==len(rows)
        assert not seen & {c&common for c in cols}
    print('local product',ranks,'frames',len(F),'states',len(S),'rows',len(rows),'columns',len(cols))

def certify_product(b,V):
    R,A,F=check(V,b,True)
    _,B,E=check(odd(b),b,False)
    for r in sorted({tuple(sorted(R[i] for i in bits(f))) for f in F}):
        local_patterns(b,r)
    B0=[0]*len(B)
    for e in E:
        for i in bits(e): B0[i]|=e^1<<i
    assert B0==B  # Every edge of B is in a full frame.
    K={E[0]}
    while any(e not in K and any((e&f).bit_count()>=max(R) for f in K) for e in E):
        K|={e for e in E if any((e&f).bit_count()>=max(R) for f in K)}
    assert len(K)==len(E)
    labels={r:{x for x in subsets(len(B),r) if any(e&x==x for e in E)} for r in set(R)}
    rcount=Counter(R)
    vertices=sum(n*len(labels[r]) for r,n in rcount.items())
    def pair_count(r,s):
        return sum(1 for x in labels[r] for y in labels[s] if not x&y and
                   all(not y&~B[i] for i in bits(x)))
    cnt={(r,s):pair_count(r,s) for r in labels for s in labels}
    edges=sum(cnt[R[i],R[j]] for i in range(len(A)) for j in bits(A[i]) if i<j)
    assert (vertices,edges)=={5:(5112,253072),6:(3784,957940)}[b]
    print('product',b,'vertices',vertices,'edges',edges,'frame overlap',max(R),'PASS')

if __name__=='__main__':
    lower()
    for b,V in ((5,z5()),(6,z6())):
        certify_product(b,V)
```

```text
binary coloring 1 {1: 1} edges 0 PASS
binary coloring 2 {1: 2, 2: 1} edges 1 PASS
binary coloring 3 {1: 4, 2: 4, 3: 1} edges 7 PASS
binary coloring 4 {1: 8, 2: 20, 3: 8, 4: 1} edges 66 PASS
binary coloring 5 {1: 16} edges 60 PASS
binary obstruction 5 {1: 16, 2: 80} frames 246 states[e0] 0
binary obstruction 6 {1: 32} frames 32 states[e0] 0
Z2 5 ranks {1: 52, 2: 12} denoms [1, 3, 5, 7, 15] edges 423 frames 54 states[e0] 0
unforced b5 states by axis [(1, 1), (2, 3), (3, 3), (4, 6)]
Z[1/2] 5 ranks {1: 39} denoms [1, 2, 4] edges 257 frames 50 states 0
local product (1, 1, 1, 1, 1) frames 120 states 10 rows 5 columns 5
local product (1, 1, 1, 2) frames 60 states 9 rows 4 columns 5
local product (1, 2, 2) frames 30 states 8 rows 3 columns 5
product 5 vertices 5112 edges 253072 frame overlap 2 PASS
Z2 6 ranks {1: 86} denoms [1, 3] edges 1135 frames 121 states[e0] 0
b6 independent set 16 > 86 / 6
Z[1/2] 6 ranks {1: 44} denoms [1, 2, 4] edges 422 frames 104 states 0
local product (1, 1, 1, 1, 1, 1) frames 720 states 12 rows 6 columns 6
product 6 vertices 3784 edges 957940 frame overlap 1 PASS
```

</details>

## 付録　第4回の認定撤回と過去の証明・検査

[開予想] **第4回に対する指摘。** [内容査読](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/pull/8635#issuecomment-8241497010)を受け、第4回の終了判定を撤回した。
[旧候補 T](#transfer) は未証明であり、反証もまだない。以下の旧判定は当時の記録である。

[紙上証明済み・査読通過] **残すもの。** [§2](#integer) の整数観測表の逆問題、§§5–7 の有限像・費用列・合流経路、補題13・14・16、定理18・命題19・補題20。§§8–9 と §11 の T を使う箇所は条件付きのままとする。

[開予想] **撤回の理由。** ① (12) の肯定例は全て形式的に導出できる側にあり、§12 で壊した強化も下の難所に届かない。② (18) で整数と局所を分けるのは補題13だけで、T を外しても分母の差は残る。③ (17) は [n1035][n35] 結び1・2で求めた有限化そのものを含む。④ §11 の固定予算には未知の倍率から業務数を決めるか極端に長い運用が必要で、固定仕様・実用規模の採否を与えない。従って条件1・3・4・5・6と GOAL §5 の2・3を満たした根拠にはしない。一般性と独立査読も新候補で再点検する。

[開予想] **難所の大きさ。** (16) に T を適用した有限表示単位的結合 $`\mathbb Z`$ 代数 $`A=\mathbb Z\langle X^+\rangle/(E^+)`$ を考える。
ある入力では $`1\ne0`$ が、正規化した階数に関するどの体上行列の超積にも単位的準同型を持たないことまで必要になる。
実際、有限像で消える全入力で $`1=0`$ が両側イデアルの関係と**あらゆる有限サイズ**の片逆則 $`UV=I\Rightarrow VU=I`$ から有限に導けるなら、その証明と有限像での反例を並行列挙できる。片逆則は有限環上の行列で健全であり、反例側は保存条件がある。§9.2 の決定不能性に反する。
従って消える側のある入力ではこの導出がなく、特に $`A\ne0`$。それでも (17) で $`h=I`$ とすれば、各座標で正規化した階数の和に $`1/C`$ の下界がある。有限個の関係が超極限で全て零にはなれない。
これは代数の近似に対する強い要求で、非 sofic 群そのものをここから得たとは主張しない。

## 第4回の候補と検査記録

[開予想] **系譜。** [同じ局所値](#examples) → [最適な件数](#integer) → [旧操作の検査の限界](#finite)
→ [操作を増やす](#partial) → [少数の積での失敗](#monomial) → [生成した代数での再利用](#transfer)。
第1〜3回の証明と判定、[標準ライブラリだけの検算](#checks) は末尾にまとめた。

<a id="transfer"></a>
## 7　同じ実装から作れる線形操作と、観測ごとの誤差

[開予想] **第4回の候補 T。** 有限な実現で観測できる違いを残したまま、将来の全ての観測について、
違反を許すことで得られる節約を抑える有限個の Law を一度だけ追加できる。

[開予想] **入力。** $`R`$ は有限表示された可換単位環で、$`D`$ は任意の可換 $`R`$ 代数とする。零環は除く。
$`b\ge1`$ 件の同時処理で Atom の実現を $`b`$ 次正方行列 $`X_i`$ に取る。
Law は $`R`$ 係数の非可換多項式の有限列 $`E`$ で、残差 $`E(X)`$ が零なら厳密とする。
変更は代入の差し替え、抽象化は係数を移す環準同型である。観測の差 $`f`$ も旧文字の非可換多項式である。
これは行列の積を含む非線形な Law である。例えば積の順序、二つの実装の同時変更による二次項を捨てない。
有限個の係数は $`R`$ の生成元に取れる。多項式環・Laurent 環・その商・局所化を使う場合も同じ式を使う。

[開予想] **三つの定義。**

1. **有限恒等式**とは、全ての有限 $`D`$、全ての $`b`$、全ての厳密解で $`f(X)=0`$ となる $`f`$ である。有限寸法の上限は設けない。
2. $`g^h`$ は定数項の単位行列だけを新しい文字 $`h`$ に替えた式とする。$`L(E')`$ は列 $`(g^h)_{g\in E'}`$ に
   $`h^2-h`$ と全ての指定文字 $`Z`$（$`h`$ 自身を除く）に対する $`hZ-Z,\ Zh-Z`$ を加えたもの。
   厳密なら $`h`$ の像でだけ実行し、残りを停止している。試験では停止の指定を含めて誤ってよい。
3. $`\iota_D(A)`$ は $`A=UV`$ と書く中間の最小の自由階数、$`s_D(A)=\inf_{l\ge1}\iota_D(A^{\oplus l})/l`$。
   一つの代入を保って反復し、実装の分解は選び直す。この区別は §5.2 で検査した。

[開予想] **主張。** $`R,E`$ だけから、新しい操作と有限個の式を追加した $`E^+\supset E`$ を一様に構成でき、次の両方を満たせる。

* **既存の実現を保つ。** どの $`D`$ でも、実現 $`X`$ が厳密で旧操作の積が有限種類なら、ある $`k\ge1`$ の $`kb`$ 次の新しい厳密解に保てる。
  旧文字の行列は全て同じ第一組に $`X`$ を直和因子として持つ。新旧全行列を $`b`$ 次のブロックに切ると、
  各ブロックは $`X`$ が生成する単位的 $`R`$ 部分代数に入る。つまり、元の操作の積（空積を含む）の有限な $`R`$ 係数線形結合でよい。
* **誤差を抑える。** $`R,E,f`$ から常に停止して正整数 $`C`$ を計算できる。
  $`f`$ が有限恒等式なら、全ての $`D,b`$ と**無制約の**新旧操作および $`h`$ の代入で

```math
 \boxed{\displaystyle
      s_D(f^h)\ \le\ C\sum_{e\in L(E^+)}s_D(e) .}                       \tag{12}
```

[開予想] $`E^+`$ は $`f`$ より先に決まる。$`C`$ の計算に有限恒等式かどうかの答えを渡さない。
既存の実現を保つ際に $`k`$ や和の項数には上限を設けない。
(12) を使うときの代入には、積が無限種類になるものも、既存の代数の外に出るものも含む。
$`D`$ 上で同じ代入を繰り返せば、右辺だけを $`\iota_D`$ に替える主張と同値である。

[開予想] 有限な環での実現は全て保存の対象であり、整数でも例えば部分置換を任意に合成する実現が入る。
任意の整数行列解をこの形で持ち上げるとの主張はしない。左辺を測る側では、整数や関数環での**全ての**最適化候補が対象になる。
旧実現を残す理由は次の必要性にある。
$`f`$ が有限恒等式でなければ、非零値の出た有限の例を第一組に残し $`h=I`$ と置ける。
有限環で $`s_D(A)\ge\log_{|D|}|\operatorname{im} A|`$ だから (12) はどの倍率でも破れる。
逆に保存を外すと、$`1=0`$ を追加するだけで $`h`$ 自体に支払わせることができ、有限の違いまで全て失う。
任意の $`D`$ における厳密な $`L(E)`$ で有限恒等式が消えることは §5.1 の有限商への降下で従う。

[反証済み no-go] **係数の仮定を全く外すとどうなるか。**
$`R=\mathbb Z\times\mathbb Q,\ E=\{x=0\},\ f=(0,1)`$ とする。
有限環では有理数成分の単位は零に移る。実際、標数の整数を有理数成分で割れるからである。
従って $`f`$ は有限恒等式である。ところが $`D=\mathbb Q`$ への射影で一件の零解を保ち、$`h=I`$ とすると、
$`k`$ 件の持ち上げで (12) の左辺が $`k`$、右辺が零になる。これは係数の有限表示を外し、なお有限環の観測だけで済ませる案への反例である。
必要なのが常に有限表示そのものだとは主張しない。

### 7.1　何が足りず、何は要らないか

[開予想] [検算前の比較](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626#issuecomment-8227112938)。
P は局所で使える分離射影が何組かの反復で大域にも取れるという強化、U は二語の比較なら倍率を観測によらず取れるという強化である。
表の T の行は T と一緒に事前に述べた予測である。最初の射影の問題は追加方法の選択を判別するためのもので、T 自体がその答えを含意するとは置かない。

| 説 | 同じ15点巡回を何組か重ねた整数上の分離 | 一辺切断に対する二語の誤差 |
| --- | --- | --- |
| P | 局所で取れる射影は大域でも使える | 観測別に線形の増大を許す |
| U | 線形操作で足りる | 追加後は一様定数 |
| T | 射影は取れず、線形操作で足りる | どの追加後も少なくとも線形、元の表示で線形 |
| 結果 | P の射影による説明を退けた | U を退けた |

[反証済み no-go] **命題 8（反復でも消えない射影の障害）。**
異なる素数 $`p,q`$、$`n=pq`$ とする。$`g`$ を整数の $`n`$ 点巡回として
```math
 A=\sum_{j=0}^{q-1}g^{pj},\quad H=\sum_{j=0}^{p-1}g^{qj},\quad
 B=(g^q-I)A,\quad L=(g^p-I)H .
```
同じ入力 $`g,B,L`$ を何組か反復して、$`PB=B,\ LP=0,\ Pg=gP`$ を満たす $`P`$ を求める。
初めに指定したのは $`(p,q)=(3,5)`$ である。準備した部分を保持し、禁止出力へ漏らさず、変更の順を保つという要求になる。
$`p,q`$ の一方は各局所環で単元である。$`q`$ が単元なら $`P=A/q`$、$`p`$ が単元なら $`P=I-H/p`$ で**冪等**な解になる。
従って実数、すべての $`\mathbb Z_\ell`$ と、直積分解により全ての有限可換環でも一件で取れる。

[反証済み no-go] 整数では $`g`$ と可換な写像の各ブロックは巡回の最初の列で決まり、$`\mathbb Z[z]/(z^n-1)`$ の元である。
原始 $`p`$ 乗根では $`B`$ が非零なので $`P(\zeta_p)=I`$、原始 $`q`$ 乗根では $`P(\zeta_q)=0`$。
それぞれ $`1-\zeta_p,1-\zeta_q`$ で割った商で読めば $`P(1)\equiv I\bmod p,\ P(1)\equiv0\bmod q`$。
整数の冪等行列が全成分で $`q`$ の倍数なら、二乗の反復で全ての $`q`$ 冪の倍数だから零である。よって矛盾。
何組でもこの証明が通る。

[紙上証明済み・査読通過] 一方、$`l\equiv0\bmod p,\ l\equiv1\bmod q`$ となる正の $`l`$ を選ぶと
$`P=I-\sum_{i=0}^{l-1}g^i`$ で線形な分離に成功する。実際、複素数で $`B`$ は位数 $`p`$ の固有空間だけに、$`L`$ は位数 $`q`$ の固有空間だけに作用し、そこでの $`P`$ はそれぞれ1と0である。
整数行列の等式なのでそのまま整数に戻る。
初めの15点では $`l=6`$、6点では $`l=4`$ でよい。6はこの種の巡回で最小である。
位数が素数冪なら、非零の $`B,L`$ がそれぞれ作用する複素根での値をその素数の上の局所体に移すと、
すべての根が同じ1に還元される。従ってその場所で既に分離できない。
ここでは $`B,L`$ を同じ巡回の整数係数多項式に限った最小性である。

[反証済み no-go] **命題 9（係数がどれだけ増えるか）。** $`E=\{X-Y\}`$、$`f_n=X^n-Y^n`$ を取る。
$`n`$ 点巡回 $`X=Y`$ の任意の持ち上げを取り、第一組でだけ $`X`$ の最後の一辺を切る。$`h=I`$ とする。
$`X^n-Y^n`$ は第一組で $`-I_n`$、他では零。$`E^+`$ の残差の階数和は、$`E^+`$ の展開における $`X`$ の総出現数以下である。
積の差を一因子ずつ展開できるからである。従ってどの拡張でも、任意の固定体で倍率は $`n`$ の定数倍以上を要する。
元の式なら $`n`$ が上界であり、切断例で等号になる。
これは観測を一度固定すればその後は本数に依存しない (12) と両立する。

[有限計算で支持された予想] 法2から300までの全商で射影を確認した。6点では法 $`2,3,5,7`$ の巡回と可換な全候補を調べ、
$`P(1)`$ は法2で1のみ、法3で0のみ。切断については $`n=1,2,3,6,15,31,100`$ の各 $`i\le n`$ で $`X^i-Y^i`$ の階数が $`i`$ となった。

<a id="chains"></a>
### 7.2　全ての既存の実現を保ちつつ、無限個の観測を制御する場合

[紙上証明済み・査読通過] **定理 10。** 以下の有限な図では T が成立する。しかも、現在の実現を一組のまま保つことができる。
保存には、旧操作の積が有限種類という仮定すら要らない。
これに対して、同じ旧操作の間の有限個の式を追加するだけでは (12) を満たせない。
式の全ての形式的な帰結を調べる方法でも、後から必要になり得る有限恒等式を有限個の旧式からは生成できない。

[紙上証明済み・査読通過] **図。** $`p\ge2`$ は整数、$`\omega\in R`$ は $`\omega^p=1`$、$`1-\omega`$ が単元となるものとする。
整数で 2 を可逆にした環と $`\omega=-1`$、三乗根を含む標数7、これらの上の任意変数の関数環や冪零拡大も扱える。
一つの自由加群を、始点 $`s`$、途中 $`m`$、終点 $`t`$ の三つの直和因子に分ける。
この指定も文字 $`e_s,e_m,e_t`$ の冪等性、両順の直交性、和が単位という Law で行う。
矢 $`X:i\to j`$ には $`e_jX=X=Xe_i`$ を課す。以下の各式の単位はその頂点の冪等元である。矢は右から作用する。

* 始点と終点のそれぞれで、可逆なループ $`a_i,d_i`$ と逆の文字を置き、$`d_i a_i d_i^{-1}=a_i^p`$ とする。
* 途中には任意の有限個（少なくとも一つ）の変更 $`N_1,\ldots,N_l`$ と、$`S U=e_m`$ だけを課す二つのループ、さらに文字 $`Z`$ を置く。
  $`T_0=Z+N_1`$ とし、$`T_0`$ は $`N_1,\ldots,N_l,S,U`$ と可換とする。これらの変更どうしの順は自由である。
* 入力 $`B:s\to m`$ と観測 $`L:m\to t`$ に

```math
                 T_0B=B a_s,\qquad a_t L=\omega L T_0
```

を課す。これで $`E`$ を定めた。$`w`$ は $`N_i,S,U`$ の任意の語（空語を含む）とする。

[紙上証明済み・査読通過] **一文字による拡張。** 途中のループ $`P`$ を一つ追加して
```math
           PB=B,\qquad LP=\omega^{-1}L,\qquad
           PX=XP\quad(X=N_i,S,U)                                      \tag{13}
```
とする。$`LwB=0`$ は $`P`$ を両端まで動かすことにより全ての $`w`$ で従う。
$`\omega^{-1}-1`$ が単元だからである。ここでは $`P`$ の冪等性を課さない。

[紙上証明済み・査読通過] **一つも実現を失わないこと。** まず $`b`$ を固定し、$`a_s,a_t`$ を任意の素イデアルの上の代数閉体でそれぞれの頂点の上に制限する。
異なる固有値の集合は $`p`$ 乗で置換される。その数は高々 $`b`$ なので、$`d=\operatorname{lcm}(1,\ldots,b)`$ として各固有値の位数は
$`p^d-1`$ を割る。従って $`p^d-1`$ の正の倍数 $`r\equiv1\bmod p`$ を選べば、両方の $`(a_i^r-e_i)^b`$ の全成分が全ての素イデアルに入る。
これらの成分は有限個の冪零元であり、ある $`j`$ で $`(a_i^r-e_i)^j=0`$ が $`D`$ 自身で成り立つ。
この証明では頂点が全体で自由であるとは仮定しない。

[紙上証明済み・査読通過] $`1-\omega^{-1}`$ は単元なので、$`R[z]`$ で
```math
       Q(z)\equiv 1\bmod (z-1)^j,\qquad
       Q(z)\equiv\omega^{-1}\bmod (z-\omega^{-1})^j
```
を同時に満たせる。$`P=Q(T_0^r)`$（定数は $`e_m`$ 倍）と置く。
$`T_0^rB=B a_s^r,\ L T_0^r=\omega^{-1}a_t^r L`$ より (13) が従う。
$`P`$ は元の操作の生成する代数に入る。各 $`b`$ で一様な $`j`$ も取れる。
各行列の成分を独立な可換変数として $`E`$ の成分で割った環にこの議論を適用すればよい。
これで係数を非平坦な商に移す前に拡張を選べる。

[紙上証明済み・査読通過] **全恒等式の分類。** 有限恒等式は、次の列が生成する両側イデアルにちょうど一致する。
```math
                     E,\qquad US-e_m,\qquad LwB\quad(\text{全ての }w).     \tag{14}
```
一方向は、有限な環では片逆が逆になることと、上の保存から分かる。
逆向きには $`Z=T_0-N_1`$ により文字を取り替え、(14) で割った後に何が残るかを調べる。以下、各頂点の表現は他の頂点を零にもできる。
有限個の異なる語を保つ有限自由な表現を作ってから、非零係数を保つ $`R`$ の有限商を取る。

1. 両端ではそれぞれ $`\langle a,d\mid dad^{-1}=a^p\rangle`$ の群環になる。
   $`d^i a d^{-i}`$ の有限個の積は最小添字での共役の冪になる。
   従って $`\mathbb Z[1/p]\rtimes\mathbb Z`$ の平行移動量と高さで語が決まり、異なる有限個の元を法 $`p`$ と互いに素な十分大きい法と、そこでの $`p`$ の乗法位数の十分大きな倍数で一緒に分けられる。
   その有限群の正則表現を使う。
2. 途中の残る語は $`T_0^j w`$。$`w`$ は $`S`$ と $`U`$ を互いの逆として簡約済みとする。
   $`S`$ の連続する指数を十分大きい法で読み、$`N_i`$ の全出現数が所定の上限を超えれば零とする有限モノイドを作る。
   積で出現数は減らないので結合則が保たれる。その非零元を基底とし、零を零写像にする左正則作用を取る。
   $`T_0`$ は別に十分高い冪で切った一変数の乗算に取れば、有限個の異なる語が独立に残る。
3. 入力を一度通る語は $`w B g_s`$、観測を一度通る語は $`g_t L w`$ の形に直る。$`g_i`$ は端の群元である。
   両方を通る語は全て消えた。一方の矢だけを残す。
   入力の場合は始点に手順1の正則表現を取り、途中では手順2のモノイドの非零元ごとにそのコピーを置く。
   $`B`$ は空語への包含、$`w`$ はモノイドの左作用、$`T_0`$ は各コピーで $`a_s`$ とする。
   始点の単位元に作用させると各 $`(w,g_s)`$ が別の基底を与える。
   観測の場合は終点の正則表現で同じコピーを作り、$`T_0`$ を各コピーで $`\omega^{-1} a_t`$、$`L`$ は調べたい一語のコピーへの射影に取る。
   空語の単位元に作用させるとその語の係数だけを各 $`g_t`$ から読める。

[紙上証明済み・査読通過] 従って簡約後の非零の係数は必ず有限環で検出できる。これは (14) を示すために必要な独立性の証明でもある。
(13) により $`LwB`$ は $`E^+`$ から形式的に従う。残る $`US-e_m`$ の価格は §5.2 の片逆の比較で抑えられる。
実際 $`h`$ を使う式でも $`e_m^2=e_m`$ と $`e_mS=Se_m=S`$ および $`U`$ の両側の式に定数項はない。
従って $`e_m`$ を同節の $`h`$ として使える。
有限の反例と $`f^h`$ の $`L(E^+),US-e_m`$ による表示を並行列挙すれば §5.3 と同じく全域的な倍率が得られる。
$`US-e_m`$ は形式的に従わない。途中だけに片側無限のシフトを置き、$`T_0=P=0`$ と置ける。

[反証済み no-go] **どの旧式の有限リストでも不足すること。**
追加できる旧式は有限恒等式でなければならない。有限の厳密解を第一組で保つためである。
(14) によるそれらの有限の表示を固定し、そこで使った $`w`$ より長い $`l'`$ を取る。
代数閉体に係数を移し、$`p`$ と互いに素な任意に大きい $`n`$ を選ぶ。始点と終点で $`a`$ は $`n`$ 点巡回、
$`d`$ は添字を $`p`$ 倍する置換とする。途中は同じ空間の $`l'+1`$ 個のコピーで、$`T_0`$ は各コピーで同じ巡回。
$`N_1`$ を隣のコピーへの移動（最後で零）、他の $`N_i`$ を零、$`S=U=e_m`$ とする。
$`B`$ は最初への包含、$`L`$ は最後からの読出しに対角 $`\omega^{-j}`$（$`0\le j\lt n`$）を掛ける。
$`Z=T_0-N_1`$ である。

[反証済み no-go] 違反は $`a_t L=\omega L T_0`$ の最後の一列だけである。
$`\omega`$ の像の位数は1より大きく $`p`$ を割るから、$`p`$ が合成数でも $`\omega^n\ne 1`$ である。
短い $`LwB`$ は全て零で、従って追加した各式の違反階数も表示の項数以下の一定値に留まる。
一方 $`L N_1^{l'} B`$ は有限恒等式であるにもかかわらず階数 $`n`$ となる。
よってどの有限個の旧式も、全ての有限恒等式の形式的導出にも誤差制御にも足りない。
ここで $`h`$ は全体の恒等に取った。長い語を一つ選んでから初めて $`n`$ を変えたことが重要である。

<a id="invariant"></a>
## 8　観測を使って修復を安くできるか

[開予想] **帰結 11。** T の拡張と倍率を固定する。観測 $`f`$ が有限恒等式であることは、
以下の任意の修復で、**元の極限費用と最適な件数の集合がどちらも変わらない**ことと同値である。
単項イデアル整域ではさらに各件数の最小費用が一致する。

[開予想] 元の要求を §1 の任意の長方形行列リスト $`\mathcal B=(B_i(Y))`$ とする。
$`Y`$ は要求内で自由に共用できるが、以下で追加する文字とは独立とする。元の最適化は
```math
 r_D(b)=\min_Y\sum_i\iota_D(B_i(Y)),\qquad
 q_D=\inf_b r_D(b)/b,\qquad S_D=\{0\}\cup\{b\ge1:r_D(b)=bq_D\}.
```
環と件数を固定した試験では同じ代入を使い、件数や係数環を替えた場合は選び直せる。
新しい実装には、観測差を何回か取り出して要求の一部を肩代わりする選択肢を与える。
$`B_i`$ が $`a_i\times b_i`$ ブロックなら、端点 $`A_{ij},D_{ij}`$ はそれぞれ $`a_i\times1,1\times b_i`$ ブロックの自由な文字である。
非負整数 $`m_i`$ を定め、全ての文字について次を最小にする。
```math
 \begin{split}
 H_M&= M\sum_{e\in L(E^+)}\iota_D(e)+
       \sum_i\iota_D\left(B_i(Y)-\sum_{j=1}^{m_i} A_{ij} f^h D_{ij}\right),
 \\ M&>C\sum_i m_i .
 \end{split}                                                           \tag{15}
```
$`M`$ は整数であり、各違反の式を $`M`$ 個並べてもよい。最適化では補助操作の使用を強制しない。

[開予想] **証明。** 有限恒等式のとき、任意の一代入で
```math
 H_M\ \ge\ \sum_i s_D(B_i(Y))+\sum_e\iota_D(e)
       \ \ge\ b q_D+\sum_e\iota_D(e).
```
最初は (12) と積・和の不等式である。次は同じ $`Y`$ を一斉に何回も繰り返せることから従う。
各 $`B_i`$ の幅を別々の極限で見ても、有限個なので全て同じ反復回数の列を使える。
逆に $`h`$ と新旧の全ての操作を零にすれば元の全ての費用を実現できる。
従って率は同じで、等号を取る代入では $`L(E^+)`$ の全式が厳密でなければならない。
そのとき $`f^h=0`$ だから、元の問題でも同じ件数で等号になる。
単項イデアル整域では $`s_D(B_i)=\iota_D(B_i)`$ であり、有限の各件数で最小値そのものが変わらない。
他の環では、一件ごとの超過額まで一致すると推論していない。

[開予想] 逆に有限恒等式でなければ、有限の厳密解を持ち上げた件数を $`d`$ とし、$`h=I`$ とする。
出力の非零の一成分 $`z`$ を一行一列ずつ取り出し、$`d`$ 対の端点で $`zI_d`$ を作れる。
係数を $`D`$ にした一つの要求 $`B=z`$ は元は正の率を持つが、(15) では零になる。
従ってこの同値の逆側でいう「任意の修復」には、係数変更先の定数を使う要求も含む。
同じ証明が、§5.3 と定理10の系については T 全体を仮定せず成立する。

[反証済み no-go] **費用規則の検査。** 観測の再利用に対して違反を全く数えなければ、$`E=\{x=0\}, f=x`$ で
$`x=h=I`$ にして $`B=I`$ を消せる。再利用の回数に対する依存も要る。
$`b=m_1`$ で $`x`$ を一つの対角成分だけが1の行列にすると $`m_1`$ 対で $`I_b`$ を作れる。
$`E^+=E`$、倍率1であり、$`M\lt m_1`$ なら元の率は保たれない。
また $`Y`$ の独立性を外すと、元の代入を保ったまま全操作を零にする上界は使えなくなる。
例えば $`B=h-I`$、$`E=\{1=0\}`$、$`f=0`$、端点なしでは、体で元の率は0、一方追加後は $`M\operatorname{rank}h+\operatorname{rank}(I-h)\ge b`$ となる。

[開予想] **三つの証明方針が止まる位置。**
(15) を導いたのは違反と観測の不等式だけである。次の方針はいずれも一般の (12) をまだ与えない。

| 実際に試した方法 | どこまでは通るか | どこが破れるか |
| --- | --- | --- |
| 形式的なイデアル表示を列挙 | 定理10の全観測では片逆の比較を合わせて成功 | 全ての有限恒等式を追加後の代数で零にする一様構成は不可能。有限群での語の判定を環の式に読めば、有限商による反例とイデアル表示を並行探索して普遍理論が決まる。群の有限像は正則置換で有限体に入り、逆も可逆行列の有限群を取れる。**より強い主張の反証** |
| 操作を組み替えて誤差を別の位置へ送る | 命題4では組の個数を変えて全恒等式を制御 | 定理6で、旧操作を単項ブロックで保ち、新操作の各入力を一様有界個の項で作る戦略は全滅する。命題7ではこの項数を実現に応じて変えた。**より強い主張の反証** |
| 厳密解に向かう極限から元の有限の区別を読み直す | 各 $`b`$ を先に固定すれば、成分を可換な変数にした普遍環で検出できる | §4 の列の極限で関係が成立しても有限像に戻せない。$`b`$ ごとの可換イデアル表示の長さも、行列全体の (12) の倍率を与えない。**一手の失敗** |

[開予想] 従って残る問題は、実現ごとに変わる線形結合を、後から選ぶ全ての $`f`$ に効く有限個の式で特徴づけられるかである。
どんな有限集合を試しても取れる大きい次元の近似を、小さい次元での厳密な実現と同一視してはならない。

<a id="rates"></a>
## 9　固定有限体での近似と整数観測表の最適件数

[開予想] **帰結 12。** T が正しければ次が成り立つ。入力は有限の記述で与え、停止の保証はここに記した約束の範囲だけでもよい。

* **第5問 A。** 任意の固定有限体で (92) の一様近似は不可能。二文字、三列五方向の形でも不可能である。
* **第9問 C。** 整数の斉次二次観測表で、任意に長い指定済みの冒頭の費用列、実数・全素数での最適率と全件数での達成、基準値 $`c`$ が与えられても、次の二通りを区別できない。
  ここで整数 $`r\ge2`$ は固定でき、$`B\ge r`$ が冒頭の長さである。$`d_b`$ は $`J_{\mathbb Z}=\mathbb Z[u_1,\ldots,u_e]/(u_1,\ldots,u_e)^3`$ 上の最小状態数である。

| C の約束 | $`b\le B`$ の $`d_b`$ | 極限 | $`S_d`$ |
| --- | --- | --- | --- |
| 毎回同じ端数処理が残る | $`cb+\lceil b/r\rceil`$ | $`c+1/r`$ | $`r\mathbb N`$ |
| ある件数から基準に届く | 同じ | $`c`$ | $`T_d=\{0\}\cup\{b\in\mathbb N:b\ge d\}`$、$`d\gt B`$ |

[開予想] 最初の行では $`d_b=cb+\lceil b/r\rceil`$ が全ての $`b`$ で成立する。
後者では $`b\ge d`$ なら $`d_b=cb`$ である。$`B\lt b\lt d`$ の場合に同じ端数式が続くとは仮定しない。
どちらの行でも実数、有理数、全 $`\mathbb Z_\ell,\mathbb Q_\ell`$、全ての非零の正標数可換環で一件から $`c`$ を達成する。
従って整数の一件あたりの値を誤差 $`1/(3r)`$ で近似すること、$`S_d`$ の最小生成系、最小の正の件数、最終的に全件数で達成するかを求めることは全て不可能である。
§2 の場合は率も最終的な達成も既知だった。ここでは $`r=2`$ で、偶数に限るか、ある件数から奇数を含め全て許すかも未決定になる。

### 9.1　各係数環での必要十分条件

[紙上証明済み・査読通過] **補題 13。** $`a_1,\ldots,a_t\in D`$ に対して
```math
               F=\prod_{\nu=1}^t(I-a_\nu Z_\nu)
```
と置く。$`Z_\nu`$ は独立な未知行列である。次は同値である。

* $`0\notin (1+a_1D)\cdots(1+a_tD)`$。
* ある一つの素イデアル $`\mathfrak p`$ があり、$`D/\mathfrak p`$ で**全ての** $`a_\nu`$ が非単元となる。
* どの $`b`$ でどう選んでも $`\iota_D(F)=b`$ である。

[紙上証明済み・査読通過] **証明。** 最初の積集合は1を含む乗法的集合である。零がなければ局所化した環は零でなく、素イデアルを一つ取って戻せる。
その素イデアルを避けることは各 $`a_\nu`$ が剰余で逆を持たないことに等しい。
すると各因子の行列式は $`D/\mathfrak p`$ の中で $`(a_\nu)`$ を法として1なので、零にならない。
一つの整域の分数体で積の階数が $`b`$ になり、これが元の幅の下界となる。
逆に積集合が零を含めばスカラーの $`Z_\nu`$ で $`F=0`$ にできる。

[紙上証明済み・査読通過] このため、$`r`$ 回使える補正 $`X`$ を持つ次の最小費用は、補題の条件が成り立つとき $`\lceil b/r\rceil`$、成り立たなければ0となる。
```math
 \min\,\iota_D(X)+
        \iota_D\left(F-\sum_{i=1}^r A_i X D_i\right).
```
実際、三角不等式から $`b\le r\iota_D(X)+\iota_D(\text{差})`$ が必要である。
$`Z_\nu=0`$ とし、階数 $`\lceil b/r\rceil`$ の座標射影から $`r`$ 対の部分置換で $`I`$ を作れば十分である。
全ての行列は $`b`$ 次とする。

[紙上証明済み・査読通過] $`\mathbb Z`$ の $`(2,3)`$、任意次元の $`k[t_1,\ldots,t_j]`$ の $`(t_1,1-t_1)`$、
Laurent 環の $`(t_1-1,t_2-1)`$ では $`\mathfrak p=0`$ が使える。
最初の二例は極大イデアルごとに少なくとも一方が単元なので、各局所環でもその全てのジェットでも一件で零。
第三例は $`(t_1-1,t_2-1)`$ を含む極大イデアルで既に検出される。
積環では、例えば $`a=(1,0),a'=(0,1)`$ はどちらも非単元だが $`(1-a)(1-a')=0`$。
また $`\mathbb Z/4`$ で $`(2,2)`$ なら常に幅 $`b`$ だが $`(2,3)`$ なら常に零にできる。
これは非平坦商への変更が**どの**非単元を同じ整域で読めるかを変えるためである。

### 9.2　同じ実現が大きい件数だけで役立つ場合

[開予想] **帰着に使う既知の問題。** 有限表示群 $`G`$ と語 $`v`$ について、ある有限像で $`v`$ が単位元でないかを問う。
この判定の決定不能性は §3.3 の Slobodskoi の定理による。
$`B`$ を任意に指定し、固定有限体 $`k`$ 上で
```math
        N=\prod_{i=1}^B|\operatorname{GL}_i(k)|,\qquad
        w=[v,t]^N
```
を用いる。$`t`$ は新しい自由な生成元である。
すると $`k`$ 上の $`B`$ 次以下では必ず $`w=1`$。一方、ある有限像で $`v`$ が非自明なら、なおある有限像で $`w`$ は非自明になる。
実際、元の有限像の正則置換を $`N+1`$ 組用意し、各組から一点ずつ取った巡回を $`t`$ とする。
$`v t v^{-1}`$ と $`t`$ は台が交わらない。従って交換子の位数は $`N+1`$ である。

[開予想] $`R=\mathbb Z`$ で、逆文字と両順の逆の式、元の群の関係、$`t`$ とその逆、さらに独立な端点の式
```math
               \sum_{i=1}^3 U_i(w-I)V_i=I                             \tag{16}
```
を $`E`$ とする。ここで使う $`w`$ は行列積として読んだものである。

* **有限像で残る場合。** 上で得た有限像のもう一度の正則置換で、$`w`$ は長さ2以上の巡回の和である。
  各巡回の隣り合わない辺を始点と終点に分ける §4 の方法で、三対の部分置換により (16) が整数で満たせる。
  旧文字は全て部分置換である。従って T の保存により、ある件数で $`E^+`$ に整数解がある。
* **全ての有限像で消える場合。** $`E`$ にはどの正の件数でも有限環上の解がない。可逆行列の群自体が有限だからである。
  そこで $`f=1`$ が有限恒等式となる。T から、**どの** $`D,b`$ でも

```math
                  s_D(h)\le C\sum_{e\in L(E^+)}s_D(e) .              \tag{17}
```

[開予想] $`E^+`$ と $`C`$ は有限像での答えをまだ知らないまま入力から作れる。
ここで厳密解だけを調べると §4 の最後の反例に突き当たる。新たに必要なのが、近似解の利用まで含めた (17) である。

### 9.3　一つの費用式からの二つの帰結

[開予想] $`E^+`$ の文字と共用しない新しい文字を使って、次のリストの費用を最小にする。
```math
 \begin{aligned}
 J&=\sum_{e\in L(E^+)}\iota_D(e),
 \\ W&=F-\sum_{i=1}^r A_i X D_i-C_1 h D'_1-C_2 h D'_2,
 \\ H_M&=M J+\iota_D(X)+\iota_D(W),\qquad M=B+2C+1 .
 \end{aligned}                                                        \tag{18}
```
これは (15) の二つの要求 $`X`$ と $`F-\sum A_iXD_i`$ で、後者だけに二対の端点を許す場合である。
$`C_1,C_2`$ は行列変数である。$`W`$ の全ての項が同じ出力の争奪に関わる。

[開予想] **全件数での下界。** $`v`$ が全ての有限像で消え、補題13の条件が成立すれば、
$`M J`$ の重みを使うことで $`\min H_M=\lceil b/r\rceil`$ が**任意の** $`D`$ で成り立つ。
実際、補題の素イデアルで割って分数体へ移した階数を $`\rho`$ と書く。同じ代入を移して (17) を適用すると
```math
 b\le r\rho(X)+\rho(W)+2\rho(h)
   \le r\,\iota_D(X)+\iota_D(W)+2C J \le r H_M .
```
上界は $`h`$ と $`E^+`$ の全ての操作を零にして補題13を使う。補題の条件が偽なら、$`h=0`$ として一件から零になる。

[開予想] **大きい件数での達成。** $`v`$ が有限像で残り、$`d`$ 件で $`E^+`$ の整数解があるとする。
$`b\ge d`$ のとき $`d`$ 件の実現を $`\lfloor b/d\rfloor`$ 組並べ、余りでは全ての操作を零にする。
稼働する座標への射影を $`h`$ に取れば $`J=0`$。この射影の幅は $`d\lfloor b/d\rfloor\ge b/2`$ である。
$`Z_\nu=X=0`$ とし、二対の部分置換で $`I_b`$ を取り出せる。従って $`H_M=0`$ はこの後の**全件数**で成立し、任意の係数変更の後も同じである。

[開予想] **整数での最初の達成。** $`k=\mathbb F_2`$ で $`N`$ を作り、$`(a_1,a_2)=(2,3)`$ とする。
整数で $`H_M=0`$ なら $`X=0`$。$`F`$ は分数体で正則なので $`h\ne0`$。
$`J=0`$ だから $`h`$ は冪等で、その像は正階数の自由な直和因子である。
制限するとその階数で $`E^+`$ の整数解となる。従って上の $`d`$ を最小のものとすれば、初めて費用が零になる件数はちょうど $`d`$。
また $`B`$ 件以下では、$`J\gt 0`$ なら費用が $`B`$ を超える。
$`J=0`$ なら $`h`$ の像上での解を法2で読めるので、(16) と $`w`$ の選択から $`h=0`$ しかない。
ゆえに有限像で残る側でも、$`B`$ 件までは必ず $`\lceil b/r\rceil`$ である。

[開予想] **C の観測表。** (18) の式のリストに [§6 の (10)](#prices) を適用する。
これは元の未知数を解として渡す判定問題を残さない。入力は全ての語に対する値が与えられた**一つの整数観測表**であり、
比較するのはその任意の線形状態実現の最小状態数である。
実数、有理数、各 $`\mathbb Z_\ell,\mathbb Q_\ell`$、非零の任意の正標数可換環では
$`(2,3)`$ に対する積集合に零があり、元のリストに一件の厳密解がある。
正標数の合成数では中国剰余定理を使う。
(10) とその直後の厳密解の評価により全ての主張が元の $`S_d`$ と $`d_b`$ について従う。表の環は二次までの商、より高い任意の打切り、多項式環、形式級数環のどれでもよい。
$`r\mathbb N`$ の最小生成系は $`\{r\}`$、$`T_d`$ のそれは $`\{d,\ldots,2d-1\}`$ である。

[開予想] **A の最小階数。** 任意の固定有限体 $`k`$ で $`(a_1,a_2)=(0,0)`$ を選べば $`F=I`$ である。
従って (18) は初めの $`B`$ 件で同じ値を持ち、極限は $`1/r`$ または0である。
有限リストの一様近似があれば誤差 $`1/(3r)`$ で上の二通りを区別できて矛盾。
[n1035 §6.3 (33)–(34)、定理329・363、結び1][n35] の同値を使うと、二文字および三列の五方向
$`\{u,v,u+v,w,w+v\}`$ の階数1行からなる形に移しても、固定有限体ごとの一様近似は不可能となる。これらは別々の制限である。
テンソル冪下界が完全なら、その下界と有限件数での上界を並行して列挙すれば指定精度で停止する。従って同下界の完全性も成り立たず、$`a(G_X)=3\Rightarrow h(G_X)=3`$ に反例が存在することになる。
この推論は同値を使った**存在**の結論であって、特定のグラフの提示ではない。

[開予想] **何を外すとどこまで残るか。** $`(2,3)`$ を $`(0,0)`$ に替えれば、失敗側では局所の費用も正になってしまう。
片方を単元に替えれば整数でも一件から零になり、整数の区別は消える。
$`h`$ の二項を外せば両入力とも補題13の答えに固定される。
T を外せば、(16) の厳密解があるかという問いは依然として難しいが、$`h`$ を使う余地を全件数で小さく抑える (17) を失う。
このため「整数で安く済むか」と「整数で一度でも厳密に満たせるか」が分かれる。
設定 B の各局所での自由な選び直しは (91) の**同じ記録**の次数選択とは異なる。(91) 自体はここでは解かない。

<a id="pencil"></a>
### 9.4　五方向で「十分多ければ毎回」を保つ

[紙上証明済み・査読通過] **補題 14。** $`m\ge1`$ 文字のスカラー式の任意のリスト $`\mathcal P`$（Law の左辺）から、
三列、各変数の係数が階数1で、方向が
```math
                      u,\quad v,\quad u+v,\quad w,\quad w+v
```
だけの一次式行列 $`A`$ と、正整数 $`K`$ を計算できる。
係数の変更に合わせて同じ構成を使え、$`s=2m+2`$ とすると、任意の零でない可換環 $`D`$ で
```math
 \begin{split}
   r_D^A(b)&\ge b+b q_D^{\mathcal P}/K,
   \\ r_D^A(b)=b&\ \Longrightarrow\ r_D^{\mathcal P}(b)=0,
   \\ r_D^{\mathcal P}(b)=0&\ \Longrightarrow
       \ r_D^A(sb)=sb,\qquad r_D^A((s+1)b)=(s+1)b .
 \end{split}                                                            \tag{19}
```
単項イデアル整域では一行目の $`b q_D^{\mathcal P}`$ を $`r_D^{\mathcal P}(b)`$ にできる。
特に、基準額を超えない件数が**あるところから全て**となる性質は両方向で保たれる。
[n1035 §§6.3, 188–189][n35] の (31), (1159) を使う。ここで必要な追加は、同じ取り出しの式を隣り合う二つの大きさで使うことである。

[紙上証明済み・査読通過] **二つの文字で読む。** $`j=s,s+1`$ の両方で、一つ上の対角のシフト $`G`$ と、
最初と最後を交換し、内部の $`2i,2i+1`$ に
```math
                      \begin{pmatrix}I&Z_i\\0&-I\end{pmatrix}
```
を置いた $`S`$ を使う。余ったところは恒等。$`S^2=I`$ であり、$`H=G+S`$ とする。
$`j`$ 用の式を
```math
     E^{j}_{ab}=G^{j-a} S G^{j-1} S G^{b-1},\qquad
     D_i^j=\sum_{k=1}^{j} E^j_{k,2i} S E^j_{2i+1,k},\qquad
     P_j=\sum_{k=1}^{j} E^j_{k1}(G^{j-1}S-SG^{j-1})E^j_{1k}
```
と置く（この式での $`a,b`$ はブロックの添字）。
$`j`$ 枠なら $`E^j_{ab}`$ は行列単位、$`D_i^j`$ は $`Z_i`$ の $`j`$ 重直和である。
括弧内は最初と最後の射影の差だから $`P_j=I`$。
$`s`$ 枠では $`G^s=0`$ なので $`P_{s+1}=0`$。従って**同じ**式
```math
             D_i=(I-P_{s+1})\big(P_s D_i^s+(I-P_s)g_i\big)+P_{s+1} D_i^{s+1},\qquad S=H-G
```
で両方を読める。ここで各 $`g_i`$ はあらかじめ選んだ $`G`$ または零である。
スカラーの $`G`$ と $`S=I`$ では両 $`P_j`$ が零になり、$`D_i=g_i`$ も使える。
任意の二文字 $`G,H`$ を入れても $`D_i`$ は元の問題の正当な代入である。

[紙上証明済み・査読通過] **五方向の行。** 先頭に $`w-Xu-Yv`$、次に $`S' w-u-T'_0v`$ を置く。
$`G=S'Y,\ H=S'(Y+I)`$ と読める。正しい代入は $`S'=S,\ X=S^{-1},\ Y=XG,\ T'_0=G`$。
各式を $`D_i`$ で展開し、恒等から右に一文字ずつ掛ける。
計算結果 $`T`$ を $`u`$ に掛け、その $`v`$ 用の写し $`T'`$ は $`Tu+T'v-R(u+v)`$ の一行で結ぶ。
$`Z=T G`$ または $`T H`$ を得る行はそれぞれ $`e=0,1`$ として
```math
                    C(w+ev)-T u-Z'v .
```
$`C`$ は専用の新文字。正しい代入なら $`C=T S`$。最後は $`u`$ だけの線形結合で元の各式を検査する。
一つの文字は一つの方向しか持たない。各語の値を写しと結ぶため、各文字のどこかの係数を $`\pm1`$ に取れる。
必要なら臨時の文字を入れて使わない方の右乗算の結果も記録し、五方向を全て使う。

[紙上証明済み・査読通過] **幅の比較。** 最初の行で消去した残りを $`L`$ とすると、全体は左右可逆変形で $`I_b\oplus L`$ となる。
$`s_D(I_b\oplus L)=b+s_D(L)`$ である。実際、$`\iota_D(I_c\oplus B)\le c+r`$ なら、同じ $`I_c`$ の部分を使い回し、
$`I_c\oplus B^{\oplus n}`$ を幅 $`c+nr`$ で作れる。初めの分解の中間を $`c`$ と $`r`$ に分け、最初の $`c`$ と次の $`B`$ に同じ分解を施す。
これを繰り返して $`I_c`$ を落とし、$`n`$ で割る。さらに最初の行列の任意の反復に使えば下界を得る。逆は直和でよい。
従って $`z=s_D(L)`$ は全費用の $`b`$ からの超過以下である。

[紙上証明済み・査読通過] $`s_D(I-S'X)\le z`$ より §5.2 で $`s_D(I-XS')\le z`$。
写しの間の差は $`2z`$ 以下。$`C-TS'=(CX-T)S'+C(I-XS')`$ だから右乗算の行で $`Z'`$ と $`TS'(Y+eI)`$ の差は $`3z`$ 以下。
従って $`j`$ 文字の語を $`u`$ 用に記録した値と実際の語の差は $`5jz`$ 以下（最初の恒等は定数でよい）。
各式の最後の行に $`z`$ を一つ、各語にこの上限を足せば、元のリストの $`s_D`$ の和は $`Kz`$ 以下になる。
これで (15) の証明と同じ反復により一行目を得る。単項イデアル整域では元の幅の和を直接使える。

[紙上証明済み・査読通過] 二行目は $`\iota_D(I_b\oplus L)=b`$ なら $`L=0`$ であることから従う。
実際、先頭の $`I_b`$ 部分で分解の二つの正方行列が互いに逆となり、非対角が零なので他の行と列も零になる。
最後の行は先の二つの大きさで正確に計算すればよい。
全ての $`b\ge d`$ で元の問題を満たすなら、$`s(d+i)+(s+1)(d+j)`$ の形の全件数でも基準に届く。
$`i,j\ge0`$ で得られる数には $`(2s+1)d+s(s-1)`$ 以上が全て入る。$`s,s+1`$ が互いに素だからである。
一つの固定の倍数を作るだけではこの性質までは出ない。

[開予想] **T を仮定して (18) に適用する。** $`R=\mathbb Z[x,y,z]`$ 上で $`(a_1,a_2)=(x,y)`$ として、同一の五方向の行列を作る。
§9.2 の指数には $`\mathbb F_2`$ と調べたい固定有限体での二つの積の公倍数を使ってよい。
このとき $`v`$ が見える側では、**全ての特殊化で**ある件数以降は毎回ちょうど $`b`$ 行でよい。
見えない側では次のように分かれる。

| $`D`$ と $`(x,y)`$ の像 | 一件あたりの最小行数 |
| --- | --- |
| 任意の体で $`(0,0)`$。整数で $`(2,3)`$。$`R`$ 自身。三変数以上の多項式環で $`(t_1,1-t_1)`$ | 全件数で $`1+1/(Kr)`$ 以上 |
| 同じ整数入力を全ての正標数・実数・各 $`p`$ 進に移したもの。最後の多項式入力の各局所環と全てのジェット | 一件から1 |
| $`\mathbb Z/4`$ で $`(2,2)`$ と $`(2,3)`$、または $`\mathbb F_2[\epsilon]/(\epsilon^2)`$ で $`(\epsilon,0)`$ と $`(\epsilon,1)`$ | 各対の前者は全件数で $`1+1/(Kr)`$ 以上、後者は一件から1 |

[開予想] ここで $`g_i`$ は (18) の二つの $`Z_\nu`$ に対してだけ $`G`$、他は零とする。
表の一件で済む例では同じスカラーを両方の $`Z_\nu`$ に使える。片方の逆元か、正標数ではその中国剰余を使えばよい。
よってスカラーでの読出しも含む (19) の構成で、**一件の**局所達成が実際に保たれる。
初めから整数の $`(2,3)`$ に固定すると有限体での区別が消えるので、有限体には別の特殊化が必要である。
五方向への移行で精度は入力に応じて小さくなるが、$`K`$ は件数と独立に計算できるため、一様近似の反証に必要な幅は消えない。
[§6](#prices) をこの一枚の整数行列に直接使えば、五方向での同じ差を一つの二次の観測表に移すこともできる。
このとき基準は $`c+1`$ になる。元の行列の一件での幅1による上界は、先頭の行での消去から明示的な分解を持つ。
§6 の上界に使う射影も、その先頭行の成分が恒等であることから作れる。
一件あたりの基準額 $`c+1`$ が下界であることは、任意の剰余体に移しても先頭の行に恒等が残ることから従う。
大域でこの基準額を正の幅だけ超えるという評価には (19) と (10) を使う。
整数の最適件数を二種類にまで特定するには、変換前の (18) へ §6 を使った §9.3 の方が精密である。

### 9.5　指定した件数が最適かどうかを半決定できるか

[開予想] **帰結 15。** T が正しければ、**任意に一つ固定した $`m\ge2`$ でも**、整数観測表に対する $`m\in S_d`$ と $`m\notin S_d`$ は両方とも半決定できない。
全ての局所で一件から基準値が取れ、整数での極限が有理数で、少なくともどこかの正の件数で達成されるという約束でも同じである。

[開予想] §9.3 の $`r=m,\ B\ge m`$ では、$`m\in S_d`$ は $`v`$ が全有限像で消える場合に限る。
有限像で残ることは半決定可能なので、消えることも半決定できれば元の問題が決まる。
一方、§2 の命題1では $`m\notin S_d`$ が整数多項式に整数零点がない場合に限り、こちらも半決定できない。
§2 だけなら前者には有限の実現という証拠があった。ここで失った情報は**極限の実際の値**である。
一方、全語で一定のこの種の整数観測表で、指定した件数が最適かどうかを停止問題のオラクルで判定するには、
その件数の各幅で実現があるかを順に問い、得た最小値の率を厳密に下回る実現がどこかの件数にあるかを問えばよい。
ここではどの幅についても有限な係数列を列挙できる。

[開予想] A の元の有限体リストでも、同じ $`r=m`$ の入力で $`m`$ が最適なことは半決定できない。
その否定は固定件数で全行列を試した後、より安い率を列挙すればよい。
従って同じ見かけの処理件数の表でも、整数でのみ逆方向の障害がさらに現れる。

<a id="words"></a>
## 10　係数の桁数と件数を取り替える

[紙上証明済み・査読通過] **補題 16（整数係数の格納）。** 有限個の整数行列 $`Z`$ を全て $`d`$ 次とし、全成分の最大絶対値を $`H`$ とする。
$`N`$ を $`\max(1,\lfloor H/2\rfloor)`$ 以上の最小の2の冪とする。全ての $`Z`$ に共通な二つの行列 $`P,Q`$ と、
それぞれの $`Z`$ ごとの三つの行列 $`U_Z,V_Z,W_Z`$ があり、
```math
                  Z\otimes I_N=P U_Z+V_Z Q+W_Z.                       \tag{20}
```
右辺の全ての行列は $`dN`$ 次で、**各成分は $`-1,0,1`$** である。
$`Q=P^{\mathsf T}`$ にできる。一件の整数 $`H`$ をこの形で作るには対角成分を一つ読めば $`2N+1\ge H`$ が必要だから、
係数の大きさに対する組数の次数は最適である。これはこの形の分解での比較である。

[紙上証明済み・査読通過] **証明。** $`N=2^l`$ とし、
```math
 K=\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
 H_0=I_N,\quad H_j=K^{\otimes(j-1)}\otimes J\otimes I_{2^{l-j}}
 \quad(1\le j\le l).
```
台は対角と、行と列の二進表示が最後に異なる位置で分かれるため、互いに交わらない。
$`KJ=-JK`$ より異なる添字について $`H_i H_j^{\mathsf T}+H_j H_i^{\mathsf T}=0`$。
一方 $`H_j H_j^{\mathsf T}=w_j I_N`$ で重みは順に $`1,1,2,4,\ldots,N/2`$（$`N=1`$ なら1だけ）。
従って $`0`$ から $`N`$ までの整数を全て部分和にできる。
$`A=\sum_j H_j`$ として、重みの和が $`a`$ の部分和行列 $`B_a`$ を取れば
```math
                 A B_a^{\mathsf T}+B_a A^{\mathsf T}=2a I_N .
```
$`P=I_d\otimes A`$ とする。各成分 $`z`$ について $`a=\lfloor |z|/2\rfloor`$ を選び、
対応するブロックに $`B_a^{\mathsf T},B_a,(|z|-2a)I_N`$ をそれぞれ $`z`$ の符号つきで置けばよい。
負号も必要であるため、以下でいう2ビットは符号と絶対値各1ビットのことである。

[紙上証明済み・査読通過] **任意の整数 Law での帰結。** §1 の全ての未知文字を (20) の右辺によって実装し、右辺の係数格納を2ビットに制限した最小値を
$`r_\pm(b)`$ とする。$`P,Q`$ は全ての未知文字で共用してよい。直和で閉じる。すると
```math
 q_\pm=q_{\mathbb Z},\qquad
 S_\pm\subseteq S_{\mathbb Z},\qquad
 d\in S_{\mathbb Z}\setminus\{0\}\ \Longrightarrow\ dN\in S_\pm
```
である。最後の $`H`$ には $`d`$ 件の一つの最適な解の最大絶対値を使う。
実際、右辺で表せる写像は全て整数写像である。逆に任意の代入を $`N`$ 回複製すれば、同じ一件あたりの費用を格納2ビットで取れる。
積も加法も保ち、各残差は並べ替えを除き $`N`$ 重直和になるからである。
非可逆な処理や任意次数の交差項もそのまま扱える。
これが保存するのは率と有限達成の有無である。例えば $`Z-4I`$ は通常一件で消えるが (20) では一件で3までしか作れない。
§2 の指定件数での係数幅の限界とは矛盾しない。実行中の値の幅と組数の費用もこの式の外で数える。

<a id="deployment"></a>
## 11　二つの採用判断を同じ費用規則で試す

[開予想] **帰結 17。** T の下では、次の二種類の変更で、最適な一件あたりの追加通信量を指定精度で見積もれる同時検証件数の一様な上限はない。
整数の運用ではとくに、**保存係数を2ビットにしてもある件数以降は全て採用できる**場合と、**係数や作業領域を増やしても全件数で予算を超える**場合を一様に区別できない。
ここで採否を分けるのは正の予算である。

### 11.1　仕様と費用

[開予想] **入力側と受信側。** 仕様は、別々の経路で更新を処理する既存コードと変更後のコードの差を、
別拠点の照合処理へ渡すサービスである。公開された各変換の設定は導入時に決める。同じ名前の変換を多くの箇所で呼べる。
処理は配列の加減、定数倍、設定した変換の呼出しとそれらの合成からなる。
公開変換には、まとめて処理しても分割してから加えても同じになることと、取消しで元へ戻せることを要求する。
このため二値の更新は $`\mathbb F_2^b`$ の加法写像、精算の更新は $`\mathbb Z^b`$ の加法写像である。
各々は標準基底の像で行列に決まる。設定の選択に使う情報は検証シナリオより前に判明した仕様と件数である。

* **変更の見積もり。** 二値の差分を合成する複数の処理経路に変更が入る。
  旧経路と新経路の各対について、送信側はその対の入力を持ち、受信側は各対の結果の差を正確に復元する。
  表現は任意の有限な処理図でよい。局所的な試作を何件まで一緒に試せば、全体の補正量を保証できるかが判断になる。
* **離散の採用。** 整数の増減を3単位の移送で処理し、残りを2単位の移送で処理する。
  入力 $`x`$ に対してまず $`x-3Z' x`$ が残り、次に $`F x=(I-2Z)(I-3Z')x`$ が残る。
  別の配分と補正を使った後で、照合時に必要な差額を転送する。操作を共用する他の経路にも独立の原票がある。
  実数での事前試験、法を変えた各試験を通った案を、実際に何件で導入できるか、係数を何ビットで置けるかが判断になる。

[開予想] **何を支払うか。** 各経路対に別々の入力が来る。受信側はそれらの原票を持たず、設定は知ってよい。
入力は一座標につき二値なら $`\nu=1`$ ビット、整数なら例えば $`\nu=8`$ ビットの全ての値を独立に許す。
後者では $`0,\ldots,2^\nu-1`$ だけでも下界が出る。出力は符号付きで丸めない。
一つの設定で $`b`$ 件を一括処理し、$`b`$ 回使う期間で総費用を比較する。各回の入力も独立である。
主費用は**全通信の最悪ビット数**を $`\nu b^2`$ で割ったものとする。
基準は補正が必要な一経路の原票全体を毎回送る場合のデータ量である。

[開予想] 通信はまとめてもよい。任意の符号化、条件分岐、引数、再試行、対話、実行間で保持する状態を許す。
制御、長さ、索引、出力選択のための識別子、初めに送る設定も全て通信に含める。
通信の各手は既に読んだビットで決まる二分木として数え、待ち時間や送信先の選択に情報を載せた分も含める。
内部で共有する中間結果に、式の見た目の項数分を重ねて課金しない。

[開予想] 記憶と実行にも上限を置く。以下は一つの固定した規則であり、後で倍率に応じて動かさない。
$`N`$ は入力された全経路の式を積と和に展開した記述のビット数に節点数と1を足したものとする。格納形式 (20) はその後で選んでよい。
資源の表では $`W`$ を (18) の差と区別し、一語に使うビット数とする。
$`\ell=1+\lceil\log_2(b+1)\rceil,\ W=\nu+8(N+1)(\ell+N+2)`$ とする。

| 資源 | 各拠点での上限 |
| --- | --- |
| 係数表、索引、作業用配列、保持する状態の合計 | $`64(N+1)^2 bW^2`$ ビット |
| 設定の読込みと各回の処理 | それぞれ $`1024(N+1)^3 b W^4`$ ビット演算 |
| 入出力の位置と中間値 | 位置を $`\ell`$ ビット、算術用の一語を $`W`$ ビットで用意。多倍長も上の総量内で許す |

[開予想] 係数の保持幅は設定表の一成分の符号と絶対値について §2 と同じ規則で測る。固定の業務定数は $`N`$ に含める。
(20) の選択肢は、各公開変換を二段の加減と合流で実装する方法である。
受入れのときはこの具体的な係数表で足りることを示し、拒否の下界ではこの格納方式への制限を外す。

### 11.2　既存の実装方法も含めた下界と達成

[開予想] (18) で $`r=2`$ とする。一方の変更には $`F=I`$ を、他方の精算には $`(2,3)`$ を使う。どちらも §9.2 で $`k=\mathbb F_2`$ とする。
まず各残差に一つずつ経路対を持たせ、$`X`$ と $`W`$（ここでは (18) の差）にも各一つ持たせる。
以下の $`\rho`$ は二値での階数または整数を有理化した階数である。全ての経路対の差を $`G_i`$ とすると、どんな実装でも
```math
       \text{主費用}\ \ge\ \sum_i\rho(G_i)/b .                           \tag{21}
```

[開予想] 二値では差の値が $`2^{\rho(G_i)}`$ 個あり、整数でも独立な列を $`\rho(G_i)`$ 本選んでその座標だけ動かせば、
少なくとも $`2^{\nu\rho(G_i)}`$ 個ある。全ての組合せが各回で独立に可能である。
受信側が同じ情報を持つ二つの場合に異なる答えを要求されれば、対話の末端は異ならなければならない。
特に二分木の深さは少なくとも $`\nu b\sum_i\rho(G_i)`$ である。全ての入力で必ず正しく、最悪時の上限を守る乱択でも、
有限個の入力について乱数を共通に固定できる。全入力での設定の共通性は必要である。
例えば各原票を送信前に見て、原票によって別の公開変換に選び直す仕様は扱わない。

[開予想] **採否。** $`M=B+2C+1`$ とし、一経路ずつなら予算を $`\eta=1/(4M)`$ とする。
$`i`$ ごとに掛ける人為的な価格はない。従来の全量送信は全ての設定行列を零にして最後の一経路を生で送ればよく、主費用は1に近づく。
次の判断はどちらも正の予算に収められるかどうかである。

| $`v`$ の有限像 | 二値の変更 | 整数精算 |
| --- | --- | --- |
| 全てで消える | 全件数で主費用は $`1/(2C)`$ 以上 | 同じ。係数や作業領域の制限を外しても必要 |
| 一つでも残る | 十分大きい**全ての**件数で予算を守れる | 同じ。設定には符号と絶対値の計2ビットで足りる |
| 共通部分 | $`B`$ 件以下は予算を超える | 同じ。各場所の実数・合同式の試験では初めから差を零にできる |

[開予想] 一行目では (17) を階数で使うと $`b\le 2\rho(X)+\rho(W)+2C J`$。ここで $`J`$ も $`\rho`$ で数えた和である。
(21) から主張を得る。$`B`$ 件以下で違反があれば少なくとも $`1/B`$、なければ §9.3 から少なくとも $`1/2`$ となる。
**予算自体を固定してもよい。** 各検査について $`M`$ 個の独立な業務が同じ処理を使い、$`X,W`$ の業務は一つずつとする。
このとき (21) の和が (18) になるので、どちらの変更でも一行目の下限は $`1/2`$、予算は $`1/4`$ に固定できる。
入力を複製して同じ情報を別々に数えると、この議論は成立しない。

[開予想] **二行目で資源は足りるか。** §9.3 の $`d`$ 件の実現に補題16を適用し、係数を2ビットで置ける件数 $`d'`$ を一つ取る。
二値では法2で読む。これを繰り返し、余りの座標は停止する。$`h`$ と最後の二対の部分置換は成分だけで直接指定できる。
(20) の共通の二行列は停止側を零で埋め、直接指定する行列には最後の加数だけを使えばよい。
この設定では全ての差が零である。各回の受信側は、決められた数の零を出力すればよい。
送信側で実際に全てを計算しても、下記の上限に入る。

[開予想] 具体的に、$`d'\ge2`$ のとき $`\ell\ge d'`$ は $`b+1\gt 2^{d'-2}`$、すなわち $`b\ge 2^{d'-2}`$ と同値である。
これは十分条件に使う不等式の閾値で、実装の必要件数とは限らない。§10 の反復数をこの節の入力長と区別して $`N_0`$ と置くと $`d'=dN_0`$、$`N_0`$ は元の係数幅に対して指数的になり得る。しかも §9.2 の最小の成功件数には計算可能な一様上限がない。成分の格納幅だけを見て実用的な精度と判断できない。
一行につき非零の項は各段で高々 $`\ell`$ 個であり、
行ごとに個数を $`\ell`$ ビット、各項を位置 $`\ell`$ ビットと成分2ビットで格納できる。
全ての段と行を含む表の大きさは $`O((N+1)b\ell^2)`$。
この表全体と $`b`$ を最初に一度送り、毎回、件数と処理終了の符号を送っても、総通信は $`O((N+1)b\ell^2+b\ell)`$ に収まる。
整数の長さを先に単進で送る方式でもこの評価である。$`N`$ は各入力で固定なので主費用は零に収束する。
予算内になる大きさは、この表示を得たときには計算できる。

[開予想] 一段ごとの値の増加は高々 $`\ell`$ 倍、合流では高々3倍、業務定数では高々 $`2^N`$ 倍である。
一経路でこれらをそれぞれ高々 $`2N,N,N`$ 回通るので中間値には表の $`W`$ ビットで足りる。
元の各節点で入出力を含め10本以下の長さ $`b`$ の配列と、五つ以下の係数表を持てばよい。
行の処理は、各段で $`\ell`$ 回以下の参照と加減、各節点で定数倍と合流を含めて $`10(\ell+1)`$ 回以下の語の処理で足りる。
番地についても長さ $`O(W)`$ の整数を使う。
例えば、ビット単位に課金するランダムアクセスで、番地を構成して送り値を読む分も含め、
加減・参照を逐次、乗算を筆算で行えば、1回の語の処理に $`100 W^2`$ ビット演算で足りる。
初めの読込みと各回ともに表の総量内に収まる。省略された残差を知っていることによる節約を使う必要はない。

### 11.3　何を保証できず、どこから予想が必要か

[開予想] **件数の打切り。** 任意の入力について主費用の下極限を誤差 $`\eta/2`$ で見積もる方法は、T の下で存在しない。
固定予算の場合も同様である。さらに、予算を満たせるなら一度はそこまでに満たせるという同時検証件数の計算可能な上限もない。
実際、両方の約束の場合で停止する上限があるとする。
その上限まで、(20) の格納表を有限列挙し、(21) の右辺が予算以下になるものがあるかを調べる。
二行目で「2ビット格納での最初の成功」に上限があるなら必ず見つかり、一行目では決して見つからない。
通信方式全体を列挙したり、(21) の達成可能性を判定したりする必要はない。
任意の格納方式での最初の成功に話を広げる場合には、次の条件が使える。
固定 $`b`$ で公開変換が作用した結果を各基底で出力でき、総記憶にその値を収める仕様ならば、全ての候補の成分を総ビット数で制限して同じ列挙ができる。
この後者の結論に、値を外へ際限なく書き出せる抽象的な演算器は含めない。

[開予想] **整数の採用。** 最初に予算に入る件数が1以上の有限値を持つか、それともどの件数でも入らないかを判定できない。
2ビット格納で成功する側では、同じ形式で1ビットにすると符号しか持たず、全て零なので $`F=I`$ をそのまま送らなければならない。
従ってこの形式での最小保持幅は2ビットである。非零成分の位置と符号だけを記録する方式の一成分あたりの実格納量には適用しない。失敗側ではどんな係数幅も十分でない。
これは位置の桁数 $`\ell`$ や中間値の桁数 $`W`$ を2ビットで済ませる主張を含まない。
また指定件数だけでの高さは §2 で別に扱った。
局所での精算試験は厳密に差を零にできるかを各係数環で調べるものである。
そこで使う $`1/2`$ や $`1/3`$ は法または実数用の試作品であり、整数設定には引き継げない。

[反証済み no-go] **厳密解がないという情報だけで拒否すると誤る。** §3.1 の $`v=[x,uxu^{-1}]`$ は全ての有限像で消える。
(16) を含む $`E`$ をそのまま採用し、追加の欄にはひとまず恒等な検査だけを置く。厳密な稼働はできない。
それでも §3.1 の $`b=6m`$ 点の置換で $`v`$ の各巡回を逆転する $`t`$ を使うと $`w=v^{2N}`$ である（ここで $`N`$ は §9.2 の指数）。
巡回数は $`N`$ を固定して有界だから、十分大きければ三対の部分置換で (16) を厳密に満たせる。
$`h=I,\ X=Z=Z'=0,\ C_1=D'_1=I`$ とし、残りの補正の項は零にする。
設定を送った後に必要なのは $`ux^2u^{-1}=x^3`$ がずれる高々5列分の入力だけになり、表と位置を送っても主費用は零に近づく。
従ってこの設定は**両方の運用で採用**できる。

[開予想] T を仮定する。各検査の業務数を変えず、恒等な検査の欄を T の与える追加式に置き換えると、
近似による節約を (17) が制限し、上の正の予算で**両方とも拒否**になる。

[開予想] この比較では検査の内容を変えた。この例単独なら、$`v`$ が消えることを利用して専用の式を足す手もある。
T で初めて得たいのは、消えるか分からない一般の入力で、同じ選択肢と費用の下、先に仕様と誤差幅を作って二行の採否を保証することである。
(21) と2ビット化だけでは一行目が出ない。無条件の §2 だけからも、正の通信予算での拒否は導けない。
結論は、入力の大きさごとに決める最悪時の打切りや採否の限界である。T の否定から手続の存在が従うわけではない。
個別の実測値や平均的な圧縮率、丸めを伴う非加法の公開変換や原票を共有済みの場合は対象外である。

<a id="stress"></a>
## 12　独立反証から残る制約

[開予想] 第4回の反証担当には §7 の命題だけを渡した。以下の二つの強化が破れ、任意個の和と任意の組数を許す T は未決である。
検査の前後で同じ実装に対する幅と、実装全体の選び直しの違いが効く。

### 12.1　全てのブロックに和を許しても、組数と項数を同時には制限できない

[反証済み no-go] **定理 18。** $`R=\mathbb F_2`$、$`E`$ は可逆な $`a,b`$ とそれぞれの逆文字、$`b a^2=a^3 b`$ だけとする。
T では保存のときの組数 $`k`$ と、新旧全ブロックを元の積の和で書く項数を、**両方とも**元の解によらず有界にできない。
積の長さは自由である。旧操作も他の組では任意の和でよい。組数を増やせば一項で十分なことは §3.3 および命題4の可逆部分から従う。
ここでは $`a`$ の可逆性を課しているので命題4の $`e=1`$ とする。追加した二つのべきの間の可換性が効く。

[反証済み no-go] **有限商をそろえる。** $`\alpha=3/2`$ とし、$`L=2!,3!,\ldots`$ に対して $`q_L=3^L-2^L`$ と置く。
```math
 Q_L=(\mathbb Z/q_L)\rtimes_\alpha(\mathbb Z/L),\qquad
       (r,h)(s,j)=(r+\alpha^h s,h+j)
```
に $`a=(1,0),b=(0,1)`$ を取る。$`q_L`$ は6と互いに素、$`\alpha^L=1\bmod q_L`$ なので定義できる。
上の段から下の段へは両座標の剰余で写る。各 $`Q_L`$ の左正則表現で持ち上げを取る。
第一組とその行・列の旧操作は指定通りに固定する。残りの各項は一つの群元であり、長さを問わず一変数で指定する。
各残差の各ブロックを展開すると、その零条件は各項が同じ群元の別の項と対にできることである。
正則表現が群環上忠実で、標数2だからである。

[反証済み no-go] 二つの上限の下で組数、項数、対の取り方を同じにした無限部分列がある。
従って $`a,b`$ を定数に持つ固定した有限連立群方程式が、全ての段で解を持つ。
さらに両立した解を取れる。解の有限分岐木に任意に深い頂点がある。

[反証済み no-go] **この連立には $`\mathbb Q\rtimes_\alpha\mathbb Z`$ で解がある。**
群変数の高さの列を $`h`$、並進の列を $`r`$ とすれば、高さは整数係数の一次方程式を満たし、
並進は $`B(h)r=d(h)`$ を満たせばよい。
各段でそれぞれ法 $`L`$ と法 $`q_L`$ で読む。
拡大係数行列の任意の小行列式は、整数係数のアフィン一次式 $`m_i`$ と整数 $`c_i`$ で
$`\sum_{i=1}^t c_i\alpha^{m_i(h)}`$ と書ける。
両立する解の高さ $`h_L`$ で、一度でも非零になる小行列式はある共通の段 $`L_0`$ で全て非零である。
それらは $`h\equiv h_{L_0}\bmod L_0`$ を保てば有理数でも非零となる。

[反証済み no-go] 全ての段で零の小行列式を一つ取る。恒等的に空の和なら飛ばす。
法 $`L`$ の円周上で $`t`$ 個の指数に少なくとも $`L/t`$ の空隙がある。そこで切り、共通の冪を掛けて
指数を $`0\le e_i\le J\le L-L/t`$ に取る。$`2^J`$ を掛けた和は $`q_L`$ で割れる整数であり、
絶対値は $`C_0\,3^J`$ 以下、$`C_0=\sum_i |c_i|`$。十分先ではこれは $`q_L`$ 未満なので和は整数でも零である。

[反証済み no-go] 有理数として和が零となる極小の部分集合に分ける。その一つで $`e_1\ge\cdots\ge e_u`$ とする。
各 $`1\le j\lt u`$ について
```math
 \alpha^{e_j}2^{-(e_1-e_j)}
 \ \le\ \left|\sum_{i\le j} c_i\alpha^{e_i}\right|
 \ \le\ C_0\alpha^{e_{j+1}} .
```
左は非零の和を $`\alpha^{e_j}`$ で割った後の分母から従う。従って隣り合う指数差は先の幅だけから抑えられる。
項数が固定なので帰納的に全幅が有界となる。全小行列式で分割と各組内の差が同じになる無限部分列を取る。
各組内の式 $`m_i(h)-m_j(h)=e_i-e_j`$ を、元の高さの式および $`h-L_0z=h_{L_0}`$ と合わせる。
これは任意に大きな階乗を法として解ける整数一次系であり、Smith 標準形から整数解を持つ。
実際、非零対角成分は階乗をやがて割り、零行の右辺は零でなければならない。

[反証済み no-go] 得た $`h`$ では小行列式が有理数上で零になることと、全ての段で零になることが一致する。
$`B(h)`$ の有理階数が $`u`$ なら、その $`u+1`$ 次の小行列式は各段で全て零。
各段で $`d`$ は列の結合だから、行列式の多重線形性より拡大係数行列でも同じである。
合成数を法とする段でもよい。従って拡大係数行列も有理階数 $`u`$、求める有理数の並進がある。

[反証済み no-go] **長い積へ戻す。** 得た並進の全分母の最小公倍数から2と3の因子を除いたものを $`D_0`$ とする。
全並進を $`D_0`$ 倍すれば群の準同型により、定数が $`a^{D_0},b`$ に替わり、
解の全成分が $`\mathbb Z[1/6]\rtimes_\alpha\mathbb Z`$ に入る。
この群は $`a,b`$ で生成される。$`\alpha^i`$ と1から整数の線形結合で $`2^{-i}`$ を作り、
同様に $`\alpha^{-i}`$ から $`3^{-i}`$ を作る。両者から $`6^{-i}`$ を作れる。
従ってブロックの全項を固定した語で表せ、残差成分はこの群環で全て零である。

[反証済み no-go] §3.1 の (4) で、残差の全ての語の高さの幅を覆う偶数 $`M`$ を選ぶ。
必要なら同じ並進と高さを持つ項の差について選ぶ。$`a\mapsto x^{2^M}, b\mapsto u`$ と置けば、
残差は $`ux^2=x^3u`$ の群環で既に零となる。
ところが第一組での旧文字は $`x^{D_0 2^M},u`$ なので、有限恒等式
```math
        f_M=(b^{M+1}a b^{-(M+1)})a-a(b^{M+1}a b^{-(M+1)})
```
は $`y=uxu^{-1}`$ として $`y^{D_0 3^M}`$ と $`x^{D_0 2^M}`$ の積の差になる。
$`x^3=y^2`$ は $`x,y`$ と可換であり $`D_0`$ は6と互いに素なので、
単元の乗算と符号を除いて $`yx-xy`$ である。逆向きの積では $`yx^{-1}-x^{-1}y=-x^{-1}(yx-xy)x^{-1}`$ を使う。
命題2の置換列で全残差の階数和は有界、第一組での $`f_M`$ の階数は $`n-O(1)`$ 以上となる。$`h=I`$ で (12) に反する。

[反証済み no-go] この証明で有限の式に戻せたのは、組数と非零項数を同時に止めたからである。
§5.4 では組数の上限を必要としなかったが、旧文字を積のまま保つ必要があった。二つは異なる強化の反証である。

### 12.2　反復しても三角行列の対角を足せない

[反証済み no-go] **命題 19。** 任意の $`n\ge2`$ で、有限可換局所環と $`n`$ 次上三角行列 $`A`$ があり、
全ての $`A_{ii}`$ の反復幅が1なのに $`s_D(A)=1`$ である。
$`\mathbb Z/4`$ でも $`n=2`$ なら $`\binom 12(2\ \ 1)`$ が使える。一般の $`n`$ には次を使う。

[反証済み no-go] $`\mathbb F_2`$ 上の次数1の基底を $`a_i,b_i`$（$`1\le i\le n`$）、次数2の基底を
$`t,\ a_i a_j\ (i\le j),\ a_i b_j\ (i\lt j)`$ とする。
$`a_i b_i=t`$、$`i\gt j`$ なら $`a_i b_j=0`$、$`b_i b_j=0`$、次数3以上は全て零とする。
この環は次数が正の三重積が零なので結合的である。$`A=(a_i b_j)`$ は幅1の積である。

[反証済み no-go] $`tI_p=UV`$ が幅 $`r`$ の積なら $`p\le r`$ を示す。
因子に単元の成分があれば、中間の基底変換と外の相似変換で単位の一行一列にでき、
残りは幅 $`r-1`$ で $`tI_{p-1}`$ を表す。よって全成分が極大イデアル内の場合に帰着できる。
次数1の部分だけを取り、より一般に $`UV=tW`$（$`W`$ は体上の長方形行列）なら $`\operatorname{rank} W\le r`$ とする。
$`U,V`$ の $`a_1`$ の係数を $`P,Q`$ とすると、$`a_1^2`$ の係数から $`PQ=0`$。
出力を $`\operatorname{im}P`$ で割り、入力を $`\ker Q`$ に制限する。
$`t`$ への添字1の寄与が消える。$`j\gt 1`$、$`z=a_j,b_j`$ に対し $`a_1z`$ の係数から
$`P V_z+U_z Q=0`$。残る $`V_z`$ は $`\ker P`$ に入り、残る $`U_z`$ は $`\operatorname{im}Q`$ を消す。
従って中間を $`\ker P/\operatorname{im}Q`$ に縮められる。
$`\operatorname{rank}P+\operatorname{rank}Q`$ だけ中間の次元が減り、$`W`$ の階数の減少はそれ以下である。
残りの添字で同じ議論をして最後には残る $`W`$ が零になる。これで下界を得る。

[反証済み no-go] 従って $`s_D(t)=1`$、$`A`$ の反復幅も対角一つで下から1となる。
対照的に、次数1の基底 $`x_1,\ldots,x_k`$、次数2の基底 $`t`$、積 $`x_ix_j=\mathbf1_{i=j}t`$ の環なら $`s_D(t)=1/k`$。
上界は列と行の積、下界は同様に単元を除き $`t`$ の係数で高々 $`k`$ 個の幅 $`r`$ の行列の和を比較すればよい。
以上は「三角に並べた一次化で各段の費用を同時に取り出せる」という一手の反証である。

### 12.3　一次の変化だけなら、どんな検査が十分か

[紙上証明済み・査読通過] **補題 20（独立反証で得た別測定）。**
体 $`k`$ 上で $`A(X)=\sum_i A_i\otimes X_i,\ B(X)=\sum_i B_i\otimes X_i`$ を定数項のない二つの一次式行列とする。
係数行列は一方が $`a\times b`$、他方が $`c\times d`$、$`X_i`$ は同じサイズの任意行列である。
非負実数 $`\lambda`$ について、次の三つは同値である。

1. 任意の可換 $`k`$ 代数 $`D`$、全サイズ、全代入で $`s_D(B(X))\le\lambda s_D(A(X))`$。
2. $`D`$ を剰余体 $`k`$ の有限次元の可換局所代数、極大イデアルの三乗が零、全ての $`X_i`$ の全成分が極大イデアルの二乗に入る場合に限って1が成り立つ。
3. 任意の $`\epsilon\gt 0`$ に対し、整数 $`l\gt 0,\ 0\le r\le(\lambda+\epsilon)l`$ と体上の行列 $`P,Q`$ があり、
   **全ての** $`i`$ で $`B_i^{\oplus l}=P A_i^{\oplus r}Q`$ となる。

[紙上証明済み・査読通過] 3 ならテンソルと和で1を得る。反復幅は同じ行列の直和反復では回数に比例する。1から2は明らかである。
以下、2から3を示す。

[紙上証明済み・査読通過] **添字を逆に読んだ積の消し方。** 体上の族 $`M_{\alpha\beta}`$ が
$`M_{\alpha\beta}=P_\alpha Q_\beta=R_\beta S_\alpha`$ の二通りに書け、中間の次元を $`p,q`$ とする。
全行列を同時に零にする出力の商と入力の制限があり、失う次元の合計は $`p+q`$ 以下である。
実際、非零の積がある $`\alpha`$ を選び、出力を $`\operatorname{im}P_\alpha`$ で割り、入力を $`\ker S_\alpha`$ に限る。
$`Q_\beta`$ の残りは $`\ker P_\alpha`$ に入り、$`R_\beta`$ の残りは $`\operatorname{im}S_\alpha`$ を消す。
失っただけ中間次元の和も減らせるので、有限回で終わる。

[紙上証明済み・査読通過] **検査用の環。** 任意の大きい $`N`$ について、次数1の基底 $`y_{u\alpha},z_{v\beta}`$（$`u\le a,\ v\le b,\ \alpha,\beta\le N`$、添字は1始まり）、
次数2の基底 $`w_{i\alpha\beta}`$ を取り
```math
          y_{u\alpha}z_{v\beta}=\sum_i(A_i)_{uv} w_{i\alpha\beta}
```
とする。他の正次数の積は可換性によるもの以外零とする。
正確には $`w_{i\alpha\beta}`$ が二乗に入らない場合がある。これを避けるために次の簡約を先に行う。

[紙上証明済み・査読通過] $`A_i`$ の任意の線形関係は $`B_i`$ の関係でもある。
$`D=k[t]/t^3`$ で関係の係数の $`t^2`$ 倍をそれぞれの入力に置けばよい。
この環で非零行列の反復幅は正である。正則表現で体に戻した階数の $`1/3`$ が下界になるからである。
従って $`A_i`$ が一次独立な部分族だけを選べばよい。残りも同じ $`P,Q`$ で戻る。空なら終了である。
この選び方なら積の係数の行列は全ての $`w`$ を張る。

[紙上証明済み・査読通過] $`X_i=(w_{i\alpha\beta})_{\alpha,\beta}`$ と置くと、$`A(X)`$ は $`y`$ の列と $`z`$ の行の積になる。
2 から、任意の $`\eta\gt 0`$ に対し $`B(X)^{\oplus l}=UV`$、中間次元 $`r\le(\lambda+\eta)l`$ を取れる。
次数0の $`U_0,V_0`$ に対し出力を $`\operatorname{im}U_0`$ で割る射影を $`\pi`$、入力を $`\ker V_0`$ に制限する包含を $`\iota`$ とする。
失う次元は高々 $`2r`$。次数2の係数を見ると
```math
 \pi(B_i^{\oplus l}\otimes E_{\alpha\beta})\iota
    =P_\alpha A_i^{\oplus r} Q_\beta+R_\beta (A_i^{\mathsf T})^{\oplus r} S_\alpha .
```
実際、$`U`$ の $`y_{u\alpha}`$ の係数を横に、$`V`$ の $`z_{v\beta}`$ の係数を縦に並べて、順をそろえ商と制限を施したものが $`P_\alpha,Q_\beta`$。もう一項は $`y,z`$ を逆にしたものである。

[紙上証明済み・査読通過] 各 $`i`$ で最後の項の中間次元は、表示のままなら $`r\operatorname{rank}A_i`$ 以下、
左辺から右辺の第一項を引けば $`l\operatorname{rank}B_i+r\operatorname{rank}A_i`$ 以下である。
左辺では $`E_{\alpha\beta}`$ を列と行の積に切ると、先に $`\alpha`$、後に $`\beta`$ が出る。
従って添字を逆に読んだ積の消し方を各 $`i`$ で用い、
```math
   2r+\sum_i(l\operatorname{rank}B_i+2r\operatorname{rank}A_i)\le H l
```
の損失で最後の項を全て消せる。$`H`$ は $`\lambda,\eta`$ と係数だけで決められる。

[紙上証明済み・査読通過] 最終的な出力の商の核を $`U'`$、残した入力を $`V'`$ とする。
$`N`$ 個ある出力の座標空間との交わりの次元が $`\dim U'/N`$ 以下の $`\alpha`$ が一つある。
入力では $`V'`$ のその座標への射影像の余次元が $`\operatorname{codim}V'/N`$ 以下の $`\beta`$ が一つある。
$`\alpha`$ の空間から商へ入れる写像の左逆を核の補空間上で取り、$`\beta`$ への射影の右逆を像上で取る。
前者は商全体に延長し、後者は像への射影と合成する。
この両側の写像を上の係数比較に掛けると、$`B_i^{\oplus l}`$ の左右に共通の射影を掛けたものが $`A_i^{\oplus r}`$ を共通の $`P,Q`$ で経由する。
元との差は各 $`i`$ で高々 $`Hl/N`$ の階数である。

[紙上証明済み・査読通過] 各 $`A_i`$ の双対座標関数を全行列に延長すると、高々 $`\min(a,b)`$ 個の $`u^{\mathsf T} A v`$ の和で書ける。
対応する差を階数1の和に分け、それぞれにこの関数を掛ければよい。
すなわち $`xy^{\mathsf T}(u^{\mathsf T} A v)=(xu^{\mathsf T}) A(vy^{\mathsf T})`$ で追加の左右因子が取れる。
増えるコピー数は添字数の $`\min(a,b)Hl/N`$ 倍以下。
$`\eta=\epsilon/2`$、その後 $`N`$ を十分大きく取れば3となる。

[開予想] **T に戻す。** $`R`$ 代数である任意の体 $`k`$ で $`L(E^+)`$ の厳密解を一つ固定する。
その解の各成分の変化を別々の行列変数とし、全残差の一次の変化の直和を $`A`$、$`f^h`$ の一次の変化を $`B`$ とする。
(12) が成り立つ有限恒等式なら、3 が $`\lambda=C\cdot\#L(E^+)`$ で必要である。
実際、解を $`N`$ 重にして各成分に条件2で許した変化を足すと、定数項は消え、二次以上の変化も全て消える。
残差一つずつの反復幅は直和全体の反復幅以下である。従って2が成り立つ。
ここで得た必要条件は同じ $`C`$ で任意の大きさの厳密解を調べられる。
一方、(17) の難しい側は稼働する厳密解が全くない場合であり、その近似を一次変化で網羅できない。
これも T 自体を崩したとは言えない。

[有限計算で支持された予想] **独立検査の範囲。** 二次の可逆行列の全対を $`2,3,4,5,7`$ 元体、法4と二元体の双対数で調べ、§12.1 の拡張を検査した。
特定の拡張を使わない置換では $`6!=720`$ 通りの配置を比較し、選んだ配置で $`n=98304`$ まで調べた。
先行する交換子を $`0,2,4,6`$ 個認めた検査、§12.1 の法で2項と3項の和の衝突を $`L=96`$ まで12種類で試した。
片逆と $`h`$ では法 $`2,3,4`$ の二次の三つ組全てを、出力階数2以下による打切り込みで検査。
§12.2 の三角形の環では $`n=1,\ldots,5`$ の次数1の積の表を使い、対角二個では幅1にできないことを数えた。
$`n=1`$ の場合の三角行列は一つの対角だけである。§12.3 の全サイズの主張には紙上の議論を使った。

[紙上証明済み・査読通過] **鋭い差。** 上三角の一次式行列で対角には同じ $`X`$、上には独立な文字を置いて $`A`$ とし、$`B`$ は対角だけを残す。
体の全サイズでは $`\lambda=1`$ でよい。$`X`$ の階数を与える小行列式を各対角から同時に選べるためである。
全可換環での最良の $`\lambda`$ はちょうど対角の個数 $`n`$。一つの対角を $`n`$ 回取り出せば十分で、命題19で必要になる。
補題20により、係数だけで比較する3でも必要な比は $`n`$ である。

[紙上証明済み・査読通過] これを §7 の式自体に代入するには、単位の分割 $`e_1,\ldots,e_n`$（直交する冪等元）と文字 $`X`$、
$`e_iXe_j=0\ (i\gt j)`$ と $`X=0`$ を $`E`$ に、$`f=\sum_i e_i X e_i`$ を観測に取る。
追加なしで、$`h=I`$、$`e_i`$ を座標射影にして命題19の $`X=A`$ を使えば、(12) の倍率が少なくとも $`n`$ 必要である。
上界 $`n`$ は任意代入で直接取れる。体で分割と三角条件を**正しく**与えたときは倍率1でよい。
この例は追加の操作に対する下界ではない。零因子のある環を体と同じ倍率で扱う失敗を具体化する。

[反証済み no-go] **別の小さい試験。** $`VU=I,\ UT=T^2U,\ T^2Z=ZT^2`$ とし、$`f=TZ-ZT`$ とする。
有限環では $`U`$ は可逆で、その位数 $`d`$ から $`T=T^{2^d}`$ なので $`f`$ は有限恒等式である。
ところが奇数 $`n\ge3`$ で $`T`$ を巡回、$`U`$ を添字の2倍、$`V`$ はその逆、$`Z`$ を添字の偶奇を並べた対角に取ると、
最後の式だけが幅2で破れ、$`f`$ の幅は $`n-1`$。差は符号つき部分置換なので反復しても同じ比である。
この三式をそのまま使う案は破れるが、この $`f`$ だけなら $`f=0`$ を追加できる。
これを全観測を先取りする有限の式にできるかは別の問いである。

[有限計算で支持された予想] この小さい試験は $`n=262145`$ まで、厳密な二次の行列は法 $`2,3,4,6`$、四元体と二元体の双対数で検算した。

<a id="comparisons"></a>
## 13　既知の下界・安定性との比較と横断確認

[開予想] **どの問いが残っていたか。** [n1035 結び1][n35] は、(92) の否定には全件数の任意の代入で正の誤差率を保つ帰着が必要だとする。
同 §39.6 の (292) では積を全称量化する。T は観測をまだ知らない段階で式を有限個に決め、
違反の大きさと観測の差を**同じ実装の上**で比べる。有限表示の環、元の全ての有限実現の保存、
反復した自由な幅、倍率まで有効な評価の組合せが焦点である。
特定の語での誤差が零に近づくことだけからは、§9 の $`1/r`$ という差を導けない。

[開予想] **比較した公開資料。** [同ノート結び2][n35] で挙がる資料を含む。リンクは照合した版を示す。
公開草稿の主張をここで証明の前提にはしない。

* [SauersML による整理](https://github.com/SauersML/group-approximation/blob/8e2f9299d4cb989ef73d9c5829b2a20864b80dc0/research/atlas-rank-stability-literature-fence.md) で確認した Bauer–Blachar–Greenfeld の定理5.1は有限次元代数の体上の階数安定性を扱う。
  [同じ資料群の ARC1](https://github.com/SauersML/group-approximation/blob/8e2f9299d4cb989ef73d9c5829b2a20864b80dc0/research/atlas-augmented-rank-zero-set-compactness.md) は特定の拡張で、階数の超積から有限の零点に戻れるかを問う。
  T は近似実現を近くの厳密解に直すことを要求しない。厳密解を保つ拡張を全ての入力から作ることと、(12) の倍率に要請がある。
  [ねじれ群の近似表現に関する例](https://github.com/SauersML/group-approximation/blob/8e2f9299d4cb989ef73d9c5829b2a20864b80dc0/research/torsion-groups-with-many-almost-representations.md) のように安定性が崩れても、有限恒等式への費用比較が崩れると直ちには言えない。
* [固定体の almost multilinear 表現](https://github.com/SauersML/group-approximation/blob/8e2f9299d4cb989ef73d9c5829b2a20864b80dc0/research/almost-multilinear-undecidable-over-each-fixed-field.md) は、任意精度で小さくできる側が列挙できない問題を扱う。
  T からは正の差が残る側で停止する一様な手続も否定される（§9.3）。
  [インデックス符号化の草稿](https://github.com/anadim/information-theory/blob/afdd40a1ec3bff310383716546e023a02926839b/multi-user-channels/index-coding/manuscript/PAPER-INDEX-CODING.md) §8.4 と付録 C では追加の階数距離の仮説や共有する符号付き置換基底が問題になる。
  (18) で置換を使うのは達成側だけである。下界側には基底、可逆性、べき零性を仮定しない。
* [Franks の情報不等式](https://github.com/brofranks/math/blob/60d18c5040332b96426e50fb0cd4d47bd8f75ecf/information-inequalities/paper/main.tex) の導入と結論を照合した。
  非停止時に初期部分のエントロピーを違反の計算可能な倍数で抑える構成は (12) に近い。
  同稿は停止まで $`T_0`$ 段なら規格化した違反が高々 $`16^{-T_0}`$ となることも明記する。
  §9.2 では有限の実現がいくら大きくても、拡張後の**全体**で $`h=I`$ としてよい。
  第一組が全体のごく一部でも、その大きさが率の差を決めることはない。ここで (16) を拡張**前**に課すことが効く。
* [Chen の線形像 §7](https://github.com/Crykkkk/math/blob/d0d7f7acbf58742e48ebfdee7392eb766ed69e6f/preprints/universal-images/source/main.tex#L782-L799) では、関数従属性と独立性の違反に対する費用の和を $`p_\Sigma`$ とし、全ての有限な同時分布で $`H(Y)\le c\,p_\Sigma`$ となる最小の倍率を調べる。
  エントロピーベクトルの集合の閉包全体で、違反が零なら $`H(Y)=0`$ という約束の下でも、有限の倍率の存在判定は $`\Sigma^0_2`$ 完全である。
  最小の倍率を1か2に限っても、どちらであるかの判別は決定不能である。
  同じ構成で、どの体上の線形階数でも同じ値を得る。
  [Dugongue の階数錐の切断 §7](https://github.com/Dugongue/MathProofs/blob/2a1e5a5ff0a33bd616278199f1dfa36f52ed8fb6/UniversalRank/RankCone.md?plain=1#L146-L177) でも、指定した面の外まで評価する。
  構成した式 $`g`$ と違反の和 $`\delta`$ について、次元を正規化した断面全体で $`g\ge -L\delta`$ となる整数 $`L`$ をプログラムから計算する。斉次化すれば錐全体で成り立つ。
  違反を許したまま費用と比較する点は (12)、(15) と共通する。
  T が求めるのは、積が有限種類の既存の実現を全て保つ拡張を観測より先に一度だけ作り、その後どの観測を選んでも必ず停止して倍率を計算することである。
  有限恒等式ならその倍率が §7 の任意の可換代数と全件数で通用すればよく、最小値は要らない。
  T を仮定した §9.3 の整数と固定有限体の例では、(18) を件数ごとに最小化したとき、一件あたりの費用の極限が $`0`$ と $`1/r`$ に分かれる。
  [Ryan の標数零での階数環](https://github.com/jackryan225/rank-rings-char0/blob/845af47a6d98402753f65458f676b2a1c4781975/README.md) の標数零の体上の超積への写像の障害も、全正標数と混合標数での (12) の成否を決めない。

[開予想] **算術側。** [n1036 §15.13][n36] の構成は指定した非零のモノイドを実現する。
§2 では、指定した件数だけに逆問題の難しさが残る。§9 ではさらに、局所の最適費用と任意長の冒頭の費用列を保って、
極限値自体の正の差と、最小生成系の型の違いを一緒に作る。
§10 の反可換な行列の使用は直交デザインの方法である。
ここで使うのは、任意の整数の非可換多項式リストで、共通の二行列を用いた符号と組数の比較である。

[開予想] Slobodskoi の定理には [n1035 §39.6][n35] の形、整数零点の決定不能性には標準の DPRM 定理を使う。
これらの原論文、引用資料の全ての証明や形式検証の再点検はしていない。
行列の安定性・表現の拡大・代数の近似可能性の全ての先行研究や、直交デザインの最良の定数までを網羅していない。
新規性の判断はこの比較範囲に限る。

### 13.1　他の GOAL と何が共通か

[開予想] **[G-148](../goals/G-148-aat-law-identification-privacy-and-abstraction-synthesis.md) の I1 / B18 と最小横断。**
$`f`$ が有限恒等式なら、(12) により、(15) の要求を肩代わりして節約できる反復幅の和は
$`C(\sum_i m_i)\sum_{e\in L(E^+)}s_D(e)`$ 以下である。
$`M`$ は違反の幅一単位に支払う価格で、$`C\sum_i m_i`$ を上回る。
[n1033 §8 の (II)](../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md) の価格のように、
観測を有限変数の準同型対数濃度で近似する仮定は置かない。
単一の場所の修正で足りるかだけなら、$`X`$ の一箇所を変更して $`X-Y`$ を消せる。
命題9では変更箇所数は同じ1でも、切った一辺を忘れたときの出力の幅は $`1,\ldots,n`$ と変わる。
従って $`\tau(\mathcal H_o)`$ を小さくする抽象化を選んでも、違反の伝わり方とその価格の評価が別に要る。
(12) は抽象化の選択そのものを解かない。

[開予想] **[G-146 の試験の幅](G-146-aat-degenerate-separation-and-finite-word-bounds.md)。**
$`b`$ を固定すれば §5.1 の有限商への下降は、行列の全成分を並べた整数普遍環での試験である。
$`p^2=d^2=0`$ の下の $`pd`$ は体上で見えず、法 $`p^2`$ の双対数なら残る。$`p=2`$ の場合、§5.2 でその反復幅は $`1/2`$ である。
一方、非零を検出する試験の幅が分かっても、同じ $`pd`$ の何個を一つの出力に通せるかは直ちに出ない。
命題19と補題20も次数2での違いを示す。幅を固定した全試験で消える式を求める G-146 の (96) と、全件数での価格を区別する。

[開予想] **[G-144 の B1 と (16.3)](G-144-aat-change-containment-and-structural-decoupling.md#gamma)。**
定理10の長い積は、$`B`$ と $`L`$ をどの位置に置くかで零にも全階数にもなる。違反した一列の位置と、その後の変更の順番が必要である。
(16.3) の係数が得られるまでの半径を固定することと、共用可能な稼働部分が現れるまでの件数を固定することは異なる。
§11 では後者だけを動かした。位置付き極小矛盾の分類や、空間的な半径への下界としては数えない。

<a id="review4"></a>
## 14　第4回の査読記録（終了判定は撤回）

[開予想] **判定対象。** 中心は T、部分結果は §6 の費用保存、§7.1–7.2、§9.1、§9.4 の (19)、§10、§12 の各命題である。
§§8–9 と §11 では、T を仮定した推論の正否と、無条件の主張の範囲をそれぞれ検査した。
反証担当とは別に、構築時の履歴を引き継がない3者が個別に判定した。

| 査読 | 中心予想 T | 部分結果 |
| --- | --- | --- |
| 厳密性・反証・証明の壁 | No major findings。観測より先の拡張、全域で計算可能な倍率、(16) の順序と (17) を確認。強化二つの反証と三角化の失敗を区別 | No major findings。補題5の特殊化、(14) の分類、(19) の復号、定理18の整数への移行、補題20の次元損失を確認 |
| 新規性・一般性・波及 | No major findings。A では全代入への正の下界、C では追加の Law を付けない観測表で全件数の費用差が残る。B は未達 | No major findings。整数での費用保存、連続する二つの大きさでの同時復号、旧操作の限界。直交デザイン自体の初出は主張しない |
| 工学 | No major findings。独立な原票、共用と分岐、設定を含む最悪通信量で二つの採用判断に (17) が必要 | No major findings。整数の格納方式、原票の出力数、端数処理、記憶と実行の上限を検査 |

[紙上証明済み・査読通過] 指摘を受け、補題5では検査を一式減らし、二次の商から多項式環と形式級数環にも戻した。
定理10の指数は合成数でもよい。二文字への移行の引用箇所を追記した。
P の反証の射程と、2ビットを係数に限ることを明記した。
査読の独立性は各担当が別に検討したことを指す。別モデルの追試や外部の査読は含まない。

[開予想] **第4回で残った一問。** 上の査読に基づく認定は別モデルの指摘を受けて撤回した。 H1 の場所ごとに選ぶ形は第1回、旧操作に有限個の式を足す説明は第2回、各組を旧操作の積で保つ S は第3回で退けた。
今回の P は反復による整数の射影の回復に、U は長い観測での一様な倍率に失敗した。
T はその両方を避けるが、全ての系での拡張と有効な倍率を構成する問題が残る。
残る最初の難所は、§9.2 の有限表示から、正の件数の厳密解がない側でも (17) まで要求した有限の式を作ることである。
これに失敗すれば、全恒等式を同時に扱う T の反証にもなる。特定の作り方の失敗と全ての作り方の排除は区別する。

## 第1〜3回と補題5の証明

<details>
<summary>第1回　同じ局所値を返す三組、整数観測表の逆問題と係数幅（§§1–2）</summary>

<a id="examples"></a>
## 1　同じ観測から分かれる三つの量

[開予想] **第1サイクルの問い。** Atom の値を同時に処理する $`b`$ 件の間の写像 $`X_i\in M_b(D)`$ とする。
Law の残差 $`\mathcal P=(P_j)`$ は定数を単位行列倍と読む非可換多項式の有限個の長方形行列である。
係数は零環でない可換環 $`D`$ に取る。変更はこれらの写像の置換、観測は指定された評価、抽象化は環準同型による係数の変更とする。
同じ文字は全ての式で共用する。別の本数で試すときは選び直せる。
$`\iota_D(M)`$ は $`M=GH`$ と書くときの中間の自由加群の最小階数とし、零行列の幅は零とする。

$`\displaystyle r_D(b)=\min_X\sum_j\iota_D(P_j(X)),\qquad q_D=\inf_{b\ge1} r_D(b)/b,\qquad S_D=\{0\}\cup\{b\ge1:r_D(b)=bq_D\}.`$

[反証済み no-go] 直和で劣加法性が成り立ち、率の下限は極限、$`S_D`$ は加法部分モノイドである。
$`q_D=0`$ なら厳密解がある件数は $`S_D`$ の正の部分と一致する。$`q_D\gt 0`$ なら厳密解はない。
一方、局所の試験では場所と商ごとに写像を選び直せる。
この二つの選択を交換してもよいという主張も、率零を有限達成と同一視する主張も、次の例で破れる。

| 舞台と既知の到達点 | 共通に見える値 | 入力ごとの大域的な $`r(b)`$ |
| --- | --- | --- |
| A　[一文字と四方向][n35]。五方向の一様近似は同ノート定理363・367の先 | 二元体で $`F=X^2+X+1`$ と $`F(X)(X^3+X+1)`$ は一件で1、幾何点では0 | 前者は $`b\bmod 2`$、後者は $`\mathbf1_{b=1}`$。率は共に0 |
| B　[原点の全次数と場所選択][n35] §5.2、定理246 | $`\mathbb F_2[t]_{(t)}`$ で $`X^2+X+t`$ と $`tX^2+X+1`$ は全ての原点ジェットで一件から0 | 前者は $`b\bmod 2`$、後者は $`b`$ |
| C　[非零モノイドの実現][n36] §15.13。逆向きは §2 で扱う | $`P=(2X-1)(3X-1)`$ と $`P(X)(X^2+1)`$ は $`\mathbb Q,\mathbb R`$、全 $`\mathbb Z_p`$、全有限商で一件から0。整数の一件では1 | 整数では前者が $`b`$、後者が $`b\bmod 2`$。前者の最適件数は全件数で、厳密解はない |

[反証済み no-go] [検算前の予測表](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626#issuecomment-8225933926) の H1 の直接的な形は B と C で破れる。
A の二式は次数2と3の既約因子の使い分けである。B では二式とも $`z^2+z=t`$ に帰着する（後者では $`z=tX`$）。
無限遠での極の位数から有理解はない。前者のモニックな式にはコンパニオン行列がある。
後者のモニック化では $`1/t`$ が現れ、局所環上の行列の特性多項式を割れない。実際、モニックな因子の係数は根の整性と整閉性から環に入る。
それでも原点では導関数が1で根が持ち上がる。C では $`p=2`$ なら $`1/3`$、他では $`1/2`$ を使える。中国剰余定理で合成数にも移る。
整数行列 $`X`$ では $`\det(aX-I)\equiv(-1)^b\bmod a`$ が $`a=2,3`$ で成り立つ。

[反証済み no-go] 三例を同時に計算するには、単項イデアル整域 $`D`$ の分数体 $`K`$ で非零多項式 $`f`$ について $`\ker f(X)`$ を取る。
内的階数は Smith 標準形により $`K`$ 上の階数である。核は $`X`$ で安定で、その次元は
$`f`$ のうちモニック化して $`D`$ に入る $`K`$ 上の既約因子の次数の和（重複可）になる。
逆にはコンパニオン行列を並べ、余りには零を置ける。この和のうち $`b`$ 以下で最大のものを $`b`$ から引けばよい。
これは [n1036 (15.15)][n36] の整性を含む形である。

[反証済み no-go] **最小性。** 一件の線形連立なら整数では Smith 標準形、原点では離散付値環での同じ分解により、全商で解ければ元の環で解ける。
整数の一変数一式の二次で、実数・全素数冪で解けるが整数根がないとする。
有限分岐木の無限路から全 $`\mathbb Z_p`$ に根がある。判別式は非負で、非零なら全素数で付値が偶数だから平方である。
二つの有理根の既約分母は共に2以上で互いに素。原始多項式の積を考えると先頭係数の絶対値は6以上であり、$`P`$ はこの最小値を取る。

[反証済み no-go] **別の二次式。** H2 のうち「率零なら共通の有限次元解が要る」は整数の $`[D_1,T]-I`$ で破れる。
$`1,t,\ldots,t^{b-1}`$ 上で微分と切断した $`t`$ 倍を取ると残差は $`-b E_{bb}`$ である。跡から零にはならず $`r(b)=1`$、$`q=0`$、$`S=\{0\}`$。
標数 $`p`$ では $`p\mid b`$ のときに限って厳密解がある。整数の一文字一式では上の核の議論からこの現象は起きない。
二文字・二次、正の欠損1がそれぞれ最小である。
実際、整数上で残差の成分数を $`s\gt 0`$ とすれば、全成分の共通核の余次元は $`s r(b)`$ 以下（最小の代入で取る）。
率零ならある $`b`$ でこの核は非零である。一文字なら核は不変で、整数格子との交わりへの制限が厳密解になる。
一次式の連立なら共通核の原始ベクトル $`v`$ と $`u v=1`$ となる整数行 $`u`$ を取り、各 $`uX_i v`$ が一件の厳密解になる。H3 の一般の近似不能性はこの例からは出ない。

[紙上証明済み・査読通過] **残る差。** 一つの代入に共通する単純な部分商を全件数で追跡すればよいだろうか。
単項イデアル整域では、各代入を $`K`$ 上の組成列に沿って分けられる。
各段の部分空間と $`D^b`$ の交わりは飽和し、連続する商は有限自由である。
長方形行列でも、上三角の各対角ブロックの階数の和は全階数以下である（各ブロックの非零小行列式を合わせる）。
逆に直和が使えるので、整な不変格子を持つ $`K`$ 上の単純な組ごとに
「次元と残差階数和」を一組ずつ残すと、和の第一成分を $`b`$ に固定した第二成分の最小が $`r(b)`$ である。
この記録では各 $`X_i`$ が同じ格子を保つ必要がある。また次元をどこまで見ればよいかはまだ分からない。

<a id="integer"></a>
## 2　一つの件数を除いて全て分かっても、最小の最適バッチ件数を決められない

[反証済み no-go] **命題 1（整数観測表の逆問題）。** 任意の $`m\ge1`$ を固定する。
$`J_D=D[u_1,\ldots,u_e]/(u)^3`$ とし、操作一つ、全ての語で同一の整数係数斉次二次式行列 $`Y`$ を返す。
$`J_D`$ 上の線形状態実現の範囲で、更新・入出力を自由に選べる。[n1036 (15.11)][n36] の最小状態数 $`d`$ で次が全て与えられても、
$`S_d(J_{\mathbb Z},Y)`$ の最小生成系を一様に求める手続は存在しない。

* 既知の整数 $`c`$ が整数上の極限費用である。
  $`\mathbb Q,\mathbb R,\mathbb Z_p,\mathbb Q_p`$ と零環でない任意の正標数可換環に係数を移すと一件で $`c`$ を達成する。
* 整数の達成集合は次のどちらかである。$`m`$ より大きい全ての件数に対する達成方法も既知とする。

$`\displaystyle T_m=\{0\}\cup\{b:b\ge m\},\qquad T_{m+1}=\{0\}\cup\{b:b\ge m+1\}.`$

[反証済み no-go] この約束で $`m`$ 件での達成は半決定可能で、停止問題と同じ多対一帰着の次数を持つ。
達成時だけを保証しても、幅 $`cm`$ の実現に必要な整数係数のビット幅には入力から常に計算できる上限がない。
ここで幅の判定は正準単項式基底に展開した入出力・更新の全係数について、
絶対値 $`\le 2^{h-1}-1`$ とする最小の $`h\ge1`$ で行う。実行中の値域は別である。

### 2.1　厳密なサイズを決める

[反証済み no-go] **証明。** 任意の整数多項式 $`f`$ から、次の有限個の単位的 $`\mathbb Z`$ 代数の直積を作る。
$`F`$ は各単項式の順を固定した $`f`$ の持ち上げである。$`L`$ を $`\mathbb Z\langle x_1,\ldots,x_s\rangle/(F)`$ とする。

$`\displaystyle \mathbb Z[1/2]\ \times\ \mathbb Z[1/3]\ \times\ M_m(L)\ \times\ \prod_{j=m+1}^{2m+1} M_j(\mathbb Z). \qquad(1)`$

[反証済み no-go] これは有限の行列方程式で提示できる。
互いに直交し和が単位の冪等元で成分を分け、各成分内でだけその生成元を使う。
局所化には $`aX=e`$、行列環には行列単位の積と対角和を課す。
$`M_m(L)`$ の $`11`$ 成分にだけ $`x_i`$ を入れ、定数項は $`E_{11}`$ 倍とする。
積と和の途中値を文字にすれば連立は二次以下で足りる。

[反証済み no-go] $`\mathbb Z^b`$ への表現は冪等元の像の直和に分かれ、各像は自由である。
局所化の二成分は、2 または 3 の乗算が正階数自由加群で可逆になれないので使えない。
行列単位の像は対角の各部分を同型にする。従って最後の積からはちょうど $`T_{m+1}`$ が得られる。
$`m+1`$ から $`2m+1`$ の後は $`m+1`$ を引く帰納法でよい。
残る成分は正なら $`m`$ の倍数で、ちょうど $`m`$ のとき $`11`$ 成分は階数1だから $`f=0`$ の整数解が必要十分。
それ以外の正の倍数は既に $`T_{m+1}`$ に入る。各局所では最初の二成分から一件の解を選べ、合成標数では中国剰余定理で合わせられる。
こうして、任意の大きさの行列解を整数のスカラー解へ戻すという仮定を使わず、指定した件数だけを分離できる。

### 2.2　整数係数から自由な二次の観測表へ

[反証済み no-go] **係数の確認。** [n1034 (75)][n34] の記載範囲は体と一変数 Laurent 環の局所化である。
ここでは同じ構成の等号達成部分を使うため、整数での下降を示す。
一般に、有限個の整数係数の非可換スカラー式 $`E`$ から、斉次二次の表 $`Y`$ と $`c`$ を作り、全 $`b`$ について

$`\displaystyle \iota_{J_{\mathbb Z}}(Y^{\oplus b})\ge cb,\qquad \iota_{J_{\mathbb Z}}(Y^{\oplus b})=cb \iff E\text{ に } b\text{ 次の整数解がある} \qquad(2)`$

とできる。以下では出力用射影を使わず、[n1034 §§14.13–14.14][n34] の記号を簡略化する。

[反証済み no-go] **線形な要求。** 一変数に一つと、各単項式の各出現に一つずつ、入出力の枠を置く。定数項にも恒等写像の枠を置く。
一件分で $`p`$ 枠、$`V=\mathbb Z^{2p}`$ とする。各要求は、外部入力 $`x`$ に対して $`F_\lambda x+K_\lambda`$ に入るベクトルを記録部分加群 $`W'\subset V^{\oplus b}`$ から選ぶこと。$`F_\lambda`$ と $`K_\lambda`$ は一件分の固定した写像と部分加群を $`b`$ 回繰り返して使う。
各要求で使わない枠は零にする。

1. 各枠単独で $`(x,*)`$ を求める。恒等の枠だけは $`(x,x)`$ を求める。
2. 同じ文字の基準と出現の二枠で同じ入力 $`x`$、同じ出力を求める。
3. 一式の各単項式で最初に作用する枠の入力を $`x`$ にし、直前の出力を次の入力にする。最後の出力の係数つき和が零になることを求める。

[反証済み no-go] 3 では全出力を零にして特解が取れる。各式に $`+I-I`$ を別の恒等二枠として加えておけば、最後の一座標を係数1で解ける。
従って全ての係数変更で同じ特解と同次部分の基底を使える。
1 の要求を全て満たすと各枠にグラフを置ける。それらの直和は周囲で分裂する階数 $`pb`$ の部分加群である。
$`W'`$ が階数 $`pb`$ ならこの直和と一致する。商が自由加群の部分加群で階数零だからである。
そのとき 2 と 3 はちょうど $`E`$ を課す。

[反証済み no-go] **二次式にする。** 要求数を $`a\ge1`$、$`M=12a`$ とする。各要求に独立な $`X_i,Y_j`$（$`1\le i,j\le M`$）を取り、
全ての $`(i,j)`$ と各 $`K_\lambda`$ の基底元 $`v`$ に対し、専用の出力座標 $`d_{rs}`$（$`1\le r,s\le9`$）を加える。
$`x_1=X_i,y_1=Y_j`$ とし、残りの $`x_r,y_s`$ はその組専用とする。専用出力の総和を $`J`$ とする。
次の一次式の全一覧を $`\Pi`$、その本数を $`p_0`$、ここまでの変数の総数を $`l`$ とする。

$`\displaystyle Q_r=\sum_s y_s d_{rs}+\mathbf1_{r=1}Y_j v,\qquad P_s=\sum_r x_r d_{rs},\qquad \sum_r x_r Q_r-\sum_s y_s P_s=X_iY_jv .`$

[反証済み no-go] 新しい $`n=4(l+1)`$ 変数 $`z_\alpha`$ を取り、
$`z_\alpha q`$（$`q\in\Pi`$）と各要求の $`X_iY_j F_\lambda e`$（$`e`$ は入力基底）を全て行として並べたものが $`Y`$ である。
$`c=p_0+p`$ とする。解があればグラフの直和の基底と $`\Pi`$ で全行を生成できる。これは任意の係数環で有効な上界である。

[反証済み no-go] **逆向きの見積り。** $`D=\mathbb Z`$ または体で $`Y^{\oplus b}=AC`$、中間幅 $`r`$ とする。
$`W`$ を $`C`$ の定数部の行空間の飽和（分数体で張って元の自由加群と交わす）、$`W'`$ をその $`V^{\oplus b}`$ への射影とする。
$`w,w_0`$ を順にその階数、$`w_*`$ を $`W'`$ の各剰余体での像の次元の最小、$`h`$ を $`A`$ の定数部の階数とする。
$`\delta`$ は各要求で $`V^{\oplus b}/(W'+K_\lambda)`$ に残る $`F_\lambda`$ の像の最少生成元数の和。
このとき

$`\displaystyle w_*\ge pb-\delta,\quad E'=r-p_0b-w_0\ge0,\quad \delta\le (6E'+w_0-w_*)/12. \qquad(3)`$

[反証済み no-go] 最初の式は各単独枠の欠損を使う。$`d`$ 元生成の像への入力写像を自由加群 $`D^d`$ に持ち上げると、
核は余次元 $`d`$ 以下の直和因子を含む。その上で要求を線形に解いたグラフは剰余体でも次元を保つ。
残り二式は [n1034 (80)–(83)][n34] の評価であり、ここで使う環と二次打切りについて要点を示す。

* $`\bar V=(V\oplus J)^{\oplus b}/W`$ は自由である。$`C_0`$ の左核を $`C_1`$ に掛けて $`\bar V`$ に写した一次式の加群 $`T`$ は階数 $`\le c'=r-w-h`$。
  実際 $`A_0C_0=0,\ A_0C_1=-A_1C_0`$ である。$`A_0`$ の左核上では $`A_1C_0=0`$ になるから、
  $`W`$ で割った後の観測行は一次式と $`T`$ の積および追加の $`h`$ 行で生成できる。ここまで定数・一次・二次の係数だけを使った。
* $`\Pi`$ の像 $`P'`$ の階数を $`p'`$、剰余での像の最小次元を $`p_*`$ とする。専用の8個の $`y_s`$ を読むと
  $`Q`$ の関係の係数を $`W`$ の純粋な $`J`$ 部分に8通り、互いに異なる座標で単射に写せる。$`P`$ 側も同様だから、
  $`p'\ge p_0b-(w-w_0)/4,\ p_*\ge p_0b-(w-w_*)/4`$。飽和により $`W`$ はどの剰余でも次元 $`w`$ を保つ。
* $`T`$ を旧変数と $`z`$ に射影して $`T_X,T_Z`$ とし $`q=\operatorname{rank}T_Z`$ とする。
  $`z_\alpha\Pi`$ の $`np'`$ 次元を作るとき、$`z`$ 同士の積の消去に少なくとも $`(n+1)q/2`$ 次元を使う。
  同じ出力で $`d`$ 個の異なる先頭変数に各 $`z_\alpha`$ を掛けると $`nd-\binom d2`$ 個の異なる先頭項が出るためである。
  従って $`np'\le nc'+lq-(n+1)q/2+h`$ で、$`E'\ge 3(w-w_0)/4+(1-1/n)h+q/4`$。
* $`I=P'\cap T_X`$ とする。混合項を $`z T_X`$ で割ると $`(P'/I)^{\oplus n}`$ は $`lq+h`$ 元で生成できる加群に入る。
  単項イデアル整域では部分加群の最少生成元数は増えず、同じ有限生成加群の $`n`$ 重直和では $`n`$ 倍になる（Smith 標準形）。
  実際 $`\mu(N)=\max_{\mathfrak m}\dim_{D/\mathfrak m}(N/\mathfrak mN)`$ である。よって $`\mu(P'/I)\le(lq+h)/n\le E'`$。各剰余で $`I`$ は周囲に少なくとも $`p_*-E'`$ 次元を残す。
  従って $`u=\mu(T_X/I)\le c'-p_*+E'\le 2E'+(w_0-w_*)/4`$。
* 一要求の $`X_iY_j`$ の係数を $`V^{\oplus b}/(W'+K_\lambda)`$ に写すと $`P'`$ の寄与は消える。$`X_i,Y_j`$ は要求ごとに異なり、同じ要求の $`v`$ は $`K_\lambda`$ に入るからである。
  $`M^2`$ 組の要求の像が $`2Mu+h`$ 元生成の加群に入るので $`M^2\delta\le a(2Mu+h)`$。これで (3) を得る。

[反証済み no-go] $`r\le cb`$ なら $`E'\le pb-w_0`$ だから $`E'+w_0-w_*\le\delta`$。
(3) と合わせると $`E'=w_0-w_*=\delta=0`$。従って $`w_0=pb`$、$`r=cb`$ で全要求を満たす。これで (2) が従う。
係数を零環でない任意の環に移したときも、剰余体での下界 $`cb`$ は残る。

[反証済み no-go] **表への帰結。** 空語での入出力の分解が下界になり、同じ分解と恒等更新が上界を達成する。
従って (1) に (2) を使えば、整数でも $`m+1`$ 件で率 $`c`$ が得られ、$`S_d`$ は主張どおりとなる。
$`T_m`$ の最小生成系は $`m,\dots,2m-1`$ である。$`m`$ 件の達成判定ができれば、任意の整数多項式の整数零点の有無が決まり、
Davis–Putnam–Robinson–Matiyasevich の定理に反する。逆に有限個の入出力係数の列挙で達成は半決定できる。
不達成でも停止する手続で達成時のビット幅に上限を与えられればその箱で入出力の候補が尽きる。更新は恒等に取り直せるから同じ矛盾を得る。
これは $`c`$ の近似不能性を意味しない。$`c`$ は初めから与えてある。

[紙上証明済み・査読通過] **既知との差。** A の有限体の二式は [n1036 §15.13 検算3][n36] の再現である。
同節は指定したモノイドから表を作り、同 M8 は欠測のある表に整数解判定を置く。
[n1034 §14.17][n34] では有限体で最終周期を判定できないが、各固定件数は全列挙で決まる。
命題1は全語の値と最終的な全件数での実現を与えたまま、任意の一つの指定件数を未決定にできる。
「最適な件数を一つ出す」なら $`m+1`$ でよい。固定した有限ビット幅での入出力の存在も有限探索できる。

[開予想] **次の問い。** 残すのは共通の整性と、全ての大きい件数が分かっても一点に残る算術的な差である。
退けたのは場所ごとの最適化と、極限で誤差を消せば有限件で達成できるとの説明である。
次に、最適な件数の違いを一件あたり正の幅の差にまで保てるかを調べる。

</details>

<details>
<summary>第2回　可逆な操作だけを扱う候補 G と、式ごとに費用を払う場合の比較（§§3–4）</summary>

<a id="finite"></a>
## 3　有限の実現で一致する変更列を、どこまでの誤差で代用できるか

[開予想] **第2サイクル。** §1 の例では、本数を変えると許される共通の作用も変わった。
逆から、全ての有限実現に共通する等式が、近似実現にどれだけ残るかを測る。
ここでは可逆な操作を扱う。有限表示 $`P=\langle S\mid R\rangle`$ で、有限商の核の共通部分を $`K(P)`$ とする。
零でない有限長加群 $`V`$ 上で各生成元を可逆写像 $`T_s`$ に取り、

$`\displaystyle d(A,B)=\ell(\operatorname{im}(A-B))/\ell(V),\qquad \delta_P(T)=\sum_{r\in R}d(r(T),1)`$

とする。$`\ell`$ は加群の長さである。体なら通常の規格化階数、$`\mathbb Z/p^a`$ 上の自由加群では像の位数の底 $`p`$ の対数を全長で割ったもの。
任意の単位的可換環でこの距離は三角不等式を満たし、可逆写像の左右からの合成で変わらない。
各場所では別の $`T`$ を許す。ある場所での $`\delta`$ と出力の比較には同じ $`T`$ を使う。

[開予想] **予想 G。** $`P`$ から有限表示 $`Q`$ と語で指定した準同型 $`j:P\to Q`$ を一様に構成でき、次を同時に満たせる。

1. $`P`$ のどの有限商への写像も、ある $`Q`$ の有限商内の $`j(P)`$ の像を経由する。
2. $`P,L`$ から常に停止して計算できる整数 $`C\ge1`$ があり、長さ $`L`$ 以下の $`w\in K(P)`$ に対し
   $`d(j(w)(T),1)\le C\delta_Q(T)`$。全ての上記 $`V`$ と代入 $`T`$ に共通である。

[開予想] $`C`$ を求める入力に $`w\in K(P)`$ の確認は含めない。
従って最初に $`Q`$ を作り、その後で何を観測するかを何度でも選べる。$`j`$ の単射性は要求しない。
1 は旧系で区別できるものを新系でも区別できるという条件である。

| [事前の三説](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626#issuecomment-8226188161) | 元の操作・関係 | 旧操作の間の有限個の関係を補う | 新しい操作と関係を入れる |
| --- | --- | --- | --- |
| I　そのまま制御 | 可 | 可 | 可 |
| II　関係だけで制御 | 不可もある | 必ず可 | 可 |
| III　予想 G の方法が必要になる | 不可もある | なお不可もある | 必ず可と予想 |
| 以下の一族での判別 | 不可 | 不可 | 可 |

### 3.1　いくつ関係を加えても残るずれ

[反証済み no-go] **命題 2。** $`P=\langle x,u\mid ux^2u^{-1}=x^3\rangle`$ とする。
$`K(P)`$ の任意の有限個の語を関係に加えても、残るある語 $`w\in K(P)`$ について、
全関係の違反階数の和を有界に保ちつつ、$`w`$ の恒等からの差の階数を $`n-O(1)`$ にできる。
ここで $`n=6m`$ は増やす本数。整数の置換行列だけで全ての体と全ての $`\mathbb Z/p^h`$ に同時に通用する。

[反証済み no-go] **どの語が残るか。** $`x_i=u^ixu^{-i}`$ とする。有限群では $`x`$ の位数が 6 と互いに素になる。
従って $`u`$ は巡回部分群上で $`3/2`$ 倍として働き、$`[x,x_i]\in K(P)`$。
一般の語は $`x_i`$ の冪の積と末尾の $`u^h`$ に書け、$`K(P)`$ に入る必要十分条件は

$`\displaystyle h=0,\qquad \sum_i e_i(3/2)^i=0, \qquad(4)`$

ただし $`e_i`$ は $`x_i`$ の指数の和である。必要性は $`u`$ の任意の有限巡回像と、6 と互いに素な任意の大きな法の巡回群に
$`3/2`$ 倍が作用する有限半直積で分かる。十分性は任意の有限像で同じ計算ができることによる。

[反証済み no-go] $`x\mapsto x^{2^d}, u\mapsto u`$ は $`P`$ の自己準同型 $`\theta_d`$ を定める。
指定された各語で添字の最大と最小の差以上に $`d`$ を取る。最小添字を $`i_0`$ とすれば
$`\theta_d(x_i)=x_{i_0}^{\,3^{i-i_0}2^{d-i+i_0}}`$ である。
従って指定した全ての語は (4) から $`\theta_d`$ で実際に単位元になる。
一方

$`\displaystyle \theta_d([x,x_{d+1}])=[x^{2^d},(uxu^{-1})^{3^d}].`$

$`y=uxu^{-1}`$ とおくと $`x^3=y^2`$ は $`x,y`$ と可換である。
$`2^d\equiv\pm1\bmod3`$、$`3^d\equiv1\bmod2`$ なので、右辺は $`[x,y]`$ またはその逆の共役になる。
群の中で等しい二語の距離は元の関係の違反の定数倍以下である。
実際、差の語は関係と逆関係の共役の有限積であり、積の長さを使える。
よって次の $`x,u`$ に $`\theta_d`$ を代入すれば主張を得る。定数は追加した語に依存してよい。

[反証済み no-go] **基になる置換。** $`0,\ldots,n-1`$ で $`T`$ を一つ進める巡回、$`r=2,3`$ に対し

$`\displaystyle D_r(i)=r(i\bmod(n/r))+\lfloor i/(n/r)\rfloor`$

とする。$`S`$ は 3 の倍数だけを $`+3\bmod n`$ で動かし、他は固定する。
$`A=D_2,\ B=S D_3,\ X=T,\ U=BA^{-1}`$ と取る。積は右から作用させる。
$`D_r T`$ と $`T^r D_r`$ が違うのは $`r`$ 列それぞれの末端だけ。$`S`$ は $`T^3`$ と可換である。
従って $`UX^2`$ と $`X^3U`$ の違反は高々5列である。

[反証済み no-go] **ずれの下界。** $`U_0=D_3D_2^{-1}`$ とする。
$`D_r`$ は最後の点を固定し、残りでは $`n-1`$ を法とする $`r`$ 倍である。
$`T`$ を最後の点を除く巡回とその点の恒等の直和に替えると二列だけ変わる。
従って $`Y_0=U_0 T U_0^{-1}`$ は定数個の例外を除き、前半で $`3m+1`$、後半で $`-3m+2`$ の平行移動となる。
実際 $`2(3m+1)\equiv3\bmod(n-1)`$ である。自然な列順ではこの二つの移動の切替えでしか $`T`$ と食い違わない。

[反証済み no-go] $`Y=UXU^{-1}=S Y_0 S^{-1}`$ は、両半区間の端から定数だけ離れたところで、
元の移動量 $`c`$ に対して $`s=i\bmod3`$ に応じた $`e_s=3(\mathbf1_{s+c\equiv0\bmod3}-\mathbf1_{s=0})`$ を余分に進む。
各半区間で三つの $`e_s`$ は $`-3,0,3`$ の並べ替えである。
従って $`(XY)^{-1}YX`$ はその内部で $`e_{s+1}-e_s`$ だけ進む（添字は法3）。
実際、$`i+e_{s+1}-e_s`$ は同じ剰余類にあり、$`XY`$ に入れると $`YX(i)`$ になる。
これは各半区間・各剰余類で一定の零でない移動である。内部だけで閉じる巡回はない。
半区間の端付近の例外は定数個なので巡回数も有界になる。
長さ $`j`$ の巡回と恒等の差の Smith 標準形は単位 $`j-1`$ 個と零一つであり、
従って差の階数は $`n-O(1)`$。任意の零でない有限長加群を $`n`$ 個並べた場合にも同じ比を得る。

[有限計算で支持された予想] **予測と違った点。** 最初の昇順の詰め直しでは $`D_2,D_3`$ が可換になった。
[変更した入力](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626#issuecomment-8226207076) では一列の開始位置だけを一つずらした。
$`n=14400`$ で元の違反階数は共に3、最初の交換子の差は2と14398。
追加の距離 $`d=3`$ で旧検査の最大は56、次の差は14396。3倍と5倍では $`n=36000,d=3`$ で214と24110になった。
全 $`n`$ で差が厳密に $`n-2`$ という主張には使わない。

### 3.2　別の二通りの反証と最小性

[有限計算で支持された予想] **反証担当の独立検算。** $`[y,x]=yxy^{-1}x^{-1}`$ とし、(4) と Britton 簡約を別々に計算した。
自由簡約した長さ1から7に (4) を満たして $`P`$ で非自明な語はなく、8では16語。従って $`[x_1,x]`$ は最短の一つである。
$`\mathbb F_2`$ では次元2、元の違反階数1で既に出力差2。次元1では交換子は消える。
$`n=6k+2`$ の置換 $`A=D_2,\,B(i)=3i\bmod n`$ では、$`k=1,2,7,31,127,511,2047`$ で違反が1、出力差が $`4k+2`$。
添字幅0から6の追加検査の後にも次の語で差を検出した。

[反証済み no-go] **最大の増幅。** 任意の偶数 $`n=2m\ge2`$ で一つの違反の階数を1、出力差を $`n`$ にできる。
$`\mathbb Q(t)`$ で $`X`$ の対角を $`r_i,-r_i+t`$ の対とする。$`r_i=m+3+i`$、$`0\le i\lt m`$ とし、対角を順に $`\lambda_i`$ と書く。
$`U_{ij}=1/(\lambda_i^3-\lambda_j^2)`$ は可逆で、$`X^3U-UX^2`$ は全成分が1である。

[反証済み no-go] $`U`$ の各対の第二列を「第二列から第一列を引き $`t`$ で割った列」に替えたものを $`V`$ とする。
$`t=0`$ で分母は零にならない。実際 $`(m+3)^3\gt (2m+2)^2`$。
Cauchy の行列式公式で、元の行列式の零点は二乗の各対が一致することからちょうど $`m`$ 重で、$`V(0)`$ は可逆。
$`K=(tUXU^{-1})|_{t=0}`$ はその基底で各対に上右成分 $`-2r_i`$ だけの行列を持つ。
従って核と像は共に $`V(0)`$ の各第一列の張る空間 $`W`$ である。

[反証済み no-go] $`D=X(0)`$ とすると $`W\oplus DW`$ が全体になる。実際、行ごとに $`\prod_i(z^3-r_i^2)`$ を掛ければ
第一列群は $`z^3`$ の次数 $`m-1`$ 以下の基底の $`z=\pm r_i`$ での評価である。
$`DW`$ と合わせると指数 $`3j,3j+1\ (0\le j\lt m)`$。偶奇を分ければそれぞれ $`m`$ 項で、正の異なる $`m`$ 点で消える非零の線形結合は
Descartes の符号則によりない。ゆえに $`DKv=KDv`$ なら $`Kv=0,Dv\in W`$、従って $`v=0`$。
$`DK-KD`$ は可逆であり、$`[UXU^{-1},X]-I`$ の階数は $`n`$ となる。
混合標数での有限個の特殊化については付録で別に測る。

### 3.3　操作の追加が効く理由

[紙上証明済み・査読通過] **命題 3（予想 G の一族）。** $`p,q\ge2`$ は互いに素とし、$`P=\langle x,u\mid ux^pu^{-1}=x^q\rangle`$ とする。
次で予想 G の二条件が成り立つ。

$`\displaystyle Q=\langle x,a,b\mid axa^{-1}=x^p,\quad bxb^{-1}=x^q,\quad ab=ba\rangle, \qquad j(x)=x,\quad j(u)=ba^{-1}. \qquad(5)`$

[紙上証明済み・査読通過] まず任意の有限像で $`x`$ の位数 $`N`$ は $`pq`$ と互いに素である。
$`u`$ の位数と法 $`N`$ での $`p,q`$ の乗法位数の公倍数を $`s`$ とする（$`N=1`$ では $`u`$ の位数だけでよい）。
巡回群 $`C_N`$ に $`C_s^2`$ がそれぞれ $`p,q`$ 倍で作用する半直積を取る。
$`x,ba^{-1}`$ の生成する部分群は $`C_N\rtimes C_s`$ であり、元の有限像へ写せる。従って1を得る。

[紙上証明済み・査読通過] 次に $`w\in K(P)`$ とする。(4) の $`3/2`$ を $`q/p`$ に替えた条件が成り立つ。
$`j(w)`$ の各 $`x`$ の共役は、共役に使う $`a,b`$ の指数の各最小値を原点とすれば、一つの元の非負整数冪で表せる。
実際、最小値を $`h,k`$ として $`a^h b^k x b^{-k}a^{-h}`$ を使うと、指数対 $`(i,j)`$ の共役はその $`p^{i-h}q^{j-k}`$ 乗である。
(4) によりこれらは逆向きの出現も含めて積が単位になる。
長さ $`L`$ 以下の全語について (4) を有理数で検査し、通るものについて (5) の関係の共役積表示を列挙すれば全て見つかる。
その積の長さの最大と1の大きい方で2を満たす。これで全ての有限長加群に対する有効な評価を得る。

[反証済み no-go] **条件を一つ外す。** $`p=2,q=3`$ で操作を増やさなければ命題2。
増やしても $`ab=ba`$ を外せば、同じ $`A,B`$ で二つのべきの違反は有界だが $`[x,uxu^{-1}]`$ の出力差はほぼ全体になる。
有限商の保持を外せば、全操作を単位元にしてしまえば全ての式の差を消せる。
これは例えば $`x`$ の位数5の有限像を失う。全有限商という仮定を観測から外すと、その観測を分ける有限像の正則置換で
$`\delta=0`$ かつ正の出力差を得る。

[反証済み no-go] **この証明で残る壁。** (5) の戦略を全入力で行い、$`K(P)`$ の全てを実際に $`Q`$ で単位元にできるとする。
すると $`w\in K(P)`$ は $`Q`$ での証明の列挙、逆は $`P`$ の有限商の列挙で決まる。
これは [n1035 §39.6][n35] でも用いる Slobodskoi の有限群の普遍理論の決定不能性に反する。普遍文の否定を、等式の連言と不等式の連言の有限選言にする。
一つの連言では等式を関係にして各不等式について別々に有限商を取れれば、直積で同時に満たせるからである。
従ってこの戦略の一様化は不可能である。さらに $`Q`$ の非単位元を全て漸近的な置換作用で分離できるように取る方針も破れる。実際、有限商保持により $`\ker j\subset K(P)`$ である。
関係の違反点の割合が零に向かい非単位元が正の割合の点を動かす近似があれば、違反の階数は違反点数以下、出力の階数は移動点数の半分以上になる。
G の比較は逆の包含をも強いる。これも上の決定手続になってしまう。
従って G が成り立てば、出力には sofic でない群を要する。以上は強化の反証であり G 自体は残る。

<a id="g-gap"></a>
## 4　有限の観測と大域の費用との比較

[開予想] **G の帰結。** 有限表示 $`P`$ と観測語 $`v`$ を受け取る。
自由な生成元 $`t`$ を加え、$`w=[v,t]`$ を使う。$`v`$ がある有限像で非自明なら、その有限群を正則置換で表し、
一点を足し、その点と動かされる点の互換を $`t`$ に取れば $`w`$ も非自明である。
逆は明らかである。$`w`$ を使う利点は、可逆な一件の実現では必ず消えることである。
この拡大した表示に G を適用する。

[開予想] $`Q`$ の各生成元と形式的な逆を二つの新しい文字にし、両順の逆の式と関係式からなるリストを $`E`$、
$`j(w)`$ の行列を $`W`$ とする。全ての行列は大きさ $`b`$、代入時には一切制約しない。
$`h`$ を関係語の長さの和、$`l`$ を $`j(w)`$ の長さ、$`C`$ を G の定数とし、
$`D_0=C(1+h)+l`$ と置く。$`w\in K`$ のとき、任意の体で

$`\displaystyle \operatorname{rk}(W-I)\le D_0 \sum_{e\in E}\operatorname{rk} e . \qquad(6)`$

[開予想] 実際、形式逆の組 $`X,Y`$ に対し $`r=\operatorname{rk}(YX-I)`$ とおく。
$`X`$ を $`\ker(YX-I)`$ 上は保って可逆に延ばし、$`Y`$ を真の逆に替える。
一方は核、他方はその像で一致するのでそれぞれ変更階数は $`r`$ 以下。各語の差は出現数を重みとする和で抑えられる。
よって関係の和は元の残差和の $`1+h`$ 倍以下、出力の差は $`l`$ 倍以下となり G が使える。
整数では同じ代入の有理化に (6) を使える。修正した行列の整性は要らない。

[開予想] 新しい独立な端点 $`A_i,B_i`$ と目標行列 $`F`$ を用い、一件に直した費用の分子を

$`\displaystyle H=M\sum_{e\in E}\iota(e)+ \iota\left(F-\sum_{i=1}^3 A_i(W-I)B_i\right),\qquad M=3D_0+1 \qquad(7)`$

とする。$`M`$ は同一の残差を $`M`$ 回数えることでも実現できる。
$`F`$ は $`b`$ 次正方行列で、$`E,W,A_i,B_i`$ と共有しない未知文字を含んでもよい。次の二つの現象が同じ $`E,W`$ で起きる。

* **$`v`$ が有限像で残る。** $`Q`$ の有限像で $`j(w)`$ が非自明になる。正則置換の $`W`$ は長さ $`s\ge2`$ の巡回の和。
  各巡回で $`\lfloor s/2\rfloor`$ 本の端を共有しない有向辺を取る。
  行を終点、列を始点に限ると $`W-I`$ から単位行列が取れる。
  合計が $`b/3`$ 以上なので、三つの部分置換対で $`I_b`$ を作れる。最後の出力側に $`F`$ を掛ければ任意の $`F`$ を作れて $`H=0`$ となる。
  これは全ての環に同時に通用する。$`F=I`$ なら係数は0と1でよい。
* **$`v`$ が全有限像で消える。** 体と整数では (6) と三角不等式から $`H\ge\iota(F)+\sum_e\iota(e)`$。
  恒等な群作用と零の端点で $`H=\iota(F)`$。どの本数であっても $`F`$ の最小費用がそのまま残る。

[開予想] **設定 A。** $`F=I`$ なら任意の固定有限体で最適率が0と1に分かれる。
もし (92) の一様近似があれば精度 $`1/3`$ で有限群の普遍理論が決まる。
従って G は (92) の否定を含意し、[n1035 定理329・363と結び1][n35] を採れば、固定した各有限体で
三列五方向の近似も不可能で、下界の完全性の含意 $`a=3\Rightarrow h=3`$ にも反例を要する。
特定のグラフをここで同定したわけではない。

[開予想] **設定 C。** $`F=(2Z-I)(3Z'-I)`$ とすると、$`Z,Z'`$ を独立に選び直しても整数では常に有理階数 $`b`$。
実数・有理数・全 $`\mathbb Z_p`$ と任意の正標数可換環では恒等な群作用のまま $`F=0`$ にできる。
従って整数では「一件から全件数で率1」と「一件は1、ある有限件数で率0」が分かれ、局所は全て一件から0である。
一件で費用0なら全逆関係が成立し、$`w`$ が交換子であることに反する。一件で費用1は恒等な作用で取れる。
後者での有限達成には $`Z=Z'=0`$ が使える。
この同じ $`F`$ を使う入力の体での値だけでは、二つの整数費用の区別はつかない。§2 の指定件数での決定不能性も正の分離幅を与えない。

[開予想] **関数環と局所試験。** 同じ式で2と3を $`t,t-1`$ に替える。
任意の体上の $`k[t,t_2,\ldots,t_d]`$ では、各因子の行列式を $`t=0,1`$ で別々に読めば、
積が分数体上で正則になる。各局所環では少なくとも片方の係数が単元で $`F=0`$ にできる。
従って大域の二値性が残り、各局所・各次数では常に零である。下界には (6) を分数体で使う。
これは (91) が要求する同じ記録の行の次数の決定とは別の問いである。

[開予想] **定数の役割。** (7) の全ての重みを1にした費用を $`H_1`$ とする。$`H_1\le H\le M H_1`$ なので、
$`v`$ がある有限像で残れば $`H_1`$ の率も0になる。
$`v`$ が全ての有限像で消え、しかも全ての代入で $`F`$ が分数体上で階数 $`b`$ を持つ場合は、$`H_1`$ の率は $`1/M`$ 以上である。
これは上の $`F=I`$ の例と、整数および多項式環の大域例に当てはまる。
この差は入力から決まり、件数に応じて式ごとの価格を調整する必要がない。
G の計算可能性を外し、未知の定数だけを仮定すると、この幅を近似手続に指定できない。

[反証済み no-go] **別の証明方針。** 近似した代入の部分列から厳密な作用を取り、有限の商で検出し直す案を試す。
命題2の追加前の列（$`d=0`$）で、正規化した階数距離が零に向かう列を同一視すれば、関係は厳密に成立する。
しかし $`[x,uxu^{-1}]`$ は恒等からの距離1で、どの有限商でも単位元である。
従って極限の作用から有限商を取り戻す一手は誤る。
この例は追加操作のない場合を反証し、追加を許す G を反証しない。
[n1035 §39.6][n35] の全ての積を同時に量化する方法は有限個の式を作る段階を欠く。
ここでの難所は、全ての将来の等式に効くように操作を一度だけ追加し、かつ有限の区別をそのまま残すことである。

[反証済み no-go] **有限指数での拡大も破れる（厳密性査読の指摘）。** 命題2の $`P`$ では、G の両条件の下で $`H=j(P)`$ を
$`Q`$ の有限指数 $`k`$ の部分群に取れないと分かる。実際、そのとき $`H`$ は Reidemeister–Schreier 法で有限表示される。
生成元を $`j(S)`$ に替えれば $`\ker j`$ は有限個の語で正規生成され、それぞれ $`K(P)`$ に入る。
命題2の置換でこれらを近似する。剰余類の代表 $`t_1=1,\ldots,t_k`$ に対し、$`Q`$ の各生成元 $`s`$ について
$`s t_i=t_{\sigma_s(i)}h_{s,i}`$ と書き、$`h_{s,i}`$ を表す $`H`$ の語で $`i`$ 番の組から $`\sigma_s(i)`$ 番の組へ送る。
$`Q`$ の各関係は各組で $`H`$ の固定した恒等語なので、違反階数は有界。
しかし命題2の残る語の $`j`$ による像は、第一組で元の残る語と有界階数しか違わない。
出力差の下極限は少なくとも $`1/k`$ となる。新しい操作を入れても有限指数では足りない。

[反証済み no-go] **G を外して残ること。** $`F=(2Z-I)(3Z'-I)`$ とする。整数での費用がある件数で厳密に零になるかだけなら、
$`Q=P*\langle t\rangle,\ j=\mathrm{id}`$ として有限像の有無と同値になる。
一方向は同じ三つの端点を使う。逆に $`F`$ は整数で分数体上正則だから、費用零なら $`W-I\ne0`$。
非零成分を消さない素数で還元すれば有限像が得られる。G を要するのは正の費用を許した場合の下界である。
例えば $`v=[x,uxu^{-1}]`$ とし、命題2の置換でその各巡回を逆転する $`t`$ を使うと $`W=v^2`$ は巡回数が有界。
長さ $`s`$ の巡回には端を共有しない辺を $`\lfloor s/2\rfloor`$ 本取れ、合計は $`b/2-O(1)`$ となる。
従って大きい $`b=6m`$ では端点で $`F=I`$ を作れ、$`H_1/b\le 3/b`$（検算した列、一般には $`5/b`$ 以下）となる。
この $`v`$ は全有限像で消えるにもかかわらず、元の式での誤差率の下限は零である。

[開予想] **引継ぎ。** 元の文字での有限関係追加を退け、有限像を保つ操作の追加と (6) の価格の比較を残す。
可逆な語だけで測る G から、非可逆な操作、非線形な残差と更新、非平坦な係数変更を含む一般の実装費用に進めるか。
特に長さで測る像と、実装の自由な行数が一致しない場合を次に判別する。

</details>

<details>
<summary>第3回　予想 S の定義、反復幅の計算と非可逆な場合の部分証明（§§5.1–5.3）</summary>

<a id="main"></a>
## 5　式を選ぶ前に操作を増やす

[開予想] **第3サイクル。** §1 の A、B、C はいずれも「各場所または一件で選び直せる写像」を同一視した。
§3 では可逆な写像で、**どの試験も通る**という情報を、**試験を少し破ればどれだけ節約できるか**という量に移した。
ここからは、非可逆な変更を含めて、全ての局所実現で同じ値になる観測の利用価格を比較する。
同じ記録を何度も読む仕様では、別々の観測を選ぶたびに実装自体を作り替えてよいとは限らない。

### 5.1　何を固定し、何を変えてよいか

[開予想] §1 と同様に零環は除く。$`R`$ を有限表示された可換単位環、$`E`$ を $`R`$ 係数の非可換多項式の有限列とする。式を成分に分けて書く。
$`D`$ は任意の可換 $`R`$ 代数である。$`X`$ は各 Atom に割り当てる $`b`$ 次正方行列の組。
Law は $`E(X)=0`$、変更は代入の変更、係数を移す抽象化は環準同型とする。
$`f`$ は観測の差を表す非可換多項式である。**有限恒等式**とは、全ての有限 $`D`$ と全ての $`b\ge1`$ で、全ての $`E`$ の解について $`f(X)=0`$ となることをいう。
関数環の変数を $`R`$ に取れば、点、ジェット、混合標数での特殊化を一つの入力で指定できる。元の多項式に現れる有限個の係数を文字で与え、関係を課すこともできる。

[開予想] 費用は実装の中間の自由な行数から測る。以下で反復するのは**既に選んだ一つの行列**である。反復した後の分解は自由に選び直せる。

$`\displaystyle s_D(B)=\inf_{n\ge1}\frac{\iota_D(B^{\oplus n})}{n}.`$

§1 の $`q_D`$ は $`X`$ も本数ごとに最適化する点が違う。
$`h`$ は稼働する部分を表す新しい文字である。式 $`g`$ の定数項の $`I`$ だけを $`h`$ に替えた式を $`g^h`$ と書く。
$`E'`$ に現れる全ての文字 $`Z`$（未使用の指定文字も含む）について

$`\displaystyle L(E')=\{g^h:g\in E'\}\ \cup\ \{h^2-h\}\ \cup\ \{hZ-Z,\;Zh-Z: Z\text{ は新旧の文字}\}.`$

列の重複を許す。$`h`$ も費用を払う対象である。厳密に満たす場合、像に制限すると $`h`$ は単位であり、残りで全操作は零である。

[開予想] **予想 S。** $`R,E`$ だけから、新しい操作と関係を有限個加えた $`E^+\supset E`$ を一様に構成でき、次の二つが同時に成り立つ。

* **保存。** 旧操作の積が有限種類になる $`E`$ の厳密解は全て、いくつかの組に増やせば $`E^+`$ の厳密解の中で使える。
  正確には、ある $`k\ge1`$ の $`kb`$ 次解で、旧操作の第一組は元の解を直和因子として持つ。
  全ての新旧操作を $`b`$ 次ブロックに切ると各ブロック行と列で非零なのは高々一つで、その値は元の操作の積である。空積も許す。
* **誤差。** $`R,E,f`$ から常に停止して整数 $`C\ge1`$ を計算できる。$`f`$ が有限恒等式なら、**任意の** $`D,b`$ と
  **制約を全く課さない**新旧操作と $`h`$ の代入について

  $`\displaystyle s_D(f^h)\ \le\ C \sum_{e\in L(E^+)} s_D(e). \qquad(8)`$

[開予想] 保存は有限な表での実装を、配線の組替えと既存操作の合成だけで使い続けられることを言う。
$`k`$ や積の長さには上限を置かない。特に $`(8)`$ の対象には、ブロック形でない代入、積が無限種類になる代入、零でも冪等でもない $`h`$ が全て含まれる。
答えを出すのは二つの全域的なアルゴリズムである。有限恒等式かどうかの判定器は与えない。
$`E^+`$ は観測 $`f`$ の選択前に一度だけ決まり、その後は任意の数の観測を試せる。
(8) の右辺の $`s`$ を $`\iota`$ に替えても同値である。代入全体の $`n`$ 重直和に使い $`n`$ で割って極限を取れるからである。

[紙上証明済み・査読通過] **保存が働く箇所。** 有限の環の各実現を残せば、保存の全主張が出る。
まず有限恒等式は任意の $`D`$ の厳密解でも成り立つ。もし非零の成分があれば、係数と代入の成分が生成する有限型の可換 $`\mathbb Z`$ 代数 $`B`$ に下ろす。
その元の零化イデアルを含む極大イデアルで局所化すると、まだ零でない。Krull の共通部分定理によりその極大イデアルの適当な冪で割っても残る。
剰余体が有限であり（有限型 $`\mathbb Z`$ 代数の極大イデアルに対する零点定理）、各層はその上で有限次元だからこの商は有限。
有限個の非零成分も有限直積で同時に残せる。$`h`$ の像が自由でないときも、厳密な $`L(E)`$ で $`f^h=0`$ である。
実際、同様に有限環に下ろす。有限可換環は Artin 局所環の有限直積であり、各因子で直和因子は自由である。正階数では定義が適用でき、階数零なら $`f^h=0`$ は直接分かる。
従って元の環でも非零成分は生じない。

[紙上証明済み・査読通過] 次に厳密解の積の集合が有限のとき、各ブロックでの各等式に出る行列は
その集合と零から式の各単項式に一つずつ選び係数を掛けて足したものであり、$`k`$ によらず有限種類である。
これらの零と非零および元の積の相異を保つ有限商を一つ選ぶ。
その商での持ち上げの非零ブロックを同じ積に戻せば、全ての等式が各ブロックで成り立つ。
従って保存の試験は有限な実現だけで足りる。$`f`$ が有限恒等式でなければ、非零の値を取る有限な代入を持ち上げ $`h=I`$ とする。
有限環で非零の行列 $`A`$ は $`|\operatorname{im} A|^n\le |D|^{\iota_D(A^{\oplus n})}`$ より $`s_D(A)\gt 0`$。よって (8) はどの定数でも偽である。

### 5.2　長さ、単発の幅、反復した幅の判別

[開予想] [実験前の予測](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626#issuecomment-8226560254) を比較する。
長さの価格は有限長の任意の非零 $`D`$ 加群 $`V`$ で $`\ell(\operatorname{im} A_V)/\ell(V)`$ を取り上限を取るものとした。
分解は $`V`$ に移せ、同じ行列の直和では長さが加わる。従って、この価格は常に $`s_D`$ 以下である。

| 測り方と予想 | $`2^{a-1}`$、$`D=\mathbb Z/2^a`$ | $`rt`$、$`D=\mathbb F_2[r,t]/(r^2,t^2)`$ | $`xy=1`$ から $`yx=1`$ |
| --- | --- | --- | --- |
| L　長さで十分 | $`1/a`$ でも一様に制御 | $`1/4`$ まで下がる | 長さは一致 |
| A　単発の幅が反復後も残る。制御には同じ式からの両側イデアルへの所属が必要 | 1 | 1 のまま | 追加式が必要 |
| S　反復での分解。形式的な帰結よりも広く制御 | 1 | $`1/2`$ | 追加式は不要 |
| 判別 | L の倍率が発散 | L、A とも外れる | A の必要性が破れる |

[反証済み no-go] **L。** $`a\ge2`$。巡回加群に分けると $`2^{a-1}`$ の長さの価格は $`1/a`$。
その $`n`$ 重直和は像が $`n`$ 元を必要とし、主イデアル環で自由加群の部分商に必要な生成元はその階数以下だから幅 $`n`$。
$`R=\mathbb Z,\ E=\{x=0\}, f=x`$ を固定し、保存を満たすどの $`E^+`$ でも $`x=0`$ の一件の解を持ち上げる。
$`h=I`$ のまま $`x`$ 全体を $`2^{a-1}I`$ に替えると各違反成分は $`2^{a-1}`$ 倍である。
$`k`$ 件なら全ての長さ価格の和は $`|L|k/a`$ 以下、出力幅は $`k`$。
従って $`D`$ に依存しない $`C`$ では (8) の右辺を長さに替えられない。これは補助操作を任意に選べるままの反証である。

[反証済み no-go] **一回と二回。** 等標数の $`r,t`$ の環での (9) は [n1035 定理335、(1067)][n35] の例である。これと、構築に使わなかった $`D=(\mathbb Z/4)[t]/t^2,\ r=2`$ の両方を考える。
$`z=rt`$ とする。長さの価格は $`1/4`$ である。実際、$`zV`$ の基底の原像が張る自由加群からの写像に核があれば、
その中に極大イデアル $`\mathfrak m`$ で消える非零元がある。$`D`$ で $`\mathfrak m`$ に消される部分は $`\mathbb F_2 z`$ だけだから基底に関係が生じてしまう。
長さ4の正則加群で上界を達成する。一方、

$`\displaystyle \binom r t \left(t\quad r\right)=zI_2,\qquad \iota_D(zI_n)=\lceil n/2\rceil . \qquad(9)`$

下界は任意の分解 $`zI_n=UV`$、幅 $`w`$ で示せる。$`U`$ に単元があれば行と中間の基底を替えて一つの単位成分を分離し、
出力の基底変更の逆を入力に行う。残りの行と列は $`zI_{n-1}`$ の幅 $`w-1`$ の分解となる。$`V`$ でも同様である。
単元がないとき全ての成分は $`\mathfrak m`$ にある。$`\mathfrak m/\mathfrak m^2`$ の $`r,t`$ 成分だけを残すと
$`I_n=U_rV_t+U_tV_r`$ が $`\mathbb F_2`$ 上で成立する。ゆえに $`n\le2w`$ である。
同じ議論で $`\mathfrak m\setminus\mathfrak m^2`$ の元の反復幅は一件あたり1である。
$`z`$ のみ $`(9)`$ で半分になる。多項式環での $`rt`$ は分数体での下界で1、二つの平方を消す非平坦な商で $`1/2`$、剰余体では0となる。

[反証済み no-go] **三変数の独立な試験。** 体 $`k`$ 上の $`x,y,z`$ を使う交代行列
$`B=\left(\begin{smallmatrix}\strut 0\\\strut -x\\\strut y\end{smallmatrix}\;\begin{smallmatrix}\strut x\\\strut 0\\\strut -z\end{smallmatrix}\;\begin{smallmatrix}\strut -y\\\strut z\\\strut 0\end{smallmatrix}\right)`$ は分数体で階数2である。
多項式環でも $`(x,y,z)^2`$ で割っても反復幅は3である。
実際、$`B^{\oplus n}=UV`$ の定数部は $`U_0V_0=0`$。
一次部 $`U_0V_1+U_1V_0`$ に $`x=I_2,y=E_{12},z=E_{21}`$ を代入すると、左は階数 $`6n`$ になる。
三つのブロック行を零と置くと、最後は $`E_{12}E_{21}-E_{21}E_{12}`$ が可逆なことから全成分が消える。
右は $`2(\operatorname{rank} U_0+\operatorname{rank} V_0)\le 2w`$ 以下。
二次以上を消した環での長さの価格は $`3/2`$。像は $`\mathfrak m V`$ の三重和に入り、$`\mathfrak m V`$ の三重和を消すので、全長の半分までである。
$`V=k^2\oplus k^2`$ の前半から後半へ上の三つの写像を置き、この上限を達成できる。
これは [n1035 (760)][n35] の一次係数による障害を、反復と長さの比較に使ったものである。

[紙上証明済み・査読通過] **片逆の比較。** どの $`D`$ でも、$`s(A+B)\le s(A)+s(B)`$、$`s(PAQ)\le s(A)`$、$`s(A^{\oplus n})=ns(A)`$。
それぞれ反復して分解し、劣加法による極限を取ればよい。さらに

$`\displaystyle s(I_j\oplus A)=j+s(A),\qquad s(I-XY)=s(I-YX).`$

第一式の下界で、$`I_{nj}\oplus A^{\oplus n}`$ を幅 $`w`$ で分解する。
恒等部分が分裂するため残りは $`P\oplus D^{nj}\simeq D^w`$ を満たす加群 $`P`$ を通る。
実際、恒等部分への射影とそこからの包含の間が恒等で、他の入力からの像はその射影の核 $`P`$ にある。
$`P^{\oplus l}\oplus D^{nj}\simeq D^{l(w-nj)+nj}`$ だから、$`l`$ 回使って $`l`$ を無限にすれば $`n s(A)\le w-nj`$。
$`w`$ の最小を取り $`n`$ についても極限を取る。上界は直和でよい。
第二式は $`\left(\begin{smallmatrix}I\\Y\end{smallmatrix}\;\begin{smallmatrix}X\\I\end{smallmatrix}\right)`$ に左右両方から可逆な行列を掛け、どちらの対角から消去してもよいことから従う。
これには射影加群の自由性も消去則も要らない。

[反証済み no-go] $`E=\{xy-I\}`$、$`f=yx-I`$ では $`E^+=E`$ のままでも (8) が成立する。
実際、$`(Y+I-h)(X+I-h)-I`$ と $`YX-h`$ の差は $`(Y-Yh)+(X-hX)+(h^2-h)`$。
逆順でも同じ展開と上の第二式を使えば、出力幅は関係違反の幅の和に $`s(h^2-h)`$ を足したもの以下である。
一方、片側無限の基底の左右のシフトを $`x,y`$ に取れば $`xy=I,\ yx\ne I`$。
従って $`f`$ は元の両側イデアルに入らない。代数の中で等しいことを必要とする A はこの点でも破れる。(8) の右辺だけを単発の幅に替える操作は §5.1 の通り同値である。

<a id="partial"></a>
### 5.3　反復幅で有限恒等式を一斉に制御できる場合

[紙上証明済み・査読通過] **命題 4。** 任意の $`R`$ と互いに素な $`2\le p\lt q`$ について、次の $`E`$ は S の二条件を満たす。

$`\displaystyle uv=vu=1,\qquad ux^p v=x^q,\qquad st=1 .`$

さらに任意個の無制約の文字を加えてよい。$`x`$ は可逆でなくてよく、$`t`$ の逆として $`s`$ が働くのは式では一方だけである。
追加の文字がこれらと可換である必要もない。結論は**全ての非可換多項式の観測**に同時に及ぶ。
以下では $`E^+`$ で実際には $`ts-1`$ は零にならず、(8) はなお成立する。

[紙上証明済み・査読通過] **拡張の作り方。** $`x,u`$ と可換な冪等元 $`e`$ と、$`e`$ を単位とする部分の文字 $`y,a,a',b,b'`$ を加える。
後者の各文字は両側から $`e`$ を掛けても変わらないと指定する。加える式は

$`\displaystyle x^p e=x^p,\quad xy=yx=e,\quad aa'=a'a=bb'=b'b=e,\quad axa'=x^p,\quad bxb'=x^q,\quad ab=ba,\quad ue=ba'.`$

$`e`$ は構造を表す文字であり、全体の稼働を表す $`h`$ とは別である。$`s,t`$ と自由な文字には一切の追加式を置かない。

[紙上証明済み・査読通過] **保存の証明。** 元の有限な積モノイドを $`M`$ とする。
$`x^q M\subseteq x^p M`$ は $`u`$ による共役で濃度が同じなので等号。従って $`x^p=x^{p+1}g`$ となる $`g`$ があり、
反復すると $`x^p=x^{p+j}g^j`$ である。十分先の周期の中の冪等な冪を $`e`$ とすれば $`ex^p=x^p`$ である。
これは $`x^p`$ と $`x^q`$ のいずれの冪にも現れる唯一の冪等元だから $`u`$ と可換である。
$`xe`$ の $`e`$ 上の位数を $`N`$ とする（零部分では1）。共役から $`N`$ は $`pq`$ と互いに素である。

[紙上証明済み・査読通過] $`k`$ を $`p^k\equiv1\bmod N`$ となる正整数にし、組 $`i=0,\ldots,k-1`$ で $`x`$ を $`x^{p^i}`$ に替え、他の旧文字はそのまま複製する。
$`e`$ は全組に同じものを使い、$`y`$ は各組の $`xe`$ の逆の冪、$`a`$ は $`e`$ を使い $`i`$ を $`i-1`$ へ巡回させ、$`b=ua`$ と置く。
$`e`$ の像の上で $`a`$ は $`p`$ 倍のべきに移し、$`u`$ は $`q/p`$ 倍に移す。
補いの部分では $`x^p`$ が既に零である。全ての式が成り立ち、逆向きの文字も同じ種類のブロックで作れる。
この議論は $`e`$ の像が自由でない場合にも適用できる。

[紙上証明済み・査読通過] **有限恒等式の検出。** 一時的に $`ts=1`$ も課した表示代数を $`B`$ とする。
$`B`$ で零でない元は有限の係数環上の行列への写像で検出できる。次の三段階で示す。

1. $`x,u,v`$ とその追加操作だけを取ると、$`e`$ により (5) の群環と $`R\langle x,u,u^{-1}\rangle/(x^p)`$ の直積になる。
   前者で $`x`$ の共役は全て可換で、各語は平行移動と二つの指数で決まる。実際、§3.3 の最小指数の計算で、
   二指数が零かつ $`\sum \pm p^i q^j=0`$ の語は単位元になる。逆は $`\mathbb Z[1/(pq)]\rtimes\mathbb Z^2`$ に作用を書けばよい。
   有限個の相異なる語は $`pq`$ と互いに素な法と、両方の乗法位数の十分大きい公倍数を用いる有限商で同時に分離できる。
   後者の基底は $`u`$ の冪の間に $`x`$ を挟み、$`x`$ が $`p`$ 個連続しない語である。
   $`u`$ の指数を十分大きい法で読み、$`x`$ の全出現数が指定数を超える語も零とすれば、有限個の基底語をそのまま別の基底語として残せる。
   これは巡回群と $`x`$ の語の積で $`x^p`$ を含む語および出現数超過の語を消す商であり、結合的である。
2. この直積、$`R[s,s^{-1}]`$、自由な文字の代数の、$`R`$ 上の自由積を取る。
   各因子に $`R`$ への増大写像を選ぶ。直積では群環側を使う。各因子には $`1`$ と増大イデアルの基底を合わせた基底がある。
   実際、直積の群環の単位を全体の単位で置き換え、残りの各基底から増大値を単位倍して引けばよい。
   各元を増大イデアルの基底語が隣り合うたび異なる因子から来る形の線形結合に直す。
   手順1と、$`s`$ の指数を法で読むこと、自由語の次数を切ることで、使った有限個の基底を保ったまま各因子を有限自由にできる。
3. 語長 $`l`$ 以下のこのような交互の語を空語も含めて基底にする。各因子の作用を別々に作る。
   その因子で始まらない長さ $`l`$ 未満の語と、その頭に一つその因子の基底を足した語の組には左正則作用を置く。
   残る長さ $`l`$ の語には増大写像で作用させる。この直和は単位的な作用で、長さ $`l`$ までの交互の積は空語に作用させると元の基底語を取り出す。
   これが上の表示の独立性も示す。非零係数一つを残す $`R`$ の有限商に移せば検出できる。

[紙上証明済み・査読通過] **誤差の証明。** 従って有限恒等式は $`B`$ で零であり、$`E^+`$ と $`ts-1`$ が生成する両側イデアルに入る。
単位を $`h`$ で読み直せば $`f^h`$ は $`L(E^+)`$ と $`ts-h`$ の生成するイデアルに入る。実際、前者の稼働条件を課した商の中で
$`h`$ の両側に挟まれた部分は $`h`$ を単位とし、そこで元のイデアル表示が使える。
積と和での $`s_D`$ の不等式および §5.2 の片逆の評価を使えば (8) を得る。
全域的な $`C`$ を得るには、有限環での反例と、最後のイデアル表示を並行列挙する。
係数の等しさも $`R`$ の関係からの有限導出を列挙すればよい。前者が先なら1、後者なら積の項数の2倍と1の大きい方を返す。
他の文字を $`x=e=a=b=0,\ u=v=1`$（対応する逆や $`y`$ も零）とすれば、片側シフトにより $`ts-1`$ は $`E^+`$ の代数では非零のままである（$`R\ne0`$）。

[反証済み no-go] **ここでも旧文字だけでは足りない。** $`p=2,q=3,\ R=\mathbb Z`$ に戻り、追加が旧文字だけの有限個の有限恒等式だとする。
$`s=t=1`$ とし、自由文字は零、$`x,u`$ は群の文字とする。
各追加式の各項を有限像で一致する語ごとに集めると、係数和が零である。
有限個の異なる類を分ける有限商の直積を取り、正則置換を全ての素数で読めば分かる。
よって命題2で有限個の語の差として近似できる。
一方、$`x^p`$ と $`u^i x^p v^i`$ の積の順を入れ替えた差は全ての $`i`$ で有限恒等式である。上の $`e`$ の上では可換であり、残りでは零だからである。
命題2で $`x`$ を $`x^{2^d}`$ に替えたとき、この式の $`i=d+2`$ は $`\theta_{d+1}`$ の残る語と同じ階数差を持つ。
これが有限個の旧式だけで全観測を扱えるという説明を退ける。

</details>

<details>
<summary>第3回　有界個の積による拡張を全て退ける反例と、その修復（§§5.4–5.5）</summary>

<a id="monomial"></a>
### 5.4　どれだけ組を増やしても、既存の操作の積だけでは一般に失敗する

[反証済み no-go] **定理 6（第3回の反証）。** 予想 S の**保存と誤差を同時に満たすことはできない**。
ある固定した $`R,E`$ に対し、保存を満たすどの有限の $`E^+`$ にも、(8) の定数が存在しない有限恒等式がある。
計算可能性を外しても、$`h=I`$、誤差を測る場所を複素数体だけにしても破れる。
新しい操作については条件を緩め、各入力ブロックから出す非零の項を一つから任意の一様有界個に増やし、
各項に任意のスカラーを掛けてもよい。旧操作には S の条件を置く。

[反証済み no-go] **考え方。** 左端と右端の間に何個の中間点を置いても、有限の厳密解なら端から端への積が零になる Law を書く。
長い一列を作ると、その積だけを生かし、一周期に一度だけ違反させることができる。
このままでは長い積を別の文字に入れて検査される危険がある。
そこで各点の値を同じ有限群の異なる表現で読み、**どんなに長い操作の積も一つの群元に戻す**。
少数の群元の線形結合が零かどうかは、後述の補題により少数の点の色だけで決まる。
その点以外に穴を開けて厳密解に直せるため、補助操作を含めて違反を低い階数に集中できる。
保存は、操作の積の取り方を厳密解から誤差を測る代入へ移すときに使う。

#### 一つの位置の値を有限群で読む

[反証済み no-go] $`H=\operatorname{PSL}_2(\mathbb F_{47})`$、位数 $`51888`$ とする。使う性質は以下である。

* $`H`$ は非可換単純群で中心が自明である。ここは $`\operatorname{PSL}_2`$ の既知の単純性定理を使う。
* 色11種類を、互いに同型でない48次元の複素既約表現 $`\rho_i`$ で表す。
  各表現は射影的にも忠実で、$`H`$ のどの自己同型で移しても型が変わらず、非自明な位数47の元の指標値は常に1。
  $`R_0=\mathbb Z[\zeta_{23},1/|H|]`$ 上で行列も各型への中心射影 $`P_i`$ も書ける。

[反証済み no-go] 後者を確認する。射影直線上の代表ベクトルを一つずつ固定する。行列で移る先の代表のスカラー倍を、
$`\mathbb F_{47}^{\times}/\{\pm1\}`$ の非自明な指標に通して、その点への置換に掛け合わせる。
逆指標の各対から一つ取れば11個ある。これは点安定群の一次元指標からの誘導である。
二つの型の絡作用素の行列成分は対角と、それ以外の二つの軌道で決まる。
対角の自由度は指標が一致したときだけ1。
異なる二点を固定する対角行列は両点の代表に逆向きの倍率で作用するので、非対角では指標が逆のときだけ自由度1である。
各点安定群は全てのスカラー類を持つ。これで既約性と相異を得る。
射影核は単純性から自明である。位数47の元の固定点は一つで、そこでの倍率は符号を除き1。
中心射影には通常の指標公式 $`P_i=48\sum_{g\in H}\chi_i(g^{-1})g/|H|`$ を使う。

[反証済み no-go] 自己同型は Sylow 47 部分群を置換する。この部分群は48点のそれぞれに対応する（各点の平行移動群である）。
従ってその置換での共役が射影直線上の $`H`$ の作用を移す。
$`\operatorname{PGL}_2`$ の作用を合成して $`\infty,0,1`$ を固定すれば、平行移動群を正規化して0と1を固定する。
素体の加法群は1で生成されるため、残った置換は恒等である。
$`\operatorname{PGL}_2`$ の共役は代表ベクトルの取り直しに過ぎず、各型を保つ。

#### 固定する Law と全ての有限実現で消える積

[反証済み no-go] $`R=R_0\times R_0,\ c=(1,0)`$ とする。以下の各式は残差に $`c`$ を掛けて課す。
加えて**各旧文字** $`X`$ に $`(1-c)(X-I)=0`$ を課す。まず $`H`$ の乗法表を群の文字で書き、別の可逆文字 $`a,d,v`$ とその逆を入れる。

$`\displaystyle dad^{-1}=a^2,\qquad av=va .`$

$`H`$ は $`aHa^{-1}`$ とも $`vHv^{-1}`$ とも要素ごとに可換とする。
$`\sum_i P_i=1`$ を課し、以下の11色に対応させる。
表中の $`L,M,B,C`$ は文字を増やさず $`P_i`$ の線形結合として読む。

| 色 | $`L`$ | $`M`$ | $`B`$ | $`C`$ |
| --- | --- | --- | --- | --- |
| 穴 $`0,A_a,D_a,A_v,D_v`$ の5種類 | 0 | 0 | 0 | 1 |
| 左端 $`L_{++},L_{-+},L_{+-}`$ | 第一符号 | 0 | 0 | 第二符号 |
| 中間 $`M_{++},M_{+-}`$ | 0 | 1 | 0 | 第二符号 |
| 右端 $`B_{++}`$ | 0 | 0 | 1 | 1 |

[反証済み no-go] $`F_j=v^j F v^{-j}`$ と書く。距離1の禁止条件と三つの更新則を課す。

$`\displaystyle \begin{gathered} P_{A_g}\, gP_{D_g}g^{-1}=0\quad(g=a,v),\qquad C^2=I,\\ aLa^{-1}=-LC,\qquad aMa^{-1}=C_{-1}MC,\qquad aBa^{-1}=C_{-1}B. \end{gathered}`$

$`n\ge3`$ に対して $`f_n=cL M_1\cdots M_{n-2} B_{n-1}`$ を取る。
$`a`$ で共役すると隣り合う $`C_j`$ が順に相殺され、$`-f_n`$ になる。遠い位置の可換性は使っていない。
有限環の $`c`$ 成分では $`a`$ は二乗と共役で位数が奇数である。2 が単元なので $`f_n=0`$ である。
これで全ての $`n`$ に対する有限恒等式を得た。

#### 厳密解をたくさん一緒に置く

[反証済み no-go] 奇数 $`P\ge3`$ を取り、$`m`$ を法 $`P`$ での 2 の位数とする。可解群

$`\displaystyle T=(\mathbb Z/P\rtimes_2\mathbb Z/m)\times\mathbb Z/n,\qquad (r,j,x)(s,l,y)=(r+2^j s,j+l,x+y)`$

を位置の集合に取る。三座標の単位移動を $`a_0,d_0,v_0`$ と書く。
位置の時刻を $`\tau=2^{-j}r\bmod P`$ の $`0,\dots,P-1`$ の代表、列を $`x`$ とすれば、右から $`a_0`$ を掛けると時刻、
$`v_0`$ を掛けると列が一つずつ進む。$`d_0a_0d_0^{-1}=a_0^2`$ は厳密に成立する。
全位置に $`H`$ の成分を一つずつ置き、左移動と合わせた群 $`G=H^T\rtimes T`$ を取る。
元の $`H`$ は単位位置に、$`a,d,v`$ は上の三つの移動に取る。ここで $`n,P`$ が変わっても $`E`$ は変えない。

[反証済み no-go] 色配置 $`\xi:T\to\{1,\ldots,11\}`$ ごとに、$`G`$ を次の複素空間 $`W`$ に作用させる。

$`\displaystyle W=\bigoplus_{t\in T}\bigotimes_{z\in T}\mathbb C^{48},\qquad \lambda=(\lambda_s)_{s\in T}\in H^T\ \longmapsto\ \bigotimes_{z\in T}\rho_{\xi(z)}(\lambda_{tz}) \quad(t\text{ 区画上}).`$

$`w\in T`$ は区画 $`t`$ を $`wt`$ に送り、内部は変えない。この式で $`w\lambda w^{-1}`$ の $`s`$ 成分は $`\lambda_{w^{-1}s}`$ になるので群作用である。
恒等になるには移動が自明で、各テンソル因子がスカラーでなければならない。射影的な忠実性からこの作用も忠実である。
位置 $`s`$ の $`H`$ の型射影は区画 $`t`$ で $`\xi(t^{-1}s)`$ を読む。従って上の式が成立するかどうかは、各位置から右に時刻と列を進めて、表で直接検査できる。

[反証済み no-go] **意図的な誤りとその修復。** 次の配置 $`\xi_*`$ を作る。

* 列0は $`C=1`$、$`L=(-1)^\tau`$ の左端。
* 列1から $`n-2`$ は $`M_{++}`$、最後は $`B_{++}`$。

[反証済み no-go] 違反は最終時刻から0へ戻るときの列0だけ。
これを直すには任意の中間列 $`i`$ を全時刻で穴 $`0`$ にし、時刻 $`P-1`$ に限って列 $`0,\ldots,i-1`$ の $`C`$ を $`-1`$ にする。
最終時刻は偶数だから左端にも対応する色がある。列0では余分な負号が消え、その右側では負号が対になる。
一つだけ残るところは穴なので両辺が零である。よって全式が満たされる。
これらの厳密な配置に、さらに $`g=a,v`$ のそれぞれについて、全体が穴で単位位置に $`A_g`$、
任意の位置 $`w\notin\{1,g_0\}`$ に $`D_g`$ を置き、他を $`0`$ としたものを全て加える。禁止した隣接は生じない。
この有限個の厳密な配置の表現の直和を $`\pi`$、次元を $`b`$ とする。
各旧文字の値を $`(\pi(g_X),I_b)`$ とすれば $`\mathbb C\times\mathbb C`$ 上で積の有限な厳密解ができる。

#### どのように組を増やしても残るもの

[反証済み no-go] 保存で得た $`kb`$ 次解を取る。各旧文字の第二成分は全体で恒等であり、零でない旧ブロックは必ず $`(\pi(g),I_b)`$ である。
従って旧文字は全てブロック対角である。各対角で第一成分に使う群元を読む。
$`\pi`$ は忠実なので、元の $`H`$ の行先は準同型 $`H\to G`$ になっている。$`T`$ は可解だからその像は $`H^T`$ の中である。
各位置への射影は自明か自己同型である。

[反証済み no-go] 非自明な位置の個数を $`r`$ とする。各区画で位数47の元の規格化した跡を取ると、テンソル積から $`48^{-r}`$。
指定した型の射影の和が単位なので、そこには11種類の表現しかなく、同じ跡は $`1/48`$ である。従って位置はただ一つ $`s`$ に決まる。
$`g=a,v`$ の行先の移動成分を $`u`$ とする。可換条件から $`us\ne s`$ である。同じ位置では $`H`$ 全体どうしが可換となってしまう。
また $`s^{-1}us\ne g_0`$ なら、単位位置に $`A_g`$、$`s^{-1}us`$ に $`D_g`$ を置いた厳密な配置の区画 $`t=s`$ で、禁止条件に反する。
自己同型や位置ごとの内部共役は型を変えないためである。従って $`s^{-1}us=g_0`$。

[反証済み no-go] ここで**全ての組の全てのブロックを、同じ群元の $`\xi_*`$ での作用に移す**。
係数は第一成分だけを取り、各ブロックの新しい次元は $`\dim W`$ とする。$`h=I`$ とする。
旧 $`H`$ の位置は組ごとに異なってよい。各組で $`v`$ の $`i`$ 乗により位置は $`s v_0^i`$ に移る。
従ってどの組でも $`f_n`$ は $`t^{-1}s`$ の列が0のときだけ符号つき恒等となり、出力階数を全次元で割った値は $`1/n`$。
最初の一組だけで測ると $`k`$ で薄まる問題があり、そのために二種類の禁止条件を使った。

#### 少数の積の和が零かどうかは、少数の位置だけで決まる

[反証済み no-go] $`r`$ 個の $`H^T`$ の元を取る。これらのテンソルの線形結合が零であるかどうかを決めるために、
高々 $`(r-1)(r-2)`$ 個の位置だけで色を読めば足りる（$`r=1`$ なら零個）。
しかも位置の集合 $`J`$ は**各元の成分だけ**から選べる。

[反証済み no-go] 最初は $`J`$ を空とし、各元を別の組にする。
異なる組の代表二つが $`J`$ の外で $`r-1`$ 箇所未満しか異ならなければ、その相違点全てを $`J`$ に入れ、二組を併合する。
各組の中では $`J`$ の外の成分は全て等しい。併合は高々 $`r-1`$ 回なので所要の個数に収まる。
最後に $`J`$ の外の代表テンソルはどの色配置でも線形独立である。
実際、一組を指定して、他の各組につき指定組と異なる点を一つずつ重複なく選べる。
その点の二つの行列は比例しない。指定組を消さずに他方だけを消す線形汎関数を取り、残る点では指定組を消さない線形汎関数を取る。
積を取ると指定組だけが残る。従って零かどうかは各組の $`J`$ 上での線形結合だけで決まる。

[反証済み no-go] **量化の順と階数。** $`E^+`$ を先に固定する。各式を展開し、一つの入力ブロックから出る項数の上限 $`r_0\ge1`$ を取る。
各文字の許す項数が $`K`$ なら、単項式ごとに $`K^{\text{長さ}}`$ を足せばよい。
$`n=r_0^2+3`$ に固定する。$`P`$ はこれ以後いくらでも大きく取る。上の持ち上げは $`P`$ ごとに違ってよい。

[反証済み no-go] 一式・一入力ブロックを取り、出力ブロックと移動 $`w`$ が同じ項ごとに集める。
各群元を $`w\lambda`$ と書けば、区画 $`t`$ で移動前に $`H^T`$ の元を作用させる形である。
元の直和では全ての厳密な配置で各和が零である。実際、同じ入力区画から別の移動は別の区画へ行く。
各和に上の補題を適用し、読む位置を元の添字で $`J`$ とする。区画 $`t`$ では $`t^{-1}J`$ の色だけでよい。
この選び方は $`t`$ によらない。$`t^{-1}J`$ に時刻 $`P-1`$ の位置が入る $`t`$ の割合は高々 $`|J|/P`$。
それ以外では、中間列が $`|J|`$ より多いので読まない列に穴を開けて修復できる。
従って同じ線形結合は $`\xi_*`$ でも零である。ここで修復に用いる列は和ごとに選び直してよい。
実際に残差を測る代入は一つの $`\xi_*`$ に固定したままである。

[反証済み no-go] 各入力ブロックについて例外の区画の割合は和を全て合わせても高々 $`r_0^3/P`$。
その区画以外の全列が零なので、$`k`$ を掛けた後でも一式の階数を全次元で割った値は同じ上限を持つ。
従って (8) は $`1/n\le C|E^+|r_0^3/P`$ を要求する。$`P`$ を奇数のまま大きくして矛盾。
**固定した** $`R,E`$、**任意の**有限拡張、その後で**一つの** $`f_n`$、最後に全ての $`C`$ を破る列、という順である。

[反証済み no-go] **非平坦な別例。** $`R=R_0[\epsilon]/\epsilon^2`$ にして、上の $`c`$ を掛ける前の式を課す。
$`(1-c)(X-I)=0`$ の代わりに、各旧単元文字に別の旧文字 $`Y_X`$ と式 $`Y_X=\epsilon(I+X)`$ を加える。
先の $`\pi`$ を $`\mathbb C[\epsilon]/\epsilon^2`$ に定数として移し、$`Y_X`$ を指定した厳密解では、積の値は群元、$`\epsilon`$ 倍の二群元の和、零のいずれかだから有限である。
持ち上げの各単元文字は剰余で可逆だから各行に群元のブロックが一つある。これが非対角なら $`Y_X`$ に非零ブロックが二つ現れる。
従って旧単元文字は全てブロック対角である。後は $`\epsilon`$ で割った商で上の証明を使える。
積環に特有の分解だけで起きる障害ではない。

[反証済み no-go] **どこまで小さくできるか。** 奇数時刻の最小の非自明な巡回は3である。長さを固定した検査では中間列が一つもなければ修復できない。
$`J`$ の上界は併合手順としては鋭い。全て同じ基準列のほかに $`r-1`$ 本の列を用意し、各々を基準列から互いに素な $`r-2`$ 個ずつの位置だけ変えれば達する。
これは上の一定の閾値で併合する手順についての鋭さである。必要な最小色数や最小の群は未確定である。

[反証済み no-go] **位置数の最良の上限（厳密性査読での強化）。** Hall の結婚定理を使うと、一般のテンソルの補題で
$`|J|\le\max(0,r-2)`$ で足りる。各組を一つずつ指定し、他の各組に、指定した組と代表が異なる $`J`$ 外の点を一つずつ重複なく割り当てたい。
できなければ、ある $`d`$ 組について候補の和集合が $`d-1`$ 個以下である。これを $`J`$ に加え、指定組とこの $`d`$ 組を併合する。
組数は $`d`$ 減り、費用は $`d-1`$ 以下だから、一回でも併合すれば合計 $`r-2`$ 個以下。停止時には上の線形汎関数が使える。
各和の項数を $`r_i`$ とすれば $`\sum_i|J_i|\le\sum_i r_i\le r_0`$。従って $`n=\max(4,r_0+1)`$ とし、一式の例外率を $`r_0/P`$ にできる。

[反証済み no-go] 非比例性だけを仮定するならこの位置数は小さくできない。
$`r\ge3`$、位置は $`r-2`$ 個、各項 $`j=1,\dots,r`$ の因子を全て $`\operatorname{diag}(1,j)`$ とする。
テンソルを列とみたときの行空間は $`j^0,\ldots,j^{r-2}`$ の張る空間である。
任意の一箇所だけ $`\operatorname{diag}(1,j^2)`$ に替えると $`j^{r-1}`$ が現れ、Vandermonde の独立性から、もとの線形関係の一つが破れる。
従って事前に省ける位置は一つもない。これは $`H`$ の表現だけに制限した下界ではない。

[反証済み no-go] **さらに7色への縮小（厳密性査読で得た別証明）。** 二つの禁止条件と四つの専用の穴およびその配置は全て消せる。
$`H`$ と $`vHv^{-1}`$ の可換性は残す。$`n\ge4`$ だから $`i=2`$ の修復配置がある。
各組で $`a,v`$ の移動を位置 $`s`$ で共役し直して $`\alpha=s^{-1}u_a s,\ \beta=s^{-1}u_v s`$ とする。
$`dad^{-1}=a^2`$ の第二・第三座標から $`\alpha=(r,0,0)`$。
高さ0、列0で $`L(\tau+r)=L(\tau+1)`$ となる。奇数周期で隣接する符号が同じ場所は一箇所なので $`r=1`$。
$`av=va`$ より $`\beta=(u,0,w)`$ となる（$`m`$ は2の乗法位数）。
同じ修復配置の高さ0、時刻 $`P-1`$、列1の位置 $`y`$ では $`M=1,\ C=-1`$。
更新後も $`M=1`$ なので $`C(y\beta^{-1})=-1`$。この高さでは負の箇所は同時刻の列0と1だけである。
従って $`u=0,\ w\in\{0,1\}`$。$`w=0`$ は可換性に反する。これで $`\beta=v_0`$ が従う。
7色なら上の議論で47を31、48を32、23を15、51888を14880に替え、位数15の巡回群の非自明指標の逆対7組を使える。

[反証済み no-go] **既知との差。**
奇数周期での符号反転と末端の違反は [n1035 §12.3][n35] で既に使われ、同 §39.6 は旧表示で有限個の積では不足することを示している。
ここでの追加は、任意の有界個の項で作る操作を新たに許し、いくら組を増やしても全ての組で誤差が残ることである。
文献上の初出を主張しない。

### 5.5　反証をどう取り込むか

[紙上証明済み・査読通過] **命題 7。** 上の同じ $`E`$ で、新操作を**既存操作の積の $`R`$ 係数線形結合**まで許し、その項数を個々の解に応じて変えるだけで、
破れた全ての $`f_n`$ に (8) を同時に回復できる。ここでは $`f_n`$ 以外の全恒等式までは主張しない。

[紙上証明済み・査読通過] $`c`$ の側で $`T=Ca,\ N=vM,\ D'=vB`$ と置くと

$`\displaystyle aL=-LT,\qquad TN=NT,\qquad TD'=D'a.`$

例えば $`Ca vM=C v C_{-1}MCa=vMCa`$ である。新たな一文字 $`P'`$ に

$`\displaystyle LP'=-L,\qquad P'N=NP',\qquad P'D'=D'`$

を課す（残差に $`c`$ を掛ける）。有限な積の解では $`c`$ の側の $`a`$ の位数 $`m`$ が奇数なので、$`P'=cT^m`$ を取れる。
これは元の解を一組のままで保つ。$`C`$ は群元の線形結合であり、$`T^m`$ を展開したときの項数を固定する必要はない。

[紙上証明済み・査読通過] 逆に $`L(P'N^j)D'`$ を左右の順で計算すると $`2LN^j D'=0`$。
$`f_n=cLN^{n-2}D'v^{-(n-1)}`$ だから、2 の可逆性により実際にイデアル表示がある。
$`j`$ 回の交換と両端の二式で表示でき、$`h`$ に移したときも §5.3 と同じ有限列挙で誤差定数を取れる。
ここで $`P'`$ は各解に依存してよいが、その三つの式は $`n`$ にも元の解にも依存しない。

[開予想] **引継ぎ。** 保つのは、全ての既存の有限実現を残し、後から選ぶ全観測に対する誤差を同時に測るという要求である。
退けるのは、補助操作が一定数の既存の積だけを読めば十分という説明である。
次は、元の操作から生成した代数の全体を使うことが、任意の Law にも十分かを判別する。

</details>

<details>
<summary>第1回から第3回までの各査読、判定と引継ぎ</summary>

### 第1回の査読と照合

[紙上証明済み・査読通過] 三者は構築時の履歴を引き継がず、中心候補と部分結果を別々に審査した。

| 査読 | 中心候補 | 部分結果 |
| --- | --- | --- |
| 厳密性 | Major findings。H1・H2 の試した形は反証。H3 には率の分離がない | No major findings。(3) の降下と核による再計算を確認 |
| 新規性と一般性 | Major findings。A の (92) と B の (91) にはまだ届かない | No major findings。C の逆問題を、任意に指定した件数の判定に絞った |
| 工学 | Major findings。最適な件数を何か一つ選ぶだけなら $`m+1`$ でよい | No major findings。線形状態実現での最小件数と係数格納幅に適用 |

[反証済み no-go] 軽微な指摘に従い、厳密解がなく最適率も未達なら両集合の正部分が空になり得ることを区別した。
例えば整数で $`I,[D_1,T]-I`$ なら $`r(b)=b+1`$ である。
この時点の7条件は、1・2は候補失敗、3・4は部分結果のみ、5・6は C の一部、7は中心差し戻し。
固有要件では 1 の一般化と 2 の二領域への波及、3 の両判断について中心予想に依存する保証が残る。

### 第2回の査読と照合

[開予想] **G は採らず、残る問題を変える。** 独立に3者が §§3–4 を審査した。部分結果の判定には、G を仮定した場合の推論の検査を含む。

| 査読 | 中心 G | 部分結果 |
| --- | --- | --- |
| 厳密性 | No major findings。ただし肯定例は全て $`\ker j=K(P)`$ | No major findings。有限指数の壁を追加。§4 の $`F`$ の独立性と、極限に使う列を明記 |
| 新規性と一般性 | Major findings。非可逆 Law と非平坦変更での内的階数、C の観測表の達成集合が残る | No major findings。A の (92) への条件付き帰結、旧文字だけでは足りないことを確認 |
| 工学 | Major findings。厳密解の有無は G に依存しない。正の許容幅と運用費が必要 | No major findings。式ごとの数学的費用に限定すれば分離が効く |

[開予想] 条件1は可逆な場合のみ生存、2は未達、3は命題2–3と二つの強化の反証、4は操作を増やす必要性まで、
5は A のみ、6は償却を打ち切る限界のみ、7は部分通過。
固有1では $`D=\mathbb Z/p^a`$ 上の $`p^{a-1}I`$ の長さの比 $`1/a`$ と幅の比1が食い違う。
固有2は整数観測表での全件数の比較、固有3は共用や分岐を含めた二つの採用判断へ進む。

### 第3回の査読と照合

[反証済み no-go] S の誤差条件と保存条件の両立を反証した。3者は中心候補にそれぞれ拒否権を行使した。

| 査読 | 中心 S | 部分結果 |
| --- | --- | --- |
| 厳密性 | Major findings。定理6があらゆる定数を破る | No major findings。零環の除外と双対数の例の対象を明示。7色への縮小と Hall の評価を取得 |
| 新規性・一般性 | Major findings。S から A、C 双方への帰結を採用できない | No major findings。操作追加後の全組での反証と同じ系列の回復が新しい部分 |
| 工学 | Major findings。展開の項数は共用した演算回数と違う | No major findings。数式上の制御を運用全体に広げない |

[反証済み no-go] 7条件は1で失敗、2・3・4は部分結果として一般の係数・鋭さと二つの障害（旧文字、有界個の積）を確保、5・6未達、7は部分通過。
固有1では非可逆・非平坦でも測れるが中心が反証され、固有2では §2 の C 以外に無条件の達成を数えず、
固有3では有限件からの見積もりと整数の採用に共通の正の許容幅を要する。

[開予想] 残すのは命題4・定理6・命題7。固定個の積だけで足りるとの説明を退ける。
次は解に応じて和を取る操作にすれば、全ての有限恒等式について有効な比較を一度に得られるかを調べる。

</details>

<details>
<summary>§6　単項イデアル整域で全件数の費用を保つ証明（補題5、§9.3 の整数観測表に使用）</summary>

<a id="prices"></a>
## 6　各件数の費用をそのまま整数観測表で読む

[紙上証明済み・査読通過] **補題 5（§2.2 の等号以外も含む形）。** 整数係数の任意のリスト $`\mathcal P`$ に対して、斉次二次の整数観測表 $`Y`$ と整数 $`c`$ を作れて、
任意の単項イデアル整域 $`D`$ と全ての $`b\ge1`$ について

$`\displaystyle d(J_D,Y^{\oplus b})=\iota_{J_D}(Y^{\oplus b})=cb+r_D(b). \qquad(10)`$

表は空語も含む全語で同じ行列を返す。$`\mathcal P`$ は長方形を許す。
これにより一件あたりの極限に $`c`$ が加わるだけで、**超過も達成件数も保存される**。
$`J_D`$ は [§2](#integer) で定めた環である。$`D=\mathbb Z`$ と混合標数の離散付値環でも使える。
[n1034 (75)–(78)][n34] の構成と評価を引き継ぎ、係数について使った条件を記す。

[紙上証明済み・査読通過] **出力を記録する。** $`P_i`$ の行数を $`a_i`$ とし、$`a_i`$ 次のブロック未知行列 $`U_i`$ を加える。
各 $`b`$ 次ブロックは独立な文字である。§2.2 の手順で

$`\displaystyle U_i^2=U_i,\qquad U_iP_i=P_i`$

を検査し、さらに $`U_i x`$ を専用の欄 $`R_i=D^{a_i b}`$ に書く手順を加える。
積の要求の最後で、零の代わりにその出力を指定する。出力の要求では $`R_i`$ の座標で解ける。
式の検査の各出力成分にはそれぞれ専用の $`+I-I`$ を足しておく。外部入力に成分が複数あればその第一成分に作用させればよい。
空の行列は捨てる。これでどの係数変更でも同じ $`K_\lambda`$ の基底が使える。

[紙上証明済み・査読通過] 単項イデアル整域では $`P_i`$ の像の飽和が直和因子になる。
そこへの射影を $`U_i`$ として取れば、出力に必要な行数はちょうど分数体での階数になる。
逆に二つの違反の分数体階数が $`e_i,f_i`$ のとき、分数体と全ての剰余体 $`\kappa`$ で

$`\displaystyle \operatorname{rank}_\kappa U_i\ \ge\ \operatorname{rank}_{\operatorname{Frac}D}P_i-e_i-f_i .`$

実際、分数体で $`\operatorname{im} U_i`$ 上の $`I-U_i`$ の階数は $`e_i`$、従ってその核の次元は
$`\operatorname{rank}U_i-e_i`$。全空間での $`I-U_i`$ の核の次元は特殊化しても減らない。第二式で失うのは $`f_i`$ 以下である。

[紙上証明済み・査読通過] **検査を一つ減らせる。** 実は $`U_i^2=U_i`$ を検査しなくてもよい。
$`K=\operatorname{Frac}D`$ とし、$`I-U_i`$ を最初から $`\operatorname{im}_K P_i`$ に制限すると

$`\displaystyle \operatorname{rank}_\kappa U_i \ \ge\ \dim_\kappa\ker(I-U_i)_\kappa \ \ge\ \dim_K\ker(I-U_i)_K \ \ge\ \operatorname{rank}_K P_i-f_i .`$

左端では固定したベクトルが像に入ることを使う。上界には同じ射影が使える。
従って以下では二式を使う場合と、第二式のみを使う場合のどちらでも、実際に選んだ手順で定数を数えてよい。

[紙上証明済み・査読通過] **同じ出力を複数組から使う。** 一組の枠数を $`p`$、検査および出力の各手順の $`1+`$ 変数出現数の総和を $`C_1`$ とする。
$`L=2C_1+1`$ 組の枠 $`V_j`$ を独立に作り、$`R=\bigoplus_i R_i`$ だけを共用する。
各要求を試すとき、別の組は全て零と指定する。上の射影とグラフを使い $`w_0=w_*=Lpb+r_D(b),\ \delta=0`$ が得られる。
一般の $`W'`$ については

$`\displaystyle \tfrac12(w_0+w_*)+(1+C_1)\delta\ge Lpb+r_D(b) . \qquad(11)`$

[紙上証明済み・査読通過] 実際、単独枠の要求で得た各組の部分グラフの直和を $`H_j\subset W'\cap V_j`$ とする。
分裂する入力部分で選んだので、全体で失った次元は $`\delta`$ 以下、各写像は全入力へ延長できる。
$`T_j`$ を $`W'\cap(V_j\oplus R)`$ の $`V_j`$ への射影、$`E_j`$ を $`T_j/H_j`$ の階数とする。
この商は自由である。$`E=\sum E_j`$ として、$`E_j\le E/L`$ となる一組を固定する。
他の要求でも入力を余次元 $`\delta_\lambda`$ 以下の直和因子に制限して解き、さらに $`T_j/H_j`$ への写像の核に限る。
こうして失うのは合計で一要求につき高々 $`\delta+E/L`$。残った入力ではその解の枠部分が $`H_j`$ にあり、出力は $`W'\cap R`$ にある。
従って各出現の写像と基準の写像との差も同じ階数以下である。

[紙上証明済み・査読通過] 各手順で基準の写像に戻すとき、積の差を一つの因子ずつ展開する。
検査の違反と出力欄での損失の合計は $`C_1(\delta+E/L)`$ 以下となる。
出力では制限した入力が特殊化しても分裂し、差の階数が増えないことを使う。
上の $`U_i`$ の不等式から $`W'\cap R`$ の像はどの点でも $`r_D(b)-C_1(\delta+E/L)`$ 次元以上。
全ての $`H_j`$ は別座標である。分数体ではさらに $`T_j`$ の持ち上げを各組への射影で分離できて $`E`$ 次元を足せる。
従って $`w_*\ge Lpb+r_D(b)-(1+C_1)\delta-C_1E/L`$、$`w_0`$ は右辺よりさらに $`E`$ 以上大きい。平均して (11) を得る。

[紙上証明済み・査読通過] **二次の表へ戻す。** §2.2 の $`M`$ を $`12a(1+C_1)`$ に替える。そこでの最後の $`M^2\delta`$ の評価から
$`(1+C_1)\delta\le (6E'+w_0-w_*)/12`$。実際 $`h\le2E'`$、$`u\le 2E'+(w_0-w_*)/4`$ を使う。
従って (11) の左辺は $`w_0+E'=r-p_0 b`$ 以下である。$`c=p_0+Lp`$ と取れば下界を得る。
逆に上記の射影とグラフを記録すればその行数で足りる。一次の一覧 $`\Pi`$ で残りを作れるからである。
空語の分解と恒等更新で (10) が従う。任意の零でない可換環で元のリストに厳密解があるときは射影を全て零にでき、
同じ上界 $`cb`$ と剰余体からの下界が一致する。一般の環で (10) の全費用までは主張しない。

[紙上証明済み・査読通過] **同じ表を他の次数で読む。** (10) は $`J_D`$ を $`D[u_1,\ldots,u_e]`$、次数 $`h\ge2`$ までの商、
または $`D[[u_1,\ldots,u_e]]`$ に替えても成立する。
上界で入力の特解と記録の差を一次式から作る §2.2 の式は多項式としての恒等式で、次数を打ち切る必要はない。
下界では二次までの商に移せばよい。空語に対応する一つの有限行列の分解で下から評価し、同じ行列の分解と恒等更新で上から達成できる。
従って [n1036 (15.16)][n36] で並べているどの次数でも、整数上の件数ごとの比較をそのまま行える。

[有限計算で支持された予想] 二次の整数行列の対 $`390625`$ 組で、出力の特殊化による損失と二つの式の違反を比較した。
一つの要求に使う一次式の全係数と、(3) から (11) への係数の評価も別に検算した。

</details>

<a id="checks"></a>
## 有限検算

[有限計算で支持された予想] 各 Python ブロックを独立に Python 3.11 以上の標準ライブラリで、検査式を無効にせず実行する。
直後のテキストが標準出力である。列挙範囲を超える量化、全ての拡張の排除や計算可能性は有限検算から推論しない。

<details>
<summary>第4回　分離の失敗、切断、途中で順を替える操作（§7）</summary>

[有限計算で支持された予想] 巡回の係数を整数で畳み込み、射影条件、操作の順、切断後の像を計算した。経路では2乗で消える誤差を含む両端に多項式を作用させ、独立に各列で長い積を検査した。指数は2、3、4、6で、法25、49での持ち上げを含む。

```python
from itertools import product

def cyclic(p,q,last):
    n=p*q
    # Z[g]/(g^n-1) の係数ベクトルで計算
    def series(exps):
        z=[0]*n
        for i in exps:
            z[i%n]+=1
        return tuple(z)
    def diff(a,b):
        return tuple(x-y for x,y in zip(a,b))
    def mul(a,b):
        return tuple(sum(a[i]*b[(j-i)%n] for i in range(n)) for j in range(n))
    I=series([0])
    A=series(range(0,n,p))
    H=series(range(0,n,q))
    B=mul(diff(series([q]),I),A)
    L=mul(diff(series([p]),I),H)
    Q=diff(I,series(range(last)))
    assert any(L) and any(B) and mul(Q,B)==B and not any(mul(L,Q))
    assert mul(Q,Q)!=Q
    for mod in range(2,301):
        # 該当する係数の片方を各素数で選び、CRT を整数で実行
        a,b=mod,1
        while a%q==0:
            a//=q
            b*=q
        def meet(x,y):
            return (x+a*((y-x)*pow(a,-1,b)%b))%mod
        P=tuple(meet(x*pow(q,-1,a),t-y*pow(p,-1,b))
                for x,y,t in zip(A,H,I))
        for r in (diff(mul(P,P),P),diff(mul(P,B),B),mul(L,P)):
            assert all(u%mod==0 for u in r)
    print("cycle",p,q,"Q^2-Q",diff(mul(Q,Q),Q),"local",299)
cyclic(2,3,4)
cyclic(3,5,6)
# 6次の係数の全数検査。局所解の値を出して整数に持ち上がるか調べる
for p in (2,3,5,7):
    def ok(u):
        n=6
        # g^3-1 と g^2-1 と各平均の積
        def times(x,y):
            return tuple(sum(x[i]*y[(j-i)%n] for i in range(n))%p for j in range(n))
        b=tuple((2*(i%2)-1)%p for i in range(n))
        l=tuple((-1,0,1)[i%3]%p for i in range(n))
        return times(u,u)==u and times(u,b)==b and not any(times(l,u))
    sel=[u for u in product(range(p),repeat=6) if ok(u)]
    print("field",p,"idempotents",len(sel),"at 1",sorted({sum(u)%p for u in sel}))
    assert sel

# 切れた一辺が f_n に現れる回数を核と像の二通りで検査
for n in (1,2,3,6,15,31,100):
    y=[(j+1)%n for j in range(n)]
    x=y[:-1]+[None]
    def apply(m,step):
        z=list(range(n))
        for _ in range(step):
            z=[m[j] if j is not None else None for j in z]
        return z
    for i in range(n+1):
        u,v=apply(x,i),apply(y,i)
        diff=[v[j] for j in range(n) if u[j]!=v[j]]
        assert len(set(diff))==i==u.count(None)
    print("cut",n,"cost",1,"observed",len(diff))
```

```text
cycle 2 3 Q^2-Q (1, 1, 2, 3, 3, 2) local 299
cycle 3 5 Q^2-Q (0, 1, 2, 3, 4, 5, 5, 4, 3, 2, 1, 0, 0, 0, 0) local 299
field 2 idempotents 1 at 1 [1]
field 3 idempotents 1 at 1 [0]
field 5 idempotents 4 at 1 [0, 1]
field 7 idempotents 8 at 1 [0, 1]
cut 1 cost 1 observed 1
cut 2 cost 1 observed 2
cut 3 cost 1 observed 3
cut 6 cost 1 observed 6
cut 15 cost 1 observed 15
cut 31 cost 1 observed 31
cut 100 cost 1 observed 100
```

```python
from itertools import product

def test(q,p,w,m):
    # 途中は 2 次行列6個の直和。N1,N2 は同じ型のコピー間を逆向きに送る。
    I=(1,0,0,1)
    O=(0,0,0,0)
    def scale(r,x):
        return tuple(r*i%q for i in x)
    def add(x,y):
        return tuple((a+b)%q for a,b in zip(x,y))
    def mul(x,y):
        a,b,c,d=x
        r,s,t,u=y
        return ((a*r+b*t)%q,(a*s+b*u)%q,(c*r+d*t)%q,(c*s+d*u)%q)
    def power(x,n):
        y=I
        for _ in range(n):
            y=mul(y,x)
        return y
    def polynomial(x):
        z=scale(pow(1-pow(w,-1,q),-1,q),add(I,scale(-1,power(x,m))))
        v=add(scale(3,power(z,2)),scale(-2,power(z,3)))
        return add(I,scale(pow(w,-1,q)-1,v))
    assert pow(w,p,q)==1 and m%p==1
    count=0
    for t in range(q):
        a=(1,t,0,1)
        d=(p,0,0,1)
        assert mul(d,a)==mul(power(a,p),d)
        assert power(add(power(a,m),scale(-1,I)),2)==O
        b=scale(pow(w,-1,q),a)
        assert polynomial(a)==I and polynomial(b)==scale(pow(w,-1,q),I)
        assert mul(a,I)==scale(w,mul(I,b))
        V=(a,a,(0,1,0,0),(0,1,0,0),b,b)
        z=list(map(polynomial,V))
        def move(i,x):
            return x+(-1 if i==1 else 1) if x%2==i else None
        for i,x in product(range(2),range(6)):
            y=move(i,x)
            if y is not None:
                assert z[x]==z[y] and V[x]==V[y]
        assert move(1,move(0,0))==0 and move(1,0) is None
        for length in range(8):
            for word in product((0,1),repeat=length):
                pos=0
                for x in word:
                    if pos is None: break
                    pos=move(x,pos)
                assert pos!=5
                count+=1
    print("ring",q,"order",p,"words",count,"interpolated")
test(5,2,4,3)
test(7,3,2,16)
test(49,3,18,16)
test(5,4,2,45)
test(7,6,3,175)
test(25,4,7,45)
# 途中を部分置換で表す。S,U は恒等。N1 以外の N を通ると零になる。
def obstruction(q,p,w,n,length):
    assert pow(w,p,q)==1 and pow(w,n,q)!=1
    assert len({p*i%n for i in range(n)})==n
    values=[pow(w,-j,q) for j in range(n)]
    diffs=[j for j in range(n) if values[j]!=w*values[(j+1)%n]%q]
    assert diffs==[n-1]
    def row(i,j):
        return None if i!=length else (j,values[j])
    assert all(row(i,j) is None for i in range(length) for j in range(n))
    rank=len({row(length,j)[0] for j in range(n) if row(length,j)[1]!=0})
    assert rank==n
    return (n,len(diffs),rank)
for q,p,w in ((5,2,4),(7,3,2),(49,3,18),(5,4,2),(7,6,3),(25,4,7)):
    print("obstruction",p,q,[obstruction(q,p,w,n,11) for n in (5,11,101,1001)])
```

```text
ring 5 order 2 words 1275 interpolated
ring 7 order 3 words 1785 interpolated
ring 49 order 3 words 12495 interpolated
ring 5 order 4 words 1275 interpolated
ring 7 order 6 words 1785 interpolated
ring 25 order 4 words 6375 interpolated
obstruction 2 5 [(5, 1, 5), (11, 1, 11), (101, 1, 101), (1001, 1, 1001)]
obstruction 3 7 [(5, 1, 5), (11, 1, 11), (101, 1, 101), (1001, 1, 1001)]
obstruction 3 49 [(5, 1, 5), (11, 1, 11), (101, 1, 101), (1001, 1, 1001)]
obstruction 4 5 [(5, 1, 5), (11, 1, 11), (101, 1, 101), (1001, 1, 1001)]
obstruction 6 7 [(5, 1, 5), (11, 1, 11), (101, 1, 101), (1001, 1, 1001)]
obstruction 4 25 [(5, 1, 5), (11, 1, 11), (101, 1, 101), (1001, 1, 1001)]
```

</details>

<details>
<summary>第4回　算術、五方向、2ビット格納、運用（§§9–11）</summary>

[有限計算で支持された予想] 係数二個と二次の行列二つの全組合せを、重複値をまとめて検査。幅1の全ての補正を一回と二回使ったときの費用も算出した。五方向は隣接する二つの大きさで同じ式を評価。乱数は固定した。格納式では直交性と順序を変えられない三次式、運用では逆転と三対の取り出し、全件数での被覆、原票の共用の有無を検査した。

```python
from itertools import product

def verify(name,q,add,mul,neg):
    vals=range(q)
    mon=lambda a,b: mul(a,b)
    el=list(product(vals,repeat=4))
    O=(0,)*4
    I=(1,0,0,1)
    def sub(X,Y):
        return tuple(add(x,neg(y)) for x,y in zip(X,Y))
    def dot(X,Y):
        return tuple(add(mul(X[i],Y[j]),mul(X[i+1],Y[j+2]))
                     for i in (0,2) for j in (0,1))
    def pair(a,X):
        return sub(I,tuple(mul(a,z) for z in X))
    outer={(mul(a,c),mul(a,d),mul(b,c),mul(b,d)) for a,b,c,d in el}
    def rho(X):
        return 0 if X==O else (1 if X in outer else 2)
    times={(x,y):dot(x,y) for x in el for y in el}
    # 2 次で X が幅2なら既に費用2。X が幅1のときだけ端点を調べればよい。
    costs=[{},{}]
    reached=set()
    for x in sorted(outer-{O}):
        orbit=frozenset(times[t,y] for t in {times[w,x] for w in el} for y in el)
        if orbit in reached:
            continue
        reached.add(orbit)
        for z in orbit:
            costs[0][z]=1
            for t in orbit:
                costs[1][tuple(add(a,b) for a,b in zip(z,t))]=1
    def price(x,r):
        return min(rho(x),costs[r-1].get(x,2))
    # 全イデアルと素イデアルを乗法表から生成
    primes=[]
    for mask in range(1,1<<q,2):
        s={x for x in vals if mask>>x&1}
        if 1 in s or any(add(x,y) not in s for x in s for y in s):continue
        if all((mon(x,y) in s)==(x in s or y in s) for x,y in product(vals,repeat=2)):
            primes.append(s)
    sets=[{pair(a,x) for x in el} for a in vals]
    full=[]
    seen=set()
    for a,b in product(vals,repeat=2):
        nz=all(mul(add(1,mul(a,x)),add(1,mul(b,y))) for x,y in product(vals,repeat=2))
        pr=any(all(add(1,mul(c,x)) not in s for c in (a,b) for x in vals)
               for s in primes)
        assert nz==pr
        out={times[x,y] for x in sets[a] for y in sets[b]}
        if nz:
            assert all(rho(z)==2 for z in out)
            full.append((a,b))
        assert (O in out)==(not nz)
        for r in (1,2):
            v=min(price(z,r) for z in out)
            assert v==(3-r)*nz
            seen.add((r,v))
    print(name,"pairs",q**10,"prime ideals",len(primes),"full",full,
          "orbits",len(reached),"min",sorted(seen))

for q in (2,3,4):
    verify("Z/"+str(q),q,lambda x,y:(x+y)%q,lambda x,y:x*y%q,lambda x:-x%q)
# a+bu の意味で a+2b と置く。u^2=u は二つの体の積。
def product_ring(X,Y,p):
    x,a=X&1,X>>1
    y,b=Y&1,Y>>1
    return (x*y)+2*((x*b+a*y+p*a*b)%2)
for p in (0,1):
    verify("dual" if not p else "split",4,lambda x,y:x^y,
           lambda x,y:product_ring(x,y,p),lambda x:x)

# 標数 2〜100。一つの分母で全てを解けない場合も含める
for n in range(2,101):
    good=[(x,y) for x in range(n) for y in range(n) if (1-2*x)*(1-3*y)%n==0]
    assert good
    if n in (4,6,12,36,72,100):
        print("Z/"+str(n),"first",good[0],"count",len(good))
# 関数環での大域と、同じ式の各点のジェットが分かれる例
for p in (2,3,5):
    for t in range(p):
        a=t if t else 1
        # a ± s を法 s^l で逆にする。t=0 では 1-(t+s) を使う。
        sign=1 if t else -1
        for l in range(1,21):
            x=[pow(a,-1,p)*pow(-sign*pow(a,-1,p),i,p)%p for i in range(l)]
            assert all((a*y+sign*(x[i-1] if i else 0))%p==(i==0)
                       for i,y in enumerate(x))
    print("jets",p,"points",p,"orders",20)
```

```text
Z/2 pairs 1024 prime ideals 1 full [(0, 0)] orbits 1 min [(1, 0), (1, 2), (2, 0), (2, 1)]
Z/3 pairs 59049 prime ideals 1 full [(0, 0)] orbits 1 min [(1, 0), (1, 2), (2, 0), (2, 1)]
Z/4 pairs 1048576 prime ideals 1 full [(0, 0), (0, 2), (2, 0), (2, 2)] orbits 2 min [(1, 0), (1, 2), (2, 0), (2, 1)]
dual pairs 1048576 prime ideals 1 full [(0, 0), (0, 2), (2, 0), (2, 2)] orbits 2 min [(1, 0), (1, 2), (2, 0), (2, 1)]
split pairs 1048576 prime ideals 2 full [(0, 0), (0, 2), (0, 3), (2, 0), (2, 2), (3, 0), (3, 3)] orbits 3 min [(1, 0), (1, 2), (2, 0), (2, 1)]
Z/4 first (0, 3) count 4
Z/6 first (2, 1) count 6
Z/12 first (2, 3) count 12
Z/36 first (5, 3) count 36
Z/72 first (5, 3) count 72
Z/100 first (0, 67) count 260
jets 2 points 2 orders 20
jets 3 points 3 orders 20
jets 5 points 5 orders 20
```

```python
from itertools import product
from random import Random
from functools import lru_cache
rng=Random(14715)

def verify(q,m,b,size):
    n=size*b
    def reduce(x):return x%q if q else x
    def to(rows):return tuple(tuple(reduce(v) for v in row) for row in rows)
    def diag(k):return to([[int(i==j) for j in range(k)] for i in range(k)])
    I=diag(n)
    zero=to([[0]*n]*n)
    def op(x,y,t=1):return to([[a+t*b for a,b in zip(r,c)] for r,c in zip(x,y)])
    def mul(x,y):
        z=[[0]*n for _ in range(n)]
        for i,row in enumerate(x):
            for k,v in enumerate(row):
                if v:
                    for j,w in enumerate(y[k]):
                        if w:z[i][j]+=v*w
        return to(z)
    def make(z):
        u=[list(row) for row in zero]
        for i,j,a in z:
            for h,row in enumerate(a):
                for l,v in enumerate(row):
                    u[(i-1)*b+h][(j-1)*b+l]=v
        return to(u)
    e=diag(b)
    s=2*m+2
    Z=[to([[rng.randrange(-8,9) for _ in range(b)] for _ in range(b)]) for i in range(m)]
    G=make([(i,i+1,e) for i in range(1,size)])
    entries=[(1,size,e),(size,1,e)]
    for i,z in enumerate(Z,1):
        entries.extend([(2*i,2*i,e),(2*i+1,2*i+1,to([[-v for v in row] for row in e])),
                        (2*i,2*i+1,z)])
    if size>s:entries.append((s,s,e))
    S=make(entries)
    H=op(S,G)
    assert mul(S,S)==I and op(H,G,-1)==S
    def decode(G,S):
        powers=[I]
        for _ in range(s+1):
            powers.append(mul(powers[-1],G))
        @lru_cache(None)
        def E(j,u,v):
            return mul(mul(powers[j-u],mul(S,mul(powers[j-1],S))),powers[v-1])
        def read(j):
            B=op(mul(powers[j-1],S),mul(S,powers[j-1]),-1)
            P=zero
            D=[zero]*m
            for k in range(1,j+1):
                P=op(P,mul(E(j,k,1),mul(B,E(j,1,k))))
                for i in range(m):
                    D[i]=op(D[i],mul(E(j,k,2*i+2),mul(S,E(j,2*i+3,k))))
            return P,D
        p,a=read(s)
        t,c=read(s+1)
        def blend(z,x,y):return op(mul(z,x),mul(op(I,z,-1),y))
        return [blend(t,x,blend(p,y,G if i<2 else zero))
                for i,(x,y) in enumerate(zip(c,a))]
    actual=decode(G,S)
    for i,z in enumerate(Z):
        assert actual[i]==make([(t,t,z) for t in range(1,size+1)])
    X=S
    Y=mul(S,G)
    for T in actual:
        C=mul(T,S)
        assert mul(C,X)==T
        for h,B in ((0,G),(1,H)):
            assert mul(C,op(Y,I,h))==mul(T,B)
    assert decode(I,I)==[I if i<2 else zero for i in range(m)]

for q in (0,2,3,4,9):
    for m,b in product(range(1,5),range(1,4)):
        for size in (2*m+2,2*m+3):
            verify(q,m,b,size)
    print("ring",q,"encodings",24)
# 逆向き。任意の代入での右乗算の誤差を 2 次全数検算。
def check():
    M=list(product(range(2),repeat=4))
    I=(1,0,0,1)
    def rank(a):
        u,v,x,y=a
        return int(any(a))+(u*y ^ v*x)
    def mul(a,b):
        u,v,x,y=a
        r,s,t,z=b
        return (u*r ^ v*t,u*s ^ v*z,x*r ^ y*t,x*s ^ y*z)
    def add(x,y):
        return tuple(a^b for a,b in zip(x,y))
    def dist(x,y):
        return rank(add(x,y))
    worst=0
    for X,S,C,T in product(M,repeat=4):
        err=dist(mul(S,X),I)+dist(mul(C,X),T)
        for Y in M:
            true=mul(T,mul(S,Y))
            dev=dist(true,mul(C,Y))
            assert dev<=err
            worst=max(worst,dev)
    print("recovery",len(M)**5,"worst",worst)
check()
for s in range(4,105,2):
    for d in (1,2,15,100):
        c=(2*s+1)*d+s*(s-1)
        assert all(any((z-(2*s+1)*d-(s+1)*j)>=0 and
                       (z-(2*s+1)*d-(s+1)*j)%s==0 for j in range(s))
                   for z in range(c,c+s))
print("tails",51*4)
```

```text
ring 0 encodings 24
ring 2 encodings 24
ring 3 encodings 24
ring 4 encodings 24
ring 9 encodings 24
recovery 1048576 worst 2
tails 204
```

```python
from random import Random
rng=Random(25147)
def diag(n,a=1):
    return [[a*int(i==j) for j in range(n)] for i in range(n)]
def transpose(X):
    return list(zip(*X))
def mul(X,Y):
    cols=transpose(Y)
    return [[sum(a*b for a,b in zip(row,col)) for col in cols] for row in X]
def add(X,Y):
    return [[a+b for a,b in zip(x,y)] for x,y in zip(X,Y)]
def kron(X,Y):
    return [[a*b for a in x for b in y] for x in X for y in Y]
def basis(n):
    I=diag(1)
    K=[[1,1],[1,-1]]
    J=[[0,1],[-1,0]]
    A=I
    out=[diag(n)]
    for i in range(n.bit_length()-1):
        out.append(kron(kron(A,J),diag(n>>(1+i))))
        A=kron(A,K)
    return out
def designs(n):
    F=basis(n)
    sub={0:diag(n,0)}
    for i,f in enumerate(F):
        w=1<<max(0,i-1)
        sub.update({a+w:add(b,f) for a,b in sub.items()})
    assert len(sub)==n+1
    p=sub[n]
    for a,b in sub.items():
        x=mul(p,transpose(b))
        assert add(x,transpose(x))==diag(n,2*a)
    return p,sub
for i in range(7):
    n=1<<i
    p,sub=designs(n)
    assert all(abs(v)==1 for row in p for v in row)
    print("copies",n,"weights",len(sub),"largest",2*n+1)

def pack(M,n):
    p,sub=designs(n)
    P=kron(diag(len(M)),p)
    def make(z,k):
        a=sub[abs(z)//2]
        b=[transpose(a),a,diag(n,abs(z)%2)][k]
        return [[(-v if z<0 else v) for v in row] for row in b]
    def blocks(k):
        return [sum(x,[]) for row in M for x in zip(*(make(z,k) for z in row))]
    U,V,W=map(blocks,range(3))
    assert all(abs(t)<=1 for Z in (P,U,V,W) for row in Z for t in row)
    val=add(add(mul(P,U),mul(V,transpose(P))),W)
    assert val==kron(M,diag(n))
    return val
for n in (1,2,4):
    for z in range(-2*n-1,2*n+2):
        pack([[z]],n)
for n in (1,2,4,8):
    for _ in range(20):
        A,B=([[rng.randrange(-2*n-1,2*n+2) for i in range(3)] for j in range(3)]
             for _ in range(2))
        X,Y=pack(A,n),pack(B,n)
        def law(x,y):
            return add(mul(mul(x,y),x),mul(y,y))
        assert law(X,Y)==kron(law(A,B),diag(n))
    print("noncommutative cubic",n,20)
```

```text
copies 1 weights 2 largest 3
copies 2 weights 3 largest 5
copies 4 weights 5 largest 9
copies 8 weights 9 largest 17
copies 16 weights 17 largest 33
copies 32 weights 33 largest 65
copies 64 weights 65 largest 129
noncommutative cubic 1 20
noncommutative cubic 2 20
noncommutative cubic 4 20
noncommutative cubic 8 20
```

```python
from itertools import product
from math import prod

def mul(x,y):
    return [x[i] for i in y]
def inv(x):
    y=[None]*len(x)
    for i,j in enumerate(x):
        assert y[j] is None
        y[j]=i
    return y
def comm(x,y):
    return mul(mul(x,y),inv(mul(y,x)))
def cycles(x):
    out=[]
    used=set()
    for i in range(len(x)):
        if i in used:continue
        t=[]
        while i not in used:
            t.append(i)
            used.add(i)
            i=x[i]
        assert i==t[0]
        out.append(t)
    return out
def power(x,s):
    p=[None]*len(x)
    for c in cycles(x):
        for j,i in enumerate(c):
            p[i]=c[(j+s)%len(c)]
    return p

def identity(w):
    # w-I で同時に取れる辺、三対の V と U での全列の照合
    n=len(w)
    edges=[(j,w[j]) for c in cycles(w) for j in c[:len(c)//2*2:2]]
    r=len(edges)
    assert 3*r>=n
    used=[0]*n
    for t in range(3):
        target=range(t*r,min((t+1)*r,n))
        V={i:e[0] for i,e in zip(target,edges)}
        U={e[1]:i for i,e in zip(target,edges)}
        for i,j in V.items():
            assert U[w[j]]==i and j not in U
            used[i]+=1
    assert used==[1]*n
    return r

N=1
for B in (1,2,3):
    N*=prod(2**B-2**i for i in range(B))
    size=2*(N+1)
    v=[i^1 for i in range(size)]
    t=[i if i%2 else (i+2)%size for i in range(size)]
    z=comm(v,t)
    w=power(z,N)
    assert sorted(map(len,cycles(z)))==[N+1,N+1]
    print("visible",B,N,"d",size,"slice",identity(w))

N=6
for m in (48,120,360,960,2400):
    n=6*m
    T=[(i+1)%n for i in range(n)]
    def D(r):return [r*(j%(n//r))+j//(n//r) for j in range(n)]
    S=[(i+3)%n if i%3==0 else i for i in range(n)]
    U=mul(mul(S,D(3)),inv(D(2)))
    v=comm(T,mul(mul(U,T),inv(U)))
    t=[None]*n
    for c in cycles(v):
        for i,j in enumerate(c):
            t[j]=c[-i]
    w=power(comm(v,t),N)
    assert w==power(v,2*N)
    l=mul(U,power(T,2))
    r=mul(power(T,3),U)
    bad=[i for i in range(n) if l[i]!=r[i]]
    assert len(bad)<=5
    print("invisible",n,"cols",len(bad),"rank",n-len(cycles(mul(l,inv(r)))),
          "cycles",len(cycles(w)),"slice",identity(w))

def cover(b,active,k):
    copies=[0]*b
    for j in range(k):
        V={i:i-j*active for i in range(j*active,min(b,(j+1)*active))}
        U={r:i for i,r in V.items()}
        for i,r in V.items():
            assert r<active and U[r]==i
            copies[i]+=1
    assert copies==[1]*b
for d in range(1,65):
    for b in range(d,3*d+1):
        cover(b,(b//d)*d,2)
        for r in range(2,8):
            cover(b,(b+r-1)//r,r)
print("covers",sum(2*d+1 for d in range(1,65))*7)
# 二つの経路、各回2件、二回。整数では2ビットずつ。原票を共用したときの違いも比較。
for mod in (2,0):
    vals=range(2 if mod else 4)
    def run(x):
        a,b=x
        y=(a+b,a+b) if mod else (2*a+2*b,-a-b)
        return tuple(z%mod for z in y) if mod else y
    inp=list(product(vals,repeat=2))
    ans={run(z) for z in inp}
    separate={(run(x),run(y)) for x,y in product(inp,repeat=2)}
    shared={(run(x),run(x)) for x in inp}
    total=len(set(product(separate,repeat=2)))
    assert total==len(ans)**4>=len(vals)**4
    assert len(shared)==len(ans)<len(separate)
    print("alphabet",len(vals),"one",len(ans),"joint",len(separate),
          "two calls",total,"shared",len(shared))
```

```text
visible 1 1 d 4 slice 2
visible 2 6 d 14 slice 6
visible 3 1008 d 2018 slice 1008
invisible 288 cols 4 rank 3 cycles 24 slice 144
invisible 720 cols 4 rank 3 cycles 24 slice 348
invisible 2160 cols 4 rank 3 cycles 24 slice 1068
invisible 5760 cols 4 rank 3 cycles 24 slice 2880
invisible 14400 cols 4 rank 3 cycles 24 slice 7200
covers 29568
alphabet 2 one 2 joint 4 two calls 16 shared 2
alphabet 4 one 7 joint 49 two calls 2401 shared 7
```

</details>

<details>
<summary>第4回　独立反証の8検査と、一次の比較の追試（§12）</summary>

[有限計算で支持された予想] 出力の総数は、式から対象外と分かるものの枝刈りや集合を用いた重複処理の分を含む。冒頭のスクリプトは独立反証のもの、二つ目は補題20の末尾の例の追試である。

```python
import itertools as it
from math import gcd
assert __debug__

def ring(name, q, kind):
    if kind == 'residue':
        def add(a, b): return (a + b) % q
        def mul(a, b): return (a * b) % q
    else:
        # a + b*u encoded by a + 2*b, u^2 = 0 or u+1 over F2
        def add(a, b): return a ^ b
        def mul(a, b):
            x,y = a & 1, a >> 1
            z,w = b & 1, b >> 1
            return (x*z) ^ ((x*w ^ y*z) << 1) ^ ((y*w)*(3 if kind=='field4' else 0))
    plus = [[add(x,y) for y in range(q)] for x in range(q)]
    times = [[mul(x,y) for y in range(q)] for x in range(q)]
    for x,y,z in it.product(range(q), repeat=3):
        assert times[x][plus[y][z]] == plus[times[x][y]][times[x][z]]
        assert times[x][times[y][z]] == times[times[x][y]][z]
    def prod(A,B):
        a,b,c,d = A
        u,v,w,z = B
        return (plus[times[a][u]][times[b][w]],plus[times[a][v]][times[b][z]],
                plus[times[c][u]][times[d][w]],plus[times[c][v]][times[d][z]])
    return name,q,prod

def bs_finite(name,q,mm):
    # Enumerate every GL_2 pair, all exact solutions of ba^2=a^3 b.
    # Inverse is unique, so the enumeration includes both inverse letters.
    I=(1,0,0,1)
    gl={}
    for a in it.product(range(q),repeat=4):
        power=[I]
        for d in range(1,q**4+1):
            x=mm(power[-1],a)
            if x == I:
                gl[a]=power
                break
            if x in power: break
            power.append(x)
    exact=0
    lift_counts={}
    for a,pows in gl.items():
        d=len(pows)
        a2,a3=pows[2%d],pows[3%d]
        for b in gl:
            if mm(b,a2)!=mm(a3,b): continue
            exact+=1
            assert gcd(d,6)==1
            t=mm(mm(b,a),gl[b][-1])
            assert mm(t,a)==mm(a,t)
            # Diagonal blocks a_j for j=0,...,k-1, c sends block j to j-1
            orbit=[a]
            while mm(orbit[-1],orbit[-1])!=a:
                x=mm(orbit[-1],orbit[-1])
                assert x not in orbit
                orbit.append(x)
            for j,x in enumerate(orbit):
                x2=mm(x,x)
                assert x2==orbit[(j+1)%len(orbit)]
                assert mm(b,x2)==mm(mm(x2,x),b)
            k=len(orbit)
            lift_counts[k]=lift_counts.get(k,0)+1
    print(f'{name:12} GL2={len(gl):4} tested={len(gl)**2:8} exact={exact:5} nonzero_f=0 lift_k={dict(sorted(lift_counts.items()))}')

def compose(p,q): return [p[j] for j in q]
def inverse(p):
    ans=[None]*len(p)
    for i,j in enumerate(p):
        assert ans[j] is None
        ans[j]=i
    return ans

def perm_diff_rank(p,q):
    # For permutation matrices the integral Smith form of P-Q consists
    # of n-#cycles ones and then zeros, by spanning paths in each cycle.
    r=compose(inverse(q),p)
    seen=[False]*len(p)
    rank=len(p)
    for i in range(len(p)):
        if seen[i]: continue
        rank-=1
        while not seen[i]:
            seen[i]=True
            i=r[i]
    return rank

def bs_pair(m,perm=(0,1,4,3,5,2)):
    n=6*m
    a=[(j+1)%n for j in range(n)]
    b=[None]*n
    for j,l in enumerate(perm):
        for t in range(m):
            b[(j//3)+2*((j%3)*m+t)]=(l//2)+3*((l%2)*m+t)
    return a,b

def bs_approx(m,perm=(0,1,4,3,5,2),quiet=False):
    n=6*m
    a,b=bs_pair(m,perm)
    a2=compose(a,a)
    a3=compose(a,a2)
    y=compose(compose(b,a),inverse(b))
    e=perm_diff_rank(compose(b,a2),compose(a3,b))
    f=perm_diff_rank(compose(y,a),compose(a,y))
    assert e<=6
    if quiet: return (e,f)
    assert e==3 and f==n-2
    print(f'n={n:7} defect={e:2} f={f:7} ratio={f/e:.4f}')

def z4rank(A):
    # #nonzero Smith entries over Z/4. For any matrix M, the
    # minimum number of generators of im M equals this number.
    # Submodules of a k-generated module over Z/4 need <=k generators,
    # so this also gives inner rank and stable inner rank.
    a,b,c,d=A
    if any(x%2 for x in A):
        return 1+int((a*d-b*c)%4!=0)
    return int(any(A))+int((a*d-b*c)%8!=0)

def corner_exhaust(q):
    # E={xy=1}, f=yx-1. Include the h-variants and all support laws.
    # Test every X,Y,H; rank shortcut early-out only on h's support terms.
    name,_,mm=ring('Z/'+str(q), q,'residue')
    mats=list(it.product(range(q),repeat=4))
    def rk(A):
        if q==4:return z4rank(A)
        a,b,c,d=A
        return int(any(A))+int((a*d-b*c)%q!=0)
    def dist(A,B):
        return rk(tuple((x-y)%q for x,y in zip(A,B)))
    times={(X,Y):mm(X,Y) for X in mats for Y in mats}
    low=zero=0
    worst=0
    n=len(mats)
    for H in mats:
        cost={X:dist(times[H,X],X)+dist(times[X,H],X) for X in mats}
        z=dist(times[H,H],H)
        # f has rank <=2, so no triple with support cost>=2 can fail C=1.
        for X in mats:
            if z+cost[X]>=2: continue
            for Y in mats:
                s=z+cost[X]+cost[Y]
                if s>=2: continue
                low+=1
                rhs=s+dist(times[X,Y],H)
                lhs=dist(times[Y,X],H)
                if not rhs: zero+=1
                assert lhs<=rhs
                if rhs: worst=max(worst,lhs/rhs)
    assert worst==1
    print(f'{name:12} all_triples={n**3:9} support_cost<2={low:6} exact={zero:3} max_ratio={worst:g}')

def binary_vectors(k):return range(1<<k)

def gram_world(k):
    # 1,x_1,...,x_k,t, x_i*x_j = delta_ij*t, m^3=0.
    # Exhaust all possible k-by-k coefficient pairings for rank-one
    # factorization of tI_p. A unit pivot cannot factor tI_p for p>=2.
    full=0
    for v in it.product(binary_vectors(k),repeat=k):
        # rows of the right inverse: columns of a dual basis
        dual=[sum(1<<j for j,x in enumerate(v) if (x & w).bit_count()%2)
              for w in binary_vectors(k)]
        if all((1<<i) in dual for i in range(k)):
            full+=1
            assert len(set(dual))==1<<k
    expected=1
    for j in range(k): expected*=(1<<k)-(1<<j)
    assert full==expected
    print(f'dim(m/m^2)={k} all_ordered_tuples={1<<(k*k):6} dual_bases={full:5} i(t)=1 s(t)=1/{k}')

def triangular_world(n):
    # m/m^2 has generators a_1,...,a_n,b_1,...,b_n.
    # m^2 has basis t, a_i*a_j (i<=j), a_i*b_j (i<j).
    # a_i*b_i=t, a_i*b_j=0 for i>j, and b_i*b_j=0.
    # Enumerate every radical product mod m^2 entries of the two
    # factors, which do not matter since m^3=0.
    t=1
    nextbit=2
    pair=[[0]*(2*n) for i in range(2*n)]
    for i in range(n):
        for j in range(i,n):
            pair[i][j]=pair[j][i]=nextbit
            nextbit <<= 1
        for j in range(n):
            val=0
            if j==i: val=t
            elif i<j:
                val=nextbit
                nextbit <<= 1
            pair[i][n+j]=pair[n+j][i]=val
    M=[row[n:] for row in pair[:n]]
    assert all(M[i][i]==t and all(M[i][j]==0 for j in range(i)) for i in range(n))
    size=1<<(2*n)
    # Count exact factorizations tI_2 = (u v)^t (w z) through size 1.
    # all products that equal t must be radical unless a unit pivot,
    # which is excluded by the second nonzero diagonal entry.
    tbl=[[0]*size for _ in range(size)]
    for u in range(1,size):
        i=(u&-u).bit_length()-1
        for w in range(1,size):
            j=(w&-w).bit_length()-1
            tbl[u][w]=tbl[u^(1<<i)][w]^tbl[1<<i][w^(1<<j)]^pair[i][j]
    diag=[{j for j,r in enumerate(row) if r==t} for row in tbl]
    zero=[{j for j,r in enumerate(row) if not r} for row in tbl]
    count=sum(len(diag[u]&zero[v])*len(zero[u]&diag[v]) for u in range(size) for v in range(size))
    assert count==0
    assert sum(map(len,diag))>0
    print(f'n={n} radical_vectors={size:4} tested_quadruples={size**4:13} rank1_tI2={count} rank1_triangular=1')

def centralizer_finite(name,q,mm):
    # Every U with a left inverse is a unit in a finite matrix ring.
    # Its inverse is unique. Enumerate T (including nonunits), U, Z.
    I=(1,0,0,1)
    mats=list(it.product(range(q),repeat=4))
    gl=[]
    for u in mats:
        if any(mm(v,u)==I for v in mats): gl.append(u)
    exact=0
    nonunit=0
    for t in mats:
        t2=mm(t,t)
        witnesses=sum(mm(u,t)==mm(t2,u) for u in gl)
        if not witnesses: continue
        for z in mats:
            if mm(t2,z)!=mm(z,t2): continue
            assert mm(t,z)==mm(z,t)
            exact+=witnesses
            if t not in gl: nonunit+=witnesses
    print(f"{name:12} triples={len(mats)**2*len(gl):10} exact={exact:8} T_nonunit={nonunit:7} nonzero_f=0")

def centralizer_approx(n):
    # T is cycle, U doubles mod n, Z is diagonal parity.
    # Commutators are signed partial permutations in every characteristic.
    assert n>1 and n%2
    t=[(j+1)%n for j in range(n)]
    u=[2*j%n for j in range(n)]
    v=inverse(u)
    z=[j%2 for j in range(n)]
    assert compose(v,u)==list(range(n))
    t2=compose(t,t)
    assert compose(u,t)==compose(t2,u)
    f=sum(z[t[j]]!=z[j] for j in range(n))
    e=sum(z[t2[j]]!=z[j] for j in range(n))
    assert (f,e)==(n-1,2)
    print(f"n={n:7} defect={e} f={f:7} ratio={f/e:g}")

def late_commutator(m,M):
    # The substitution a=x^(2^M) defeats every fixed finite list of
    # additional old relations. Here we explicitly test [b^j a b^-j,a]
    # for 1<=j<=M as the added relations, and j=M+1 as the challenge.
    n=6*m
    _,b=bs_pair(m)
    bi=inverse(b)
    a=[(j+2**M)%n for j in range(n)]
    a2=compose(a,a)
    e=perm_diff_rank(compose(b,a2),compose(compose(a,a2),b))
    assert e<=3*2**M
    y=a
    ranks=[]
    for j in range(1,M+2):
        y=compose(compose(b,y),bi)
        rank=perm_diff_rank(compose(y,a),compose(a,y))
        if j<=M:
            assert rank<=6*(3**j*2**(M-j)-2**M)
        else:
            assert rank>=n+3-9*3**M+4*2**M
        ranks.append(rank)
    denom=e+sum(ranks[:-1])
    print(f'M={M} n={n:6} base={e:3} earlier={str(ranks[:-1]):32} next={ranks[-1]:6} ratio={ranks[-1]/denom:.3f}')

def sparse_relations(L):
    # Complete multiset check of all 2-term versus 3-term sums in the
    # special cyclic quotient. A hash table counts all pairs of multisets.
    q=3**L-2**L
    alpha=3*pow(2,-1,q)%q
    assert pow(alpha,L,q)==1
    vals=[pow(alpha,r,q) for r in range(L)]
    sums={}
    for i,j in it.combinations_with_replacement(range(L),2):
        sums.setdefault((vals[i]+vals[j])%q,[]).append((i,j))
    matches=0
    for a,b,c in it.combinations_with_replacement(range(L),3):
        for i,j in sums.get((vals[a]+vals[b]+vals[c])%q,()):
            assert a==b==c and i==j==(a+1)%L
            matches+=1
    assert matches==L
    total=(L*(L+1)//2)*(L*(L+1)*(L+2)//6)
    print(f"L={L:3} q_bits={q.bit_length():3} multiset_pairs={total:12} exact_matches={matches:3} unexpected=0")

def main():
    print('1. Exhaustive exact Baumslag-Solitar tests and cyclic lift')
    for cfg in [('F2',2,'residue'),('F3',3,'residue'),('F4',4,'field4'),
                ('F5',5,'residue'),('F7',7,'residue'),('Z/4',4,'residue'),
                ('F2[u]/u^2',4,'dual')]:
        bs_finite(*ring(*cfg))
    print('\n2. Approximate permutations over any nonzero commutative ring')
    data=[(bs_approx(5,p,True),p) for p in it.permutations(range(6))]
    best=max(data,key=lambda x:x[0][1]/x[0][0])
    print(f"all {len(data)} block permutations (m=5), first maximizer (defect, f), permutation = {best}")
    for m in (1,2,4,8,16,32,64,256,1024,4096,16384):
        bs_approx(m)
    print('\n3. Exhaustive h-support check for xy=1 => yx=1')
    for q in (2,3,4):
        corner_exhaust(q)
    print('\n4. Nilpotent coefficient rings with compressed tI_k')
    for k in (1,2,3,4):
        gram_world(k)
    print('\n5. Nilpotent triangular counterexamples to diagonal additivity')
    for n in (1,2,3,4,5):
        triangular_world(n)
    print('\n6. Four letters, three equations: VU=1, UT=T^2 U, [T^2,Z]=0')
    for cfg in [('F2',2,'residue'),('F3',3,'residue'),('F4',4,'field4'),
                ('Z/4',4,'residue'),('F2[u]/u^2',4,'dual'),('Z/6',6,'residue')]:
        centralizer_finite(*ring(*cfg))
    for n in (3,5,9,17,33,65,257,1025,4097,65537,262145):
        centralizer_approx(n)
    print('\n7. Earlier commutators added to the original BS equations')
    for M in (0,2,4,6):
        for m in (2048,8192,16384):
            late_commutator(m,M)
    print('\n8. Sparse exponent equalities mod 3^L-2^L (two terms vs three)')
    for L in (3,4,5,6,8,12,16,24,32,48,64,96):
        sparse_relations(L)
    print('\nAll finite checks passed.')
if __name__=='__main__':
    main()
```

```text
1. Exhaustive exact Baumslag-Solitar tests and cyclic lift
F2           GL2=   6 tested=      36 exact=    6 nonzero_f=0 lift_k={1: 6}
F3           GL2=  48 tested=    2304 exact=   48 nonzero_f=0 lift_k={1: 48}
F4           GL2= 180 tested=   32400 exact=  540 nonzero_f=0 lift_k={1: 180, 4: 360}
F5           GL2= 480 tested=  230400 exact=  960 nonzero_f=0 lift_k={1: 480, 4: 480}
F7           GL2=2016 tested= 4064256 exact= 4032 nonzero_f=0 lift_k={1: 2016, 3: 2016}
Z/4          GL2=  96 tested=    9216 exact=   96 nonzero_f=0 lift_k={1: 96}
F2[u]/u^2    GL2=  96 tested=    9216 exact=   96 nonzero_f=0 lift_k={1: 96}

2. Approximate permutations over any nonzero commutative ring
all 720 block permutations (m=5), first maximizer (defect, f), permutation = ((3, 28), (0, 1, 4, 3, 5, 2))
n=      6 defect= 3 f=      4 ratio=1.3333
n=     12 defect= 3 f=     10 ratio=3.3333
n=     24 defect= 3 f=     22 ratio=7.3333
n=     48 defect= 3 f=     46 ratio=15.3333
n=     96 defect= 3 f=     94 ratio=31.3333
n=    192 defect= 3 f=    190 ratio=63.3333
n=    384 defect= 3 f=    382 ratio=127.3333
n=   1536 defect= 3 f=   1534 ratio=511.3333
n=   6144 defect= 3 f=   6142 ratio=2047.3333
n=  24576 defect= 3 f=  24574 ratio=8191.3333
n=  98304 defect= 3 f=  98302 ratio=32767.3333

3. Exhaustive h-support check for xy=1 => yx=1
Z/2          all_triples=     4096 support_cost<2=   392 exact= 13 max_ratio=1
Z/3          all_triples=   531441 support_cost<2=  7734 exact= 73 max_ratio=1
Z/4          all_triples= 16777216 support_cost<2= 80642 exact=145 max_ratio=1

4. Nilpotent coefficient rings with compressed tI_k
dim(m/m^2)=1 all_ordered_tuples=     2 dual_bases=    1 i(t)=1 s(t)=1/1
dim(m/m^2)=2 all_ordered_tuples=    16 dual_bases=    6 i(t)=1 s(t)=1/2
dim(m/m^2)=3 all_ordered_tuples=   512 dual_bases=  168 i(t)=1 s(t)=1/3
dim(m/m^2)=4 all_ordered_tuples= 65536 dual_bases=20160 i(t)=1 s(t)=1/4

5. Nilpotent triangular counterexamples to diagonal additivity
n=1 radical_vectors=   4 tested_quadruples=          256 rank1_tI2=0 rank1_triangular=1
n=2 radical_vectors=  16 tested_quadruples=        65536 rank1_tI2=0 rank1_triangular=1
n=3 radical_vectors=  64 tested_quadruples=     16777216 rank1_tI2=0 rank1_triangular=1
n=4 radical_vectors= 256 tested_quadruples=   4294967296 rank1_tI2=0 rank1_triangular=1
n=5 radical_vectors=1024 tested_quadruples=1099511627776 rank1_tI2=0 rank1_triangular=1

6. Four letters, three equations: VU=1, UT=T^2 U, [T^2,Z]=0
F2           triples=      1536 exact=     240 T_nonunit=    120 nonzero_f=0
F3           triples=    314928 exact=    8640 T_nonunit=   4320 nonzero_f=0
F4           triples=  11796480 exact=   97920 T_nonunit=  48960 nonzero_f=0
Z/4          triples=   6291456 exact=   52224 T_nonunit=  26112 nonzero_f=0
F2[u]/u^2    triples=   6291456 exact=   52224 T_nonunit=  26112 nonzero_f=0
Z/6          triples= 483729408 exact= 2073600 T_nonunit=1555200 nonzero_f=0
n=      3 defect=2 f=      2 ratio=1
n=      5 defect=2 f=      4 ratio=2
n=      9 defect=2 f=      8 ratio=4
n=     17 defect=2 f=     16 ratio=8
n=     33 defect=2 f=     32 ratio=16
n=     65 defect=2 f=     64 ratio=32
n=    257 defect=2 f=    256 ratio=128
n=   1025 defect=2 f=   1024 ratio=512
n=   4097 defect=2 f=   4096 ratio=2048
n=  65537 defect=2 f=  65536 ratio=32768
n= 262145 defect=2 f= 262144 ratio=131072

7. Earlier commutators added to the original BS equations
M=0 n= 12288 base=  3 earlier=[]                               next= 12286 ratio=4095.333
M=0 n= 49152 base=  3 earlier=[]                               next= 49150 ratio=16383.333
M=0 n= 98304 base=  3 earlier=[]                               next= 98302 ratio=32767.333
M=2 n= 12288 base= 12 earlier=[10, 26]                         next= 12282 ratio=255.875
M=2 n= 49152 base= 12 earlier=[10, 26]                         next= 49146 ratio=1023.875
M=2 n= 98304 base= 12 earlier=[10, 26]                         next= 98298 ratio=2047.875
M=4 n= 12288 base= 48 earlier=[42, 102, 180, 296]              next= 12208 ratio=18.275
M=4 n= 49152 base= 48 earlier=[42, 102, 180, 296]              next= 49072 ratio=73.461
M=4 n= 98304 base= 48 earlier=[42, 102, 180, 296]              next= 98224 ratio=147.042
M=6 n= 12288 base=192 earlier=[170, 390, 708, 1168, 1864, 2874] next= 11940 ratio=1.621
M=6 n= 49152 base=192 earlier=[170, 390, 708, 1168, 1868, 2926] next= 48718 ratio=6.564
M=6 n= 98304 base=192 earlier=[170, 390, 708, 1168, 1868, 2926] next= 97858 ratio=13.185

8. Sparse exponent equalities mod 3^L-2^L (two terms vs three)
L=  3 q_bits=  5 multiset_pairs=          60 exact_matches=  3 unexpected=0
L=  4 q_bits=  7 multiset_pairs=         200 exact_matches=  4 unexpected=0
L=  5 q_bits=  8 multiset_pairs=         525 exact_matches=  5 unexpected=0
L=  6 q_bits= 10 multiset_pairs=        1176 exact_matches=  6 unexpected=0
L=  8 q_bits= 13 multiset_pairs=        4320 exact_matches=  8 unexpected=0
L= 12 q_bits= 20 multiset_pairs=       28392 exact_matches= 12 unexpected=0
L= 16 q_bits= 26 multiset_pairs=      110976 exact_matches= 16 unexpected=0
L= 24 q_bits= 39 multiset_pairs=      780000 exact_matches= 24 unexpected=0
L= 32 q_bits= 51 multiset_pairs=     3159552 exact_matches= 32 unexpected=0
L= 48 q_bits= 77 multiset_pairs=    23049600 exact_matches= 48 unexpected=0
L= 64 q_bits=102 multiset_pairs=    95180800 exact_matches= 64 unexpected=0
L= 96 q_bits=153 multiset_pairs=   708158976 exact_matches= 96 unexpected=0

All finite checks passed.
```

```python
from itertools import product

# 2x2 ブロックの上下で、同じ写像 X と独立な Y を使う
def rank(rows):
    P={}
    for x in rows:
        while x:
            v=x.bit_length()
            if v not in P:
                P[v]=x
                break
            x^=P[v]
    return len(P)
for n in (1,2,3):
    pairs=list(product(range(2**n),repeat=n))
    tests=0
    for x,y in product(pairs,repeat=2):
        a=tuple(u^(v<<n) for u,v in zip(x,y))+tuple(u<<n for u in x)
        assert rank(a)>=2*rank(x)
        tests+=1
    print("field blocks",n,tests)

# 補題20の条件3、l=1。P と Q を全て調べる。
def dot(x,y):return (x&y).bit_count()%2
for r in (1,2):
    cnt=0
    for a,b,c,d in product(range(1<<(2*r)),repeat=4):
        if [dot(x,y) for x in (a,b) for y in (c,d)]!=[1,0,0,1]:
            continue
        if not any(dot(x,(y&10)>>1) for x in (a,b) for y in (c,d)):
            cnt+=1
    print("comparisons",r,cnt)
    assert (cnt>0)==(r==2)

# 2 次の積による検査。A1=I、A2=E12。Y と Z の係数の積だけを読み出す。
for n in (1,2,4):
    N=1+4*n+2*n*n
    def wy(i,a,b):return 1+4*n+i*n*n+a*n+b
    def prod1(i,j):
        if j<2*n:i,j=j,i
        if not (i<2*n<=j):return 0
        s,a=divmod(i,n)
        t,b=divmod(j-2*n,n)
        if s==t:return 1<<wy(0,a,b)
        if s==0 and t==1:return 1<<wy(1,a,b)
        return 0
    images=[]
    for i,j in product(range(4*n),repeat=2):
        assert prod1(i,j)==prod1(j,i)
        images.append(prod1(i,j))
    assert rank(images)==2*n*n
    for i,j in product(range(2*n),repeat=2):
        s,a=divmod(i,n)
        t,b=divmod(j,n)
        want=(1<<wy(0,a,b)) if s==t else (0 if s>t else 1<<wy(1,a,b))
        assert prod1(i,2*n+j)==want
    print("test algebra",n,"length",N,"degree two",rank(images))
```

```text
field blocks 1 4
field blocks 2 256
field blocks 3 262144
comparisons 1 0
comparisons 2 480
test algebra 1 length 7 degree two 2
test algebra 2 length 17 degree two 8
test algebra 4 length 49 degree two 32
```

</details>

<details>
<summary>第4回　整数観測表と、厳密性・工学の査読者による別の検算（§§6–12）</summary>

[有限計算で支持された予想] 初めの検算では整数二次行列の対、§2.2 の式の係数と (11) に使う数値を調べた。二つ目は検査を一つ減らした場合、全ての矢を一緒に分ける場合、二つの枠数での復号、命題19と補題20の幅を別の方法で調べた。三つ目は原票の列挙、余りの処理と記憶・時間の上限の数値確認である。所要時間の実測を意味しない。

```python
from itertools import product
from collections import defaultdict
from math import gcd

def mul(x,y):
    a,b,c,d=x
    l,m,n,r=y
    return (a*l+b*n,a*m+b*r,c*l+d*n,c*m+d*r)
def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))
def rk(x,p=0):
    a,b,c,d=x=(tuple(a%p for a in x) if p else x)
    det=a*d-b*c
    return int(any(x))+int(bool(det%p if p else det))
M=list(product(range(-2,3),repeat=4))
I=(1,0,0,1)
O=(0,0,0,0)
# 射影の特殊化後の損失を、二つの等式の違反で払う。
lost=0
for U in M:
    e=rk(sub(mul(U,U),U))
    w=min(rk(U,p) for p in (0,2,3,5,7))
    lost+=(w<rk(U))
    for A in M:
        f=rk(sub(mul(U,A),A))
        assert w+e+f>=rk(A)
print("projection bound",len(M)**2,"specialization losses",lost)
# 像の飽和への整数射影を計算する。
for A in M:
    if rk(A)==1:
        v=next(col for col in (A[::2],A[1::2]) if any(col))
        u,t=(a//gcd(*v) for a in v)
        x,y=next((a,b) for a,b in product(range(-2,3),repeat=2) if a*u+b*t==1)
        P=(u*x,u*y,t*x,t*y)
    else:P=I if any(A) else O
    assert mul(P,P)==P and mul(P,A)==A
    assert all(rk(P,p)==rk(A) for p in (0,2,3,5,7))
print("saturated",len(M))

# §2.2 の一次式表示の全係数を計算。
# 一つの要求の三つの v で X1,Y1 を共有。
for a in (2,3,4,12):
    U=[(1,0,a,1),(0,1,1,-a),(a,1,1,a*a)]
    store=defaultdict(int)
    expected=defaultdict(int)
    for k,v in enumerate(U):
        def x(i):return 1 if i==0 else 3+16*k+2*i
        def y(j):return 2 if j==0 else 4+16*k+2*j
        Q,P=[[] for _ in range(9)],[[] for _ in range(9)]
        for i,j in product(range(9),repeat=2):
            dest=4+81*k+9*i+j
            Q[i].append((y(j),dest,1))
            P[j].append((x(i),dest,1))
        for u,t in enumerate(v):
            Q[0].append((y(0),u,t))
            expected[1,2,u]+=t
        for i in range(9):
            for var,d,c in Q[i]:store[x(i),var,d]+=c
            for var,d,c in P[i]:store[var,y(i),d]-=c
    assert all(store[t]==expected.get(t,0) for t in store)
    assert all(store[t]==expected[t] for t in expected)
    print("homogeneous",a,"support",{k:v for k,v in store.items() if v})
# (3), (11) の数値部分。e は追加幅、z は w0-w*。
total=0
for C,e,z in product((1,2,9,100),range(100),range(50)):
    for a in (1,13):
        L=2*C+1
        M=12*a*(1+C)
        assert (1+C)*a*(2*M*(8*e+z)+8*e)*12<=4*M*M*(6*e+z)
        assert 6*e+z<=12*e+6*z and 2*C<=L
        total+=1
print("price checks",total)
```

```text
projection bound 390625 specialization losses 424
saturated 625
homogeneous 2 support {(1, 2, 0): 3, (1, 2, 1): 2, (1, 2, 2): 4, (1, 2, 3): 3}
homogeneous 3 support {(1, 2, 0): 4, (1, 2, 1): 2, (1, 2, 2): 5, (1, 2, 3): 7}
homogeneous 4 support {(1, 2, 0): 5, (1, 2, 1): 2, (1, 2, 2): 6, (1, 2, 3): 13}
homogeneous 12 support {(1, 2, 0): 13, (1, 2, 1): 2, (1, 2, 2): 14, (1, 2, 3): 133}
price checks 40000
```

```python
from itertools import product, combinations

def subspaces(n,k):
    for piv in combinations(range(n),k):
        cells=[(i,j) for i,p in enumerate(piv)
                      for j in range(p+1,n) if j not in piv]
        for mask in range(1<<len(cells)):
            rows=[1<<p for p in piv]
            for t,(i,j) in enumerate(cells):
                if (mask>>t)&1: rows[i]|=1<<j
            yield rows

def rank(columns):
    piv={}
    for a in columns:
        while a:
            i=a.bit_length()
            if i not in piv:
                piv[i]=a
                break
            a ^= piv[i]
    return len(piv)

def product2(A,B,q=0):
    a,b,c,d=A
    e,f,g,h=B
    T=(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
    return tuple(t%q for t in T) if q else T

def sub(A,B):
    return tuple(a-b for a,b in zip(A,B))

def rank2(A,q=0):
    a,b,c,d=A
    if q:
        return int(any(t%q for t in A))+int(bool((a*d-b*c)%q))
    return int(any(A))+int(bool(a*d-b*c))

I=(1,0,0,1)
O=(0,0,0,0)

# §6. Test the loss on passage from integers to several residue fields,
# without assuming idempotence or even rank preservation.
vals=list(product(range(-2,3),repeat=4))
nontrivial=0
for u in vals:
    e=rank2(sub(product2(u,u),u))
    low=min(rank2(u,q) for q in (2,3,5,7))
    for x in vals:
        f=rank2(sub(product2(u,x),x))
        bound=rank2(x)-f
        assert low>=bound
        if e and low==bound and 0<low<rank2(u): nontrivial+=1
print('6 projection',len(vals)**2,'sharp without idempotence penalty and with rank drop',nontrivial)

# §7.1. Iterate the induced action on the regular column.
for m in (4,6,8):
    P=[]
    for v in product(range(m),repeat=6):
        if sum((-1)**j*x for j,x in enumerate(v))%m!=1:continue
        if len({(v[j]+v[j+3])%m for j in range(3)})>1:continue
        if all((sum(x*v[(i-j)%6] for j,x in enumerate(v))-v[i])%m==0
                 for i in range(6)):
            P.append(sum(v)%m)
    print('7.1 cyclic mod',m,'idempotents',len(P),'augmentations',sorted(P))
    assert sorted(P)==[{4:1,6:3,8:1}[m]]

# §7.2. All two-dimensional T and endpoint matrices over F3.
# Simultaneously force ALL legal B,L for ALL endpoint solutions.
# Solve in span(I,T), not via CRT.
q=3
matrices=list(product(range(q),repeat=4))
times={(a,b):product2(a,b,q) for a in matrices for b in matrices}
gl=[a for a in matrices if rank2(a,q)==2]
ends=[a for a in gl if any(times[d,a]==times[times[a,a],d] for d in gl)]
active=0
for t in matrices:
    Bs={b for b in matrices if any(times[t,b]==times[b,a] for a in ends)}
    Ls={l for l in matrices if any(times[a,l]==tuple(-x%q for x in times[l,t]) for a in ends)}
    C={z for z in matrices if times[t,z]==times[z,t]}
    Ps={tuple((i*x+j*y)%q for x,y in zip(I,t)) for i,j in product(range(q),repeat=2)}
    assert any(all(times[p,b]==b for b in Bs) and
               all(times[l,p]==tuple(-x%q for x in l) for l in Ls)
               for p in Ps)
    for z in C:
        for b in Bs: assert times[z,b] in Bs
    assert all(times[l,b]==O for l,b in product(Ls,Bs))
    active+=int(len(Bs)>1 and len(Ls)>1)
print('7.2 simultaneous',len(ends),'endpoints',len(matrices),'T both active',active)

# §7.2. Z/9, a_s=a_t=1, omega=-1. Endpoints 1-dimensional.
q=9
vectors=list(product(range(q),repeat=2))
def eigenset(t,s):
    a,b,c,d=t
    return [(x,y) for x,y in vectors if ((a-s)*x+b*y)%q==0 and (c*x+(d-s)*y)%q==0]
active=0
for t in product(range(q),repeat=4):
    a,b,c,d=t
    Bs=eigenset(t,1)
    Ls=eigenset((a,c,b,d),-1)
    if len(Bs)==1 or len(Ls)==1:continue
    assert all((x*u+y*v)%q==0 for (x,y),(u,v) in product(Bs,Ls))
    # P=T simultaneously works on every B,L.
    active+=1
print('7.2 Z/9',q**4,'T both active',active)


# §§9.1-9.3. Enumerate all 3x3 binary matrices, images of arbitrary
# X, and a strict corner of fixed dimension d (or 0), no guessing endpoints.
# Any matrix of rank <=s is a pair of left and right multiples of
# one rank-s matrix over a field. Build the sums of these sets exactly.
def action(m,x):
    return sum(((x&row).bit_count()&1)<<j for j,row in enumerate(m))

def mask(m):
    return sum(x<<(3*j) for j,x in enumerate(m))

slices=[set() for _ in range(4)]
for m in product(range(8),repeat=3):
    k=len({action(m,x) for x in range(8)}).bit_length()-1
    for j in range(k,4):slices[j].add(mask(m))
def sums(a,b):
    return {x^y for x in a for y in b}
def price(a,w):
    return min(next(i for i,s in enumerate(slices) if w^x in s) for x in a)
for d in (0,1,2,3):
    free=sums(slices[d],slices[d])
    prices=[]
    for r in (1,2,3):
        arr=free
        costs=[price(arr,mask((1,2,4)))]
        for x in (1,2,3):
            arr=free
            for i in range(r):arr=sums(arr,slices[x])
            costs.append(x+price(arr,mask((1,2,4))))
        prices.append(min(costs))
    assert prices==[(max(3-2*d,0)+r-1)//r for r in (1,2,3)]
    print('9.3 field binary b=3',d,prices)

# §9.4. Run both decoders on F2^b vectors instead of multiplying matrices.
# Every pair of two-bit endomorphisms, among them noncommuting pairs.
from functools import lru_cache
def test_decoder(Z,n):
    s=2*len(Z)+2
    def power(x,r):return x>>(2*r)
    def swap(x):
        digs=[(x>>(2*i))&3 for i in range(n)]
        digs[0],digs[-1]=digs[-1],digs[0]
        for i,z in enumerate(Z):
            digs[2*i+1]^=action(z,digs[2*i+2])
        return sum(t<<(2*i) for i,t in enumerate(digs))
    def E(x,j,a,b):
        return power(swap(power(swap(power(x,b-1)),j-1)),j-a)
    def read(x,j,i):
        y=0
        for k in range(1,j+1):
            if i==0:
                u=E(x,j,1,k)
                y^=E(power(swap(u),j-1)^swap(power(u,j-1)),j,k,1)
            else:y^=E(swap(E(x,j,2*i+1,k)),j,k,2*i)
        return y
    def pr(x,j):
        return read(x,j,0)
    for j in range(2*n):
        x=1<<j
        assert swap(swap(x))==x
        assert pr(x,n)==x
        if n==s:assert pr(x,s+1)==0
        for i,z in enumerate(Z,1):
            w=power(x,1)
            y=pr(read(x,s,i),s)^w^pr(w,s)
            y^=pr(y,s+1)^pr(read(x,s+1,i),s+1)
            assert y==action(z,1<<(j%2))<<(j-j%2)
    return 2*n

all2=list(product(range(4),repeat=2))
for n in (6,7):
    print('9.4 binary blocks',n,'basis vectors',sum(test_decoder(z,n) for z in product(all2,repeat=2)))


# §12.2 n=2. Search tI_p=UV of width r via the row space of U.
# For radical factors only their linear parts contribute. A k-linear
# dependence among rows prevents tI_p. By GL_p, RREF is exhaustive.
# Basis a1,a2,b1,b2. Output basis t,a1^2,a1a2,a2^2,a1b2.
forms=[[2,4,1,16],[4,8,0,1],[1,0,0,0],[16,1,0,0]]
for p,r in ((2,1),(3,2)):
    for gram in (False,True):
        def column(u,i):
            w=(u>>(4*(i//4)))&15
            if gram:return (w>>(i%4))&1
            ans=0
            for j in range(4):
                if (w>>j)&1:ans^=forms[i%4][j]
            return ans
        table=[[column(u,i) for i in range(4*r)] for u in range(1<<(4*r))]
        goals=[1<<(5*i) for i in range(p)]
        total=success=0
        for rows in subspaces(4*r,p):
            total+=1
            images=[sum(v<<(5*i) for i,v in enumerate(col)) for col in zip(*(table[u] for u in rows))]
            success+=rank(images+goals)==rank(images)
        print('12.2',('gram' if gram else 'triangular'),p,r,total,success)
        assert success==(total if gram else 0)

# §12.3. ME1N=I, ME2N=0 where E1=I and E2=direct sum of E12.
# Such M exists iff im N intersects E2(im N) trivially.
for l,r in ((1,1),(1,2),(2,2),(2,3),(2,4)):
    total=success=0
    for rows in subspaces(2*r,2*l):
        total+=1
        e=[(u&0xAA)>>1 for u in rows]
        success+=rank(rows+e)==len(rows)+rank(e)
    print('12.3 coefficient comparison l,r',l,r,total,success)
    assert bool(success)==(r>=2*l)


# §10. Direct entry formula from the last differing bit, no tensor matrices.
# Select the alternative representation 1+2+... if a < N.
for n in (1,2,4,8,16,32,64):
    idx=range(n)
    def entry(i,j,a):
        if i==j:
            return int(a==n)
        shift=((i^j)&-(i^j)).bit_length()-1
        flag=(n//2)>>shift
        choose=(a==n) or bool(a&flag)
        sign=((i&j)>>(shift+1)).bit_count()+((i>>shift)&1)
        return (-1)**sign*choose
    P=[[entry(i,j,n) for j in idx] for i in idx]
    for a in range(n+1):
        V=[[entry(i,j,a) for j in idx] for i in idx]
        for i in idx:
            for j in range(i,n):
                assert sum(P[i][k]*V[j][k]+V[i][k]*P[j][k] for k in idx)==2*a*(i==j)
    print('10 entrywise signs',n,'weights',n+1)

# §§9.2,11. Verify the visible witness of the prefix trick over the
# regular permutation group GL_2(F_2), with non-involutory v.
from math import lcm,gcd
perms=list(__import__('itertools').permutations(range(3)))
u=(1,2,0)
for B,N in [(1,1),(2,6),(3,1008)]:
    size=N+1
    R=list(product(range(size),perms))
    def tr(x,k):
        i,p=x
        return ((i+k)%size if p==(0,1,2) else i,p)
    def action3(x,k):
        i,p=x
        return i,tuple((j+k)%3 for j in p)
    def comm(x):
        return action3(tr(action3(tr(x,-1),-1),1),1)
    seen=set()
    lens=[]
    for i in R:
        if i not in seen:
            j=i
            m=0
            while j not in seen:
                seen.add(j)
                j=comm(j)
                m+=1
            if m>1:lens.append(m)
    assert lens==[size,size] and all(gcd(n,N)==1 for n in lens)
    print('9.2 hidden prefix',B,'commutator nontrivial orbits',lens)

# §12.1. Arbitrary short signed relations. Require a cyclic cut converting
# a modular zero into an EXACT ordinary integer identity at that shift.
from itertools import combinations_with_replacement
for L in (6,12,24):
    q=3**L-2**L
    a=3*pow(2,-1,q)%q
    weights=[3**i*2**(L-1-i) for i in range(L)]
    sums={}
    for k in range(1,5):
        for v in combinations_with_replacement(range(L),k):
            t=sum(weights[i] for i in v)%q
            sums.setdefault(t,[]).append(v)
    pairs=bad=0
    for bucket in sums.values():
        for v,w in combinations(bucket,2):
            pairs+=1
            if not any(sum(weights[(i+s)%L] for i in v)==sum(weights[(i+s)%L] for i in w)
                       for s in range(L)):bad+=1
    print('12.1 signed relations L',L,'pairs',pairs,'no exact cut',bad)
    if L>=12:assert bad==0
```

```text
6 projection 390625 sharp without idempotence penalty and with rank drop 24640
7.1 cyclic mod 4 idempotents 1 augmentations [1]
7.1 cyclic mod 6 idempotents 1 augmentations [3]
7.1 cyclic mod 8 idempotents 1 augmentations [1]
7.2 simultaneous 9 endpoints 81 T both active 12
7.2 Z/9 6561 T both active 972
9.3 field binary b=3 0 [3, 2, 1]
9.3 field binary b=3 1 [1, 1, 1]
9.3 field binary b=3 2 [0, 0, 0]
9.3 field binary b=3 3 [0, 0, 0]
9.4 binary blocks 6 basis vectors 3072
9.4 binary blocks 7 basis vectors 3584
12.2 triangular 2 1 35 0
12.2 gram 2 1 35 35
12.2 triangular 3 2 97155 0
12.2 gram 3 2 97155 97155
12.3 coefficient comparison l,r 1 1 1 0
12.3 coefficient comparison l,r 1 2 35 29
12.3 coefficient comparison l,r 2 2 1 0
12.3 coefficient comparison l,r 2 3 651 0
12.3 coefficient comparison l,r 2 4 200787 136177
10 entrywise signs 1 weights 2
10 entrywise signs 2 weights 3
10 entrywise signs 4 weights 5
10 entrywise signs 8 weights 9
10 entrywise signs 16 weights 17
10 entrywise signs 32 weights 33
10 entrywise signs 64 weights 65
9.2 hidden prefix 1 commutator nontrivial orbits [2, 2]
9.2 hidden prefix 2 commutator nontrivial orbits [7, 7]
9.2 hidden prefix 3 commutator nontrivial orbits [1009, 1009]
12.1 signed relations L 6 pairs 48 no exact cut 0
12.1 signed relations L 12 pairs 168 no exact cut 0
12.1 signed relations L 24 pairs 624 no exact cut 0
```

```python
from itertools import product
assert __debug__

# (21) 二次行列。独立な原票をすべて入力し、異なる出力を数える。
# p=0 は整数、p=2 は二元体。整数の原票には各座標2ビットを使う。
for p, nu, entries in [(2, 1, (0, 1)), (0, 2, (-1, 0, 1))]:
    counts = [0, 0, 0]
    for a, b, c, d in product(entries, repeat=4):
        det = a*d - b*c
        rank = 2 if (det % p if p else det) else int(any((a, b, c, d)))
        outputs = set()
        for x, y in product(range(2**nu), repeat=2):
            u, v = a*x + b*y, c*x + d*y
            outputs.add((u % p, v % p) if p else (u, v))
        assert len(outputs) >= 2**(nu*rank)
        counts[rank] += 1
    print("p", p, "matrices", sum(counts), "by rank", counts)

# (18) 稼働する先頭 m 座標から二対の部分置換で恒等を取り出す。
# 各基底の像を直接合成。None は零に写すことを表す。
sizes = (1, 2, 3, 5, 7, 13, 27, 97, 512)
tests = 0
for k in sizes:
    for b in sorted({k, k+1, 2*k-1, 2*k, 3*k-1, 5*k+9}):
        m = k*(b//k)
        assert b-m <= m
        for i in range(b):
            out = []
            for start, length in ((0, m), (m, b-m)):
                j = i-start if start <= i < start+length else None
                if j is not None and 0 <= j < m and j < length:
                    out.append(start+j)
            assert out == [i]
        tests += 1
print("block sizes", len(sizes), "batches", tests)

# §11.2 一節点で係数表5個、配列10本、語の処理10(ell+1)回とした見積もり。
# 数式に値を代入して上限と比較する。実行時間の計測ではない。
tests = 0
for N, b, nu in product((1, 10, 50, 100), (2, 3, 31, 2**10, 2**100), (1, 8)):
    ell = 1 + b.bit_length()
    W = nu + 8*(N+1)*(ell+N+2)
    memory = 5*N*b*(ell + ell*(ell+2)) + 10*N*b*W
    work = 10*(ell+1)*N*b*100*W**2
    assert memory <= 64*(N+1)**2*b*W**2
    assert work <= 1024*(N+1)**3*b*W**4
    tests += 1
print("resource bounds", tests)
```

```text
p 2 matrices 16 by rank [1, 9, 6]
p 0 matrices 81 by rank [1, 32, 48]
block sizes 9 batches 50
resource bounds 40
```

</details>

<details>
<summary>第1回の有限検算　単純因子と整数条件</summary>

[有限計算で支持された予想] ここで照合するのは各式の有限例。Python 3.12 の標準ライブラリで各ブロックを個別に実行する。先に二元体の行列を全列挙し、二式の最小階数を比べる。B は全ジェットを次数14まで検査する。C は2次の整数行列の係数を $`-4`$ から4まで動かし、二式それぞれで特異になる個数を数える。最後は切断微分の残差と (1) のサイズの和を検査する。次の独立検算は原点と整数で実際に積と行列式を作る。最後の行は $`m=1`$ での別の式 $`[A,B]C=P(A)F(X)`$ を試す。整数一件では $`f=0`$ と同値で、二件以上では符号つき置換行列になる交換子を使い $`C`$ で右辺を実現できる。巨大な二次式の表そのものの全列挙や決定不能性の実験的確認は行っていない。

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

[有限計算で支持された予想] §1 の最小値を核の個数から検査し、ジェットの持ち上げ木も別に調べる。(1) の $`m=b=2`$ では行列単位と隅の作用を全成分 $`[-2,2]`$ で試す。隅に限らないと $`X^2=-I`$ を誤って許す。(2) の $`2X=aI`$ は各要求の代表の変数対で係数の相殺を直接調べる。$`a`$ が奇数のときは有理数で復元し、分母が残ることを確かめる。最後の行では整数の一枠で特殊化の損を測る。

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

[有限計算で支持された予想] 前半は置換の巡回数、後半は語の計算、別の置換、Cauchy 行列、有限商の拡大と自己同型群全体での調査。後半の $`W_i`$ は $`[x_i,x]`$。混合標数では像の長さを分子で表示する。最後の5種類では同じ加群の可逆な三つ組を全列挙し $`i=1,2,3`$ で出力差と関係誤差の比を測る。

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

[有限計算で支持された予想] 列消去、分数上のブロック行列、双対数上の全可逆三つ組、形式逆の延長、三組の端点、指数2の拡大を検算した。この拡大では追加の位数2の元が $`x`$ を逆にし $`u`$ を固定する。末尾は巡回を逆転する $`t`$ と端点の検査。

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

<details>
<summary>第3回の長さと幅、片逆、非可逆な操作の拡張（Python 3、標準ライブラリ）</summary>

[有限計算で支持された予想] 一つ目では (9) を実現する全ての幅1の因子を列挙。後半は二次行列の片逆の試験で、$`h`$ は法2と3で全数、法4では対角と左上・右下が零で右上が非零の場合を用いる。三変数の試験では二次の置換後の像を列挙する。二つ目は §5.3 の構成を冪零部つきで計算する。$`\mathbb Z/12`$ では周期部分の $`e`$ を4倍の射影に取り、自由でない直和因子を含める。最後は法2、3、4、6 の二次の $`u,x`$ を全列挙し、合格数、非零で冪零な数、非自明な $`e`$ を持つ数を表示。

```python
from itertools import product
from fractions import Fraction

# ふたつの長さ4の局所環。元は a+b*t、前者の a,b は F2[r]/r²、後者では Z/4。
def tests(mixed):
    def add4(x,y):
        return (x+y)%4 if mixed else x^y
    def mul4(x,y):
        return x*y%4 if mixed else ((x%2)*y)^((y%2)*(x&2))
    def add(x,y):
        return add4(x%4,y%4)+4*add4(x//4,y//4)
    def mul(x,y):
        a,b=x%4,x//4
        c,d=y%4,y//4
        return mul4(a,c)+4*add4(mul4(a,d),mul4(b,c))
    elems=range(16)
    inv={a:next(b for b in elems if not add(a,b)) for a in elems}
    def sub(x,y):
        return add(x,inv[y])
    def price(x):
        return 0 if x==0 else 1 if x==8 else 2  # s の2倍、同型類は本文で証明
    widths=sum([mul(a,c),mul(a,d),mul(b,c),mul(b,d)]==[8,0,0,8]
               for a,b,c,d in product(elems,repeat=4))
    assert widths and mul(2,4)==8 and mul(2,2)==mul(4,4)==0
    print("mixed",mixed,"one-column factorizations",widths)
    # 一般の h で全ての片逆、左右の補正と15種類の非零係数
    peak,ok=Fraction(0),0
    for h,x,y in product(elems, repeat=3):
        err=[sub(mul(x,y),h),sub(mul(h,h),h)]
        err += [sub(mul(v,h),v) for v in (x,y)]*2
        target=sub(mul(y,x),h)
        total=sum(map(price,err))
        if not total:
            assert not target
            ok+=1
        else:
            peak=max(peak,Fraction(price(target),total))
        assert all(price(mul(c,target))<=price(target) for c in elems)
    print("triples",16**3,"exact",ok,"peak",str(peak))

tests(False)
tests(True)

# 全ての F2, F3 の 2 次行列。 Z/4 は h を非単元が対角の例と非対角に絞る
def mat_tests(q):
    d=list(product(range(q),repeat=4))
    ix={x:j for j,x in enumerate(d)}
    def mul(x,y):
        a,b,c,e=x
        r,s,t,u=y
        return ix[((a*r+b*t)%q,(a*s+b*u)%q,(c*r+e*t)%q,(c*s+e*u)%q)]
    def rank(x):
        if not any(x):
            return 0
        a,b,c,e=x
        if q==4 and not any(v%2 for v in x):
            return 1+((a*e-b*c)//4)%2
        return 1+int((a*e-b*c)%q!=0)
    R=[[rank(tuple((a-b)%q for a,b in zip(x,y))) for y in d] for x in d]
    P=[[mul(x,y) for y in d] for x in d]
    rows=range(len(d))
    trial=rows if q!=4 else [j for j,(a,b,c,e) in enumerate(d)
                             if (not b and not c) or (b and not a and not e)]
    count=exact=0
    best=Fraction(0)
    for h in trial:
        g=R[P[h][h]][h]
        cost=[R[P[v][h]][v]+R[P[h][v]][v] for v in rows]
        for x in rows:
            for y in rows:
                e=R[P[x][y]][h]+cost[x]+cost[y]+g
                f=R[P[y][x]][h]
                count+=1
                assert f<=e+g
                if e==0:
                    exact+=1
                elif f>best*e:
                    best=Fraction(f,e)
    print("base",q,"triples",count,"exact",exact,"peak",str(best))
for q in (2,3,4):
    mat_tests(q)

# 一次係数を二次行列で置換して三変数の下界を検査
for q in (2,3,5):
    def image(v):
        a,b,c,d,e,f=v
        return (c-f,d,-a,b*(-1)+e,b,-c)
    # ブロック [0,I,-E12; -I,0,E21; E12,-E21,0] をそのまま計算
    im={tuple(z%q for z in image(v)) for v in product(range(q),repeat=6)}
    assert len(im)==q**6
    print("skew",q,"image",len(im))
for a in range(2,13):
    q=2**a
    assert {q//2*i%q for i in range(q)}=={0,q//2}
print("length denominator",list(range(2,13)))
```

```text
mixed False one-column factorizations 96
triples 4096 exact 9 peak 1
mixed True one-column factorizations 96
triples 4096 exact 9 peak 1
base 2 triples 4096 exact 13 peak 1
base 3 triples 531441 exact 73 peak 1
base 4 triples 1835008 exact 101 peak 1
skew 2 image 64
skew 3 image 729
skew 5 image 15625
length denominator [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
```

```python
from itertools import product
from math import gcd

# 各行に高々一つの非零成分を持つ行列を (列,値) で表す。零行の列は0。
def test(p,q,n,mixed):
    k=1
    while pow(p,k,n)!=1:
        k+=1
    base,unit=(12,4) if mixed else (5,1)
    z=(0,0)
    d=n+p
    def times(a,b):
        def entry(j,v):
            l,w=b[j]
            w=w*v%base
            return (l,w) if w else z
        return tuple(entry(*r) for r in a)
    def one(d):
        return tuple((i,1) for i in range(d))
    def power(x,l):
        out=one(len(x))
        while l:
            if l%2: out=times(out,x)
            x,l=times(x,x),l//2
        return out
    def diag(arr):
        return tuple((i+j*d,v) if v else z
                     for j,a in enumerate(arr) for i,v in a)
    def perm(r):
        return tuple((r*i%n,1) for i in range(n))+one(d)[n:]
    # x は位数 n の部分と冪零度 p の部分をもつ。u は添字に q/p を掛ける。
    x=tuple(((i-1)%n,unit) for i in range(n))+(z,)+tuple((i-1,1) for i in range(n+1,d))
    u,v=perm(p*pow(q,-1,n)%n),perm(q*pow(p,-1,n)%n)
    e=power(x,n*(1+p//n))
    assert times(e,e)==e and times(u,v)==one(d)
    assert times(times(u,power(x,p)),v)==power(x,q)
    assert all(times(power(x,p),power(x,j))==power(x,j+p) for j in range(n))
    # x の nilpotent 部分を残したまま第一組に入れる
    X=diag([power(x,pow(p,j)) for j in range(k)])
    Y=diag([times(e,power(x,(-pow(p,j))%n)) for j in range(k)])
    E=diag([e]*k)
    U,V=(diag([a]*k) for a in (u,v))
    def shift(step):
        return tuple((i+((j+step)%k)*d,v) if v else z for j in range(k) for i,v in e)
    A,A1=shift(1),shift(-1)
    B,B1=times(U,A),times(A1,V)
    assert X[:d]==x and times(U,V)==one(d*k)
    for a,b in ((X,Y),(A,A1),(B,B1)):
        assert times(a,b)==times(b,a)==E
    assert times(times(A,X),A1)==power(X,p)
    assert times(times(B,X),B1)==power(X,q)
    assert times(A,B)==times(B,A) and times(U,E)==times(B,A1)
    assert times(times(U,power(X,p)),V)==power(X,q)
    for j in range(1,9):
        a=power(X,p)
        b=times(times(power(U,j),a),power(V,j))
        assert times(a,b)==times(b,a)
    return d,k,sum(v!=0 for i,v in E)
for p,q in ((2,3),(3,5),(5,7)):
    for mixed in (False,True):
        rows=[(n,*test(p,q,n,mixed)) for n in range(2,26) if gcd(n,p*q)==1]
        print(p,q,mixed,"count",len(rows),"max blocks",max(rows,key=lambda row:row[2]))
# 有限行列全数調査。2×2 の x に可逆性を仮定しない
def all_pairs(l,p,q):
    mats=list(product(range(l),repeat=4))
    def mul(m,n):
        a,b,c,d=m
        e,f,g,h=n
        return ((a*e+b*g)%l,(a*f+b*h)%l,(c*e+d*g)%l,(c*f+d*h)%l)
    I=(1,0,0,1)
    invertible={u:v for u in mats for v in mats if mul(u,v)==I}
    count=nil=nonunit=0
    for x in mats:
        powers=[I]
        while True:
            y=mul(powers[-1],x)
            if y in powers:
                j=powers.index(y)
                break
            powers.append(y)
        period=len(powers)-j
        def f(r):
            return powers[r] if r<j else powers[j+(r-j)%period]
        e=f(period*(j+1))
        for u,v in invertible.items():
            def conj(z):
                return mul(mul(u,z),v)
            if conj(f(p))!=f(q): continue
            assert mul(f(p),e)==f(p) and conj(e)==e
            assert gcd(period,p*q)==1
            z=f(p)
            for _ in range(6):
                z=conj(z)
                assert mul(z,f(p))==mul(f(p),z)
            count+=1
            nil+=int(not any(e) and any(x))
            nonunit+=int(e!=I and any(e))
    print("all",l,p,q,count,nil,nonunit)
for l in (2,3,4,6):
    for p,q in ((2,3),(5,7)):
        all_pairs(l,p,q)
```

```text
2 3 False count 8 max blocks (25, 27, 20, 500)
2 3 True count 8 max blocks (25, 27, 20, 500)
3 5 False count 12 max blocks (19, 22, 18, 342)
3 5 True count 12 max blocks (19, 22, 18, 342)
5 7 False count 16 max blocks (23, 28, 22, 506)
5 7 True count 16 max blocks (23, 28, 22, 506)
all 2 2 3 36 18 6
all 2 5 7 48 18 6
all 3 2 3 528 384 48
all 3 5 7 912 384 96
all 4 2 3 2976 2592 192
all 4 5 7 7680 6048 384
all 6 2 3 19008 10080 8352
all 6 5 7 43776 10080 26496
```

</details>

<details>
<summary>第3回の反証、別の係数での再計測、修復（Python 3、標準ライブラリ）</summary>

[有限計算で支持された予想] 一つ目が独立反証担当の検算。円分整数のまま群の全要素を使い、位置の計算は9種類の $`n,P`$ で照合した。二つ目は標数139での各群元の計算、基底列での射影と、別のテンソルでの線形関係の再計測。三つ目は §5.5 の $`P'`$ を各時刻・各列で乗算し、予測した違反と比較する。$`48^{|T|}`$ 次の全行列の生成は行わず、各因子、位置、和の相殺を個別に検査した。一般の拡張に対する量称は紙上の論証に依る。

```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd
from random import Random

rng = Random(147003)


def group_checks():
    """Exact principal-series calculations in Z[z]/(1+...+z^22)."""
    q = 47
    Hsize = q * (q*q - 1) // 2
    inf = q
    inv = [0] + [pow(a, -1, q) for a in range(1, q)]
    base = next(g for g in range(2, q) if len({pow(g, k, q) for k in range(q-1)}) == q-1)
    log = {pow(base, k, q): k % 23 for k in range(q-1)}
    assert all(log[r] == log[q-r] for r in range(1, q))

    def canon(a, b, c, d):
        g = a % q, b % q, c % q, d % q
        return min(g, tuple(-x % q for x in g))

    def mul(g, f):
        a, b, c, d = g
        e, j, k, l = f
        return canon(a*e+b*k, a*j+b*l, c*e+d*k, c*j+d*l)

    I = (1, 0, 0, 1)
    u = (1, 1, 0, 1)
    v = (1, 0, 1, 1)
    group, seen = [I], {I}
    for g in group:
        for h in (u, v):
            gh = mul(g, h)
            if gh not in seen:
                seen.add(gh)
                group.append(gh)
    assert len(group) == Hsize == 51888
    assert all((a*d-b*c) % q == 1 for a, b, c, d in group)

    def vector_image(g, z):
        a, b, c, d = g
        r, s = (a, c) if z == inf else ((a*z+b) % q, (c*z+d) % q)
        if not s:
            return inf, log[r]
        return r*inv[s] % q, log[s]

    def fixed(g):
        a, b, c, d = g
        out = [log[a]] if c == 0 else []
        for z in range(q):
            if (c*z*z+(d-a)*z-b) % q == 0:
                out.append(log[(c*z+d) % q])
        return tuple(sorted(out))

    for _ in range(2048):
        f, g, z = rng.choice(group), rng.choice(group), rng.randrange(q+1)
        y, cy = vector_image(g, z)
        x, cx = vector_image(f, y)
        assert vector_image(mul(f, g), z) == (x, (cx+cy) % 23)

    # Accumulate common data for the exact character Gram matrix and projectors.
    hist, data, counts = Counter(), Counter(), Counter()
    for g in group:
        a, b, c, d = g
        exps = fixed(g)
        assert fixed(canon(a, base*b, inv[base]*c, d)) == exps
        counts[len(exps)] += 1
        if len(exps) == 1:
            assert exps == (0,)
        if len(exps) == 48:
            assert g == I
        if not exps:
            continue
        hist[exps] += 1
        y, s = vector_image(g, inf)
        for exp in exps:
            data[y, s, exp] += 1
    assert counts[1] == 2208
    rank_one_proj = Hsize // 48
    for i, j in product(range(1, 12), repeat=2):
        gram = [0]*23
        for exps, mult in hist.items():
            for a in exps:
                for b in exps:
                    gram[(i*a-j*b) % 23] += mult
        gram[0] -= (i == j)*Hsize
        assert len(set(gram)) == 1
        col = [[0]*23 for _ in range(q+1)]
        for (y, s, exp), mult in data.items():
            col[y][(i*s-j*exp) % 23] += mult
        col[inf][0] -= (i == j)*rank_one_proj
        assert all(len(set(c)) == 1 for c in col)
    # A central operator is determined by its value on the infinity vector,
    # since the monomial action is transitive on the coordinate lines.
    assert [l for l in range(1001) if 48**l == 48] == [1]
    print("H = PSL2(47):", len(group), "elements, fixed-line histogram", sorted(counts.items()))
    print("  121/121 character inner products and 121/121 central projector actions verified exactly.")
    print("  All outer diagonal conjugates preserve fixed eigenvalue exponents; 2048 monomial product checks.")


def table(n, p):
    assert p >= 3 and p % 2 and n >= 3
    m = 1
    while pow(2, m, p) != 1:
        m += 1
    T = list(product(range(p), range(m), range(n)))
    powers = [pow(2, j, p) for j in range(m)]

    def mul(s, t):
        u, j, x = s
        w, k, y = t
        return (u+powers[j]*w) % p, (j+k) % m, (x+y) % n

    def inv(s):
        u, j, x = s
        return -u*powers[-j % m] % p, -j % m, -x % n

    def tau(s):
        u, j, x = s
        return u*powers[-j % m] % p

    a, d, v = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    return T, mul, inv, tau, a, d, v


# Values are L, M, Q and the outgoing sign C.
values = {"O": (0, 0, 0, 1), "L++": (1, 0, 0, 1), "L-+": (-1, 0, 0, 1),
          "L+-": (1, 0, 0, -1), "M++": (0, 1, 0, 1),
          "M+-": (0, 1, 0, -1), "R++": (0, 0, 1, 1)}
for marker in ("Aa", "Ba", "Av", "Bv"):
    values[marker] = values["O"]
assert len(values) == 11


def symbol(n, p, x, time, hole=None):
    if hole == x:
        return "O"
    negative = (hole is not None and time == p-1 and x < hole)
    if x == 0:
        if negative:
            assert not (time % 2)
            return "L+-"
        return "L-+" if time % 2 else "L++"
    if x == n-1:
        assert not negative
        return "R++"
    return "M+-" if negative else "M++"


def config_checks():
    cases = ((3, 3), (4, 5), (5, 9), (7, 15), (11, 31), (19, 63),
             (20, 127), (5, 257), (7, 511))
    checks = marker_pairs = patches = 0
    for n, p in cases:
        T, mul, inv, tau, a, d, v = table(n, p)
        N, m = len(T), len(T)//(n*p)
        assert mul(mul(d, a), inv(d)) == mul(a, a)
        assert mul(a, v) == mul(v, a) and mul(d, v) == mul(v, d)
        assert Counter(map(tau, T)) == Counter({t: m*n for t in range(p)})
        assert all(mul(s, inv(s)) == T[0] == mul(inv(s), s) for s in T)
        assert all(tau(mul(s, a)) == (tau(s)+1) % p for s in T)
        assert all(mul(s, v)[2] == (s[2]+1) % n for s in T)
        assert all(mul(mul(s, d), inv(d)) == s for s in T)
        prior, nxt = {s: mul(s, inv(v)) for s in T}, {s: mul(s, a) for s in T}
        for i in (None, *range(1, n-1)):
            cells = {s: values[symbol(n, p, s[2], tau(s), i)] for s in T}
            errors = []
            hits = 0
            for s in T:
                L, M, Q, C = cells[s]
                Cm = cells[prior[s]][3]
                assert C*C == 1
                if cells[nxt[s]][:3] != (-L*C, Cm*M*C, Cm*Q):
                    errors.append(s)
                if L:
                    t = s
                    res = L
                    for j in range(1, n):
                        t = mul(t, v)
                        res *= cells[t][2 if j == n-1 else 1]
                    hits += bool(res)
            assert len(errors) == (m if i is None else 0)
            assert all(tau(s) == p-1 and s[2] == 0 for s in errors)
            assert hits == (N//n if i is None else 0)
            checks += N
        # Check all positions and shifts for small T, sample full traversals on larger T.
        positions = T if N <= 100 else rng.sample(T, min(7, N))
        shifts = T if N <= 100 else rng.sample(T, min(11, N))
        for q in positions:
            for X in (a, v):
                unique = mul(mul(q, X), inv(q))
                candidates = shifts if N <= 100 else shifts+[T[0], unique]
                for w in candidates:
                    marker_pairs += 1
                    r = mul(inv(q), mul(w, q))
                    if r == T[0]:
                        assert w == T[0]
                    elif r == X:
                        assert w == unique
                    else:
                        # A at identity, B at r. All other cells are neutral.
                        good = not (mul(T[0], X) == r)
                        bad = mul(inv(q), mul(w, q)) == r
                        assert good and bad
                assert mul(unique, q) == mul(q, X)
        # The number of exceptional primary sectors must be identical at all old sites.
        for q in positions:
            assert sum(mul(inv(t), q)[2] == 0 for t in T) == N//n
        # Each fixed position, after arbitrary multiplication by w, sees exactly N/p seams.
        for j in range(4):
            J = rng.sample(T, min(n-3, 2+j))
            w = rng.choice(T)
            count, bad = Counter(), 0
            for t in T:
                z = inv(mul(w, t))
                obs = [mul(z, s) for s in J]
                seam = False
                for s0, s in zip(J, obs):
                    if tau(s) == p-1:
                        count[s0] += 1
                        seam = True
                if seam:
                    bad += 1
                    continue
                free = set(range(1, n-1)).difference(s[2] for s in obs)
                i = min(free)
                assert all(symbol(n, p, s[2], tau(s), i) == symbol(n, p, s[2], tau(s))
                           for s in obs)
                patches += 1
            assert all(count[s] == N//p for s in J) and bad <= len(J)*N//p
        print("  n=%2d p=%3d height=%2d |T|=%6d  bad seam=%d  f hits=%d  repairs=%d" %
              (n, p, m, N, m, N//n, n-2))
    print("  Exactly checked", checks, "time cells,", marker_pairs, "shift/marker cases,",
          patches, "nonseam observation patches.")


def cluster(labels):
    l = len(labels)
    N = len(labels[0])
    groups = [[i] for i in range(l)]
    J = set()
    while True:
        for a, b in combinations(range(len(groups)), 2):
            j, k = groups[a][0], groups[b][0]
            diff = [x for x in range(N) if x not in J and labels[j][x] != labels[k][x]]
            if len(diff) < l-1:
                J.update(diff)
                groups[a] += groups[b]
                del groups[b]
                break
        else:
            break
    assert len(J) <= (l-1)*(l-2)
    for g in groups:
        assert all(len({labels[i][x] for i in g}) == 1 for x in range(N) if x not in J)
    for g, h in combinations(groups, 2):
        assert sum(labels[g[0]][x] != labels[h[0]][x] for x in range(N) if x not in J) >= l-1
    return J, groups


def span(rows, p):
    """Canonical RREF for a row space. Columns are the terms being summed."""
    basis = {}
    for row in rows:
        v = list(row)
        for c in sorted(basis):
            if v[c]:
                v = [(x-v[c]*y) % p for x, y in zip(v, basis[c])]
        if any(v):
            pivot = next(c for c in range(len(v)) if v[c])
            invpivot = pow(v[pivot], -1, p)
            v = [x*invpivot % p for x in v]
            for c, u in basis.items():
                if u[pivot]:
                    basis[c] = [(x-u[pivot]*y) % p for x, y in zip(u, v)]
            basis[pivot] = v
    return tuple(tuple(basis[c]) for c in sorted(basis))


def tensor_rows(labels, types, sites, p=7):
    # Z/3 represented by diag(1, 2^(j*g)), j=1,2, in F_7.
    # Distinct labels are projectively distinct at either type.
    # For short tensors, enumerate every diagonal entry directly.
    N = len(labels)
    rows = [(1,)*N]
    for x in sites:
        vals = [pow(2, labels[i][x]*types[x], p) for i in range(N)]
        rows += [tuple(a*b % p for a, b in zip(row, vals)) for row in rows]
    return rows


def tensor_test(labels, types):
    J, groups = cluster(labels)
    full = span(tensor_rows(labels, types, range(len(types))), 7)
    reduced_rows = []
    for row in tensor_rows(labels, types, sorted(J)):
        for g in groups:
            reduced_rows.append(tuple(x if i in g else 0 for i, x in enumerate(row)))
    reduced = span(reduced_rows, 7)
    # Equality of row spaces is equivalent to equality of zero tests for all coefficients.
    assert full == reduced
    return len(full), len(J), len(groups)


def tensor_checks():
    tested, dependent, saved = 0, 0, 0
    for sites, top in ((1, 5), (2, 5), (3, 3)):
        all_labels = list(product(range(3), repeat=sites))
        for l in range(1, top+1):
            for labels in combinations_with_replacement(all_labels, l):
                for types in product((1, 2), repeat=sites):
                    rank, size, _ = tensor_test(labels, types)
                    tested += 1
                    dependent += rank < l
                    saved += size < sites
    for _ in range(450):
        sites, l = rng.randrange(3, 10), rng.randrange(2, 9)
        labels = [tuple(rng.randrange(3) for _ in range(sites)) for _ in range(l)]
        if rng.randrange(2):
            labels[1] = labels[0]
        types = [rng.choice((1, 2)) for _ in range(sites)]
        rank, size, _ = tensor_test(labels, types)
        tested += 1
        dependent += rank < l
        saved += size < sites

    # A one-coordinate change can matter; no test may assume that all small sums are independent.
    labels = [(0,), (1,), (2,)]
    assert span(tensor_rows(labels, (1,), [0]), 7) != span(tensor_rows(labels, (2,), [0]), 7)
    # Long supports with prescribed almost-equal clusters and many internal dependencies.
    for l in (3, 4, 7, 17, 47):
        sites = 5000
        base = tuple(rng.randrange(3) for _ in range(sites))
        labels = [base]
        for i in range(l-1):
            y = list(base)
            for k in range(i*(l-2), (i+1)*(l-2)):
                y[k] = (y[k]+1) % 3
            labels.append(tuple(y))
        J, groups = cluster(labels)
        assert len(J) == (l-1)*(l-2) and len(groups) == 1
    print("  Tensor zero-test row spaces agree in", tested, "cases over F7;", dependent,
          "dependent,", saved, "discarded at least one coordinate.")
    print("  Greedy fixed-coordinate bound attained for term counts 3,4,7,17,47 at support length 5000.")


def matrix_checks():
    # R0 maps to Z/139 and Z/139^2: units and explicit primitive roots below.
    # 2 by 2 matrices are stored as quadruples.
    count = noncommuting = 0
    for mod in (139, 139**2):
        assert gcd(mod, 51888) == 1
        root = next(x for x in range(2, mod) if pow(x, 23, mod) == 1
                    and sum(pow(x, j, mod) for j in range(23)) % mod == 0)
        assert pow(root, 23, mod) == 1

        def mul(X, Y):
            a, b, c, d = X
            e, f, g, h = Y
            return ((a*e+b*g) % mod, (a*f+b*h) % mod,
                    (c*e+d*g) % mod, (c*f+d*h) % mod)

        def neg(X):
            return tuple(-u % mod for u in X)

        def randmat():
            return tuple(rng.randrange(mod) for _ in range(4))

        def involution():
            z = rng.randrange(mod)
            return rng.choice(((1, z, 0, mod-1), (mod-1, 0, z, 1)))

        I = 1, 0, 0, 1
        for n in (3, 4, 17, 139, 257):
            for rep in range(80):
                B = [randmat() for _ in range(n)]
                C = [involution() for _ in range(n-1)]
                assert all(mul(x, x) == I for x in C)
                base, image = I, I
                for i, b in enumerate(B):
                    base = mul(base, b)
                    value = neg(b) if not i else mul(C[i-1], b)
                    if i < n-1:
                        value = mul(value, C[i])
                    image = mul(image, value)
                assert image == neg(base)
                noncommuting += mul(C[0], B[-1]) != mul(B[-1], C[0])
                count += 1
        # Conjugation by a unipotent a of odd order mod with d*a*d^-1=a^2.
        a = 1, 1, 0, 1
        d = 2, 0, 0, 1
        dinv = pow(2, -1, mod), 0, 0, 1
        assert mul(mul(d, a), dinv) == mul(a, a)
        # aX+Xa=0 forces 2X21=0, then 2X11=2X22=0 then 2X12=0.
        assert pow(2, -1, mod)*2 % mod == 1
    print("  Telescoping in M2(Z/139), M2(Z/139^2):", count,
          "cases,", noncommuting, "noncommuting remote pairs.")

    lifted = 0
    for k in range(1, 9):
        count = 0
        for p in permutations(range(k)):
            offdiag = any(x != y for x, y in enumerate(p))
            # Component 2 of a nonzero group label is identity.
            # Over dual numbers the support of epsilon(I+X) includes both
            # the diagonal and the displaced entry in each displaced row.
            displaced = any(len({i, p[i]}) > 1 for i in range(k))
            assert displaced == offdiag
            count += not displaced
            lifted += 1
        assert count == 1
    print("  Product-ring and dual-number support constraints: only identity among permutations")
    print("  of each size 1 through 8, a total of", lifted, "permutations checked.")


def bounds_checks():
    # Check the quantifier order and integer gap at very large thresholds.
    for r, W, K in ((1, 2, 1), (13, 8, 91), (10**30, 10**60, 10**360)):
        n = W**2 + 3
        threshold = n*r*W**3*K
        p = threshold + 1 + (threshold % 2)
        assert p % 2 and p > threshold and p-2 <= threshold
        for k in (1, p+1, 10**2000):
            assert p*k > k*K*r*W**3*n
    print("  Integer contradiction threshold checked up to K=10^360 and k=10^2000.")


if __name__ == "__main__":
    print("Exact factor-level checks for theorem 6. Seed 147003, standard library only.")
    group_checks()
    print("Torus configurations and repairs")
    config_checks()
    print("Fixed-coordinate lemma")
    tensor_checks()
    print("Ring identities and thresholds")
    matrix_checks()
    bounds_checks()
    print("PASS. Finite computations complement the general proof and do not enumerate E+.")
```

```text
Exact factor-level checks for theorem 6. Seed 147003, standard library only.
H = PSL2(47): 51888 elements, fixed-line histogram [(0, 24863), (1, 2208), (2, 24816), (48, 1)]
  121/121 character inner products and 121/121 central projector actions verified exactly.
  All outer diagonal conjugates preserve fixed eigenvalue exponents; 2048 monomial product checks.
Torus configurations and repairs
  n= 3 p=  3 height= 2 |T|=    18  bad seam=2  f hits=6  repairs=1
  n= 4 p=  5 height= 4 |T|=    80  bad seam=4  f hits=20  repairs=2
  n= 5 p=  9 height= 6 |T|=   270  bad seam=6  f hits=54  repairs=3
  n= 7 p= 15 height= 4 |T|=   420  bad seam=4  f hits=60  repairs=5
  n=11 p= 31 height= 5 |T|=  1705  bad seam=5  f hits=155  repairs=9
  n=19 p= 63 height= 6 |T|=  7182  bad seam=6  f hits=378  repairs=17
  n=20 p=127 height= 7 |T|= 17780  bad seam=7  f hits=889  repairs=18
  n= 5 p=257 height=16 |T|= 20560  bad seam=16  f hits=4112  repairs=3
  n= 7 p=511 height= 9 |T|= 32193  bad seam=9  f hits=4599  repairs=5
  Exactly checked 763420 time cells, 14722 shift/marker cases, 314462 nonseam observation patches.
Fixed-coordinate lemma
  Tensor zero-test row spaces agree in 41036 cases over F7; 13817 dependent, 34088 discarded at least one coordinate.
  Greedy fixed-coordinate bound attained for term counts 3,4,7,17,47 at support length 5000.
Ring identities and thresholds
  Telescoping in M2(Z/139), M2(Z/139^2): 800 cases, 800 noncommuting remote pairs.
  Product-ring and dual-number support constraints: only identity among permutations
  of each size 1 through 8, a total of 46233 permutations checked.
  Integer contradiction threshold checked up to K=10^360 and k=10^2000.
PASS. Finite computations complement the general proof and do not enumerate E+.
```

```python
from collections import Counter
from itertools import product
p,l=47,139
size=(p*p-1)*p//2
z=pow(2,6,l)
assert pow(z,23,l)==1 and z!=1
dl={pow(5,i,p):i for i in range(46)}
assert len(dl)==46
# 射影直線、最後の点が無限遠。g を左から作用させる
def elements():
    for a,c in product(range(p),repeat=2):
        if not (a or c) or (a,c)>((-a)%p,(-c)%p):
            continue
        for r in range(p):
            if a:
                b,d=r,((1+c*r)*pow(a,-1,p))%p
            else:
                b,d=(-pow(c,-1,p))%p,r
            yield (a,b,c,d)
def action(g):
    a,b,c,d=g
    for u in range(p+1):
        x,y=((a*u+b)%p,(c*u+d)%p) if u<p else (a,c)
        yield (x*pow(y,-1,p)%p,dl[y]%23) if y else (p,dl[x]%23)
powz=[[pow(z,i*j,l) for j in range(23)] for i in range(12)]
def trace(g):
    roots=[e for u,(v,e) in enumerate(action(g)) if u==v]
    return tuple(sum(r[e] for e in roots)%l for r in powz[1:])
def compose(g,h):
    a,b,c,d=g
    i,j,k,m=h
    return ((a*i+b*k)%p,(a*j+b*m)%p,(c*i+d*k)%p,(c*j+d*m)%p)
g1=(1,1,0,1)
g2=(0,46,1,0)
aa=[list(action(g)) for g in (g1,g2)]
assert trace(g1)==(1,)*11
# 生成元との積、PGL による共役と中心射影の最終列を全元で照合する
T=Counter()
for g in elements():
    a,b,c,d=g
    img=list(action(g))
    assert set(s for s,t in img)==set(range(p+1))
    for j,h in enumerate((g1,g2)):
        val=[(aa[j][i][0],(aa[j][i][1]+v)%23) for i,v in img]
        assert val==list(action(compose(h,g)))
    ch=trace(g)
    assert ch==trace((a,b*5%p,c*pow(5,-1,p)%p,d))==trace((d,-b%p,-c%p,a))
    T[(ch,)+img[-1]]+=1
assert T.total()==size
for i,j in product(range(1,12),repeat=2):
    vals=[0]*(p+1)
    for (ch,k,e),cnt in T.items():
        vals[k]+=cnt*ch[i-1]*powz[j][e]
    col=[v*48*pow(size,-1,l)%l for v in vals]
    assert col==[0]*p+[int(i==j)]
print("PSL",T.total(),"patterns",len(T),"colors",11,"pairs",11**2,"unipotent",trace(g1))
# 他の位置の差で線形独立な組を分ける。小さな二元テンソルで消滅判定を別計算する
def chosen(labels):
    m=len(labels)
    reps=list(range(m))
    kept=set()
    while True:
        for pos,i in enumerate(reps):
            for j in reps[:pos]:
                diff={x for x,(a,b) in enumerate(zip(labels[i],labels[j])) if a!=b}
                if len(diff-kept)<m-1:
                    kept|=diff
                    reps.remove(i)
                    break
            else: continue
            break
        else: return kept
from random import Random
rng=Random(147)
def span(rows):
    basis={}
    for r in rows:
        u=list(r)
        for i,v in sorted(basis.items()):
            u=[(a-u[i]*b)%l for a,b in zip(u,v)]
        if any(u):
            i=next(j for j,c in enumerate(u) if c)
            v=[x*pow(u[i],-1,l)%l for x in u]
            for j,w in list(basis.items()):
                basis[j]=[(a-w[i]*b)%l for a,b in zip(w,v)]
            basis[i]=v
    return [v for i,v in sorted(basis.items())]
def rows(labels,colors):
    m=len(labels)
    out=[[1]*m]
    for i,x in enumerate(colors):
        vals=[pow(2+x,g[i],l) for g in labels]
        out=span(out+[[u*v%l for u,v in zip(r,vals)] for r in out])
    return out
for m in range(2,8):
    n=m*m+3
    peak=0
    for _ in range(100):
        labels=[]
        for j in range(m):
            seq=([rng.randrange(4) for _ in range(n)] if j==0 or rng.randrange(3)==0
                 else rng.choice(labels).copy())
            for i in rng.sample(range(n),rng.randrange(m)):
                seq[i]=rng.randrange(4)
            labels.append(seq)
        kept=chosen(labels)
        assert len(kept)<=(m-1)*(m-2)
        peak=max(peak,len(kept))
        c=[rng.randrange(2) for _ in range(n)]
        d=[v if j in kept else 1-v for j,v in enumerate(c)]
        assert rows(labels,c)==rows(labels,d)
    print("terms",m,"trials",100,"max kept",peak)
```

```text
PSL 51888 patterns 14077 colors 11 pairs 121 unipotent (1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1)
terms 2 trials 100 max kept 0
terms 3 trials 100 max kept 2
terms 4 trials 100 max kept 5
terms 5 trials 100 max kept 10
terms 6 trials 100 max kept 11
terms 7 trials 100 max kept 19
```

```python
from itertools import product

# 左から右へ、P'= (Ca)^p をそのまま乗算する。
# (v f)(t,x)=f(t,x+1)。各時刻で独立に全ての対角候補も試す。
def run(n,p,hole):
    def point(t,x):
        if x==hole:
            return 0,0,0,1
        return ((-1)**t if x==0 else 0,int(0<x<n-1),int(x==n-1),
                -1 if t==p-1 and x<hole else 1)
    def at(t,x):
        return point(t%p,x%n)
    Q=[]
    for x in range(n):
        val=1
        for t in range(p):
            val*=at(t,x)[-1]
        Q.append(val)
    def score(z,t):
        left=middle=right=0
        for x in range(n):
            y=(x+1)%n
            left+=bool(at(t,x)[0]*(z[x]+1))
            middle+=bool(at(t,y)[1]*(z[x]-z[y]))
            right+=bool(at(t,y)[2]*(z[x]-1))
        return left+middle+right
    defect=signal=new=0
    for t in range(p):
        new+=score(Q,t)
        for x in range(n):
            l,m,b,c=at(t,x)
            f=at(t,x-1)[-1]
            defect+=int((-l*c,f*m*c,f*b)!=at(t+1,x)[:3])
            s=l*at(t,x+n-1)[2]
            for i in range(1,n-1):
                s*=at(t,x+i)[1]
            signal+=int(s!=0)
    if hole>0:
        assert defect==signal==new==0
    else:
        assert (defect,signal,new)==(1,p,p)
    return (defect,signal,new)
for n in range(3,10):
    for p in (3,5,9,13,101):
        for i in range(1,n-1):
            run(n,p,i)
        ans=run(n,p,-1)
    print("columns",n,"exact repairs",5*(n-2),"exception",ans)
# 一時刻の全 n 列で P' を選び直し、補正なしの最小違反を数える。
for n in (3,4,6,9):
    best=min(int(z[0]!=-1)+sum(int(z[i-1]!=z[i]) for i in range(1,n-1))
             +int(z[n-2]!=1) for z in product((-1,0,1),repeat=n))
    print("diagonal",3**n,"minimum",best)
    assert best==1
```

```text
columns 3 exact repairs 5 exception (1, 101, 101)
columns 4 exact repairs 10 exception (1, 101, 101)
columns 5 exact repairs 15 exception (1, 101, 101)
columns 6 exact repairs 20 exception (1, 101, 101)
columns 7 exact repairs 25 exception (1, 101, 101)
columns 8 exact repairs 30 exception (1, 101, 101)
columns 9 exact repairs 35 exception (1, 101, 101)
diagonal 27 minimum 1
diagonal 81 minimum 1
diagonal 729 minimum 1
diagonal 19683 minimum 1
```

</details>

<details>
<summary>第3回の厳密性査読での再計測（Python 3、標準ライブラリ）</summary>

[有限計算で支持された予想] 三次行列の核と像、異なる二つの群の指標の直交性、専用の穴を使わない位置復元、非対角の補助行列、自由代数の恒等式、Hall の上限と鋭さを別の方法で検査した。

```python
from itertools import product
from collections import Counter
from math import gcd

# 命題4。F2^3 の全ての線形写像を8点の像で表す。
# x^3 の核と像の直和から e を作る。
def fitting(p,q):
    I=tuple(range(8))
    def mul(x,y):
        return tuple(x[i] for i in y)
    def power(x,j):
        y=I
        while j:
            if j%2: y=mul(y,x)
            x,j=mul(x,x),j//2
        return y
    maps=[(0,a,b,a^b,c,a^c,b^c,a^b^c) for a,b,c in product(I,repeat=3)]
    units=[u for u in maps if len(set(u))==8]
    counts=Counter()
    for x in maps:
        h=power(x,3)
        split={a^b:a for a in set(h) for b in I if not h[b]}
        e=tuple(split[i] for i in I)
        xp,xq=power(x,p),power(x,q)
        for u in units:
            if mul(u,xp)!=mul(xq,u): continue
            assert mul(e,e)==e and mul(xp,e)==xp and mul(e,u)==mul(u,e)
            N=next(j for j in range(1,169) if mul(power(x,j),e)==e)
            assert gcd(N,p*q)==1
            k=next(j for j in range(1,N+1) if (p**j-1)%N==0)
            blocks=[power(x,p**i) for i in range(k)]
            for i,z in enumerate(blocks):
                y=mul(power(z,N-1),e)
                assert mul(z,y)==mul(y,z)==e
                shifted=mul(blocks[(i+1)%k],e)
                assert shifted==power(z,p)
                assert mul(u,shifted)==mul(power(z,q),u)
            counts[k]+=1
    print('F2^3',p,q,'pairs',sum(counts.values()),'blocks',sorted(counts.items()))

# 定理6。上三角部分群 B を用いて B と U w B に分解。
# 特性多項式から指標値を求め、B の一次元指標への射影の跡も計算する。
def characters(p):
    r=(p-1)//2
    phi=[1]*23 if r==23 else [1,-1,0,1,-1,1,0,-1,1]  # Phi_15
    def vanish(coeff):
        v=coeff[:]
        for i in range(len(v)-len(phi),-1,-1):
            a=v[i+len(phi)-1]
            for j,b in enumerate(phi): v[i+j]-=a*b
        return not any(v)
    z=next(g for g in range(2,p) if len({pow(g,k,p) for k in range(p-1)})==p-1)
    vals={}
    for k in range(p-1):
        tr=(pow(z,k,p)+pow(z,-k,p))%p
        vals.setdefault(tr,[]).append(k%r)
    B,H=Counter(),Counter()
    for h in range(r):
        a,d=pow(z,h,p),pow(z,-h,p)
        for b in range(p):
            e=(0,)*(p+1) if (h,b)==(0,0) else tuple(vals[(a+d)%p])
            B[h,e]+=1
            H[e]+=1
            for t in range(p):
                H[tuple(vals.get((t*a+b)%p,()))]+=1
    size=sum(H.values())
    assert size==(p+1)*sum(B.values())==p*(p*p-1)//2
    assert H[(0,)]==p*p-1 and H[(0,)*(p+1)]==1
    colors=range(1,r//2+1)
    for i,j in product(colors,repeat=2):
        gram,proj=[0]*r,[0]*r
        for e,num in H.items():
            for u,v in product(e,repeat=2): gram[(i*u-j*v)%r]+=num
        for (h,e),num in B.items():
            for u in e: proj[(i*u-j*h)%r]+=num
        if i==j:
            gram[0]-=size
            proj[0]-=sum(B.values())
        assert vanish(gram) and vanish(proj)
    print('PSL2',p,'order',size,'unipotents',H[(0,)],'Gram and B tests',len(colors)**2)

# 時刻と列の非交和の上の置換として T を生成する。
def positions(n,p):
    U=tuple(range(p))
    V=tuple(range(p,p+n))
    one=U+V
    a,d,v=U[1:]+U[:1]+V,tuple(2*i%p for i in U)+V,U+V[1:]+V[:1]
    def compose(g,h):
        return tuple(g[i] for i in h)
    group=[one,a,d,v]
    ix={x:i for i,x in enumerate(group)}
    for g in group:
        for h in (a,d,v):
            f=compose(g,h)
            if f not in ix:
                ix[f]=len(group)
                group.append(f)
    b=len(group)
    A,D,V=1,2,3
    T=range(b)
    op=[[ix[compose(g,h)] for h in group] for g in group]
    inv=[row.index(0) for row in op]
    assert op[D][A]==op[op[A][A]][D]
    time=[-group[inv[i]][0]%p for i in T]
    col=[g[p]-p for g in group]
    def mask(test):
        return sum(1<<j for j in T if test(j))
    for g in (A,V):
        markers=[mask(lambda t: op[inv[t]][s] not in (0,g)) for s in T]
        for s in T:
            left=mask(lambda t: op[inv[t]][s]==0)
            ok=[u for u in T if op[u][s]!=s and not left&markers[op[u][s]]]
            assert len(ok)==1 and op[ok[0]][s]==op[s][g]
    # マーカーなしでも i=2 の修復で両移動が決まる。移動候補を全列挙。
    if n>=4:
        C=[-1 if time[y]==p-1 and col[y]<2 else 1 for y in T]
        L=[(-1)**time[y] if not col[y] else 0 for y in T]
        M=[int(0<col[y]<n-1 and col[y]!=2) for y in T]
        old=[]
        for a in T:
            if not any(op[d][a]==op[op[a][a]][d] for d in T): continue
            if any(L[op[y][a]]!=-L[y]*C[y] for y in T): continue
            for v in range(1,b):
                if op[a][v]!=op[v][a]: continue
                if all(M[op[y][a]]==C[op[y][inv[v]]]*M[y]*C[y] for y in T):
                    old.append((a,v))
        assert old==[(A,V)]
    # 符号付き部分置換。各列に非零の行番号+1と符号を記録する。
    def mul(g,h):
        return tuple(g[z-1] if z>0 else -g[-z-1] if z<0 else 0 for z in h)
    def shift(g):
        return tuple(op[y][inv[g]]+1 for y in T)
    def diagonal(f):
        return tuple((y+1)*f(time[y],col[y]) for y in T)
    def neq(g,h):
        return sum(x!=y for x,y in zip(g,h))
    def neg(g):
        return tuple(-z for z in g)
    a,v=shift(A),shift(V)
    for hole in (-1,*range(1,n-1)):
        l=diagonal(lambda t,x: (-1)**t if x==0 else 0)
        m=diagonal(lambda t,x: int(0<x<n-1 and x!=hole))
        r=diagonal(lambda t,x: int(x==n-1))
        c=diagonal(lambda t,x: -1 if t==p-1 and x<hole else 1)
        # L++ 型への B 指標射影を s と s*a で使った積が非零となる区画。
        good=mask(lambda y: l[y]>0 and c[y]>0)
        adj=mask(lambda y: good&(1<<op[y][A]))
        hits=(good&adj).bit_count()
        u,w,z=mul(c,a),mul(v,m),mul(v,r)
        test=[neq(mul(a,l),neg(mul(l,u))),neq(mul(u,w),mul(w,u)),
              neq(mul(u,z),mul(z,a))]
        P=shift(0)
        for _ in range(p): P=mul(u,P)
        extra=[neq(mul(l,P),neg(l)),neq(mul(P,w),mul(w,P)),neq(mul(P,z),z)]
        F=l
        for _ in range(n-2): F=mul(F,w)
        rank=sum(x!=0 for x in mul(F,z))
        assert hits==sum(test)==(b//(p*n) if hole<0 else 0)
        assert rank==sum(extra)==(b//n if hole<0 else 0)
    print('n P |T|',n,p,b,'marker trials',2*b*b,'seam and f',b//(n*p),b//n)

# 命題7。n=3 で非対角成分も許す。L=E11, N=E12, D'=E23。
# [P',N] の非零成分は第1行と第2列に限られる。
def endpoints():
    hist=Counter()
    for a,b,c,d,e,f,g,h,i in product((-1,0,1),repeat=9):
        left=int((a,b,c)!=(-1,0,0))
        right=int((b,e,h)!=(0,1,0))
        middle=2 if (d or f) and (d or g) else int(any((d,a-e,f,g)))
        hist[left+middle+right]+=1
    assert min(hist)==1
    print("P' integer matrices",sum(hist.values()),'rank costs',sorted(hist.items()))
    for j in range(1,258):
        expr=Counter({'L'+'N'*j+'D':-2})
        for s in ('LP','L'):
            expr[s+'N'*j+'D']+=1
        for i in range(j):
            l,r='L'+'N'*i,'N'*(j-1-i)+'D'
            expr[l+'PN'+r]-=1
            expr[l+'NP'+r]+=1
        expr['L'+'N'*j+'PD']-=1
        expr['L'+'N'*j+'D']+=1
        assert not any(expr.values())
    print('free algebra certificates',257)

for p,q in ((2,3),(2,11),(5,7)): fitting(p,q)
for prime in (47,31): characters(prime)
for n,p in ((3,3),(4,3),(4,5),(5,7),(6,9),(7,15)): positions(n,p)
endpoints()

# Hall の条件とその破れを全集合で検査。候補位置はビット列。
from itertools import combinations, combinations_with_replacement
from math import prod
def select(labels):
    reps=list(labels)
    J=0
    while len(reps)>1:
        for d in range(1,len(reps)):
            for group in combinations(range(len(reps)),d+1):
                # どの代表を基準にしても相違点の和集合は同じ。
                union=sum(1<<j for j,u in enumerate(zip(*(reps[i] for i in group)))
                          if len(set(u))>1)
                if (union&~J).bit_count()<d:
                    J|=union
                    for i in reversed(group[1:]): reps.pop(i)
                    break
            else: continue
            break
        else: break
    assert J.bit_count()<=max(0,len(labels)-2)
    return J

# 各ラベル k の行列は diag(1,k^a) で a=1,2。
# 全成分の展開を避けて整数の Gram 行列を直接計算する。
def gram(labels,mask):
    return [[prod(1+(a*b)**(1+(mask>>i&1)) for i,(a,b) in enumerate(zip(x,y)))
             for x in labels] for y in labels]

def rank(A):
    r=0
    while A:
        h=A[0]
        if h[0]:
            r+=1
            A=[[h[0]*a-u[0]*b for a,b in zip(u[1:],h[1:])] for u in A[1:]]
        else:
            assert not any(h)
            A=[u[1:] for u in A[1:]]
    return r

def combined(F,G):
    return rank([[a+b for a,b in zip(f,g)] for f,g in zip(F,G)])

tests=changes=0
for sites,top in ((2,5),(3,4)):
    values=list(product((1,2,3),repeat=sites))
    for r in range(1,top+1):
        for labels in combinations_with_replacement(values,r):
            kept=select(labels)
            seen={}
            for mask in range(1<<sites):
                G=gram(labels,mask)
                rr=rank(G)
                F=seen.setdefault(mask&kept,G)
                if G is not F:
                    assert rr==rank(F)==combined(F,G)
                    changes+=1
                tests+=1
print('Gram tests',tests,'same retained colors',changes)
for r in range(3,11):
    labels=[(i,)*(r-2) for i in range(1,r+1)]
    assert select(labels)==(1<<(r-2))-1
    F=gram(labels,0)
    assert rank(F)==r-1
    assert all(combined(F,gram(labels,1<<i))==r for i in range(r-2))
print('sharp for diagonal matrices',list(range(3,11)))
```

```text
F2^3 2 3 pairs 4704 blocks [(1, 4704)]
F2^3 2 11 pairs 5376 blocks [(1, 4704), (2, 336), (3, 336)]
F2^3 5 7 pairs 12600 blocks [(1, 12264), (2, 336)]
PSL2 47 order 51888 unipotents 2208 Gram and B tests 121
PSL2 31 order 14880 unipotents 960 Gram and B tests 49
n P |T| 3 3 18 marker trials 648 seam and f 2 6
n P |T| 4 3 24 marker trials 1152 seam and f 2 6
n P |T| 4 5 80 marker trials 12800 seam and f 4 20
n P |T| 5 7 105 marker trials 22050 seam and f 3 21
n P |T| 6 9 324 marker trials 209952 seam and f 6 54
n P |T| 7 15 420 marker trials 352800 seam and f 4 60
P' integer matrices 19683 rank costs [(1, 33), (2, 513), (3, 4221), (4, 14916)]
free algebra certificates 257
Gram tests 259716 same retained colors 221169
sharp for diagonal matrices [3, 4, 5, 6, 7, 8, 9, 10]
```

</details>
