# G-148　どの観測点と変更箇所を残すか

[GOAL](../goals/G-148-aat-law-identification-privacy-and-abstraction-synthesis.md) ・ [第2問・第7問][n40] ・ [追跡 Issue #8639](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8639)

[n40]: ../../docs/note/n1040_ten_problems_of_aat_and_shigure.md
[n36]: ../../docs/note/n1036_nonlinear_minimal_realization_and_law_discovery.md
[n34]: ../../docs/note/n1034_universal_limits_of_observation_and_change.md
[n33]: ../../docs/note/n1033_composition_information_and_the_dynamics_of_repair.md
[n27]: ../../docs/note/n1027_shigure_v2_mathematical_foundations.md
[ch11]: ../../docs/aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md
[ch20]: ../../docs/aat/algebraic_geometric_theory/part_6/chapter_20_observation_sufficiency_and_selection.md
[ch21]: ../../docs/aat/algebraic_geometric_theory/part_6/chapter_21_repair_and_observation.md
[g143]: G-143-aat-future-equivalence-and-preemptive-choice.md
[g144]: G-144-aat-change-containment-and-structural-decoupling.md
[g147]: G-147-aat-asymptotic-cost-and-arithmetic-batch-gap.md

[開予想] ラベルは次のラベルまでの主張とその根拠に及ぶ。予想が正しい場合だけに得られる保証には [開予想] を付ける。Lean 形式化は行っていない。

<a id="choices"></a>
## 1　後から必要になる観測点と変更箇所

[開予想] **最初の問い。** 設備を選ぶときには、どのモジュールが使えなくなるか分からない。
停止箇所が分かってから、使える観測点や変更箇所を $k$ 個まで選ぶ。
全設備があれば成功する状況を一つも失わないため、あらかじめ何箇所を用意すればよいか。

| 設定 | 同じに見えるもの | どこで差が出るか |
| --- | --- | --- |
| A　[n1036 §18.8][n36]、[問題21.10][ch21] | 閉じた周回全て。各点での解の存在 | 基準点での変更、具体的な解、自己同型を含む全解、正則な選択 |
| B　[n1027 §4.3][n27] | 各報告の秘密ごとの周辺分布 | 共有状態を通して二つの報告を結合した分布 |
| C　[n1027 §§3.3–3.7][n27] | 現在の外部値と追加変数の個数 | 次の要求を動かせる方向と最小編集箇所数。単なる中継なら $\Delta E=0$ |

[紙上証明済み・査読通過] 三つに共通するのは、後から**同じ場所**を使って複数の制約を満たす必要があることだ。
第1回では同じ予算内の案を同等に扱う。費用の順位を保つ問題とは区別する。

### 定義と比較対象

[紙上証明済み・査読通過] 有限の場所集合 $V$ に対して、$T\subseteq V$ だけに権限を与えたときに、要求を満たす手順が存在することを $P(T)$ と書く。
実際に使うかは手順が決める。権限を増やせば前の手順をそのまま使える。個々の報告の**強制公開**のように、使用自体に不利益がある場合も、公開を計画に含めて選べるときにこの定義を使う。
$P$ は各設定の原始データから [§3](#three) で導く。包含極小の成功集合を案、全ての案と交わる包含極小集合を障害と呼ぶ。
$P(T)$ が成立することと、全ての障害と $T$ が交わることは同値。失敗した $T$ の補集合からは、全案を遮る極小集合を取り出せるからである。
障害の最大サイズを $r$ とする。常に失敗、常に成功のときは準備不要なので、以下 $r,k\ge1$ とする。

[紙上証明済み・査読通過] 既知の配置から準備集合 $R\subseteq V$ を選ぶ。次に停止 $F\subseteq V$ が判明し、担当者は $T\subseteq R\setminus F$ を $|T|\le k$ で選び、その後で未知の入力を受け取る。
$V\setminus F$ から成功する $T$ が選べる全ての $F$ について、$R$ でも選べることを求める。
$F$ が任意ならば、最小の $R$ は **$k$ 個以下の全案の和集合** である。十分性は定義から従い、必要性は各案だけを残す停止で分かる。
実は各点 $x$ を使う案 $B$ について $B\setminus\{x\}$ が失敗するので、$B$ と $x$ だけで交わる障害 $A$ がある。$F=A\setminus\{x\}$ とすれば既に $x$ を省けない。

[紙上証明済み・査読通過] こうした和集合の最大値が $N(r,k)$ である。以下の式で全ての添字 $x$ が異なる場所を指し、補助点を許すときの添字数の最大値にも等しい。

```math
 |A_x|\le r,\quad |B_x|\le k,\quad
 A_x\cap B_x=\{x\},\qquad A_x\cap B_y\ne\varnothing\quad(\forall x,y).
 \tag{1}
```

[紙上証明済み・査読通過] 一方は先の議論。逆には $A_x$ を全て横断することを成功とすれば、$B_x$ を縮めても $x$ が要る。
従って $N(r,k)=N(k,r)$。さらに、障害の大きさを全く制限せず、**停止を高々 $s$ 箇所に限る**とき、最小準備数の最悪値は $N(s+1,k)$ となる。
実際、包含極小な準備集合の各 $x$ に、省くと失敗する $F_x$ と、$F_x$ を避ける成功案 $B_x$ を取る。$A_x=F_x\cup\{x\}$ が (1) を満たす。
逆は前段の $A\setminus\{x\}$ による。両方の制限を置くときは $N(\min(r,s+1),k)$。
この式は個別配置の最小値を断定しない。個別には全停止について上の含意を検査し、最小の $R$ を選ぶ。

<a id="F"></a>
### 第1回の予想と反例

[有限計算で支持された予想] 両側の地点を共用するときの予想は

```math
 N(r,k)=D(r,k):=\max_{0\le a<r,\ 0\le b<k}
 \left(a+b+\binom{a+b}{a}(r-a)(k-b)\right).                 \tag{2}
```

[反証済み no-go] 事前に、独立な $k$ 個の要求に各 $r$ 択を与える説 $rk$、(2)、さらに (2) の積を $N(r-a,k-b)$ に置き換えて再帰する説（$a+b>0$ とし $rk$ も許す）を比べた。
$(r,k)=(2,4)$ で予測は $8,9,9$。二葉の星を三つ並べ、各辺に最低一点を用意する。一つの中心が停止すればその二葉と他の二中心を使う。任意の葉を削ると対応する停止に耐えず、他の中心が停止したときには各中心も必要。よって $rk$ は破れる。
一方の引数が1なら他方が答え。$(2,2),(2,3)$ は後述の式で $4,6$。これで $r+k$ が最小の反例の一つとなる。

[紙上証明済み・査読通過] **(2) の下界。** $a+b$ 点の各 $a$ 元部分集合 $S$ に、他と重ならない $(k-b)$ 行 $(r-a)$ 列の表を置く。
障害を $S$ と一行の和、案の候補を $S$ の補集合（共用点の中で取る）と一列の和とする。
違う表なら共用点で交わり、同じ表なら一つのマスで交わる。$a,b>0$ では共用点も一個だけの交換で単独交差になる。
一方が零の項は $rk$ 以下である。従って (1) により下界を得る。

[紙上証明済み・査読通過] 再帰説は常に (2) と同じ値になる。
実際、外の $a,b$ と内の $c,d$ は正でよい。片方が零の段は、(2) の値が各引数を一増すと少なくとも一増えるため除ける。
残りを $u=r-a-c,v=k-b-d$、$A=\binom{a+b}a,B=\binom{c+d}c,C=\binom{a+b+c+d}{a+c}$ とする。
二段を一段にまとめる利得は $(C-AB)uv-(A-1)(c+d)$。
Vandermonde の畳み込みで項 $AB$ の両隣を足し相加相乗を使うと
$C-AB\ge2AB\sqrt{abcd/((a+1)(b+1)(c+1)(d+1))}\ge AB/2$。
$uv\ge2$ なら $B\ge c+d$ で十分。$uv=1$ で $c,d\ge2$ なら $C-AB\ge2AB/3$ と $B\ge\binom{c+d}2$ を使う。
残る $uv=1,\min(c,d)=1$ では内段は $(c+1)(d+1)$ の単純積に等しい。よって内側から順に段を除ける。

[有限計算で支持された予想]
未使用の入力 $(3,3),(3,4),(4,4)$ では、$10,16,28$ を超えれば (2) が破れる。
最初の二値は [§2](#small) で上界まで検査した。最後の値は下界で、上界は [§4](#buy) に示す。

<a id="small"></a>
## 2　障害から一点ずつ外したときの費用

[紙上証明済み・査読通過] **別の測り方。** $H$ を異なる $(r-1)$ 元集合からなる有限族とし、
$t_S$ を $S$ の点を使わずに $H\setminus\{S\}$ を全て横断する最小点数とする。
このとき

```math
 N(r,k)=\max_{H:\ t_S<k\ (\forall S\in H)}
 \left(\left|\bigcup H\right|+\sum_{S\in H}(k-t_S)\right).
 \tag{3}
```

[紙上証明済み・査読通過] **証明。** (1) の行と列を、全ての組が交わる二つの集合族と見て、単独交差で現れる全ての点を数える。
その個数には有限の上界がある。実際、各点 $x$ について $A_x$ の他の全点、$x$、$B_x$ の他の全点がこの順に並ぶ置換事象を取る。
別の点 $y$ の事象と同時には起きない。$A_x\cap B_y$ と $A_y\cap B_x$ の点から $y\le x$ と $x\le y$ が強制されるためである。
各確率は少なくとも $(r-1)!(k-1)!/(r+k-1)!$ なのでよい。

最大例のうち行数が最小で、その上で行の総サイズが最小のものを取る。
各行 $E$ には、その行でしか単独交差を作れない点 $x$ がある。なければ行を除ける。
その $x$ が別の行にもあれば、その行から $x$ を削っても全交差と全単独交差が保たれる。従って $x$ は $E$ にしかない。
この専用点があるので、行を新点で $r$ 点まで埋めてもよい。$x$ の列の $x$ を新点に取り替えた列を追加すれば新点も数えられ、最大例では初めから満杯である。

各行から専用点を一つ外し、残った集合が $S$ となる行を $q_S$ 本とする。
専用点との単独交差には $S$ を避ける列が必要で、同じ $S$ の専用点を全部使う。他の行の専用点を使っていたら、その行の支持 $S'$ のうち $S$ の外にある一点に取り替えられる。従って $q_S+t_S\le k$。
逆に各 $S$ に $k-t_S$ 個の専用点を付け、それぞれ $S$ と一つの専用点を行とする。
$t_S$ を実現する横断集合に同じ支持の全専用点を加えると、各専用点の単独交差を実現する。
全専用点を外して代わりに $S$ の任意の一点を入れれば、その一点も実現する。これで (3) を得た。

[紙上証明済み・査読通過] $r=2$ では $m$ 個の相異なる一点集合について $t_S=m-1$。従って
$N(2,k)=\max_{1\le m\le k} m(k-m+2)=\lfloor(k+2)^2/4\rfloor$。
$r=3$ では $H$ は単純グラフになる。辺 $uv$ の他の隣接点は全て強制され、残りは頂点被覆である。
例えば五角形の各辺で $t_S=2$、従って $k=3$ で $5+5=10$ に達する。全ての等号例が完全グラフになるという強化は誤りである。

[紙上証明済み・査読通過] **集合対との対応。** $N(r,k)$ は、対角だけ互いに素で非対角では必ず交わる集合対 $(U_i,V_i)$、$|U_i|\le r, |V_i|\le k-1$ の $|\bigcup_i U_i|$ の最大値でもある。先の各行を $U_i$ とし、専用点との単独交差の列からその専用点を除けば $V_i$ が得られる。逆には各 $x\in U_i$ で $V_i\cup\{x\}$ を使う。
また (3) の各 $S$ と大きさ $k-1$ の横断集合の対（$t_S$ 点の横断集合を $S$ ごとに固有の新点で埋める）では、**両側の和集合の大きさに組数を加えたもの**が (3) の得点である。任意のこのサイズの対角非交差・非対角全交差の対から出発しても、各列のうち行の和集合に属する点は少なくとも $t_S$ 個。この最大値も $N(r,k)$ に等しい。

### 証明の試みと残る差

[紙上証明済み・査読通過] **置換を数える方法。** $S$ が $t_S$ 点の最小横断集合より全て先に来る事象は互いに排反である。これは Bollobás の集合対の不等式の証明そのもので、

```math
 \sum_S\binom{r-1+t_S}{r-1}^{-1}\le1,\qquad
 N(r,k)\le\max_{0\le t<k}(r-1+k-t)\binom{r-1+t}{r-1}.       \tag{4}
```

全支持の和集合を重複込みで数えたのが損失である。$r=k=4$ で (4) は $80$、(2) は $28$。
逆に和集合の大きさを $r-1+\max t_S$ で抑えようとすると、二つの互いに素な二点集合で $4>3$。この一手が破れた。

[紙上証明済み・査読通過] **被覆数を固定する方法。** $r=3$ で頂点被覆数 $p$ が同じなら最適な支持は $p+1$ 点の完全グラフ、という強化を試す。
$k=4,p=2$ なら三角形では $3+3(4-1)=12$。
四角形に対角線を一本加えたグラフでは各 $t_S=2$ で $4+5(4-2)=14$。
最小被覆のサイズが同じでも、特定の二点を避ける余分な費用を、多くの支持を持つ利得で補える。
(2) 自体を否定する計算ではない。

[有限計算で支持された予想] **上界を含む有限検査。** [付録 I](#checks1) の連結成分ごとの探索では $N(3,k)$ が $k=1,2,3,4,5$ の順に $3,6,10,16,25$。
独立に単独交差を直接足していく探索でも $N(3,3)=10$ となった。
(3) の $H$ は最小被覆が $k$ 点以下で、各点の次数が $k$ 以下のグラフなので、孤立点を除けば高々 $k(k+1)$ 点。
頂点を処理した順に未発見の隣接点へ連番を付けるとき、既発見で未処理の点への辺は全ての部分集合を試す。
点や辺を追加しても既存の $t_S$ は下がらない。よって部分グラフの段階で $t_S\ge k$ を除ける。
全成分の最小被覆の合計が $p$ なら、被覆数 $j$ の成分に残る予算は $k-p+j$。成分の得点を足す動的計画法は全分割を含む。

<a id="three"></a>
## 3　三つの設定で何を選ぶか

### A　期間の限られた記録から修復の式まで求める

[紙上証明済み・査読通過] **原始的な検査。** 各観測点では、許された介入と観測記録だけを使える。
同じ記録を返す実現全てについて、要求した出力の共通の候補を求める。
例として、候補が具体的な補正値なら全実現の許容式を同じ補正変数に課す。
再同定まで要求する場合、各対象の像と各射の像を変数に加え、始点・終点、恒等、合成、各実現への比較とその自然性を課す。
全解の同値を要求するなら、各対象対の射集合の全単射と対象の本質的全射も検査する。これらは有限 groupoid では直接検査できる。
正則な式なら係数環での恒等式と、指定した開集合への制限の一致を課す。
各記録にこのような出力があれば $P(T)$。特に、共通候補の存在は候補対の一致検査より強い。許容値が $\{1,2\},\{2,3\},\{1,3\}$ の三実現は二者ずつなら共通値がある。
この原理だけでは任意の正則切断の決定手続きは得られない。

[紙上証明済み・査読通過] **出力ごとの閾値を計算できる非線形族。** 標数零の代数閉体で、入力の閾値や最小値による既知の分岐ごとに独立な一変数の仕様領域を持つ。各領域で局所座標を $t$ とする。
未知の Law と修復変数 $u$ を
```math
             u^2-S(t)u+P(t)=0,\qquad \deg S\le d,\quad
             \deg P\le 2d,\quad d\ge1                                      \tag{5}
```
とする。領域は互いに素なアフィン直線のコピーとし、例えば整数の負荷を閾値で分け、周期的に現れる異なる負荷値に対して係数対を記録する。
センサー $i$ の許された記録または介入点を領域 $e$ ごとの有限集合 $L_{ei}$ とする。任意の語や全ての入力を自由には試せない。
再同定を $u\mapsto S-u$ の対合による作用 groupoid とし、解のスキームとこの作用を座標付きで出力する。
どの実現でも、幾何点では修復でき、解の同型類は一つである。

[紙上証明済み・査読通過] **必要十分条件。** 設計法則と座標付き全解の出力、および各領域での大域正則解の出力（なければ不能と回答）のいずれにも、全入力保証で必要かつ十分なのは
```math
                \left|\bigcup_{i\in T} L_{ei}\right|\ge 2d+1
                       \qquad\text{（全ての領域 $e$）}.                    \tag{6}
```
ここから最小の $|T|$ をとる。追加で個別に読み出せる点は一点の集合として同じ最適化に含める。
補間後は $S^2-4P$ が多項式の平方なら二次公式で解を出せる。零の場合は重根を残し安定化群は二元群、異なる二根の点では自明群となる。局所化での一価正則解も、分数体での平方性と正規性で検査できる。
非零の判別式を逆にした開集合では、平方根を加える有限エタール被覆上なら局所切断が得られる。

[紙上証明済み・査読通過] 必要性には $S=P=0$ の実行で返答を固定する。
一点以上で $2d$ 点以下しか見ていない領域があれば、見た相異なる点 $\alpha$ の積 $P=\prod_\alpha(t-\alpha)$ に変える。零点が単純なので $-4P$ は平方にならない。
未観測なら $P=t$ とする。各点での存在・同型類は変わらず、正則解の有無と Law は分かれる。
全解も、重根での自己同型の変化で区別できる。よって全て零の実行に必要な箇所は適応的に次を選んでも減らない。次数を後から無制限に上げてよいなら任意の有限記録に同じ反例を作れる。
(6) では繰り返した時刻数を相異なる入力数の代わりにはできない。

[紙上証明済み・査読通過] (6) の障害は、ある領域で $2d$ 点以下の入力しか残らなくなるように除く極小のセンサー集合を全領域で合わせ、包含極小なものを残せば得られる。
特に一つの経路の有効なセンサーがそれぞれ一周期の $2d+1$ 点を保存する場合、必要なのは経路ごとに生きたセンサーが一つあること。
経路の監視範囲を (2) の各行に取ると、追加観測を準備するための下界をそのまま実現する。
これは [定理21.20][ch21] の固定出力に対する有限表の作成を必要としない。係数が無限に多くの値を取るときにも最小数が決まる。
[n1036 の (20.1)、K2、K3][n36] や、一般の混合系の有限語決定は残る。

### B　公開する順番と原因ごとの漏洩

[紙上証明済み・査読通過] **一回の監査単位を全履歴に取る。** 原因 $c$ を固定し、有限の秘密 $S$ と内部状態、複数の組織が順に公開する診断を考える。
選べる公開方策は既知の有限な手順の木で表し、次の問い合わせ、終了時点、公開した値も含む全記録を $Y$ とする。
条件付き分布は葉までの状態遷移を合計して求める。再利用される内部状態や偏りを許す。
原因の識別には異なる原因の葉の台が互いに素であることを課す。任意の所定の原因の分類にまとめる場合も、分類間で同じ検査をする。

[紙上証明済み・査読通過] [n1027 設定4.3a][n27] の有限な場合で、局所的に公開値を保てる変位群 $H$ が秘密に作用し、各大域持上げは内部履歴の全単射として作用するとする。
出力・変位保存核を $\mathscr N_\ell$ とし、接続写像が基点に送る変位の群
$D=\ker\partial_{\rm leak}\le H$ の軌道を $O$ とする。持上げは全履歴の公開値を保存する。各秘密で内部履歴に置かれた確率を $W_s$、公開分布を $P_s$、秘密の確率を $p_s$ とする。
各軌道内で、持上げで不変に移り合う全台の基準確率 $Q_s$ を取る。例えば有限履歴の一様分布でよい。
その公開分布を $M_O$ と書ける。対数を底2とすると

```math
 H(O)-H(O\mid Y)
 \ \le\ I(S;Y)\
 \le\ H(O)-H(O\mid Y)+\sum_s p_s D_{\rm KL}(W_s\Vert Q_s).
 \tag{7}
```

[紙上証明済み・査読通過] 左辺との差は $I(S;Y\mid O)$。
これは $\sum_s p_s D_{\rm KL}(P_s\Vert M_{O(s)})$ から $\sum_o p_o D_{\rm KL}(P_{Y|o}\Vert M_o)$ を引いたもの。
公開に伴う対数和不等式で右辺が出る。従って全台の一様な持上げなら軌道間の項だけでよい。
障害類の非消滅は事前分布も軌道同士の出力の重なりも指定しないので、それだけで正の漏洩は言えない。
原因について平均すると条件付き情報量になる。原因も特定されるとき無条件量には $I(S;C)$ が加わる。

[紙上証明済み・査読通過] **極端例。** 秘密を二つの運用区分、公開する二つの監視値を二値とする。
一方では二値が同じ、他方では異なり、それぞれ二通りが等確率とする。
各単独の分布は同じ。二領域の共有状態を第一の値とすると、区分の交換には第一の領域で状態の維持、第二で状態の反転が必要なので持上げは貼り合わない。
等確率の区分で結合時には左辺の1ビットに等しい。
逆に、どちらの区分も同じ二履歴を許し公開値も同じで、確率だけが $(3/4,1/4)$ と $(1/4,3/4)$ に分かれるときは、軌道が一つでも漏洩は $1-h_2(1/4)$ ビットある。$h_2$ は二元エントロピー。これは一様基準での右辺に等しい。

[紙上証明済み・査読通過] $P(T)$ は、$T$ で実行できる方策の中に、所定の原因を特定して情報量の上限を守るものがあること。
方策ごとに全葉を合計し、閾値以下なら成功とする。情報量に有理分布と有理のビット上限を使う場合は分母を払い整数の積を比較できる。
成功する原因の分類を細かい順に比較すれば解像度の限界も求まる。一般の統計的不等式の部分は既知で、(7) だけに新規性を主張しない。

<a id="design"></a>
### C　密結合した出力から中間変数を逆算する

[紙上証明済み・査読通過] **何を保存し、何を変えるか。** 外部の仕様スキームを $X$、現在の実現を $Y_0\to X$ とする。
もし既に $Y_0=X$ で、同じ点への射 $Y\to X$ を合成するだけなら、接写像の像は増えない。
そこで以下では実際に硬直している**旧実現**と比較する。
仕様空間が同じでも、同じ点の上の実現を取り換えることには意味がある。

[紙上証明済み・査読通過] 整数上で、共通の入力 $x$、独立に管理される局所調整値 $y_1,\ldots,y_n$、経路 $e$ で複数部署が読み取る値 $z_{ea}$ を取り、
密結合イデアル
```math
 I=\left(z_{ea}-f_{ea}(x,y):e,a\right),\qquad
 f_{ea}(0,0)=0
 \tag{8}
```
から $X$ を作る。$f_{ea}$ は任意の整数係数多項式。直接には $z$ の各複製に個別の値を置けない。
旧設備は全ての $y_i$ を $x u_i$ として実現する。$x=0,u=0$ に戻すと次の一次変更で全ての $dy_i$ が零になる。
変更の単位は各管理主体が物理的に開く調整箇所とする。未許可の箇所の出力は変わらず $y_i=xu_i$ であり、基準点で $u_i=0$。$x$ は試験中固定。選択後は演算、表の参照、条件分岐、引数の共有や複数箇所の同時制御を許す。

[紙上証明済み・査読通過] まず各経路に、指定の出力ベクトル $o_e$ への変更を一つずつ要求する。別の要求時には操作を選び直せる。
体上の一次変更では、$J_e$ を $(\partial f_{ea}/\partial y_i)(0,0)$ の行列として
```math
 \mathcal H=\min_{\subseteq}\left\{\{i:\lambda J_{e,i}\ne0\}:
                 e,\ \lambda o_e\ne0\right\}.
 \tag{9}
```
$\lambda$ は行ベクトル、$J_{e,i}$ は第 $i$ 列である。$T$ が全要求を扱える必要条件はこの全てに交わること。
実際、変更できるのは $J_e$ の選んだ列が張る範囲までで、範囲外なら分離する $\lambda$ がある。
この段は [定理11.8][ch11] の線形な分離である。さらに、**この下界を達する中間表示を仕様から構成する**。

[紙上証明済み・査読通過] $T$ を一つの横断集合とし、$X$ 上で中心と実現を
```math
       Z_T=V(x,y_i\ (i\notin T)),\qquad Y_T=\operatorname{Bl}_{Z_T} X
                 \xrightarrow{\pi_T} X
 \tag{10}
```
とする。$x$ を先頭とするチャートで、選んだ $y_i$ は自由、他だけ $y_i=xu_i$ にする。基準点を全て零とする。
各要求に対し $J_{e,T}v=o_e$ を解き、自由な $y_i$ に $v_i\varepsilon$ を入れると二乗零で持ち上がる。
全仕様接空間への像は $dx$ と選択した $dy_i$ を持ち、旧表示からの $\Delta E=|T|$。有効な外部出力への寄与は $J_{e,T}$ の像で別に測れる。
最小の変更可能箇所数は $\tau(\mathcal H)$ で、全最小横断集合から(10) の同費用の中心を全て生成できる。
個々の要求で実際に操作する最小箇所数は (9) をその要求と $T$ に制限して同様に求める。

[紙上証明済み・査読通過] **保存の検査。** (8) で $z$ を消すと $X$ はアフィン空間で、中心は長さ $c=1+n-|T|$ の座標正則列である。
従って正則閉埋め込みの導来ブローアップも古典表示 (10) で計算できる。
自由な座標を除けば全空間は $\mathbb P^{c-1}_{\mathbb Z}$ 上の $\mathcal O(-1)$ の全空間。
構造層のコホモロジーは $\bigoplus_{d\ge0}H^j(\mathcal O(d))$ で、$j>0$ では消え、$j=0$ は元の多項式環で、自然な引き戻しと一致する。
$X$ がアフィンなので $\mathcal O_X\simeq\mathbf R\pi_{T*}\mathcal O_{Y_T}$。$c=1$ なら恒等射である。
この計算は外部の正則関数を保存する。非正則中心を含む一般の $I$ に同じ結論を移すには別の検査が要る。

[紙上証明済み・査読通過] **高次の変更と価格。** $x=0$ を保つ変更では、許可された箇所の任意の値が同じチャートで実現できる。
従って任意の局所 Artin 環で、要求された $f_{ea}(0,y)$ の式を未許可座標零で連立すれば正確な $P(T)$ になる。例えば $y^2$ は一次では動かず、$y=\varepsilon$ は三乗零で $\varepsilon^2$ を動かす。
非線形の場合にも失敗する最大の $T$ の補集合から障害を作り、(10) で最小の表示を選べる。有限環なら全列挙でよい。
この逆算は $Y_T$ だけに探索を限定した最適性ではない。末端の未許可座標が固定なら、任意の実装が作る値は同じ連立式を満たす。局所性を外して全末端を書けるなら、同じ下界は一般には保たれない。

[紙上証明済み・査読通過] 一例として経路ごとの調整が一個で、全ての複製に $f_{ea}(0,y)=\sum_{i\in e}y_i$、同量の変更を求めると (9) は極小な経路の族そのものになる。
この場合も $(r,k)$ に応じて (2) の下界を実現できる。$n$ 個のうち未許可の箇所を残せば、どの部分空間を中心にするかは経路表と停止箇所に依存する。
導入費用を $C(R)$、運用ごとの旧費用と新費用の差を $d_j$ とすれば、損益分岐点は $\min\{K:\sum_{j=1}^K d_j\ge C(R)\}$（空なら $\infty$）。旧設備が要求を扱えないときは代替手段の費用を明示して比較する。

<a id="buy"></a>
## 4　停止が分かる前に準備する設備

[紙上証明済み・査読通過] **共通の発注判断。** これは実測でなく、次期の配置を受け入れるための仕様例である。
独立に接続・停止する箇所を最大64、経路を最大64とする。各経路は1〜4箇所を通る。
本部は配置の登録前に32系統の装置一台で保証するか、二台を見積もるか決める。
配線は登録後でよいが稼働期間中の配線変更は保守作業を要する。最大3箇所の停止が分かってから同時に4箇所まで接続し、その選択で全経路を扱う。
**全64系統を用意しても4箇所で扱えないときは延期してよい**。目的は、全設備なら扱える案件を取りこぼさず、装置の台数を最小にすること。
接続する位置は故障中も決まったままの物理端子であり、停止するのは候補位置である。
受動的な分岐、アドレス指定、圧縮、集中計算、事前計算も許す。一つの入力端子で複数の独立した地点に到達する切替器を追加するなら、設置した末端の独立接続数を数える。
費用はその端子数を32で割って切り上げた台数、運用上限は動かす末端の数である。共有バスの全データが初めから中央にあれば、この費用設定は当てはまらない。

| 使い道 | 同じ配置で一台が受け持つもの | 接続しない場合に代替できない理由 |
| --- | --- | --- |
| A　装置の校正 | 各経路で (5) の $d=2$。記録は現地にあり入手できる地点で一周期の5点 $0,\ldots,4$ で $S,P$ の両値をまとめて取得し、解は記号式で返す。未知係数は符号付き16ビット整数 | 経路を全く読めないと $P=0$ と $P=t$ が同じ。他の経路からは独立に選べる |
| B　組織間の診断 | 期間中、一件だけ生じる障害の経路名を、障害なしも含めて特定。通過地点は経路別の発生フラグを返せる。公開するのは発生フラグの集計で、内部の処理件数は共有状態に依存してよい | 読めない経路の単独障害と平常運転が同じ。フラグだけなら原因を条件とした公開分布は一定で、無条件の漏洩には $I(S;C)$ が残る |
| C　調整用の中間変数 | (8) の各経路に $f_{ea}(0,y)=\sum_{i\in e}(y_i+2y_i^2)$。要求は一経路ずつで、他の経路は Law に従って変わってよい。$x=0$、16ビットの循環カウンタの任意の値を要求 | 未許可の箇所しかなければ零だけ。許可が一つあれば差が $(u-v)(1+2(u+v))$ なので、一変数の式は法 $2^{16}$ で全単射。1ビットずつ合わせれば16段で求まる |

[紙上証明済み・査読通過] A の評価は $4^4$ までなので各係数の評価値は符号付き32ビットに収まる。全64経路で1箇所当たり最大 $64\cdot5\cdot2\cdot4=2560$ バイトの数値に加え、経路表と時点番号を持つ。補間と解の出力には整数・有理数の演算と平方根の記号を使う。B は一接続64ビット、C は一操作16ビットと位置番号があれば足りる。
A と B の通信や C の機器側の変更は別の資源であり、配線の下界を通信ビット数の下界には使わない。

[紙上証明済み・査読通過] 各用途で成功する集合はまさに経路の横断集合になる。
登録後は64ビットのマスクを使い、上限4で高々679,121通りを調べ、成功してどの一点を落としても失敗する集合の和を取る。
各集合で経路を一巡し、選んだ各点が一つは単独で経路と交わるかを同時に確かめればよい。二台で常に十分。
後述の有限検査から **いずれも一台で十分** と分かる。
(2) の $a=b=2$ の下界では12経路・28地点が必要。これは一台保証の証明にはならない。

[紙上証明済み・査読通過] **小さい入力での逆方向。** この一台保証は各用途で正確に $N(4,4)\le32$ に相当する。
実際、(1) の入力の単独交差全てに添字を付ける。単独交差でない補助点は一点ずつ消し、新たな単独交差が生じたらそれにも添字を付ける。こうすれば交差は失われない。
$n>33$ なら $(A_x\setminus\{x\})\times(B_x\setminus\{x\})$ のどこにもどちらの順序でも現れない異なる二点がある。使われた非順序対は総計 $9n$ 以下だからである。
この二点を同一視し、一方の添字を落とす。他の単独交差は保たれ、残した側でも交差が増えるのは同一視したその点だけである。
従ってもし保証が偽になる大きさがあれば、33点33行に縮められる。各行を一経路とすると、その中の一点を残して他の全点が停止したとき、対応する列が使え、その一点は必須である。これはどの経路でも最大3停止である。


[紙上証明済み・査読通過] **適用範囲。** 設備数が変わらないときに、現地で選ぶ4箇所の費用まで最小のものを保証したい場合は別の問題になる。
第1回は、4箇所で成功できるかと、運用前にどこまで用意しておくかを分けた。


[有限計算で支持された予想] **32 の無条件上界。** 第1回の査読で二通りの有限検査が得られた。短い方を示す。
(3) で $n=|\bigcup H|$ とする。置換の不等式から $\sum_S(4-t_S)\le\max_{0\le t\le3}(4-t)\binom{3+t}3=20$ なので、$n\le12$ ならよい。
$n\ge13$ なら、和集合を変えない極小部分族 $L\subseteq H$ を取る。その三点集合にはそれぞれ専用点があり、一つずつ外すと単純グラフ $G$ と各辺の重複数 $p_e$ を得る。
対応する三点集合を避けて他の $L$ を横断する費用は $p_e-1+t_e^G$（(3) と同じ置換）。
従って $1\le p_e\le 4-t_e^G$。和集合と $L$ の分は合わせて $n+\sum_e p_e(5-p_e-t_e^G)$ 以下である。

$S\in H\setminus L$ には $t_S$ 点の最小横断集合を選び、その中の $L$ の極小被覆 $D$ 一つに割り当てる。
該当する $L$ には一点被覆がないことを検算した。三点被覆なら同じ $D$ に二組を割り当てられない。各横断集合は自分の $S$ だけを避けるからである。
二点被覆で横断集合が $D$ 自身なら一組で得点2。全てに追加の一点があるなら、各 $S$ は他の全ての追加点を含む。従って高々四組で得点は計4以下。
[付録 I](#checks1) の全1,031通り（同型の重複を含む）でこの合計は32以下。従って (2) を仮定せず一台を選べる。

<a id="review1"></a>
## 5　第1回の照合と差し戻し

[開予想] 中心 (2) は未決。初期の H1（共通原理）からは $rk$ は従わない。退けたのは独立な要求の積が極値になる説明である。
H2 の役割は、出力の可否と後でどこを使うかを分離することにあった。
H3 については、停止と予算を制限すれば (4) の有限上界がある一方、(6) で次数を外すと有限の同定保証は消える。

| 第1回 | 判定 |
| --- | --- |
| 1 反証・3 根拠と壁 | [二通りの検算](#checks1) と [§2](#small)。一般の上界は残る |
| 2 一般性・4 新規性、固有1 | 未達。集合対の片側の和集合の極値に一致する。同じ予想を述べる文献の有無は未確認 |
| 5 波及、固有2 | 未達。(6) と (9)–(10) は (2) なしでも成立する |
| 6 工学、固有3 | 未達。[一台保証](#buy) は無条件。旧設備の代替策の費用を定めないと損益分岐点も得られない |
| 7 独立査読 | 厳密性は無条件上界、新規性は問題本体への寄与不足、工学は採用判断への影響不足で中心に Major。部分結果は三者とも No major findings |

[紙上証明済み・査読通過] **残す結果**は (1)–(3) の還元と下界、二点・三点の検査、(6) の零応答、(7) の軌道、(10) の中心。**退けた説明**は独立な要求の積と、設備の規模だけで同定や抽象の逆算が進むという見通し。
**次の一問**は、同じ経路でどの変数が一緒に動き、どの係数の一致が必要かを数えると、必要な観測数と回復すべき方向数の双方を直接決められるか。

<a id="two"></a>
## 6　第2回　複数の箇所を同時に変えたときの差

[開予想] 一か所ずつなら影響が見えなくても、二か所の同時操作で異常が起こりうる。例えば $x_1x_2$ と零は各軸上で一致する。
[§1](#choices) の障害の族を $H$、全案を $\mathcal B$ とし、次の量を取る。

```math
 c(S)=\min\{|B|:B\in\mathcal B,\ S\subseteq B\},\qquad
 \Delta_k=\{S:c(S)\le k\},\qquad
 f_j=|\{S\in\Delta_k:|S|=j\}|.                                     \tag{11}
```

[開予想] 空の最小値は $\infty$。案 $B$ を設置すると、そこでだけ変数を自由に動かせ、零に戻した箇所も費用に含む。要求の都度 $B$ を選び直せる。
包含極小性は構成の部分を外しても役割を全て果たせるなら外す運用を表す。不要な予備系も自由に動かす運用を区別する。
許される入力の合併 $U=\bigcup_{B\in\mathcal B,\ |B|\le k}\mathbb A^B$ は各案の座標平面でできている。

[有限計算で支持された予想] 体上で、総次数 $d$ 以下の応答を $U$ 上で一意にするスカラー観測数と、この範囲の全ての応答を設定するための独立な係数の数は、ともに
```math
                         M_d=\sum_{j=0}^{d}\binom d j f_j .           \tag{12}
```
各箇所で零を含む $d+1$ 個の相異なる値の直積を各案内で使えるとする。
単項式が残るのは指数の台が $\Delta_k$ に入るときに限る。各台上で正の指数の和を $d$ 以下にする方法は $\binom d j$ 通り。
零から始まる各変数の節点列で、指数を番号とする節点だけを選ぶと、Newton 基底では評価行列が三角で対角は非零。順序には指数の成分別の順序の任意の線形拡大を使う。
不足すれば全応答が零の実行に対し非零の核が残る。同じ台を異なる案で別に数えてはいけない。
これは多項式関数の同定までの議論で、正則解の貼り合わせや中間抽象の合成は別に要る。

### 比較した三説

[反証済み no-go] $r,k,d$ 固定で (12) を最大にする構造について、次を事前に比較した。

| 説 | 最大を与えるとする構造 | $(2,6,2)$ | $(3,6,2)$ | $(4,4,2)$ |
| --- | --- | ---: | ---: | ---: |
| X | 独立な $r$ 択を $k$ 本 | 85 | 172 | 129 |
| Y | X または次の対称な一成分 | 87 | 223 | 135 |
| Z | 成分の任意の直和。全体で予算 $k$ を共有する | 87 | 223 | 136 |

[有限計算で支持された予想] 対称な成分では $a+b$ 点の芯の各 $a$ 元集合に $h$ 行を置き、各行に $r-a$ 個ずつ別々の専用点を付ける。$1\le a<r,\ b\ge0,\ h\ge1$。単独の $r$ 択も成分とする。
使わない芯の数を $u$ とすると、極小な案は $u=a-1$ で芯だけを使うか、$u\ge a$ で残った全ての行から専用点を一つずつ選ぶ。
各採用済みの芯の点には、その点と不採用の $a-1$ 点を使う行があるので省けない。
費用 $a+b-u+h\binom u a$ はこの範囲で単調非減少である。

[有限計算で支持された予想] 指定集合 $S$ が芯だけなら高々 $b+1$ 点までで、費用は $b+1$。
指定した専用点があれば同じ行に二つは取れず、それらの行の芯の和集合を不採用にする。その大きさを $u$ とすれば、残りの芯は全て使うのが最安。
指定の専用点 $j$ 個がちょうど $u$ 点を覆う行の選び方を包除で数え、残りの芯の指定点数と合わせる。直和では $(|S|,c(S))$ を加算し、$c(S)>k$ を捨てる。
他成分で最小費用を使ってなお $b+h$ を出せない成分は、$h=1$ にしても芯の選択を失わない。このため付録ではそうなる候補を飛ばせる。

### 六行の反例

[反証済み no-go] 入力 $(4,4,2)$ で全説を退けるには137あればよい。行を $1,\ldots,6$ とする。
各組 $12,13,23$ と $45,46,56$ にその二行を兼ねる点を一つずつ置き、各行の点数が4になるまで専用点を置く。
次に行3と4から専用点を一つずつ取り、同一の点にする。さらに同じ操作を行1と6に施す。

| 同一視した組 | $(f_0,f_1,f_2,f_3,f_4)$ | 3点の案、4点の案 | $M_2$ |
| --- | --- | --- | ---: |
| なし | $(1,18,99,162,81)$ | 0、81 | 136 |
| $34$ | $(1,17,102,167,82)$ | 1、82 | **137** |
| $34,16$ | $(1,16,96,176,87)$ | 2、87 | 129 |

[反証済み no-go] 二つの三角形を結ぶと $\{12,34,56\}$ が初めて3点で全六行を担当する。特に $34$ を使えば両側にまたがって予算を節約できる。変数が一つ減る一方、同時に使える対が差し引き三つ増える。二本目の追加は逆効果で、単調な同一視も、対称な直和への分割も極値を保たない。
独立の反証担当による下界の数え方もある。共有点を $z=34$ とする。各側で $z$ を避ける2点の案が8通りあり、残り8点を使い尽くす（芯二つが3通り、芯一つと対向する行の専用点が5通り）。よって同じ側で $2\cdot8$ 対、左右にまたがって $8^2$ 対。
$z$ と同時に使えるのは両側の芯と、$z$ に接しない行の専用点の少なくとも計14点。反対側で $z$ とその対向する芯を使えばよい。
さらに各側で $z$ に接しない二行から専用点を一つずつ選ぶ4対も、$z$ と反対側の対向する芯で補える。計 $16+64+14+8=102$ 対に達する。

[反証済み no-go] この反例は $r=k=4,d=2$ で行数最小。15点までなら $1+2\cdot15+\binom{15}2=136$ 以下。
全行に新しい専用点を足して各行4点にしても既存の案は極小なまま。従って五行以下なら共有による減少は高々 $4\cdot5-16=4$ 点。各共有点を列としてこの範囲の多重集合を尽くした [付録 II](#checks2) では四行の最大129、五行の最大132である。二つの体での標本行列による独立計測でも階数は137。

[開予想] **引継ぎ。** 残す結果は組ごとの最小費用 (11) と137の反例。退けた説明は総次数ごとの極値が独立な対称成分の直和で実現すること。
次の一問は、$j\le d$ の一部だけを見ると失われる規則性が、全ての同時変更を最小費用ごとに数えたときに回復するか。
条件1で三説とも反証。条件2–6と固有1–3は保留し、条件7の三者査読は中心・新しい部分とも反証段階なので実施しない。

<a id="checks1"></a>
## 付録 I　第1回の検算

[有限計算で支持された予想] 各コードは Python 3.12 の標準ライブラリだけで独立に実行できる。出力順はコードに合わせた。

<details>
<summary>(3) による階数3の全探索。各成分の頂点数別の探索数と、被覆数別の最大値</summary>

```python
"""r = 3 の厳密探索。Python 3.10+ 標準ライブラリのみ。

各行で次数 1 の専用点を一つ選び、それを除く 2 点を単純グラフの辺とする。
同じ辺 e の最大重複数は k - t(e)。t(e) は e の両端を使わずに e 以外
の全辺を覆う最小頂点数。成分の外からは通常の最小頂点被覆数だけ払う。
"""

from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
import sys


def cover_cost(n, edges):
    """ビット集合 s を避け、s に含まれない全辺を覆う最小費用を返す関数。"""
    @cache
    def minimum(remaining):
        for e in edges:
            if e & remaining == e:
                x = e & -e
                y = e ^ x
                return 1 + min(minimum(remaining ^ x), minimum(remaining ^ y))
        return 0

    def outside(s):
        forced = 0
        for e in edges:
            if s & e:
                forced |= e & ~s
        return forced.bit_count() + minimum(((1 << n) - 1) & ~(s | forced))

    return outside


def connected(budget):
    """幅優先番号で全連結グラフを生成する。同型の重複は許す。"""
    def visit(i, n, edges):
        if i == n:
            if edges:
                yield n, edges
            return
        x = 1 << i
        # x の各接続辺 e について t(e) >= deg(x)-1 なので次数は budget 以下。
        available = budget - sum(1 for e in edges if e & x)
        for d in range(min(available, n - 1 - i) + 1):
            for old in combinations(range(i + 1, n), d):
                # 未発見の隣接点には発見順に新しい番号をつけられる。
                for fresh in range(available - d + 1):
                    add = tuple(x | (1 << j) for j in (*old, *range(n, n + fresh)))
                    enlarged = edges + add
                    if add:
                        t = cover_cost(n + fresh, enlarged)
                        # 辺追加で既存の t(e) が減ることはない。
                        if any(t(e) >= budget for e in enlarged):
                            continue
                    yield from visit(i + 1, n + fresh, enlarged)

    # 探索は有限。非空グラフはどの e に対しても t(e)+1 点で被覆でき、
    # 孤立点がないため頂点数は budget*(budget+1) 以下。
    yield from visit(0, 1, ())


def solve(limit):
    optimum = {}
    for local in range(1, limit + 1):
        count = Counter()
        for n, edges in connected(local):
            count[n] += 1
            t = cover_cost(n, edges)
            cost = t(0)
            score = n + sum(local - t(e) for e in edges)
            optimum[cost, local] = max(optimum.get((cost, local), 0), score)
        print("local", local, "graphs", sorted(count.items()),
              "maxima", [optimum.get((p, local)) for p in range(1, local + 1)],
              flush=True)
    for k in range(1, limit + 1):
        best = 0
        # 全成分の被覆数合計を total に固定。費用 p の成分の局所予算は
        # k - (total-p)。費用の整数分割を動的計画法で全列挙する。
        for total in range(1, k + 1):
            dp = [0]
            for j in range(1, total + 1):
                dp.append(max(dp[j - p] + optimum[p, k - total + p]
                              for p in range(1, j + 1)))
            best = max(best, dp[total])
        prediction = max(a + b + comb(a + b, a) * (3 - a) * (k - b)
                         for a in range(3) for b in range(k))
        print("N(3,%s)" % k, best, "prediction", prediction)
        assert best == prediction


if __name__ == "__main__":
    solve(int(sys.argv[1]) if len(sys.argv) > 1 else 5)

from itertools import product


graphs = [[] for _ in range(5)]
for n, edges in connected(4):
    graphs[cover_cost(n, edges)(0)].append((n, edges))

def disjoint(start, n, edges, budget):
    if n:
        yield n, edges
    for cost in range(start, budget+1):
        for j, part in graphs[cost]:
            yield from disjoint(cost, n+j, edges+tuple(x<<n for x in part), budget-cost)

def skeletons(limit):
    for n, edges in disjoint(1, 0, (), 4):
        t = cover_cost(n, edges)
        qs = [4-t(e) for e in edges]
        if min(qs) < 1 or n+sum(qs) < limit:
            continue
        for p in product(*(range(1, q+1) for q in qs)):
            N = n+sum(p)
            if N < limit:
                continue
            L = []
            for e, a in zip(edges, p):
                for _ in range(a):
                    L.append(e | (1 << (n+len(L))))
            w = N + sum(a*(1+q-a) for a, q in zip(p, qs))
            yield N, L, w

def minimal_covers(n, L):
    found = []
    for j in (1, 2, 3):
        for a in combinations(range(n), j):
            m = sum(1 << i for i in a)
            if all(m & e for e in L) and all(m & c != c for c in found):
                found.append(m)
    return found

if __name__ == '__main__':
    count, high = Counter(), Counter()
    for n, L, w in skeletons(13):
        C = minimal_covers(n, L)
        assert all(c.bit_count() >= 2 for c in C)
        value = w + sum(4 if c.bit_count() == 2 else 1 for c in C)
        count[n] += 1
        high[n] = max(high[n], value)
    print(sum(count.values()), sorted(count.items()), sorted(high.items()))
    assert max(high.values()) == 32
```

```text
local 1 graphs [(2, 1)] maxima [3]
local 2 graphs [(2, 1), (3, 3)] maxima [5, 6]
local 3 graphs [(2, 1), (3, 3), (4, 17), (5, 5)] maxima [7, 9, 10]
local 4 graphs [(2, 1), (3, 3), (4, 17), (5, 171), (6, 148), (7, 17)] maxima [10, 14, 16, 15]
local 5 graphs [(2, 1), (3, 3), (4, 17), (5, 171), (6, 3113), (7, 5774), (8, 2145), (9, 153), (10, 24)] maxima [13, 19, 23, 25, 21]
N(3,1) 3 prediction 3
N(3,2) 6 prediction 6
N(3,3) 10 prediction 10
N(3,4) 16 prediction 16
N(3,5) 25 prediction 25
1031 [(13, 682), (14, 309), (15, 39), (16, 1)] [(13, 32), (14, 32), (15, 32), (16, 32)]
```

</details>

[有限計算で支持された予想] 独立な直接検査では、§4 の二点の同一視で $r=k=3$ の反例を11点にできる。ここでは既に11点あるので各組の交差を保ったまま相方にない点で両側を3点まで拡大できる。
選んだ行を全て横断する全列を保持し、未実現の点についてその点との単独交差を作る行を追加する。未使用点に名前を付ける順以外の対称性は使わない。
既に選んだ各行による指定の単独交差が作れなくなったら打ち切る。実際に解があればその解で各点を担当する行を順に選ぶ枝が残る。出力は深さ別の訪問数と可否である。

<details>
<summary>(1) を11点上で直接検査する</summary>

```python
from itertools import combinations
from collections import Counter


def exact(n,r,k):
    ground=range(n)
    def masks(k):return [sum(1<<i for i in s) for s in combinations(ground,k)]
    def verts(mask):
        while mask:
            v=mask&-mask
            yield v.bit_length()-1
            mask^=v
    edges=masks(r)
    cols=masks(k)
    colidx=[sum(1<<j for j,e in enumerate(cols) if e>>x&1) for x in ground]
    hit={e:sum(1<<j for j,f in enumerate(cols) if f&e) for e in edges}
    witnesses={e:{x:sum(1<<j for j,f in enumerate(cols) if f&e==1<<x)
                  for x in verts(e)} for e in edges}
    allV=2**n-1
    allC=2**len(cols)-1
    nodes=Counter()
    def solve(covered, G, chosen, bound):
        nodes[len(chosen)]+=1
        if any(not s&G for s in colidx):return
        if covered==n:
            good=0
            for e in chosen:
                for x in verts(e):
                    if witnesses[e][x]&G:good|=1<<x
            if good==allV:return chosen,G
            target=next(verts(allV^good))
        else:
            target=covered
        other=range(min(n,covered+1))
        others=[x for x in other if x!=target]
        for a in range(r):
            if max(covered,target+1)+a>n:continue
            fresh=((1<<a)-1)<<max(covered,target+1)
            for L in combinations(others,r-1-a):
                e=fresh|(1<<target)|sum(1<<x for x in L)
                if not G&witnesses[e][target]: continue
                if e in chosen:continue
                h=G&hit[e]
                if any(not h&j for j in bound):continue
                new=bound+(witnesses[e][target],)
                res=solve(max(covered,e.bit_length()),h,chosen+(e,),new)
                if res:return res
    result=solve(0,allC,(),())
    print(n,r,k,list(nodes.values()),bool(result))
    return result

if __name__=='__main__':
    for n in [10,11]:exact(n,3,3)
```

```text
10 3 3 [1, 1, 1, 1, 1, 1, 2, 13, 1] True
11 3 3 [1, 1, 7, 103, 2191, 35709, 202947, 248684, 13176] False
```

</details>

<details>
<summary>閾値での二値の判別、法4での調整、強制される点の和。右は経路数、可能な選択数、必須点数</summary>

```python
from itertools import combinations
from math import comb

def sets(n, k):
    return [sum(1<<x for x in v) for j in range(k+1)
            for v in combinations(range(n),j)]

def ideal(r,k,a,b):
    d=a+b
    H=[]
    for I in combinations(range(d),a):
        q=sum(1<<i for i in I)
        for _ in range(k-b):
            H.append(q|(((1<<(r-a))-1)<<d))
            d+=r-a
    return d,H

def check(n,H,k,s):
    # T は開く場所、F は停止。
    U=(1<<n)-1
    feasible=[]
    for T in sets(n,k):
        # 閾値を持つ二次応答の区別と、経路ごとの横断を照合。
        good=all(e&T for e in H)
        probe=lambda e,t:tuple(int((t*int(bool(e>>j&1)))**2>=1)
                          for j in range(n) if T>>j&1)
        assert good==all(probe(e,1)!=probe(e,0) for e in H)
        # 4 を法とする出力の像を直接作る。
        def image(e):
            vals={0}
            for j in range(n):
                if e & T & (1<<j):
                    vals={(v+a)%4 for v in vals for a in range(4)}
            return vals
        assert good==all(len(image(e))==4 for e in H)
        if good:feasible.append(T)
    assert feasible
    force=0
    for F in sets(n,s):
        plans=[b for b in feasible if not b&F]
        if not plans:continue
        needed=U
        for b in plans:needed&=b
        force|=needed
    assert force==U
    return len(H),len(feasible),force.bit_count()

for r,k in [(2,4),(3,3),(3,4),(4,3)]:
    val,a,b=max((a+b+comb(a+b,a)*(r-a)*(k-b),a,b)
                for a in range(r) for b in range(k))
    n,H=ideal(r,k,a,b)
    assert val==n
    print((r,k),(a,b),check(n,H,k,r-1))
```

```text
(2, 4) (1, 2) (6, 10, 9)
(3, 3) (2, 2) (6, 10, 10)
(3, 4) (2, 2) (12, 59, 16)
(4, 3) (2, 2) (6, 16, 16)
```

</details>

<details>
<summary>係数列の補間と二段公開。二つの秘密で周辺分布が一致する異なる同時分布の組数と漏洩の最小・最大（ビット）</summary>

```python
from itertools import product
from math import log2

# (5) のうち S=0。有限体上で係数と観測値を直接比較。
for p,d in [(5,1),(7,2),(11,1)]:
    images=[set() for _ in range(2*d+2)]
    for coef in product(range(p),repeat=2*d+1):
        z=tuple(sum(c*t**i for i,c in enumerate(coef))%p
                for t in range(2*d+1))
        for j,table in enumerate(images):table.add(z[:j])
    print("values",p,d,list(map(len,images)))
    assert all(len(T)==p**j for j,T in enumerate(images))

# 二値の二時点の同時分布、区分は等確率。独立性は整数で判断。
def info(a,b):
    def h(w):
        return -sum(x/sum(w)*log2(x/sum(w)) for x in w if x)
    return h([i+j for i,j in zip(a,b)])-(h(a)+h(b))/2

for m in (2,4,7):
    laws=[x for x in product(range(m+1),repeat=4) if sum(x)==m]
    def marg(a):return a[0]+a[1],a[0]+a[2]
    q=[info(a,b) for a in laws for b in laws if marg(a)==marg(b) and a!=b]
    print("join",m,len(q),round(min(q),6),round(max(q),6))
print("bias",round(info([3,1],[1,3]),6))
```

```text
values 5 1 [1, 5, 25, 125]
values 7 2 [1, 7, 49, 343, 2401, 16807]
values 11 1 [1, 11, 121, 1331]
join 2 2 1.0 1.0
join 4 22 0.311278 1.0
join 7 160 0.062899 0.742169
bias 0.188722
```

</details>

<a id="checks2"></a>
## 付録 II　第2回の検算

[反証済み no-go] 最初の二つは事前予測と反例の行数・階数の確認。独立の反証担当は、点の所属を一、二行に限った別の列挙でも同じ反例を得た。
二行に所属する点を辺とする単純グラフを同型を除いて頂点追加で求め、重複度を列挙し、残りを専用点とした。この範囲では六行と七行の最大はそれぞれ137と132。直和の上限136も成分内の全候補から独立に検算した。

<details>
<summary>予測 X, Y, Z。各説の値とそれを与える成分</summary>

```python
from math import comb
def c(n,t):
    return comb(n,t) if n>=t>=0 else 0
def part(r,k,d,a,b,h):
    if not a:
        return {(0,1):1,(1,1):r}
    n=a+b
    t={(j,b+1):comb(n,j) for j in range(min(b+1,d)+1)}
    for u in range(a,n+1):
        cost=n-u+h*comb(u,a)
        if cost>k:break
        for j in range(1,d+1):
            cover=sum((-1)**(u-v)*comb(u,v)*c(h*c(v,a),j)
                      for v in range(a,u+1))
            for p in range(min(n-u,d-j)+1):
                key=j+p,cost
                t[key]=t.get(key,0)+comb(n,u)*cover*(r-a)**j*comb(n-u,p)
    return {key:t[key] for key in t if t[key]}
def join(A,B,k,d):
    z={}
    for (j,g),a in A.items():
        for (l,t),b in B.items():
            key=j+l,g+t
            if j+l<=d and g+t<=k:z[key]=z.get(key,0)+a*b
    return z
def score(T,d):
    return sum(c(d,i)*v for (i,t),v in T.items())
def preds(r,k,d):
    x=sum(comb(d,i)*comb(k,i)*r**i for i in range(min(k,d)+1))
    L=[(0,0,1)]+[(a,b,h) for a in range(1,r) for b in range(k)
                 for h in range(1,k-b+1)]
    parts=[part(r,k,d,*l) for l in L]
    y=max([(x,(0,0,1))]+[(score(t,d),l) for t,l in zip(parts,L)])
    def solve(start,rem,T,path):
        z=score(T,d),path
        for i in range(start,len(L)):
            a,b,h=L[i]
            if b+h<=rem and (not path or max(m for _,_,m in path)+b<=rem):
                z=max(z,solve(i,rem-b-1,join(T,parts[i],k,d),path+((a,b,h),)))
        return z
    z=solve(0,k,{(0,0):1},())
    return x,y,z
if __name__=='__main__':
    for args in ((4,4,2),(2,4,1),(2,6,2),(2,9,2),(3,6,2),(3,8,2),(3,6,3),(4,6,2)):
        print(args,preds(*args),flush=True)
```

```text
(4, 4, 2) (129, (135, (2, 2, 2)), (136, ((2, 1, 1), (2, 1, 1))))
(2, 4, 1) (9, (10, (1, 2, 2)), (10, ((1, 2, 2),)))
(2, 6, 2) (85, (87, (1, 3, 3)), (87, ((1, 3, 3),)))
(2, 9, 2) (181, (239, (1, 6, 2)), (239, ((1, 6, 2),)))
(3, 6, 2) (172, (223, (2, 4, 2)), (223, ((2, 4, 2),)))
(3, 8, 2) (301, (540, (2, 5, 3)), (540, ((2, 5, 3),)))
(3, 6, 3) (1000, (1043, (1, 3, 2)), (1043, ((1, 3, 2),)))
(4, 6, 2) (289, (491, (3, 4, 2)), (491, ((3, 4, 2),)))
```

</details>

<details>
<summary>反例の面数、行数の最小性と二つの体での評価階数</summary>

```python
from itertools import combinations, product
from math import comb
from collections import Counter

# A column in shared contains the numbers of the rows that can use it.
def rows(shared,m):
    n=len(shared)
    H=[]
    for i in range(m):
        s=sum(1<<j for j,A in enumerate(shared) if (A>>i)&1)
        a=4-s.bit_count()
        H.append(s|(((1<<a)-1)<<n))
        n+=a
    return H

def profile(H):
    F=Counter()
    shadow=set()
    def add(T):
        if not all(T&e for e in H):return
        if any(not any(T&e==x for e in H) for x in bits(T)):return
        F[T.bit_count()]+=1
        v=T
        while v:
            shadow.add(v)
            v=(v-1)&T
    def bits(v):
        while v:
            yield v&-v
            v^=v&-v
    # A minimal transversal chooses a point on the first unhit row.
    prev={0}
    for e in H:
        q=set()
        for t in prev:
            if t&e:q.add(t)
            elif t.bit_count()<4:q.update(t|x for x in bits(e))
        prev=q
    for T in prev:add(T)
    f=[1]+[sum(x.bit_count()==j for x in shadow) for j in range(1,5)]
    return f,sorted(F.items()),1+2*f[1]+f[2]

def small(m):
    opts=[s for s in range(1,1<<m) if s.bit_count()>=2]
    def step(j,T,slack):
        yield T
        for i in range(j,len(opts)):
            s=opts[i]
            if s.bit_count()>1+slack:continue
            U=T+[s]
            if any(sum(x>>v&1 for x in U)>4 for v in range(m)):continue
            yield from step(i,U,slack-s.bit_count()+1)
    scores=[profile(rows(L,m))[2] for L in step(0,[],4*m-16)]
    return len(scores),max(scores)

shared=[3,5,6,24,40,48]
for extra in [[],[12],[12,33]]:
    print(extra,profile(rows(shared+extra,6)))
for m in [4,5]:
    print("rows",m,small(m))

# Test interpolation by direct evaluation over two different fields.
def rank(A,p):
    basis={}
    for row in A:
        for j in range(len(row)):
            if not row[j]:continue
            if j in basis:
                row=[(a-row[j]*b)%p for a,b in zip(row,basis[j])]
            else:
                basis[j]=[a*pow(row[j],-1,p)%p for a in row]
                break
    return len(basis)

H=rows(shared+[12],6)
n=max(H).bit_length()
hits=lambda T:all(T&e for e in H)
B=[t for i in range(1,5) for u in combinations(range(n),i)
   if hits(t:=sum(1<<j for j in u)) and all(not hits(t^(1<<j)) for j in u)]
masks=sorted({sum(1<<j for j in I) for j0 in range(3)
             for I in combinations(range(n),j0)
             if any(all(b>>j&1 for j in I) for b in B)})
tests=[[a*int(t>>j&1) for j in range(n)]
       for t in masks for a in ([1,2] if t.bit_count()==1 else [1])]
table=[[1]+x+[u*v for i,u in enumerate(x) for v in x[i:]] for x in tests]
for p in [3,7]:
    print(p,len(B),len(tests),rank([[x%p for x in v] for v in table],p))
```

```text
[] ([1, 18, 99, 162, 81], [(4, 81)], 136)
[12] ([1, 17, 102, 167, 82], [(3, 1), (4, 82)], 137)
[12, 33] ([1, 16, 96, 176, 87], [(3, 2), (4, 87)], 129)
rows 4 (1, 129)
rows 5 (1772, 132)
3 83 137 137
7 83 137 137
```

</details>

<details>
<summary>六、七行で各点が高々二行を兼ねるときの独立探索</summary>

```python
"""r=k=4, d=2, 6 or 7 rows, 1 or 2 incidences per point, repeated columns OK."""
from itertools import combinations, permutations, product
from collections import Counter
from math import comb

def canonical(n,E):
    nb=[[] for _ in range(n)]
    for a,b in E: nb[a].append(b);nb[b].append(a)
    colors=[len(N) for N in nb]
    for _ in range(n):
        S=[(colors[i],tuple(sorted(colors[j] for j in N))) for i,N in enumerate(nb)]
        D={t:c for c,t in enumerate(sorted(set(S)))}
        cols=[D[t] for t in S]
        if cols==colors:break
        colors=cols
    classes=[[i for i,x in enumerate(colors) if x==c] for c in sorted(set(colors))]
    best=None
    for p in product(*(permutations(g) for g in classes)):
        order=[v for g in p for v in g]
        inv=[0]*n
        for j,x in enumerate(order): inv[x]=j
        res=tuple(sorted((min(inv[a],inv[b]),max(inv[a],inv[b])) for a,b in E))
        if best is None or res<best:best=res
    return best

def bases(n):
    B={()}
    for j in range(n):
        out=set()
        for E in B:
            allowed=[i for i in range(j) if sum(i in e for e in E)<4]
            for q in range(min(4,len(allowed))+1):
                for row in combinations(allowed,q):
                    out.add(canonical(j+1,E+tuple((v,j) for v in row)))
        B=out
        print('simple degree<=4',j+1,len(B),flush=True)
    return B

def weights(n,E):
    # Start at multiplicity 1 on all non-loop edges
    remaining=[4]*n
    M=[1]*len(E)
    for a,b in E:remaining[a]-=1;remaining[b]-=1
    def gen(i):
        if i==len(E):
            yield tuple(M+remaining)
            return
        a,b=E[i]
        for extra in range(min(remaining[a],remaining[b])+1):
            M[i]=extra+1
            remaining[a]-=extra;remaining[b]-=extra
            yield from gen(i+1)
            remaining[a]+=extra;remaining[b]+=extra
    yield from gen(0)

def possible(n,E):
    masks=[(1<<a)|(1<<b) for a,b in E]+[1<<v for v in range(n)]
    for j in range((n+1)//2,5):
        for T in combinations(range(len(masks)),j):
            covered=twice=0
            for i in T:
                twice|=covered&masks[i]
                covered|=masks[i]
            if covered!=(1<<n)-1:continue
            if all(masks[i]&~twice for i in T):yield T

def check(n):
    best=total=feasible=0
    hist=Counter()
    for E in sorted(bases(n)):
        T=list(possible(n,E))
        for W in weights(n,E):
            total+=1
            A=[t for t in T if all(W[i] for i in t)]
            if not A:continue
            feasible+=1
            F1=sum(W[i] for i in {x for t in A for x in t})
            F2=sum(W[i]*W[j] for i,j in {p for t in A for p in combinations(t,2)})
            val=1+2*F1+F2
            hist[val]+=1
            if val>best:
                best=val;winner=E,W,F1,F2,A
    print('n',n,'assignments',total,'feasible',feasible,'best',best,'top',sorted(hist.items(),reverse=True)[:5],flush=True)
    verify(n,winner,best)

def verify(n,winner,best):
    E,W,F1,F2,A=winner
    rows=[set() for _ in range(n)]
    for m,sites in zip(W,list(E)+[(v,) for v in range(n)]):
        for _ in range(m):
            z=len(set().union(*rows))
            for u in sites:rows[u].add(z)
    assert all(len(e)==4 for e in rows)
    V=set().union(*rows)
    sol=[]
    for j in range(1,5):
        for t in combinations(V,j):
            U=set(t)
            if all(e&U for e in rows) and all(any(e&U=={v} for e in rows) for v in U):
                sol.append(t)
    a=len({v for t in sol for v in t})
    b=len({p for t in sol for p in combinations(t,2)})
    assert (a,b,1+2*a+b)==(F1,F2,best)
    print('expanded','transversals',len(sol),'f_1',a,'f_2',b,'M',best,flush=True)

if __name__=='__main__':
    for n in [6,7]:check(n)
```

```text
simple degree<=4 1 1
simple degree<=4 2 2
simple degree<=4 3 4
simple degree<=4 4 11
simple degree<=4 5 34
simple degree<=4 6 122
n 6 assignments 2406 feasible 2379 best 137 top [(137, 1), (136, 3), (134, 2), (133, 3), (132, 8)]
expanded transversals 83 f_1 17 f_2 102 M 137
simple degree<=4 1 1
simple degree<=4 2 2
simple degree<=4 3 4
simple degree<=4 4 11
simple degree<=4 5 34
simple degree<=4 6 122
simple degree<=4 7 510
n 7 assignments 11977 feasible 11084 best 132 top [(132, 2), (130, 2), (129, 16), (128, 17), (127, 36)]
expanded transversals 52 f_1 16 f_2 99 M 132
```

</details>

<details>
<summary>六行の例の直接検算と、直和 2764 個の比較</summary>

```python
"""反例と全候補直和を、各成分の4点以下の集合の直接列挙で検算する。"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from itertools import count

K=R=4
H=[{0,1,7,8},{0,2,9,10},{3,4,11,12},{3,5,13,14},{1,2,6,15},{4,5,6,16}]

def block(a,b,h):
    n=a+b
    V=count(n)
    return [set(S)|{next(V) for _ in range(R-a)}
            for S in combinations(range(n),a) for _ in range(h)]

def direct(edges):
    V=sorted(set.union(*edges))
    mins={}
    hist=Counter()
    for c in range(K+1):
        for z in combinations(V,c):
            hits=[set(z)&e for e in edges]
            if not all(hits) or any({v} not in hits for v in z):continue
            hist[c]+=1
            for j in range(3):
                for s in combinations(z,j):mins.setdefault(s,c)
    P=Counter((len(s),c) for s,c in mins.items())
    return P,hist

def val(P):
    f=tuple(sum(q for (i,c),q in P.items() if i==j) for j in range(3))
    return f[0]+2*f[1]+f[2],f

def combine(P,Q):
    G=Counter()
    for (j,c),x in P.items():
        for (i,t),y in Q.items():
            if i+j<=2 and c+t<=K:G[i+j,c+t]+=x*y
    return G

def main():
    P,hist=direct(H)
    print('H',val(P),'number by size',dict(hist),'extension counts',sorted(P.items()))
    assert val(P)==(137,(1,17,102))
    # b+1 is the minimum cost, and a private point costs at least b+h.
    # For h>4-b no such point can appear. Replacing h by 1 keeps
    # every all-core transversal of size b+1. A lone edge is (1,0,1).
    tab={}
    for a in range(1,R):
        for b in range(K):
            for h in range(1,K-b+1):
                Q,_=direct(block(a,b,h))
                assert Q[0,b+1]==1
                tab[a,b,h]=Q
    best={}
    counts=Counter()
    for n in range(1,K+1):
        for G in combinations_with_replacement(tab,n):
            part=tuple(sorted(b+1 for a,b,h in G))
            if sum(part)>K:continue
            counts[part]+=1
            F=Counter({(0,0):1})
            for t in G:F=combine(F,tab[t])
            candidate=val(F),G
            if part not in best or best[part]<candidate:best[part]=candidate
    for part in sorted(best,key=lambda s:(sum(s),s)):
        print(part,counts[part],best[part])
    print('all',sum(counts.values()),'best',max(best.values()))
    assert max(best.values())[0]==(136,(1,18,99))
if __name__=='__main__':main()
```

```text
H (137, (1, 17, 102)) number by size {3: 1, 4: 82} extension counts [((0, 3), 1), ((1, 3), 3), ((1, 4), 14), ((2, 3), 3), ((2, 4), 99)]
(1,) 12 ((81, (1, 13, 54)), ((1, 0, 4),))
(1, 1) 78 ((114, (1, 20, 73)), ((1, 0, 3), (1, 0, 3)))
(2,) 9 ((114, (1, 20, 73)), ((1, 1, 3),))
(1, 1, 1) 364 ((124, (1, 18, 87)), ((1, 0, 2), (1, 0, 2), (3, 0, 1)))
(1, 2) 108 ((126, (1, 19, 87)), ((2, 1, 2), (3, 0, 1)))
(3,) 6 ((135, (1, 28, 78)), ((2, 2, 2),))
(1, 1, 1, 1) 1365 ((129, (1, 16, 96)), ((3, 0, 1), (3, 0, 1), (3, 0, 1), (3, 0, 1)))
(1, 1, 2) 702 ((132, (1, 17, 97)), ((2, 1, 1), (3, 0, 1), (3, 0, 1)))
(1, 3) 72 ((135, (1, 20, 94)), ((2, 2, 1), (3, 0, 1)))
(2, 2) 45 ((136, (1, 18, 99)), ((2, 1, 1), (2, 1, 1)))
(4,) 3 ((129, (1, 16, 96)), ((1, 3, 1),))
all 2764 best ((136, (1, 18, 99)), ((2, 1, 1), (2, 1, 1)))
```

</details>
