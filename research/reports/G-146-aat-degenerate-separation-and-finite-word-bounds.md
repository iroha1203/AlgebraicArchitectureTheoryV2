# G-146　何か所で、どの深さまで、何手先を試せばよいか

[GOAL](../goals/G-146-aat-degenerate-separation-and-finite-word-bounds.md) ・ [追跡 Issue #8595](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8595) ・ [n1040 第3問](../../docs/note/n1040_ten_problems_of_aat_and_shigure.md)

[紙上証明済み・査読通過] 単元をガードに使うとき、実行に同意すべき場所がいくつあるかで一様有限決定の可否が分かれる。第1サイクルでは定理 1 を中間結果とした。

## 1　どの変更を共通にするか

[開予想] **第 1 サイクルの問い。** 同じ変更列を複数の環境へ配るとき、どの環境でも選び直せる検査から何が抜けるか。
以下でラベルは次のラベルまでの命題、導出、検算を含む。比較する実現、基準とする Law、初期点と更新は検査の前に指定する。

| 舞台 | 既知の到達点 | 同じ観測で答えが分かれる組 |
|---|---|---|
| A　退化の分離 | [n1027 §4.4](../../docs/note/n1027_shigure_v2_mathematical_foundations.md) の二次障害、[n1037 §5.10](../../docs/note/n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md) の一残差の最小長 | $u^2=v^2=0$ のもとで出力 $0$ と $uv$ は全ての体と全長の一変数切断で一致する。二方向では異なる |
| B　全域変更 | [第24章](../../docs/aat/algebraic_geometric_theory/part_7/chapter_24_uniform_finiteness_of_polynomial_operations.md) と n1037 §§7–8 で普遍上限の存在。二次の塔の高さは未決 | $x^2=0$ に恒等とせん断を作用させ、初めの二値 $x=u,x'=v$ を許す。両検査を通った幾何点では以後も零。標数零の二方向ではせん断だけが次に $-4uv$ を返す |
| C　実行と退路 | n1037 §3.3 は局所環の冪零次数を固定して単元ガードを全域化。n1027 定理5.1d は開閉の生存領域に二段の閉条件を使う | 開目標 $z\ne0$ を満たす体上の $(x,z)=(n,1)$ から $x'=x-1$ とする。$z'=z$ と $z'=xz$ は初めの $n$ 手まで目標内にあり、標数零で後者だけが次に全退路を失う |

[紙上証明済み・査読通過] **同じ語の規約。** 非零単位的可換環 $S$ で Atom の値を $x\in S^N$ とする。
有限個の名前付き変更 $j$ は多項式 $F_j$ によって更新し、$g_j(x)\in S^\times$ のときだけ実行できる。無効手は除く。ガード $1$ も許す。
第24章と同じく $vw$ は $w$ から実行する。語 $w$ の途中で読むガードの積を $G_w$、最後に読む多項式を $h_w=h\circ F_w$ と書く。
空語では $G=1$。候補ごとに初期点と係数を固定する。次の三つの最短長を測り、該当語がなければ $\infty$ とする。

* $D$ は有効語で Law 残差 $h_w\ne0$ となるまで。これは安全違反である。
* $R$ は有効語で $h_w$ が単元になるまで。これは開目標への到達である。
* $L$ は有効語で到達した先で $R=\infty$ となるまで。$L=\infty$ が $\mathrm{AG}\,\mathrm{EF}$ である。

どの環境でも同じ語を実行する。退路は運用の各接頭語を見た後で選び直す。異なる接頭語で同じ退路を予約する条件は課さない。
$D$ と $R$ は問題に応じて別の $h$ を使える。残差の有限個のどれかを検出するなら最短長の最小を取る。
$R$ で複数の式のどれかが全環境で単元となる条件と、各環境で別の式を選んでよい条件は区別する。
後者は有限生成イデアルが単位イデアルになる条件である。

### 1.1　検算に先立つ予測と結果

[反証済み no-go] [先に固定した表](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8595#issuecomment-8182779532)では、GOAL の三つの方向を次の検査可能な命題にした。

| 説 | 二環境を別々に更新してから単元を要求 | 一つの極大イデアルで深さ・文字数を増やす | 結果 |
|---|---|---|---|
| H1　各局所での有限最短長の最大で足りる | 延びない | 共通化による増分なし | 二成分で反証 |
| H2　極大イデアルの個数が有限決定を分ける | 延びうる | 各固定変数数・次数で有界 | §2 の同値 |
| H3　厚みだけで有限決定が失われる | 長さは決めない | ある固定変数数・次数で非有界 | §2 の上界で反証 |

$S=\mathbb F_2\times\mathbb F_2$、初期値 $(0,0)$ から二文字がそれぞれ一方を $1$ にし他方を保つ。
$h=x$ の $R$ は各成分で $1$、全体で $2$。一文字でも $(0,1)\mapsto(1,0)\mapsto(1,1)$ を $F(u,v)=(1,1+v)$ で実現できる。
$D$ でも、初期値 $x=y=0$ から無条件で $(x,y)=(1,0)$ にする文字と、ガード $(1,x_2),(x_1,1)$ でそれぞれ $(0,1)$ にする二文字を使えば、残差 $y$ の初違反は各成分で $1$、全体で $2$。ここで $x_i$ は直積の第 $i$ 成分で、ガードは定数と $x$ の一次結合である。
一つの極大イデアルならその局所化は元の環であり、この差には二つが最小である。空語での非零はどれかの局所化で検出される。全成分で空語から単元なら元の環でも単元である。両例とも全局所の値が有限な場合の最小の遅れである。

## 2　単元ガードに対する有限決定

[紙上証明済み・査読通過] **定理 1。** 環の族 $\mathcal S$ を固定する。$b(S)=|\operatorname{Max} S|$ とする。
$D,R$ のそれぞれについて次は同値である。

1. どの $N,d\ge1$ に対しても、変数数 $N$、更新・ガード・最後の式の次数 $\le d$ で、族の全ての環と全ての係数・点・有限文字集合にわたり、最短長の有限値に共通上限がある。
2. $b(S)$ が族で一様有界である。

上限 $b$ を与えれば、全ての $b(S)\le b$ に対する最良の語長を計算できる。
係数を置く環は任意で、判定に効くのは実際に値を取る試験環 $S$ である。
一つの $N,d$ だけで必要性を主張すると誤る。例えば $\mathbb Z$ 上の一変数では、非零多項式の根が高々 $d$ 個で、最短違反の前に同じ状態は現れない。

**必要性。** $n$ 個の異なる極大イデアルを選ぶ。中国剰余定理で、選んだ各剰余体では第 $i$ 成分だけ $1$ の元 $a_i$ を取り、最後の元を $1-\sum_{i<n}a_i$ として $\sum a_i=1$ にする。
$x=0$ からの文字 $x\leftarrow x+a_i$ で単元になるには全ての名前が必要であり、一度ずつ使えば足りる。
$D$ には初期値 $y=0$ と、$x$ が単元のときだけ $y\leftarrow1$ とする文字を加えれば $n+1$ 手を要する。
選ばなかった極大イデアルがあっても最後は $1$ である。

### 2.1　環ごとに異なる零判定を組み合わせる補題

[紙上証明済み・査読通過] **補題。** 固定個の変数と、名前ごとに同じ有限個の変数を置いた整数係数多項式を使う。
行 $i$ は最初の $n_i$ 個の名前を使う。古い行の名前は後の行へ狭義単調に付け替える。
各行に次のデータがあるとする。

* 固定長の非負整数列と、各名前に付く固定長の非負整数列。これをまとめて印 $v_i$ と呼ぶ。
* $b$ 個の多項式 $A_i^1,\ldots,A_i^b$ と、各式ごとに指定した体への評価。各式は自分の行で非零。標数は全て異なってよい。

無限に行があれば、ある $k<i$ と付け替えがあり、$v_k\le v_i$ が成分ごとに成り立ち、かつ、$k$ 行の全ての式が $i$ 行の対応する評価で非零になる。印の空いた位置は零で埋める。

**証明。** $b=0$ は Dickson の補題と Higman の補題である。$b>0$ で結論を避ける列があると仮定する。
第一式を順次簡約する。単項式順序は次数の後で固定変数、名前順の変数の指数を辞書式に比較する。付け替えはこの順序を保つ。
各行の簡約の際には、その行のもとの印以下であり、残りの $b-1$ 個の式がその行の評価で全て非零になる前の行を、付け替えも含めて使う。残りの式には次に述べる積への更新を反映する。

前の行の簡約済み先頭単項式が現在の先頭単項式を割り、符号を正にそろえた先頭係数が現在の係数以下なら、整数の商を使って引く。
一回ごとに先頭単項式またはその係数の絶対値が減る。使った前の行の残りの式を、対応する位置ごとに現在の行の残りの式に掛ける。
この積は現在の評価で非零である。

簡約済みの式は、もとの印がその行以下で、残りの積が非零なら残りの式も非零となる過去・現在の行の第一式の線形結合である。付け替えは合成し、印の比較は推移するため、これは引くたびに保たれる。
従って引いた式は全て現在の第一評価で零である。さもなければ結論を避けた仮定に反する。
自分の第一式は非零のままであり、簡約は零になることなく停止する。

各行の印に、簡約後の先頭単項式の指数と正の先頭係数を追加する。第一式を忘れ、残りの積に帰納法を使う。
得られた二行では、前の行を使って後の行の簡約をさらに進められる。これは停止条件に反する。□

### 2.2　一つの環で残った差と複数の体での可否

[紙上証明済み・査読通過] **十分性。** 上限がなければ、任意の $i\ge1$ で最短長がちょうど $i$ の例がある。
もっと長い最短語の最後の $i$ 文字を、その直前の点から実行すればよい。
その語に現れる文字だけを残して初めから番号を振る。
更新・ガードの係数を名前ごとの変数にし、初期値と $h$ の係数は固定個の変数にした普遍式を考える。
$i$ 行の評価にはその例の係数と点を使う。極大イデアルは重複を許して $b$ 個並べる。

$R$ なら $A_i^j=G_{w_i}h_{w_i}$ を各剰余体で評価する。補題を印なしで使うと、後の行で成功する短い語がある。

$D$ では $G_{w_i}$ を各剰余体で読み、$h_{w_i}$ を環そのもので読む。
補題の帰納段と同じ整数除法を、第一段として $h_{w_i}$ に対し停止条件まで繰り返す。使える前の行のガードの積は全剰余体で非零なので、対応する短い語は全て有効である。
最短性から、それらの残差は環の中で零であり、引いても今の非零値は消えない。
積を作るのは剰余体側だけなので、環に零因子があってもよい。
簡約後の印と $b$ 個の積に補題を使えば、ここでも停止に反する。これで十分性が従う。□

この操作は n1037 §7.2 の全域の簡約を、**どの短い語を引いてよいかも変化する**場合に拡張する。
開条件の積を残差に掛ける方法では、無効な手のガードが非零の冪零元の場合に虚偽の違反が出る。剰余体が異標数なら、一つの体上で全成分のガードを掛けることもできない。

### 2.3　ちょうど何手必要かを判定する

[紙上証明済み・査読通過] 正の長さ $i$ の最短語の存在だけを検査すればよい。文字数は高々 $i$、全て別名の一語を標的とする。
同じ更新とガードを複製しても短い実行はもとの実行に戻せる。文字数を制限する場合は位置の分割を使う（n1037 §7.17）。

普遍式の環を $P$、$b$ 個の極大イデアルの逆像を $\mathfrak p_j\in\operatorname{Spec}P$ とする。
長さ $i$ 以下の各語の $G_w$ がどの $\mathfrak p_j$ に属すかを有限通りに分ける。
全てで属さない語を有効とし、標的 $w$ も有効とする。$R$ は $h_v$ の所属も同じように検査すればよい。
$D$ では短い有効語の残差が生成するイデアルを $J$ とする。必要十分条件は

$$
 J\subseteq\mathfrak p_j\quad(\text{全 }j),\qquad
 (J:h_w)\subseteq\mathfrak p_a\quad(\text{ある }a).                 \tag{1}
$$

必要性は $h_w$ の値の消滅イデアルを含む極大イデアルを選べばよい。十分性には $a$ 番で $(P/J)_{\mathfrak p_a}$、他では $\kappa(\mathfrak p_j)$ を取り、直積を作る。
仕様に初期方程式があれば $J$ に加える。この場合も (1) は指定時刻の検査に使えるが、指定初期点から途中点に移ってよいとは限らない。

各場所での条件は $V(I)\cap D(g)$ の非空性で、$1\notin(I,1-tg)$ を整数係数で調べられる。商イデアルも消去で計算できる。
初期点を自由にした普遍上限は最初の不成立の $i$ から $1$ を引けばよい。§2.2 により必ず止まる。
さらに $P$ は有限生成 $\mathbb Z$ 代数なので各非空条件に有限剰余体を持つ閉点がある。
$a$ 番で極大イデアルの十分高い冪を加えても、Krull の交叉定理で非零値が残る。
従って **短い全ての語を同時に退けるのに、厚みのある有限局所環は高々一つでよい**。他の場所は有限体で足りる。
これは普遍例の構成であり、所与の任意の $S$ 自体に有限商があるという主張はしない。

### 2.4　二場所の厳密値と設計判断

[紙上証明済み・査読通過] $N=d=1,\ b=2$ で $R$ の最良の上限は $5$。各剰余体で $h$ が非定数なら、その唯一の根に対応する縦線・横線を取る。零定数の場所があれば成功不能、非零定数なら対応する線はない。
最短成功路の成功前の剰余体対は相異なり、この二線の和集合にある。

片方の線が最後に現れる時点を取り、その直後の文字を見る。固定した側のガードはその線上で常に通り、更新後はその側の根を外れる。
これが終手なら、自由な側でガードが零か、更新後に根となる点が、既に通った同じ線上の点を尽くす。そうでなければ短縮できる。
どちらの式も最後の点で非零の一次以下の式だから、そのような点は高々二つである。
終手でなければ他方の線へ移る。自由な側の更新が非定数ならその根への逆像は今の点だけである。定数ならガードを通った全点から同じ行先となる。
いずれも以前の点ではガードが零でなければ短縮できるので、高々一点である。
従って合計は $3+2$ 以下、両線がともに終手直前まで残る場合も交点を一度引いて $3+3-1=5$ 以下。
独立反証で得た $\mathbb F_3^2$ の達成例では
$(0,1),(0,2),(1,0),(2,0),(0,0),(1,1)$ と進む。全ての短い語は末尾の幅優先探索で検査する。

[反証済み no-go] 二拠点で同じ復旧指示を使うロールバックを考える。各拠点の準備済みフラグ $x$ を $0$ から $1$ にする。
候補甲（費用 1）は他方の準備が必要で、二文字はそれぞれガード $(1,x_2),(x_1,1)$、更新 $(1,x_2),(x_1,1)$ とする。
候補乙（費用 2）は同じ更新を無条件に許す。両拠点が準備済みになれば成功、期限二手、通過した候補の最小費用を選ぶ。
別々の系として試すと甲が通る。共通指示なら甲は一手も進めず、乙だけが通る。
これは小例の直接計算である。定理 1 を使うと、期限自体のない試験で、名前数や冪零次数が増えても場所数を固定すれば事前に有限の打切りを設けられる。

[開予想] **引継ぎ。** 残すのは (1) の「一つの非零と全ての場所の実行可否」。局所最短長の最大という説明を退ける。
次の判別は、変更名を固定したとき、極大イデアルがいくら多くても共通の語を短くできる環があるか。

## 第 1 サイクルの判定

[開予想] 大予想への認定は見送る。H2 の同値は中間結果で、上下界の桁と試験の最小化を含む一般形が残る。

| 独立査読 | 中心候補の認定 | 部分結果 |
|---|---|---|
| 厳密性・反証 | Major。証明が閉じ、困難な予想の条件を満たさない | No major findings。二場所の達成例を長さ 5 まで直接列挙 |
| 新規性・波及 | Major。設定 C の前進にとどまる | No major findings。異標数でも使える条件付きの簡約 |
| 工学 | Major。退路喪失と健全な冗長性を保つ試験は未決 | No major findings。二拠点の全語を独立確認 |

| 1 反証 | 2 鋭さ | 3 根拠・壁 | 4 新規性 | 5 波及 | 6 工学 | 7 査読 |
|---|---|---|---|---|---|---|
| 部分 | 部分 | 壁が未達 | 部分 | 未達 | 部分 | 中心未通過 |


## 3　有限決定の三つの条件

[紙上証明済み・査読通過] **定理 2。** [第 2 サイクルで先に定めた比較](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8595#issuecomment-8183001670)で文字数 $m$ を上限の入力に戻す。
「有界」は全ての $N,d$、右列ではさらに全ての $m$ をそれぞれ固定し、全初期点・全係数・族の全環で有限な最短長に一様上限があることを表す。
$\kappa(P)=S/P$（$P$ は極大イデアル）とし、次の三条件を使う。定数は環族で共通である。

* (a) $|\operatorname{Max} S|\le b$。
* (b) ある有限 $q,B$ で $\#\{P:|\kappa(P)|>q\}\le B$。
* (c) ある有限 $Q$ で全ての $|\kappa(P)|\le Q$。

| 有界にしたい長さ | 文字数に依存しない上限 | 文字数に依存してよい上限 |
|---|---|---|
| $D$　安全違反 | (a) | (b) |
| $R$　現在点からの復旧 | (a) | (b) |
| $L$　退路の喪失 | (a) かつ (c) | (c) |

左下は $|S/\operatorname{Jac}(S)|$ の一様有界性と同値である。条件の定数を与えれば上限は計算できる。
位置を持つ制御表は位置数を固定して 0,1 の座標に符号化できる。位置ごとに遷移を別名にし、その位置を表す座標をガードに掛ければ、指定の位置からの意味を保つ。表の自由な初期化は要しない。

**十分性。** (b) の小さい剰余体では体の同型を選び、初期点と全係数の像が同じ場所を一つだけ残す。全語でガードと目標の値が一致する。
$M=N+(m(N+1)+1)\binom{N+d}d$ とすれば、代表の数は大きな場所も含め $B+\sum_{2\le l\le q}l^M$ 以下。$D$ では環の中の非零判定をそのまま残す。
非零値を保つ極大イデアルをその型の代表に選び、その局所化と他の代表の剰余体との直積に移せる。短い語で零だった値は零のままなので §2.3 の計算可能な上限が使える。
(c) のときは同じ圧縮後の剰余体の状態の直積が有限である。$R,L$ はこの上の目標からの逆像とその補集合への到達で求まる。例えば代表数 $k$ で $Q^{Nk}-1$ 手で足りる。(a) もあれば $k=b$ として $m$ を外せる。

**(b) の必要性。** 任意の $n$ に対し、濃度 $>n+1$ の場所を $n$ 個選べるとする。場所 $i=0,\ldots,n-1$ で $t_i^i\ne t_i^n$ となる元を選び、$a_i=(t_i^n-t_i^i)^{-1}$ とする。
根の個数から選べる。中国剰余定理で $t,a$ に持ち上げ、

$$
 x_0=1,\qquad x'=tx,\qquad h(x)=1+a(x-t^n)
$$

を使う。時刻 $i<n$ に $h$ は第 $i$ 場所で消え、時刻 $n$ に環で $1$ となる。従って一文字で $R=n$。
$h$ をガードとして、別の初期値零の座標を $1$ にする二文字目を足せば $D=n+1$。逆に一文字だけの $D$ は、有効な接頭語が一本の列をなすのでガードを外した上限で足りる。

**$L$ の必要性。** 単元になる $h$ を待つ系から、初期値 $z=1$、目標 $z$ が単元、$h$ が単元のときだけ $z$ を $0$ にして戻せなくする文字を加えれば $L=R_{\rm 元}+1$。これで左列の (a) と右列の (b) が必要である。
(b) の下で (c) が破れるとする。一つの大きな場所で $t^i\ne t^n$（$0\le i<n$）となる $t$ を選ぶ。避ける根の個数は有限なのでよい。
この場所だけで $1$、他で $0$ となる係数 $e$ を剰余体上で作る。実際、
$W(T)=\prod_{l=2}^q(T^l-T)$ は小さい全ての体で消える。選んだ体をさらに大きくして $W$ の非零値を取り、他の大きい場所で入力を $0$ とし、必要な倍率とともに中国剰余定理で持ち上げればよい。
$(x,z)=(1,1)$、目標 $z$ が単元、全域の一文字

$$
 x'=tx,\qquad z'=z\big(1-e+e(x-t^n)\big)
$$

とすれば $L=n+1$。よって (c) が必要となる。□

[反証済み no-go] **対立説の判別。** $\mathbb F_2^r$ を全ての $r$ で動かす族は (c) を満たして (a) を破るので、固定文字数でも場所数が決める説は崩れる。
一方、全ての体の族は (a) を満たして (c) を破るので、体の大きさが三問を決める説も崩れる。
両特徴を合わせた $\mathbb F_2^r\times(\mathbb Z/p^e)$ の族は (b) だけを満たす。
$\mathbb Z$ 一つの族は (b) も破る。従って (a) と (c) のどちら一方でも三問は分類できない。

## 4　準アフィン開集合で退路が失われるまで

[紙上証明済み・査読通過] **定理 3。** 各 $X_i$ を体上または $\mathbb Z$ 上有限型のスキームとし、点の空間の有限直積 $X=\prod_i|X_i|$ を直積位相で使う。
異標数の場所を許す。この直積では場所ごとの点を独立に動かし、スキームのファイバー積は取らない。
更新は各成分の開集合上で定義された基礎上の射を並べたもので、定義域はそれらの直積とする。開目標を $U$ とする。
単元判定には各場所での基本開集合を使う。例えば $\mathbb A^2$ の原点を除く開集合では、二座標の一方が非零ならよい。
$R,L$ はこの目標で定め、初期点は $X$ 全体で動かす。

$\operatorname{Pre}(E)=\bigcup_j(\operatorname{dom}F_j\cap F_j^{-1}E)$ と書く。
$U$ に $\operatorname{Pre}$ を加える反復は有限で止まり、補集合 $T$ は全ての有効手で保たれる。$T$ が復旧不能な点全体である。
次に

$$
 B_0=T,\qquad B_{i+1}=B_i\cup\operatorname{Pre}(B_i),\qquad B=\bigcup_i B_i
$$

とすると、$B$ がいずれかの運用で退路を失う点全体になる。次の三条件は同値である。

1. $L$ の有限値に共通上限がある。
2. $B$ は構成可能である。
3. 任意の既約閉集合 $Z\subset X$ で $B\cap Z$ が $Z$ に稠密なら $Z$ の生成点が $B$ に属する。

**さらに各更新が定義域から $X$ へ全射なら**、以上は $\operatorname{Pre}(T)\subseteq T$ と同値である。つまり、いま退路のある点から一手で失う例があるとき、各初期点での実行検査に共通の深さを設けられない。なければ全点で $\mathrm{AG}\,\mathrm{EF}\,U$ と $\mathrm{EF}\,U$ が一致する。

**証明。** 直積の閉集合は閉長方形の有限和になる。実際、既約閉集合の直積の真閉部分集合は、ある非空な基本開長方形と交わらない。
従って一因子を小さな閉集合に替えた有限個の長方形で覆える。因子の次元和に関する帰納法で、各因子を先に既約分解して同じ議論を続ければよい。
既約な閉長方形には生成点の組があり、この帰納法で直積も Noether 空間となる。
従って最初の開集合の昇鎖は停止する。$B_i$ は構成可能なので、1 から 2 が従う。
稠密な構成可能部分集合は既約空間では非空な開集合を含み、2 から 3 が従う。
3 を仮定する。$\overline B$ の各既約成分の生成点はある $B_i$ に入る。$B_i$ はその成分内の非空な開集合を含む。残りの閉集合でこの議論を繰り返すと Noether 帰納法で $B=B_n$ を得る。

全射の場合に $B=B_n$ とする。$Y=\overline B$ と置く。各文字 $F$ について、$B$ の点に移る全ての点は $B$ に入り、全射性から

$$
 Y\subseteq\overline{F(Y\cap\operatorname{dom} F)}
$$

である。右辺は定義域に会う $Y$ の各既約成分の像の閉包の和で、各像の閉包は既約、次元和は増えない。各因子で生成点の剰余体の包含を取り、体上の超越次数か、整数上ならそれに標数零で $1$ を加えた次元公式を用いればよい。
最大次元和の成分は、同じ次元和の像の閉包と一致するほかない。これらを対応させた後、別の成分は既に対応した成分には含まれないので、一段ずつ降りられる。
従って全ての成分が定義域に会い、$F$ はその生成点を置換する。
どの生成点も $B$ にあるので、ある語で $T$ に入る。その語の置換を繰り返せば、$T$ の順方向不変性により元の生成点も $T$ にある。$T$ は閉だから $Y=T$。
逆に $\operatorname{Pre}(T)\subseteq T$ なら初めから $B=T$ である。□

有限表示の多項式と開集合で構成可能条件の空判定が計算できる場合、$B_i=B_{i+1}$ の検査は有限であり、成立時にはそれ以後も変わらない。
全射性が既知なら一手の包含で一様性まで決まる。一般に 3 は構造上の特徴づけで、失敗時も止まる判定手続きとは限らない。
全点についての結論から指定した初期集合での非有界性は従わない。

[反証済み no-go] **全射を落とすとどうなるか。** 体上 $(x,y)\mapsto(x,xy)$ は $x\ne0$ 上で同型なので支配的だが、$(0,1)$ は像にない。目標 $D(y)$ では $T=V(y)$、$B=B_1=V(xy)$ であり、一手で失う点があっても最短長は有界である。
一方 $x\mapsto x(x-1)$ はアフィン直線上の全射で、目標 $D(x)$ なら $1$ から $0$ に落ちる。定理 3 により有限最短長は非有界となる。
$x\mapsto x^2$ なら同じ目標で $B=T=V(x)$、生存領域は開閉でなくても検査が終わる。

### 4.1　個別の初期点での決定可能性

[紙上証明済み・査読通過] **定理 4。** 半局所環 $S$ を一つ固定し、極大イデアルの有限リスト、各剰余体への写像とそこでの演算・等号判定を実効的に与える。各元は有限の記号列で指定できるとし、以下の超越元や持ち上げは固定環ごとの定数として使う。$S$ でも演算・等号判定ができるとする。
全ての有限入力に対する $D=\infty$ と $R<\infty$ は決定できる。
一方、$L=\infty$ が全ての有限入力で決定可能なのは、**全ての剰余体が有限体の代数拡大である場合に限る**。
否定側はガードなし、目標は一座標 $z$ の単元性、二文字のうち一方が線形同型、他方が二次で階数 2 の有限自由射、という範囲に既に現れる。各環ごとに更新・目標を固定し、初期点だけを入力にできる。

前二問は定理 1 による。各剰余体が有限体の代数拡大なら、有限個の入力が生成する部分体は有限である。剰余体の組を初期点から幅優先探索すれば、体の大きさを先に知らなくても停止する。
開目標への到達と、その到達不能集合への到達を順に検査すればよい。

**逆向きのための固定した語の対。** 有限アルファベット上の空でない語どうしの有限書換え規則で、入力語 $s$ から固定語 $t$ に到達できるか判定不能なものを一つ取る。
これは固定した万能 Turing 機械の停止問題から得られる。両端の記号と、読取位置の直前の状態記号でテープを表す。
右移動は $qac\to bq'c$、左移動は $cqa\to q'cb$ とする。$a$ を $b$ に書き換え、$c$ は隣のテープ記号を走る。端なら端記号を残し空白を一つ挿入する。
停止状態にだけ左右の隣接記号を一つずつ消す規則を加え、停止状態記号だけを $t$ とすればよい。

新しい区切り記号を $\#,\$$ とする。上段を $s\#$、下段を空で始め、次の固定された対のどれかを両段に追記する。

$$
 (a,a),\quad (r,l)\ \ (l\to r\text{ は規則}),\quad
 (\#,\#),\quad (\$,t\#\$).
$$

$a$ は元のアルファベットだけを走る。両段が一致するのは $s$ から $t$ に達する場合に限る。
区切り数の差から最後の種類が必要で、最初の $\$$ までで比較できる。
そこでは下段は $\#$ で終わるので、上段も直前が $\#$ である。コピーと規則の上段は空でないから、各区切り間で下段が前の上段と同じになり、上段にはその互いに重ならない箇所の書換え結果が載る。
これらは逐次実行でき、最終ブロックが $t$ になる。逆に一回の書換えごとに他の記号をコピーして対を並べればよい。

**退路の喪失に移す。** 特定の剰余体 $K$ が標数零なら $\alpha=2$、正標数で有限体上代数的でなければ $\alpha$ を素体上超越的に取る。
記号に固定幅の異なる二進表示を与え、両段の先頭に一つずつ $1$ を付け、基数 $\alpha$ で読む。両段の値を $u,v$ とすれば、その等号は語の一致と同値である。
長さ $k$ ビット、値 $c$ の追記は $u\mapsto\alpha^k u+c$ で、各対はアフィン同型になる。

$z=1$ から始め、追記と別に判定文字

$$
 z\longmapsto z\big(z-1+\alpha(u-v)\big)                         \tag{2}
$$

を使う。$z=0$ は保存される。最初の判定で一致すれば $0$ に落ちる。
一致しなければ $z$ は $\mathbb Z$ または $\mathbb F_p[\alpha]$ で $\alpha$ の非零倍となる。以後、括弧は $\alpha$ を法として $-1$ なので、二度と $0$ に落ちない。
体 $K$ の中で計算していても、ここで割り切れ方を調べるのはこの部分環である。従って $L<\infty$ は語の一致と同値になる。

**二文字への圧縮。** 追記の対ごとと判定用にそれぞれ一つ、$(u,v,c)$ の欄を作り、初期値は一欄だけに両段の値と $c=1$ を置く。
他は零。第一文字で欄を巡回させ、第二文字で各欄に割り当てた追記を一斉に行う。定数項には $c$ を掛け、$c$ は保つ。判定欄の三座標は変えない。
$\alpha$ は他の剰余体で $1$ となる単元に、$e$ は $K$ で $1$、他で $0$ となる元に持ち上げる。
第二文字は同時に、判定欄の値を使い

$$
 z'=z\big(z+e(\alpha(u-v)-c)\big)
$$

とする。$K$ では判定欄にデータがあるとき (2)、他のとき $z^2$ なので上の議論を保つ。
他の場所では常に $1$ が続く。どの命令列も巡回で実行でき、逆にどの実行もデータがある一欄だけを追えばそのような列である。
$z$ 以外が線形同型で最後がモニック二次式なので、第二文字の座標環は像上 $1,z$ を基底とする自由加群である。□

[反証済み no-go] 単元ガードを等式ガードまで広げると、標数零で「$x$ を一つ下げる、$x=0$ でだけ違反フラグを立てる」の二文字で定理 1 が破れる。
さらに非負整数の零・非零分岐の全語安全性は n1037 §3.1 の停止問題の符号化を含む。
ここで新たに判定不能とした定理 4 の側は、定義域の制限が一つもなくても退路を問うだけで起きる。

### 4.2　設計判断と反証

[紙上証明済み・査読通過] ロールバックに必要な接続を一つでも確保できれば目標達成とする。接続の二つの検査値が $(x,y)$ のとき、体上の目標は $D(x)\cup D(y)$ である。
各接頭語で切替指示を選び直す。仕様は「全ての初期状態で、いま切替可能ならその後も常に切替可能」。保証を満たす候補のうち設備費が最小のものを選ぶ。
候補甲（費用 1）は $(x(x-1),y)$、乙（費用 2）は $(x^2,y)$ を運用の一文字にする。
両方とも全射で、不能集合は原点。現在点での可否だけなら甲、保証を課すと $(1,0)$ により甲を外し乙を採る。
定理 3 は甲で違反までの有限最短長に共通上限がないことも示す。採否は一手の包含で決まり、全射性は共通打切りの不存在を導くために使う。空語で目標にいる状態でも有効手がないことはある。デッドロックも防ぐなら、目標に復旧指示の有効性を含める。ここで全射はスキームの点に関するものである。
有限体の有理点だけ、特定の初期点だけ、選び直せない切替先を使う場合はこの主張の適用外となる。

[反証済み no-go] さらに小さな支配的な反例は $\mathbb A^1_{\mathbb F_2}$ 上でガードと目標をともに $D(x)$、変更を $x+1$ とするもの。
原点で $L=0$、$1$ で $L=1$、他の点は $L=\infty$。像は $D(x+1)$ なので全射性がない。
独立反証では一次元のこの型と二次元の単項式で全射・非全射を比較した。有限環では 15 環の 45,919 遷移グラフで $D,R,L$ を逆像反復から調べた。
検算 2 の末尾では (2) の二文字化を文字列の直接比較と照合する。いずれも無限入力の判定不能性の根拠は紙上の帰着にある。

[開予想] **引継ぎ。** 語の可否を読む場所と違反を検出する厚みは異なる。退路をただ一度見つける条件で退路の維持まで保証する説明を退ける。
次の判別は、(1) を満たす試験環を実際にどれだけ小さくでき、その大きさと初違反までの語長を同じ限界で抑えられるか。

## 第 2 サイクルの判定

[開予想] 定理 2–4 は設定 C の中間結果である。中心に据えるには、非被約な差を見つける最小の試験と、全域系での語長の増大率に進む必要がある。

| 独立査読 | 中心候補の認定 | 部分結果 |
|---|---|---|
| 厳密性・反証 | Major。設定 A・B での定量的な効果と証明の壁が未決 | No major findings。順方向の幅優先探索でも 15 環の結果を再現 |
| 新規性・波及 | Major。既存の未解決課題を動かしたのは設定 C | No major findings。複数の部分全射の扱いと二文字の制限を評価 |
| 工学 | Major。退化と健全な防御を分ける費用つき判断が不足 | No major findings。全点共通の打切りと指定点の判定を区別 |

| 1 反証 | 2 鋭さ | 3 根拠・壁 | 4 新規性 | 5 波及 | 6 工学 | 7 査読 |
|---|---|---|---|---|---|---|
| 部分 | C で充足 | 壁が未達 | 部分 | 未達 | C で充足 | 中心未通過 |


## 5　二つの二次操作で予想 Q を反証する

[反証済み no-go] [n1037 §8.2](../../docs/note/n1037_polynomial_word_length_bounds_and_nilpotent_thresholds.md#82-二次操作で指数の塔の高さは変数数に比例するか) の予想 Q は、**ガードなし、二文字、整数係数、一次残差、標数零の幾何点**で破れる。任意の素標数でも同じ手数を達成できる。

[紙上証明済み・査読通過] 規模を比べるため、$f^{[r]}$ を $r$ 回の反復とし、非負整数上で

$$
 E_0=1,\quad E_{j+1}=2^{E_j},\qquad
 F_0(t)=t+1,\quad F_{i+1}(t)=F_i^{[t]}(t)
$$

とする。この節の $F_i$ は増大率であって、個々の変更写像とは区別する。$F_1(t)=2t,\ F_2(t)=t2^t$ である。
[第3サイクルの事前比較](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8595#issuecomment-8183309229) は、同じ二文字の装置に通常の入力と平方零の入力を通すものだった。

| 説 | 通常の入力 | 平方零の入力 | 結果 |
|---|---|---|---|
| Q | 高さ $O(N)$ の塔以内 | 同左 | 反証 |
| 塔を越すのは厚みの効果 | 塔以内 | 塔を越える | 反証 |
| 同じ状態を次の桁の反復にも使える | 先頭だけで $F_h(n)$ 手必要 | 同左 | 両方で達成 |

**定理 5。** $h,n\ge0$ とする。$N=9h+2n+8$ 座標で、最短違反が有限かつ $F_h(n)$ 手以上である系が存在する。操作は二次以下の二つ、残差は一座標の読み出しである。整数版の係数は $0,\pm1$ で足りる。

### 5.1　必要な投入量を逆算する

[紙上証明済み・査読通過] 自然数 $X,Y,K_1,\ldots,K_h$ を零から始める。先頭で $X$ を任意回一つずつ増やし、手続き $P_h$ を通った後、$X$ を $n$ 回減らせれば受理する。減らす辺は直前に正値を要求する。

* $P_0$ は $X$ を一つ減らして戻る。
* $P_i$ は $P_{i-1}$ を任意回呼び、戻るたびに $K_i$ を一つ増やす。次いで $X,K_i$ を各一つ減らして $Y$ を一つ増やす組を任意回行う。最後に同時に $(X,Y,K_i)\leftarrow(Y,0,0)$ として戻る。

呼出し時と復帰時に $Y$ とその層以下の補助変数は全て零である。$Y$ を使うのは下位を呼び終わってからでよい。
$P_i$ が $t$ 以上を返せる必要十分条件は、入力が $F_i(t)$ 以上であること。実際、下位を $k$ 回呼んだ後に $v$ 残り、その後の組を $l$ 回行うなら $k,v\ge l$ であり、帰納法で

$$
 X_{\rm in}\ge F_{i-1}^{[k]}(v)\ge F_i(l).
$$

逆に $k=l=t$ を選び、下から順に必要量を満たす実行を使えばよい。各 $F_i$ は単調で恒等以上である。
丁度の量から一度も余らせない実行を以下で標準実行と呼ぶ。

### 5.2　全ての誤分岐を二つの全域写像に含める

[紙上証明済み・査読通過] 制御位置を次の表で指定する。文字は実行順で読む。$\rho_i=C_{i+1}$（$i<h$）、$\rho_h=A_n$ とする。空欄に対応する辺はない。

| 位置 | 0 | 1 |
|---|---|---|
| $G$ | $X$ を増やし $G$ | $E_h$ |
| $E_0$ | $X$ を減らし $\rho_0$ | |
| $E_i\ (i>0)$ | $E_{i-1}$ | $U_i$ |
| $C_i$ | $K_i$ を増やし $E_i$ | |
| $U_i$ | $X$ を減らし $V_i$ | $(X,Y,K_i)\leftarrow(Y,0,0)$ として $\rho_i$ |
| $V_i$ | $K_i$ を減らし $Y$ を増やして $U_i$ | |
| $A_j\ (j>0)$ | $X$ を減らし $A_{j-1}$ | |
| $A_0$ | | |

位置は $4h+n+3$ 個である。データ列を $z$ と書く。各文字について、表の辺 $e:q\to r$ ごとにアフィン更新 $T_e$ と、減らす前の変数（減算がないとき $1$）を読む $g_e$ を定める。
各位置に $s_q,p_q$ を置き、最初は $s_G=1,p_G=c$ 以外を全て零とする。$c=1$ が通常の入力である。

$$
 s'_r=\sum_{e:q\to r}s_q,\qquad
 z'=\sum_{e:q\to r\ \mathrm{all}}s_q T_e(z),\qquad
 p'_r=\sum_{e:q\to r}p_q g_e(z),\qquad h_{\rm obs}=p_{A_0}.             \tag{3}
$$

中央の和だけはその文字の全辺にわたる。$s$ は一つの位置でだけ $1$、辺がないと全て零になる。$p$ は同じ位置で $c$ に検査値を全て掛けたものとなる。最初の不正な減算は必ず零を掛けるので、その後データが負になっても違反は復活しない。
従って全域の二文字で十分である。初期点一つの違反は全初期点共通の安定手数の下界になる。

標準実行の $P_i$ 内の手数を $T_i(t)$ と書くと

$$
 T_0(t)=1,\qquad
 T_i(t)=4t+2+\sum_{j=0}^{t-1}T_{i-1}(F_{i-1}^{[j]}(t)),\qquad
 D=F_h(n)+1+T_h(n)+n.                                                \tag{4}
$$

どの成功路も最後の $t$ 回の下位呼出しで、後ろから数えて順に $t,F_{i-1}(t),\ldots$ 以上を返す必要がある。
呼出しと復帰に各一手、組に二手、切替えと終了に各一手だから (4) が最小である。ただしこの等号は標準実行の検査積が残るときのものとする。

$F_3(n)\ge E_n$、$F_4(n)\ge F_3(F_3(n))\ge E_{2^n}$（$n\ge2$）。従って **$h=4$ を固定**し $n$ を増やすだけで $E_{C(2n+44)}$ を任意の固定 $C$ に対して越す。$c=u$、$k[u]/(u^2)$ に替えると、指定した初期条件で全ての被約試験を全語で通ったまま、同じ最短手数を要する。§5.3 の体を $k$ とすればよい。全初期点で $B_{\rm red}=0$ と主張するものではない。□


### 5.3　周期が長くても検査積が消える場合

[紙上証明済み・査読通過] 正標数でも一つの単元 $a$ を用い、自然数 $j$ を $[j]=a^j-1$ で表せる。増減は $y\mapsto a^{\pm1}(y+1)-1$、減算時の検査は $y$ である。通常の加算表示では $[j]=j$ とする。
独立反証から得た次の判定は、有限体の濃度と標数の差に加え、零因子が起こす消失も扱える。

**命題 6。** 任意の可換環で、$W(t)=\prod_{j=1}^t[j]$ とし、

$$
 J_1(t)=W(2t)W(t),\qquad
 J_i(t)=W(t)^2\prod_{j=0}^{t-1}J_{i-1}(F_{i-1}^{[j]}(t))\quad(i\ge2)
$$

とする。$H_0(t)=W(t+1),\ H_i(t)=J_i(t)W(t)$（$i\ge1$）と置く。
(3) の違反があることと $cH_h(n)\ne0$ は同値であり、あるときの長さは (4) である。

**証明。** 連続する正の $t$ 個の $[j]$ の積は $W(t)$ の倍数である。加算版は二項係数、乗算版は $\mathbb Z[T]$ で $T^j-1$ を円分多項式に分け、区間に $d$ の倍数が少なくとも $\lfloor t/d\rfloor$ 個あることから従う。環の中で除算しない。
自然数上で不正な経路は最初の違反で $[0]=0$ を掛ける。
$P_1$ で出力が $t$ 以上なら連続した $X$ の減算が $2t$ 回以上、$K_1$ の減算が $t$ 回以上ある。
さらに上の各層では最後の $t$ 回の下位呼出しに (4) と同じ順で帰納法を使い、最後の組の $X,K_i$ で $W(t)^2$ を得る。
尾部 $n$ 回も同様で、$h=0$ なら $P_0$ と連続する。どの受理路の積も $H_h(n)$ の倍数で、標準実行の積は丁度それに等しい。□

体上で $c=1$ のとき、加算なら正標数、乗算なら $a$ の有限位数が $F_h(n)$ 以下だと、先頭の投入量をその周期で減らして全く同じ状態にできるので成功しない。
反対に標準実行のどの計数値も $F_h(n)$ を越えない。よって周期がこれより大きいか無限なら成功する。例えば任意の素標数の代数閉体で十分大きな位数を選べる。

[反証済み no-go] 環への単なる周期判定の延長は、加算では $\mathbb Z/6,\ h=0,n=2$（$3!=0$）、乗算では $\mathbb Z/9,\ a=4,h=0,n=1$（位数 $3$、$[1][2]=0$）で破れる。
検算 3 の探索範囲で法を増やす順にこれらが最小である。$\mathbb Z[\epsilon]/(\epsilon^2)$ の $1+\epsilon$ でも位数は無限だが検査二回で消える。

[紙上証明済み・査読通過] 下表は逆算した標準語の手数と、出力量からの順方向の独立検算である。
$0\le x\le2048$ の表を層ごとに作り、下位の最大出力量を $k$ 回反復した値と $k$ の小さい方の最大値を取った。下位の最大値が単調なので、各回でそれを選んでよい。二文字での幅優先探索は (3) から直接計算し、$h=0,1,2$ で最短長を照合した。

| $h$ | $n$ | 最小の投入量 | 最短長 | 加算、法 11 |
|---|---|---|---|---|
| 0 | 2 | 3 | 7 | 7 |
| 1 | 2 | 4 | 19 | 19 |
| 2 | 2 | 8 | 55 | 55 |
| 3 | 2 | 2048 | 12355 | 検出不能 |

最後の行は法 $65537$ で $a=2$ と $3$ でも成否が分かれる。逆算、順方向、円分因子、剰余環上の全周期の検査範囲とコードを末尾に載せた。独立査読では法 2–21 を素数冪に分け、付値を使った逆向き最短路 85,850 件を別に照合した。§6.1 の小例（位置表に必要なビット数に縮めたもの）も検算 3 の最後で扱う。


## 6　場所ごとの座標数が何段の反復を支えるか

[紙上証明済み・査読通過] $N,b\ge1$、$K=bN$ とする。変更と単元ガードは二次以下、観測は一次以下、有限な文字数は自由とする。
$b(S)\le b$ での $D,R$ の有限値の最大を $D_*(N,b),R_*(N,b)$ と書く。$D_{\rm field}$ は $D_*$ のうち $b$ 個以下の体の直積だけを使った最大である。

**定理 7。** $r=\lceil\log_2(5K+6)\rceil$ とする。$K\ge4(r+1)^2$ のとき

$$
 F_{K-4r-4}(2)\ \le\ \min(D_{\rm field},R_*)\ \le\
 \max(D_{\rm field},R_*)\ \le\ F_{K+7}(2).                           \tag{5}
$$

右端は全ての $K$ で成り立つ。左端は任意に指定した $b$ 個の標数で達成できる下界である。$b=1$ でガードを全て除いても左端は保たれる。
$R_*$ は元の環の冪零の深さに依存しない。$D_*$ の上側にはまだ隔たりがある。

### 6.1　ほぼ全ての座標を使う下界

[紙上証明済み・査読通過] (3) の文字数の節約をやめ、辺に別々の名前を付ける。$n=2,\ h=K-4r-4$ とする。
場所をまたぐ代入はできないため、$U_i$ の終了時に $X,K_i$ を零にして新しい位置に移る。そこで $Y$ を減らして $X$ を増やす辺を任意回使い、残った $Y$ を零にして戻る。
復元できる量はもとの $Y$ 以下で、全量を復元できる。§5.1 はそのまま成立し、制御位置は $5h+5$ 個になる。
$h+2$ 個の計数用の座標を各体に分けて置く。増減、消去、保持は各場所だけでできる。各減算はその場所だけで単元を検査する。正標数では十分大きい位数の表示を使う。
各文字の係数は直積の成分ごとに自由に選べる。

* $b\ge r$ なら、位置の二進表示を一ビットずつ別の場所に置く。各辺で始点の全ビットをガードで照合する。ビット $z$ が $1$ なら $z$、$0$ なら $1-z$ を要求する。同じ場所で減算もあれば二つを掛けても二次である。行先のビットを定数で書く。受理位置からだけ実行できる一辺で専用座標を零から $1$ にする。
* $b<r$ なら $N\ge 3r+2$ である。一つの場所に各ビットごとに二座標を置き、初めは値に対応する片方だけを $1$ にする。各辺は始点の指定側だけを読み、行先の指定側に写し、他方を零にする。始点を一ビットでも違えるとその対は永久に零である。末尾で別の文字を反復し、受理ビットに対応する座標 $z_j$ の積を $y'_1=z_1,\ y'_j=y_{j-1}z_j$ で読む。この間はビットと計数値を保ち、他の文字では $y$ を全て零に戻す。初期 $y=0$ から $y_r\ne0$ になるには正しい受理が必要である。

観測は、指定した場所で専用座標または $y_r$ を読み、他の場所では $D$ 用に $0$、$R$ 用に $1$ を読む。
$b=1$ なら減算検査の積を §5.2 のように一座標に蓄え、積の読み出しをもう一段延ばせばガードも要らない。
全て $K$ 座標内に収まる。従ってどちらの成功にも少なくとも $F_h(2)$ 手がかかる。□


### 6.2　異なる標数を通る上界

[紙上証明済み・査読通過] まず一つの系の最短語を一つ取り、長さ $i=0,1,\ldots$ の末尾と、その直前にいた点を並べる。各行は自分の点で成功し、より短い行はその点で失敗する。
$R$ では各剰余体で $G_wh_w$ を取る。体の直積の $D$ では終点で $h\ne0$ となる場所を一つ選び、そこで $G_wh_w$、他で $G_w$ を取る。
異なる行でも同じ場所では係数が同じ体にあるため、§2.1 の簡約を **名前の変数なしに、場所ごとに体上で** 行える。先頭係数の大小を比べる必要もない。

既に処理した全場所で指数が成分ごとに以下、未処理の他の場所の積が現在行で全て非零となる前の行だけを使う。先頭単項式で割れる限り簡約し、後の場所に残す式を掛け直す。簡約に使った全ての前の行について、残る場所の非零条件を引き継ぐ。§2.1 と同じ帰納法で、最後に先頭単項式の指数を連結した $\alpha_i\in\mathbb N^K$ が残り、

$$
 k<i\ \Longrightarrow\ \alpha_k\not\le\alpha_i
$$

となる。途中で同じ場所の係数以外は割っていない。

**次数。** $a_0(i)=2^{i+3},\ a_{j+1}(i)=(2+a_j(i))^{(N+1)(i+2)}$ とする。
最初の次数は合成と積を合わせて $a_0(i)$ 以下。場所を一つ処理するとき、$A=a_j(i)$ 以下の次数の一行には高々 $(1+A)^N$ 回の簡約しか起きない。次数順で先頭単項式が毎回下がるからである。
他の場所の積の次数は、もとの $A$ に前の行までの最大次数をこの回数だけ足したもの以下。行 $0$ から $i$ までで $A(1+(1+A)^N)^i\le a_{j+1}(i)$ が得られる。
$z=K+8+i$ とすれば $\log_2(2+a_b(i))\le z^{3b+1}\le 2^{z^3}$ だから、全成分は $2^{2^{z^3}}$ 以下である。

**長さ。** 初め全体を一つの $\mathbb N^K$ として持つ。一つの $j$ 次元の部分で指数を一つ選ぶたび、その後の同じ部分の指数は、少なくとも一つの自由座標が選んだ値を下回る。
その座標と値で分け、重なれば最初の該当座標を選ぶ。元の部分を高々 $j\,2^{2^{z^3}}$ 個の $(j-1)$ 次元の部分で置き換えればよい。$j=0$ なら消える。既に固定した座標は同じなので比較を保つ。
時計 $z$ は一手で一つ進む。どの時点でも部分の総数は

$$
 1+zK\,2^{2^{z^3}}\ \le\ F_4(z)
$$

以下である（$z\ge9$、例えば $F_3(z)$ は既に $F_2$ の四回以上の反復を含む）。

次元 $j$ 以下の部分だけを選ぶ連続区間の終了時計は、開始が $z$ なら $F_{j+5}^{[2]}(z)$ 以下と帰納する。
$j=0$ は個数から従う。$j>0$ では次元 $j$ を選べるのは高々 $F_4(z)$ 回。
その間と前後の小さい次元の区間に帰納法を使う。次元 $j$ の一手も含め $F_{j+4}$ の $3(F_4(z)+1)$ 回の反復で足りる。
これは $z+F_{j+5}(z)$ 回以下だから帰納が閉じる。
最後に $F_{K+6}(2)\ge K+8$ より $F_{K+5}^{[2]}(K+8)\le F_{K+7}(2)$。これで (5) を得た。□

同じ体 $k$ に全係数を置く全域系で、初期値を任意の $k$ 代数に取る場合にも、$D$ は一列の簡約で抑えられる。引く前の短い残差がその代数で零だからである。
従って幾何点から任意の厚みへ移っても、この係数条件とガードなしのもとでは、最悪の反復の段数は $N+O(\log(N+1))$ で共通になる。


### 6.3　既知の計算量とここで比べた量

[紙上証明済み・査読通過] 体上の全域多項式操作については、多項式オートマトンの全語零判定が非常に近い。
Benedikt, Duff, Sharad, Worrell, [Polynomial automata: Zeroness and applications](https://doi.org/10.1109/LICS.2017.8005101)（LICS 2017、[書誌](https://github.com/AliaumeL/transducer-bib/blob/815f0aed4a57176b82a3cf7fd3e5278eeb99ff71/hilbert-method.bib)）の定理 1 と系 1 から同値判定の Ackermann 完全性が得られるとの[後続論文の記述](https://github.com/lclem/lax-946791/blob/0168b3fee2e2575f955043b618d5f2a961d86f99/paper/05_Hadamard.tex#L728-L730)がある。
Ghosh と Lopez の [Computability of Equivariant Gröbner bases](https://github.com/AliaumeL/AtomicHilbert/blob/58aab374c926b91376030f407f0be2ee24cd762f/src/applications.tex) では体上の無限変数の対称性を用いた零判定も扱う。
確認した範囲は公開されたこれらの資料で、LICS 原論文の全文、リセット付きカウンタの逆計算や制御された Dickson 列の長さに関する文献の全てまでは照合していない。急増大そのものの初出を主張しない。

計算量から (3) の二次・二文字・一次残差という制約や、(5) の各環境の**状態座標だけ**を数えた段数は引用していない。上では構成と証明を与えた。通常の有理係数入力での困難性からも、n1037 §7.18 の二次化と有限全探索を通じて Q のような小さな上限への疑いが生じる。
同じ二文字でも一つを禁止すれば残った一文字だけでは §5.2 の受理路は書けない。全ての一文字系が Q の範囲に収まるかは残る。
定理 7 を使えば、有限個の拠点が同時に通す復旧語に、文字数や拠点ごとの標数を予算に入れずに上限を設定できる。上限を $B$ とすると $m$ 文字の列挙数は $\sum_{i=0}^B m^i$ であり、値は非常に大きいので実装の試験回数には向かない。具体系では小さな証明や §4 の判定を優先する。

[開予想] **引継ぎ。** 残すのは (5) の上下評価と (3) の全域二文字での反証。塔の上限と「厚みだけが塔を越す原因」という説明を退ける。
次に判別するのは、係数を任意の環に戻した $D_*$、および具体テストを全て通る実現の最小検出次数にも、同じ $K$ 段が現れるかである。


## 第 3 サイクルの判定

[反証済み no-go] **固定実現の最小検出次数を $K$ だけで抑える案。** 各査読から一座標の反例が出た。
$s\ge1$ とし、$A=\mathbb Z/2^{s+1}$、$x_0=0$、変更を $x'=2^s,\ x'=x^2$、観測を $x$ とする。
$D=1$、全被約試験で全語零だが、局所 Artin 環への写像では $2$ が極大イデアルに入る。
その $s$ 乗を零とする試験では見えず、$A$ 自身でようやく見える。$k[u]/(u^{s+1})$ と $u^s$ でも同じ。
正の遅れを問う最小の座標数、場所数、語長で破れ、無関係な座標を足しても破れる。これは $D_*$ の上界の反証にはならない。

| 独立査読 | 中心候補の認定 | 部分結果 |
|---|---|---|
| 厳密性・反証 | Major。固定係数から既に深さが生じる | No major findings。付値で逆向きにも最短路を検算 |
| 新規性・波及 | Major。平方零の信号を一つ掛けるだけでは最小次数を決めない | No major findings。文字数・係数・積・段数の明示性を評価 |
| 工学 | Major。入力精度と、試験で区別すべき仕様が必要 | No major findings。周期だけでは環を選べず、語長と全列挙数も異なる |

| 1 反証 | 2 鋭さ | 3 根拠・壁 | 4 新規性 | 5 波及 | 6 工学 | 7 査読 |
|---|---|---|---|---|---|---|
| 中心反証 | 反例確定 | 根拠のみ | B・C で進展 | B・C に帰結 | A が未達 | 部分のみ通過 |

[開予想] **差し戻し。** 残すのは定理 5–7。既に入力された高次成分まで動的な深さとする説明を退ける。
次の一問は、静的な入力の精度を別に測れば、共通に配る変更の語長と、退化を検出する次数に双方向の評価が得られるかである。


<details>
<summary>検算 1　独立反証の全探索、直積と局所環</summary>

[有限計算で支持された予想] Python 3.11 以上。以下の検算は標準ライブラリのみを使う。None は未到達を表す。

```python
from collections import Counter, deque
from itertools import combinations_with_replacement, product
from math import gcd, prod
from random import Random


def shortest(start, moves, hit):
    """有限到達グラフを幅優先探索。無効遷移と未到達には None を使う。"""
    queue = deque([(start, 0)])
    visited = {start}
    while queue:
        x, length = queue.popleft()
        if hit(x):
            return length
        for step in moves:
            y = step(x)
            if y is not None and y not in visited:
                visited.add(y)
                queue.append((y, length + 1))
    return None


def product_step(local):
    def step(x):
        y = tuple(f(v) for f, v in zip(local, x, strict=True))
        return None if None in y else y
    return step


def distances(start, letters, tests, combine):
    # 局所環の有限直積に対してのみ使用。局所化すると対応する一成分が残る。
    local = tuple(shortest(x, tuple(op[i] for op in letters), tests[i])
                  for i, x in enumerate(start))
    full = shortest(start, tuple(map(product_step, letters)),
                    lambda xs: combine(test(x) for test, x in zip(tests, xs, strict=True)))
    return full, local


def exhaustive_binary_product():
    # F₂ の 1 変数アフィン写像は全 4 写像。ガード込みで 9 部分写像。
    values = (0, 1)
    states = tuple(product(values, repeat=2))
    linear = tuple(product(values, repeat=2))
    partial = {tuple(f[x] if g[x] else None for x in values)
               for f in linear for g in linear}
    assert len(partial) == 9
    letters = tuple(product(sorted(partial, key=repr), repeat=2))
    for size in (1, 2):
        count = 0
        failures = {any: Counter(), all: Counter()}
        highest = {any: 0, all: 0}
        for subset in combinations_with_replacement(letters, size):
            for u, v in product(linear, repeat=2):
                tests = (u.__getitem__, v.__getitem__)
                moves = tuple(tuple(f.__getitem__ for f in letter) for letter in subset)
                for x in states:
                    count += 1
                    for mode in (any, all):
                        total, local = distances(x, moves, tests, mode)
                        finite = [i for i in local if i is not None]
                        if total is None:
                            continue
                        assert finite
                        highest[mode] = max(highest[mode], total)
                        if total > max(finite):
                            failures[mode][len(finite)] += 1
        assert not failures[any][2] and failures[all][2]
        assert not failures[all][1]
        print(f"F2^2 N=d=1 k={size} cases={count} "
              f"max_nz/unit={highest[any]}/{highest[all]} "
              f"local_max_failures_by_finite_count nz={dict(failures[any])} "
              f"unit={dict(failures[all])}")


def small_examples():
    zero = lambda x: 0
    one = lambda x: 1
    toggle = lambda x: 1 - x
    ready = lambda x: 1 if x else None
    identity = lambda x: x
    unit = distances((0, 1), ((one, toggle),), (identity, identity), all)
    nz = distances((0, 0), ((zero, one), (one, lambda x: 0 if x else None)),
                   (identity, zero), any)
    # (x,y)∈S² を、各局所成分ごとに組にして表現する。
    a = lambda xy: (1, 0)
    b = lambda xy: (0, 1)
    c = lambda xy: (0, 1) if xy[0] else None
    test = lambda xy: xy[1]
    nz_both = distances(((0, 0), (0, 0)), ((a, a), (b, c), (c, b)),
                        (test, test), any)
    assert unit == (2, (1, 0))
    assert nz == (2, (1, None))
    assert nz_both == (2, (1, 1))
    # 局所で成功できても大域では成功できない。
    blocked = distances((0, 0), ((one, ready), (ready, one)), (identity, identity), all)
    assert blocked == (None, (1, 1))
    print("minimal unit", unit, "nz", nz, "nz_N2", nz_both, "blocked", blocked)


def sharp_two_maximals():
    # F₃², N=d=1, h=x。各 (a,b,c) は f(t)=at+b, g(t)=t−c。
    def affine(a, b, c):
        return lambda t: (a*t + b) % 3 if (t-c) % 3 else None
    letters = (
        (affine(0, 0, 1), affine(0, 2, 0)),
        (affine(0, 1, 1), affine(0, 0, 1)),
        (affine(0, 2, 0), affine(0, 0, 1)),
        (affine(0, 0, 1), affine(1, 0, 1)),
        (affine(1, 1, 1), affine(1, 1, 1)),
    )
    path = [(0, 1)]
    for letter in letters:
        path.append(product_step(letter)(path[-1]))
    result = distances(path[0], letters, (bool, bool), all)
    assert result == (5, (1, 0))
    print("F3^2 sharp affine unit", result, path)


def counters():
    # 下位がすべて 1、現在ビットが 0 のときだけ桁上がりできる。
    for r in (1, 2, 3, 6, 10, 14):
        lower = lambda x: 0 if x else None
        current = lambda x: 1 if 1 - x else None
        higher = lambda x: x
        steps = tuple((lower,) * i + (current,) + (higher,) * (r - i - 1)
                      for i in range(r))
        start = (0,) * r
        f2 = distances(start, steps, (bool,) * r, all)
        assert f2 == (2 ** r - 1, (1,) * r)
        # F₃ 上では 0 と 1 が h=x(x−1) の根。追加文字だけが 2 に移す。
        end = lambda x: 2 if x else None
        test = lambda x: (x * (x - 1)) % 3 != 0
        f3 = distances(start, steps + ((end,) * r,), (test,) * r, any)
        assert f3 == (2 ** r, (2,) * r)
        print(f"counter r={r} F2_unit={f2[0]} max_local={max(f2[1])} "
              f"F3_nz={f3[0]} max_local={max(f3[1])}")


def integer_crt():
    primes = [p for p in range(2, 600)
              if all(p % k for k in range(2, p))][:100]
    for n in (2, 4, 16, 100):
        modulus = prod(primes[:n])
        factors = [modulus // p for p in primes[:n]]
        e = [f * pow(f, -1, p) for f, p in zip(factors, primes[:n], strict=True)]
        for i, x in enumerate(e):
            assert abs(x) != 1 and gcd(x, modulus) > 1
            assert all(x % p == int(i == j) for j, p in enumerate(primes[:n]))
        path = e + [1]
        for unit in (lambda z: abs(z) == 1, lambda z: gcd(z, modulus) == 1):
            def step(i):
                return lambda x: path[i+1] if unit(1 + x - path[i]) else None
            def step2(i):
                return lambda xy: (path[i+1], int(i + 1 == n)) if unit(1 + xy[0] - path[i]) else None
            assert shortest(path[0], tuple(map(step, range(n))), unit) == n
            assert shortest((path[0], 0), tuple(map(step2, range(n))), lambda xy: xy[1]) == n
        # ℤ 上で 1 変数の次数 d の非零判定の上限 d は達成される。
        assert shortest(0, (lambda x: x+1,), lambda x: prod(x-i for i in range(n))) == n
        print(f"CRT Z and Z/m, m has {n} prime divisors: unit_N1={n} nz_N2={n}; Z_nz_N1_d{n}={n}")


def local_rings():
    rng = Random(146)
    # F₂[t]/t⁴ と F₂[u,v,w]/(u,v,w)² は同じ濃度だが冪零性が異なる。
    def truncated(a, b):
        out = 0
        for k in range(4):
            if (a >> k) & 1:
                out ^= b << k
        return out & 15

    def square_zero(a, b):
        return (a & b & 1) ^ ((a & 14) * (b & 1)) ^ ((b & 14) * (a & 1))

    for name, q, add, mul, p in (
            ("Z/16", 16, lambda a,b: (a+b)%16, lambda a,b: (a*b)%16, 2),
            ("Z/27", 27, lambda a,b: (a+b)%27, lambda a,b: (a*b)%27, 3),
            ("F2[t]/t^4", 16, int.__xor__, truncated, 2),
            ("F2[u,v,w]/(u,v,w)^2", 16, int.__xor__, square_zero, 2)):
        def polynomial():
            a, b, c = (rng.randrange(q) for _ in range(3))
            return tuple(add(a, mul(x, add(b, mul(x, c)))) for x in range(q))
        def letter():
            f, g = polynomial(), polynomial()
            return tuple(f[x] if g[x] % p else None for x in range(q)).__getitem__
        stats = {kind: Counter() for kind in ("nz", "unit")}
        for _ in range(2500):
            start = rng.randrange(q)
            moves = tuple(letter() for _ in range(rng.randint(1, 8)))
            raw = polynomial()
            # 初期値で h=0 となるよう定数を調整。
            h = tuple((y - raw[start]) % q if name.startswith("Z") else y ^ raw[start]
                      for y in raw)
            nz = shortest(start, moves, h.__getitem__)
            un = shortest(start, moves, lambda x: h[x] % p)
            stats["nz"][nz] += 1
            stats["unit"][un] += 1
            assert un is None or (nz is not None and nz <= un <= p-1)
        print(name, "N=1 d=2 k=1..8 seed=146", {k: dict(v) for k,v in stats.items()})


if __name__ == "__main__":
    small_examples()
    sharp_two_maximals()
    exhaustive_binary_product()
    counters()
    integer_crt()
    local_rings()
```

```text
minimal unit (2, (1, 0)) nz (2, (1, None)) nz_N2 (2, (1, 1)) blocked (None, (1, 1))
F3^2 sharp affine unit (5, (1, 0)) [(0, 1), (0, 2), (1, 0), (2, 0), (0, 0), (1, 1)]
F2^2 N=d=1 k=1 cases=5184 max_nz/unit=1/2 local_max_failures_by_finite_count nz={} unit={2: 8}
F2^2 N=d=1 k=2 cases=212544 max_nz/unit=2/3 local_max_failures_by_finite_count nz={1: 432} unit={2: 2420}
counter r=1 F2_unit=1 max_local=1 F3_nz=2 max_local=2
counter r=2 F2_unit=3 max_local=1 F3_nz=4 max_local=2
counter r=3 F2_unit=7 max_local=1 F3_nz=8 max_local=2
counter r=6 F2_unit=63 max_local=1 F3_nz=64 max_local=2
counter r=10 F2_unit=1023 max_local=1 F3_nz=1024 max_local=2
counter r=14 F2_unit=16383 max_local=1 F3_nz=16384 max_local=2
CRT Z and Z/m, m has 2 prime divisors: unit_N1=2 nz_N2=2; Z_nz_N1_d2=2
CRT Z and Z/m, m has 4 prime divisors: unit_N1=4 nz_N2=4; Z_nz_N1_d4=4
CRT Z and Z/m, m has 16 prime divisors: unit_N1=16 nz_N2=16; Z_nz_N1_d16=16
CRT Z and Z/m, m has 100 prime divisors: unit_N1=100 nz_N2=100; Z_nz_N1_d100=100
Z/16 N=1 d=2 k=1..8 seed=146 {'nz': {1: 2005, None: 477, 2: 18}, 'unit': {None: 1646, 1: 854}}
Z/27 N=1 d=2 k=1..8 seed=146 {'nz': {None: 202, 1: 2290, 2: 8}, 'unit': {None: 690, 2: 140, 1: 1670}}
F2[t]/t^4 N=1 d=2 k=1..8 seed=146 {'nz': {1: 2056, None: 420, 2: 24}, 'unit': {None: 1655, 1: 845}}
F2[u,v,w]/(u,v,w)^2 N=1 d=2 k=1..8 seed=146 {'nz': {1: 1825, None: 668, 2: 7}, 'unit': {1: 819, None: 1681}}
```

</details>

<details>
<summary>検算 2　退路の逆像と二文字の符号化</summary>

[紙上証明済み・査読通過] Python 3.11 以上、標準ライブラリのみ。

```python
"""Finite graph tests for D/R/L, and an exact affine-line test on Spec, using only Python."""
from itertools import product, combinations_with_replacement
from math import gcd

def solve(pred, goal):
    """Union of all predecessors, and the maximum of the shortest finite lengths."""
    seen = frontier = goal
    length = -1
    while frontier:
        length += 1
        previous = 0
        while frontier:
            bit = frontier & -frontier
            previous |= pred[bit.bit_length()-1]
            frontier ^= bit
        frontier = previous & ~seen
        seen |= frontier
    return seen, length

def enumerate_ring(name, n, add, mul, unit, branches, residue_states):
    A = range(n)
    poly = set()
    for a,b,c in product(A, repeat=3):
        poly.add(tuple(add(a, mul(x, add(b, mul(x,c)))) for x in A))
    def masks(test):
        return {sum(1<<i for i,y in enumerate(f) if test(y)) for f in poly}
    full = (1<<n)-1
    dgoal, rgoal = masks(bool), masks(unit)
    letters = set()
    for f,guard in product(poly,rgoal):
        pred = [0]*n
        for i,y in enumerate(f):
            if (guard>>i)&1:
                pred[y] |= 1<<i
        letters.add(tuple(pred))
    if branches == 1:
        graphs = letters
    else:
        graphs = {tuple(i|j for i,j in zip(a,b))
                  for a,b in combinations_with_replacement(letters, 2)}
    D=R=L=0
    for p in graphs:
        for goal in dgoal:
            D = max(D, solve(p,goal)[1])
        for goal in rgoal:
            seen,r = solve(p,goal)
            R = max(R,r)
            L = max(L,solve(p,full^seen)[1])
    assert R < residue_states and L < residue_states
    print('%-14s m=%d  graphs=%7d  h_masks=(D=%3d,R=%3d)  max=(%d,%d,%d)' %
          (name,branches,len(graphs),len(dgoal),len(rgoal),D,R,L),flush=True)

def binary_mul(n, modulus, square_zero=False):
    def mul(a,b):
        if square_zero:
            return (a if b & 1 else 0) ^ ((b&~1) if a & 1 else 0)
        out = 0
        while b:
            if b&1: out ^= a
            b >>= 1
            a <<= 1
            if a&n: a ^= modulus
        return out
    return mul

def ring_tests():
    for n,rad in [(2,2),(3,3),(4,2),(6,6),(8,2),(9,3),(12,6),(16,2)]:
        enumerate_ring('Z/'+str(n),n,lambda a,b:(a+b)%n,lambda a,b:(a*b)%n,
                       lambda a:gcd(a,n)==1, 2 if n<=4 else 1,rad)
    for n,modulus,field,sq in [(4,7,True,False),(8,11,True,False),
                            (4,4,False,False),(8,8,False,False),(16,16,False,False),
                            (8,8,False,True),(16,16,False,True)]:
        name = 'F'+str(n) if field else ('sqzero_'+str(n) if sq else 'F2[t]/t^'+str(n.bit_length()-1))
        enumerate_ring(name,n,int.__xor__,binary_mul(n,modulus,sq),bool if field else lambda a:a&1,
                       2 if n<=4 else 1,n if field else 2)

def affine_line():
    """A^1 as a scheme. f=ax+b, guard 1 or x-c, and target D(x-t).
    For affine automorphisms restricted to an open, every predecessor of t is
    k-rational, so all non-rational points have L=infty. Thus the finite check
    gives the exact result for the scheme, not just the rational dynamics.
    """
    for p in (2,3,5,7):
        for onto in (True,False):
            count=bad=0
            first=None
            for a,b,t in product(range(1,p),range(p),range(p)):
                for c in ([None] if onto else range(p)):
                    count+=1
                    pred=[0]*p
                    for x in range(p):
                        if x!=c:
                            pred[(a*x+b)%p] |= 1<<x
                    full=(1<<p)-1
                    reachable,r=solve(pred,full^(1<<t))
                    trap=full^reachable
                    _,l=solve(pred,trap)
                    if l>=1:
                        bad+=1
                        if first is None: first=(a,b,c,t,l)
            assert bool(bad) != onto
            print('A^1/F%d affine, onto=%s, crossing with bounded L=%d/%d, first (a,b,c,t,maxL)=%s'
                  %(p,onto,bad,count,first),flush=True)

def monomial_plane():
    """A^2 on Spec, images of primes on x,y membership masks.
    The exponent matrices have rank two. A permutation of the four masks
    with both rows nonzero forces a diagonal or anti-diagonal power map,
    which is surjective over any field. Monomial guards and goals depend
    only on these masks, and all four masks occur.
    """
    for onto in (True,False):
        count=bad=0
        first=None
        for a,b,c,d in product(range(3),repeat=4):
            if a*d==b*c: continue
            pred=[0]*4
            for x,y in product(range(2),repeat=2):
                u,v=int(bool(a*x+b*y)),int(bool(c*x+d*y))
                pred[2*u+v] |= 1<<(2*x+y)
            if all(pred)!=onto: continue
            for mask in (1,2,3):
                count += 1
                goal=sum(1<<i for i in range(4) if not i&mask)
                reachable,r=solve(pred,goal)
                _,l=solve(pred,15^reachable)
                if l>=1:
                    bad+=1
                    if first is None: first=(a,b,c,d,mask,l)
            assert not onto or not bad
        print('A^2 total dominant monomials, onto=%s, crossing with bounded L=%d/%d, first=%s'
              %(onto,bad,count,first),flush=True)

if __name__=='__main__':
    affine_line()
    monomial_plane()
    ring_tests()

def extremes():
    # First simultaneous guard hit in S=(F257)^k, by following the orbit.
    # m=1: R for h=g. m=2: advance preserves y, finish is guarded by g,
    # and writes y=1 (D, starting y=0) or y=0 (L, starting y=1).
    p=257
    for k in (1,17,128,255):
        powers=[pow(3,i,p) for i in range(k+1)]
        b=powers[-1]
        coeff=[pow((b-x)%p,-1,p) for x in powers[:-1]]
        enabled=[all((1+c*(x-b))%p for c in coeff) for x in powers]
        assert enabled == [False]*k+[True]
        hit=enabled.index(True)
        print('F257^%d: separate examples R=%d D=%d L=%d'%(k,hit,hit+1,hit+1))
    # In F256 x (Z/16)^k, let h be X-a in the first factor and
    # 1 identically on the other factors. h is also the only guard.
    times=binary_mul(256,0x11d)
    orbit=[1]
    for _ in range(255):
        orbit.append(times(2,orbit[-1]))
    assert len(set(orbit[:-1]))==255 and orbit[-1]==1
    k=254
    enabled=[bool(x^orbit[k]) for x in orbit[:k+1]]
    assert enabled==[True]*k+[False]
    print('F256 x (Z/16)^k: m=1, affine, L=%d'%enabled.index(False))

if __name__=='__main__':
    extremes()
```

```text
A^1/F2 affine, onto=True, crossing with bounded L=0/4, first (a,b,c,t,maxL)=None
A^1/F2 affine, onto=False, crossing with bounded L=2/8, first (a,b,c,t,maxL)=(1, 1, 0, 0, 1)
A^1/F3 affine, onto=True, crossing with bounded L=0/18, first (a,b,c,t,maxL)=None
A^1/F3 affine, onto=False, crossing with bounded L=12/54, first (a,b,c,t,maxL)=(1, 1, 0, 0, 2)
A^1/F5 affine, onto=True, crossing with bounded L=0/100, first (a,b,c,t,maxL)=None
A^1/F5 affine, onto=False, crossing with bounded L=80/500, first (a,b,c,t,maxL)=(1, 1, 0, 0, 4)
A^1/F7 affine, onto=True, crossing with bounded L=0/294, first (a,b,c,t,maxL)=None
A^1/F7 affine, onto=False, crossing with bounded L=252/2058, first (a,b,c,t,maxL)=(1, 1, 0, 0, 6)
A^2 total dominant monomials, onto=True, crossing with bounded L=0/24, first=None
A^2 total dominant monomials, onto=False, crossing with bounded L=68/126, first=(0, 1, 1, 1, 1, 1)
Z/2            m=2  graphs=     16  h_masks=(D=  4,R=  4)  max=(1,1,1)
Z/3            m=2  graphs=    343  h_masks=(D=  8,R=  8)  max=(2,2,2)
Z/4            m=2  graphs=    809  h_masks=(D= 12,R=  4)  max=(2,1,1)
Z/6            m=1  graphs=    505  h_masks=(D= 22,R= 22)  max=(2,5,2)
Z/8            m=1  graphs=    321  h_masks=(D= 36,R=  4)  max=(2,1,1)
Z/9            m=1  graphs=   1540  h_masks=(D= 44,R=  8)  max=(2,2,2)
Z/12           m=1  graphs=   3025  h_masks=(D= 78,R= 22)  max=(2,5,2)
Z/16           m=1  graphs=   2561  h_masks=(D=124,R=  4)  max=(2,1,1)
F4             m=2  graphs=  13425  h_masks=(D= 12,R= 12)  max=(2,2,3)
F8             m=1  graphs=  18945  h_masks=(D= 38,R= 38)  max=(2,2,6)
F2[t]/t^2      m=2  graphs=    809  h_masks=(D= 12,R=  4)  max=(2,1,1)
F2[t]/t^3      m=1  graphs=    321  h_masks=(D= 36,R=  4)  max=(2,1,1)
F2[t]/t^4      m=1  graphs=   2561  h_masks=(D=124,R=  4)  max=(2,1,1)
sqzero_8       m=1  graphs=    161  h_masks=(D= 28,R=  4)  max=(2,1,1)
sqzero_16      m=1  graphs=    577  h_masks=(D= 84,R=  4)  max=(2,1,1)
F257^1: separate examples R=1 D=2 L=2
F257^17: separate examples R=17 D=18 L=18
F257^128: separate examples R=128 D=129 L=129
F257^255: separate examples R=255 D=256 L=256
F256 x (Z/16)^k: m=1, affine, L=254
```

```python
# 上段 a# と下段空から a→b、目標 b の場合、および逆の規則。

def digit(s):
    return "".join({"a":"00","b":"01","#":"10","$":"11"}[c] for c in s)

def check(rule, finite_char):
    pairs = [('a','a'),('b','b'),rule,('#','#'),('$','b#$')]
    A = int.__xor__ if finite_char else int.__add__
    def times(u, v):
        if not finite_char:
            return u*v
        out = 0
        while v:
            bit = v & -v
            out ^= u << (bit.bit_length()-1)
            v -= bit
        return out
    def push(u, c, s):
        b = digit(s)
        return A(u << len(b), c*int(b,2))
    def walk(rows, z, top, bottom, active, hit, depth):
        assert (z == 0) == hit
        if depth == 0:
            return int(hit)
        p = (active+1) % len(rows)
        h = walk(rows[-1:]+rows[:-1], z, top, bottom, p, hit, depth-1)
        u,v,c = rows[-1]
        term = (u ^ v) if finite_char else u-v
        w = times(z, A(A(z,c if finite_char else -c),term << 1))
        after = [(push(x,b,i),push(y,b,j),b)
                 for (x,y,b),(i,j) in zip(rows[:-1],pairs)] + [rows[-1]]
        if active < len(pairs):
            top += pairs[active][0]
            bottom += pairs[active][1]
        else:
            hit = hit or (top == bottom)
        return h + walk(after,w,top,bottom,active,hit,depth-1)
    rows = [(int("1"+digit("a#"),2),1,1)] + [(0,0,0)]*len(pairs)
    return walk(rows,1,"a#","",0,False,12)

for rule in [('b','a'),('a','b')]:
    count = [check(rule,p) for p in (False,True)]
    assert count[0] == count[1] and (count[0] > 0) == (rule == ('b','a'))
    print(rule, "4096 words, loss over Q and F2(T)", count)
```

```text
('b', 'a') 4096 words, loss over Q and F2(T) [8, 8]
('a', 'b') 4096 words, loss over Q and F2(T) [0, 0]
```

</details>

<details>
<summary>検算 3　二文字での下界、算術、順方向と逆方向</summary>

[紙上証明済み・査読通過] Python 3.11 以上、標準ライブラリのみ。

```python
from functools import cache
from math import prod
from collections import deque

# 逆方向の要求最小値から最短の実行を作る。0 と 1 は実行順。
@cache
def plan(i, n):
    if i == 0:
        return n+1, "0"
    x, calls = n, []
    for j in range(n):
        x, word = plan(i-1, x)
        calls.append("0"+word+"0")
    return x, "".join(calls[::-1])+"1"+"00"*n+"1"

def path(h, n):
    x, w = plan(h, n)
    return x, "0"*x+"1"+w+"0"*n

# 剰余環で、各辺の検査値を出す。
def run(h, n, word, a, mod):
    x = y = 0
    ks = [0]*(h+1)
    it, guards = iter(word), []
    def inc(x):
        return (x+1 if a is None else a*(x+1)-1) % mod
    def dec(x):
        guards.append(x)
        return (x-1 if a is None else pow(a,-1,mod)*(x+1)-1) % mod
    def sub(i):
        nonlocal x, y
        if not i:
            assert next(it) == "0"
            x = dec(x)
            return
        while next(it) == "0":
            sub(i-1)
            assert next(it) == "0"
            ks[i] = inc(ks[i])
        while next(it) == "0":
            x = dec(x)
            assert next(it) == "0"
            ks[i], y = dec(ks[i]), inc(y)
        x, y, ks[i] = y, 0, 0
    while next(it) == "0":
        x = inc(x)
    sub(h)
    for j in range(n):
        assert next(it) == "0"
        x = dec(x)
    assert x == y == sum(ks) == 0 and next(it, None) is None
    return prod(guards) % mod

for h,n in [(0,2),(1,2),(2,2),(2,3),(3,2)]:
    x, w = path(h,n)
    hit = [bool(run(h,n,w,a,m)) for a,m in
           [(None,2),(None,5),(None,9),(None,2053),(2,65537),(3,65537)]]
    assert hit[3] and hit[5]
    print(h,n,x,len(w),hit)

# 順方向にデータと検査値の積を同時に列挙する。
# cap は先頭投入量。正の出力を保ち、同じ残量・検査積では最短だけを残す。
def first(h,n,cap,mod):
    def sub(i,x):
        if not i:
            return {(x-1,x%mod):1} if x else {}
        work = deque([(x,0,1,0)])
        seen, ans = set(), {}
        while work:
            v, k, p, t = work.popleft()
            if (v,k,p,t) in seen:
                continue
            seen.add((v,k,p,t))
            r = p
            for b in range(min(v,k)+1):
                key = (b,r)
                ans[key] = min(ans.get(key,10**9),t+2*b+2)
                r = r*(k-b)*(v-b) % mod
            # Pi-1(0) は i>1 で繰り返せる。ここでは n>0。
            if v:
                for (z,u),dt in cache_sub(i-1,v).items():
                    if z:
                        work.append((z,k+1,p*u%mod,t+dt+2))
        return ans
    cache_sub = cache(sub)
    good = []
    for x in range(cap+1):
        for (v,p),t in cache_sub(h,x).items():
            if v>=n and p*prod(range(v-n+1,v+1))%mod:
                good.append((x,x+1+t+n))
    return min(good,default=None)

for h,n in [(0,2),(1,2),(2,1),(2,2)]:
    x,w = path(h,n)
    hits = []
    for m in range(2,41):
        ans = first(h,n,x+2,m)
        if ans:
            assert ans == (x,len(w)) and run(h,n,w,None,m)
            hits.append(m)
        else:
            assert not run(h,n,w,None,m)
    print("nonzero",h,n,hits)

# 下位の最大到達量の表だけで前から解く。投入量の逆算式は使わない。
best = [-1]+list(range(2048))
for i in range(1,5):
    nxt = []
    for x in range(len(best)):
        k = m = 0
        y = x
        while y > m:   # これ以上 y が増えることはない
            y = best[y]
            k += 1
            m = max(m, min(k,y))
        nxt.append(m)
    assert nxt == sorted(nxt)
    best = nxt
    print(i,"first with 2", next((x for x,y in enumerate(best) if y>=2), None),
          "last two", best[-2:])
```

```text
0 2 3 7 [False, True, True, True, True, True]
1 2 4 19 [False, True, True, True, True, True]
2 2 8 55 [False, False, False, True, True, True]
2 3 24 153 [False, False, False, True, True, True]
3 2 2048 12355 [False, False, False, True, False, True]
nonzero 0 2 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]
nonzero 1 2 [5, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40]
nonzero 2 1 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40]
nonzero 2 2 [11, 13, 17, 19, 22, 23, 25, 26, 29, 31, 33, 34, 37, 38, 39]
1 first with 2 4 last two [1023, 1024]
2 first with 2 8 last two [7, 8]
3 first with 2 2048 last two [1, 2]
4 first with 2 None last two [1, 1]
```

```python
from collections import deque
from itertools import product

# 辺は (到着, 検査座標, データのアフィン変換)。
def graph(h,n):
    Q = ["G","E0"]+[p+str(i) for i in range(1,h+1) for p in "ECUV"]
    Q += ["A"+str(i) for i in range(n,-1,-1)]
    X,Y = 0,1
    edges = {}
    def edge(q,b,r,test=None,changes=()):
        edges[Q.index(q),b] = Q.index(r),test,changes
    def ret(i):
        return "C"+str(i+1) if i<h else "A"+str(n)
    edge("G",0,"G",None,[(X,X,1)])
    edge("G",1,"E"+str(h))
    edge("E0",0,ret(0),X,[(X,X,-1)])
    for i in range(1,h+1):
        E,C,U,V = [p+str(i) for p in "ECUV"]
        K = i+1
        edge(E,0,"E"+str(i-1))
        edge(C,0,E,None,[(K,K,1)])
        edge(E,1,U)
        edge(U,0,V,X,[(X,X,-1)])
        edge(V,0,U,K,[(K,K,-1),(Y,Y,1)])
        edge(U,1,ret(i),None,[(X,Y,0),(K,None,0),(Y,None,0)])
    for i in range(n,0,-1):
        edge("A"+str(i),0,"A"+str(i-1),X,[(X,X,-1)])
    return len(Q), edges

def check(h,n,m):
    q,E = graph(h,n)
    D = (0,)*(h+2)
    S = (1,)+(0,)*(q-1)
    init = D,S,S
    todo, seen = deque([(init,0)]), {init}
    while todo:
        (d,s,p),t = todo.popleft()
        if p[-1]:
            return t
        for b in [0,1]:
            a,u,v = [0]*len(D),[0]*q,[0]*q
            for (j,c),(r,k,changes) in E.items():
                if c!=b or not (s[j] or p[j]):
                    continue
                u[r] += s[j]
                v[r] += p[j]*(1 if k is None else d[k])
                image = list(d)
                for dest,src,z in changes:
                    image[dest] = z+(0 if src is None else d[src])
                for i,y in enumerate(image):
                    a[i] += s[j]*y
            nxt = tuple(tuple(x%m for x in w) for w in (a,u,v))
            if nxt not in seen:
                seen.add(nxt)
                todo.append((nxt,t+1))

for h,n in [(0,2),(1,2),(2,2)]:
    print("binary BFS",h,n,[check(h,n,m) for m in [2,3,5,7,9,11]])

# 位置をビットごとに照合する場合。すべての辺の始点・終点を自由にした有限検査。
for q in range(2,10):
    k = (q-1).bit_length()
    def bits(v):
        return [(v>>i)&1 for i in range(k)]
    for a,b,c,e in product(range(q),repeat=4):
        states = [(1-r,r) for r in bits(a)]
        out = [((1-z)*v[j],z*v[j]) for v,j,z in zip(states,bits(b),bits(c))]
        chain = [0]*k
        for _ in range(k):
            chain = [w*v[j] for w,v,j in zip([1]+chain,out,bits(e))]
        assert chain[-1] == (a==b and c==e)
print("bit check 2..9 OK")
```

```text
binary BFS 0 2 [None, None, 7, 7, 7, 7]
binary BFS 1 2 [None, None, 19, 19, 19, 19]
binary BFS 2 2 [None, None, None, None, None, 55]
bit check 2..9 OK
```

```python
"""Python 3.9+。円分多項式の指数と剰余環で別々に全探索する。"""
from functools import cache, reduce
from itertools import product
from operator import add, sub

B = 32


@cache
def target(h, n):
    """必要投入量と標準実行の階乗引数列。末尾の n 回も含む。"""
    if h == 0:
        return n + 1, (n + 1,)
    x, lengths = n, [n, n]
    if h == 1:
        return 2*n, (2*n, n, n)
    for _ in range(n):
        x, lower = target(h - 1, x)
        if x > B:
            return B + 1, ()
        lengths.extend(lower[:-1])
    return x, (*lengths, n)


# L[r] は Π_{j=1}^r (T^j-1) の Φ_d ごとの指数。区間積は差で計算。
L = [tuple(r // d for d in range(1, B + 1)) for r in range(B + 1)]


def merge(out, key, value):
    out[key] = tuple(map(min, out[key], value)) if key in out else value


@cache
def natural(h, x):
    """出力ごとの全実行の積の gcd。X=0 以降の空呼出しは出力を変えない。"""
    if h == 0:
        return {x - 1: tuple(map(sub, L[x], L[x-1]))} if x else {}
    out, frontier, k = {}, {x: L[0]}, 0
    while frontier:
        nxt = {}
        for t, cost in frontier.items():
            for y in range(min(k, t) + 1):
                merge(out, y, tuple(c + a - b + d - e for c, a, b, d, e in
                                     zip(cost, L[t], L[t-y], L[k], L[k-y])))
            if t:
                for u, v in natural(h-1, t).items():
                    merge(nxt, u, tuple(map(add, cost, v)))
        k, frontier = k + 1, nxt
    return out


for h in range(7):
    for n in range(B+1):
        f, lengths = target(h, n)
        expected = tuple(map(sum, zip(*(L[r] for r in lengths)))) if f <= B else None
        found = {}
        for x in range(B+1):
            for y, cost in natural(h, x).items():
                if y >= n:
                    merge(found, x, tuple(c+a-b for c, a, b in zip(cost, L[y], L[y-n])))
        assert min(found, default=B+1) == min(f, B+1)
        if found:
            assert found[f] == expected, (h, n, f, found[f], expected)
            assert all(all(u >= v for u, v in zip(cost, expected)) for cost in found.values())
print("円分因子と投入量の照合 OK  h=0..6, n,x=0..32")


def modular(m, a, poly=None):
    """Z/m または e²=b e+c の二次環。x+ye は x+my と表す。a=0 は加算。"""
    size = m*m if poly else m
    if poly:
        b, c = poly
        vec = lambda x, y: x % m + m*(y % m)
        plus = lambda x, y: vec(x%m + y%m, x//m + y//m)

        def mul(x, y):
            u, v = divmod(x, m)
            w, z = divmod(y, m)
            return vec(v*z + c*u*w, u*z + v*w + b*u*w)
    else:
        plus = lambda x, y: (x+y) % m
        mul = lambda x, y: x*y % m
    if a:
        inv = next((z for z in range(size) if mul(a, z) == 1), None)
        if inv is None:
            return
        inc = lambda x: plus(mul(a, x), plus(a, m-1))
        dec = lambda x: plus(mul(inv, x), plus(inv, m-1))
    else:
        inc = lambda x: plus(x, 1)
        dec = lambda x: plus(x, m-1)
    orbit = [0]
    while inc(orbit[-1]):
        orbit.append(inc(orbit[-1]))

    @cache
    def run(h, x):
        if h == 0:
            return {(dec(x), x)} if x else set()
        todo, seen, out = {(x, 0, 1)}, set(), set()
        while todo:
            t, k, p = todo.pop()
            seen.add((t, k, p))
            for u, v in run(h-1, t):
                state = u, inc(k), mul(p, v)
                if state[-1] and state not in seen:
                    todo.add(state)
            y = 0
            while p:
                out.add((y, p))
                p = mul(mul(p, t), k)
                t, k, y = dec(t), dec(k), inc(y)
        return out

    for h, coeff in product(range(5), (1, m) if poly == (0, 0) else (1,)):
        first = {}
        for j, x in enumerate(orbit):
            for y, p in run(h, x):
                n, p = 0, mul(coeff, p)
                while p:
                    first.setdefault(n, j)
                    n, p, y = n+1, mul(p, y), dec(y)
        for n in range(len(orbit)+1):
            f, lengths = target(h, n)
            valid = f < len(orbit) and reduce(mul, (y for t in lengths for y in orbit[1:t+1]), coeff)
            assert first.get(n) == (f if valid else None), (m, poly, coeff, a, h, n, first)
            if not valid and f < len(orbit):
                yield m, a, h, n, f, len(orbit), coeff


bad = [row for m in range(2, 22) for a in range(m) for row in modular(m, a)]
print("剰余環で全周期を照合 OK  m=2..21, 加算と全単元, h=0..4")
assert (21, 2, 1, 2, 4, 6, 1) in bad  # 被約環でも 2,3 の二つの位数に分かれる
for multiplicative in (False, True):
    print("周期>F で全語零となる最小例 (m,a,h,n,F,周期,係数)",
          min((v for v in bad if bool(v[1]) == multiplicative), key=lambda v: (v[0], v[4])))
for p, irr in [(2, (1, 1)), (3, (0, 2)), (5, (0, 2))]:
    assert not any(row for a in range(p*p) for row in modular(p, a, irr))
    dual = [row for a in range(p*p) for row in modular(p, a, (0, 0))]
    assert all(a >= p for _, a, *_ in dual)
    assert (p, p+1, 0, 0, 1, p, p) in dual
    print(f"F_{p*p} と F_{p}[e]/e² で照合 OK  加算・全単元・h=0..4・全周期")
```

```text
円分因子と投入量の照合 OK  h=0..6, n,x=0..32
剰余環で全周期を照合 OK  m=2..21, 加算と全単元, h=0..4
周期>F で全語零となる最小例 (m,a,h,n,F,周期,係数) (6, 0, 0, 2, 3, 6, 1)
周期>F で全語零となる最小例 (m,a,h,n,F,周期,係数) (9, 4, 0, 1, 2, 3, 1)
F_4 と F_2[e]/e² で照合 OK  加算・全単元・h=0..4・全周期
F_9 と F_3[e]/e² で照合 OK  加算・全単元・h=0..4・全周期
F_25 と F_5[e]/e² で照合 OK  加算・全単元・h=0..4・全周期
```

```python
"""第3稿独立検算。標準実行語も剰余環の検査積も保持しない。"""
from functools import lru_cache
from math import prod, gcd
from heapq import heappop, heappush

def factors(m):
    for p in range(2,m+1):
        e = 0
        while m%p == 0:
            e += 1
            m //= p
        if e:
            yield p,e

def order(m,a):
    if not a:
        return m
    return next(i for i in range(1,m+1) if pow(a,i,m)==1)

@lru_cache(None)
def summary(p,e,a):
    # 各 p^e 成分で検査値の p 進付値を辺の費用とする。
    m = p**e
    period = order(m,a)
    def val(u):
        return sum(u%(p**k) == 0 for k in range(1,e+1))
    def read(i):
        return i if a==0 else pow(a,i,m)-1
    costs = [val(read(i)) for i in range(period)]
    S = [0]
    for v in costs[1:]:
        S.append(S[-1]+v)
    def interval(t,n):
        return S[t]-S[t-n]
    # B[out] に (in, 付値, 長さ)。下位の出力から入力へ遡る。
    B = [[] for _ in costs]
    for x in range(1,period):
        B[x-1].append((x,costs[x],1))
    ans = {}
    for h in range(5):
        for y,rows in enumerate(B):
            for x,c,t in rows:
                for n in range(y+1):
                    val_tot = c+interval(y,n)
                    for v in range(e-val_tot):
                        k = h,n,v
                        ans[k] = min(ans.get(k,10**6), 1+x+t+n)
        if h == 4:
            break
        C = [[] for _ in costs]
        for y in range(period):
            # 出力 y のとき U への切替時の X,K はどちらも y 以上。
            # 全候補から逆辺だけで Dijkstra 法。最後に K=0 から入る経路を選ぶ。
            q = []
            best = {}
            def push(x,k,c,t):
                if c<e and best.get((x,k,c),10**6)>t:
                    best[(x,k,c)] = t
                    heappush(q,(t,x,k,c))
            for x in range(y,period):
                for k in range(y,period):
                    push(x,k,interval(x,y)+interval(k,y),2*y+2)
            while q:
                t,x,k,c = heappop(q)
                if best[(x,k,c)] < t:
                    continue
                if k==0:
                    C[y].append((x,c,t))
                for u,d,z in B[x]:
                    push(u,(k-1)%period,c+d,t+z+2)
        B = C
    return ans

def counts(h,n):
    # 法21以下では、正の出力が2以上の際に残り得るのは深さ2まで。
    # 無駄なしの呼出木は内部節点 I、葉 x-n、辺数 I+x-n-1。
    # 手数は葉1ずつ、辺4ずつ、内部節点2ずつに投入・終了を加算。
    if h == 0:
        x,I,W = n+1,0,[n+1]
    elif n == 0:
        x,I,W = 0,1,[]
    elif n == 1:
        x,I,W = 2,h,[2]+[1]*(2*h)
    elif h == 1:
        x,I,W = 2*n,1,[2*n,n,n]
    elif h == 2:
        x,I,W = n*2**n,1+n,[n]*3+[z for j in range(n) for z in (n<<j,n<<(j+1))]
    elif (h,n) == (3,2):
        x,I = 8*2**8,1+2+2+8
        W = [2]*3+counts(2,2)[2][1:]+counts(2,8)[2][1:]
    else:
        return 22,None,[]
    return x,6*x-4*n+6*I-3,W

def check():
    bad = [[],[]]
    total = 0
    for m in range(2,22):
        for a in range(m):
            if a and gcd(a,m)>1:
                continue
            L = order(m,a)
            w = [1]
            for j in range(1,L+1):
                w.append(w[-1]*(j if a==0 else pow(a,j,m)-1)%m)
            for c in range(m):
                tables = []
                for p,e in factors(m):
                    v = sum(c%(p**k)==0 for k in range(1,e+1))
                    if v<e:
                        tables.append((v,summary(p,e,a%(p**e))))
                for h in range(5):
                    for n in range(L+1):
                        total += 1
                        got = min((B[(h,n,v)] for v,B in tables if (h,n,v) in B),default=None)
                        x,t,W = counts(h,n)
                        want = t if x<L and c*prod(w[z] for z in W)%m else None
                        assert got==want, (m,a,c,h,n,got,want)
                        if c==1 and x<L and want is None:
                            bad[bool(a)].append((m,x,h,n,a))
    print('CRT・逆向き最短路の照合',total,'周期だけでは決まらない最小例',list(map(min,bad)))
    for h,n in [(0,2),(1,2),(2,2),(2,3),(3,2)]:
        x,t,W = counts(h,n)
        hits = []
        for a,m in [(0,2),(0,5),(0,9),(0,2053),(2,65537),(3,65537)]:
            value = 1
            for r in W:
                for k in range(1,r+1):
                    value = value*(k if not a else pow(a,k,m)-1)%m
            hits.append(int(bool(value)))
        print(h,n,x,t,hits)
    print('固定実現の反例 (s, D, 最小試験次数)')
    for s in [1,2,3,4,8,16,32,64,128]:
        t = next(r for r in range(s+1) if 2**s % (2**(r+1)) != 0)
        assert t==s
        print((s,1,t), end=' ' if s<128 else '')
    print()

if __name__=='__main__':
    check()

def audit_design(h,b):
    # 定理7の読出しを加えた小例。各場所の計数器は異なる標数で動かす。
    from collections import deque
    n = 2
    G = ('G',0)
    accept = ('A',0)
    def ret(i):
        return ('A',n) if i==h else ('C',i+1)
    edges = []
    def edge(u,v,inc=None,dec=None,clear=()):
        edges.append((u,v,inc,dec,clear))
    edge(G,G,inc=0)
    edge(G,('E',h))
    edge(('E',0),ret(0),dec=0)
    for i in range(1,h+1):
        edge(('E',i),('E',i-1))
        edge(('E',i),('U',i))
        edge(('C',i),('E',i),inc=i+1)
        edge(('U',i),('V',i),dec=0)
        edge(('V',i),('U',i),inc=1,dec=i+1)
        edge(('U',i),('Z',i),clear=(0,i+1))
        edge(('Z',i),('Z',i),inc=0,dec=1)
        edge(('Z',i),ret(i),clear=(1,))
    for j in range(1,n+1):
        edge(('A',j),('A',j-1),dec=0)
    ids = {u:i for i,u in enumerate(sorted({s for e in edges for s in e[:2]}))}
    assert len(ids)==5*h+5
    r = (len(ids)-1).bit_length()
    p = [11,13,17,19]
    fields = [p[i%b] for i in range(h+2)]
    def bits(u):
        return tuple((ids[u]>>j)&1 for j in range(r))
    def encode(u):
        return tuple((1-x,x) for x in bits(u))
    init = (encode(G),(0,)*(h+2),0)
    Q = deque([(init,0)])
    seen = {init}
    while Q:
        (q,d,y),t = Q.popleft()
        def add(v):
            if v not in seen:
                Q.append((v,t+1))
                seen.add(v)
        if b>=r:
            if q==encode(accept):
                return t+1
        else:
            # 読出しを途中で挟む語も許す。p は非零の経路だけが残る。
            z = sum(pair[j]<<i for i,(pair,j) in enumerate(zip(q,bits(accept))))
            z |= (b==1)<<r
            y1 = ((2*y+1)&z)
            if y1>>(r-1+(b==1)):
                return t+1
            add((q,d,y1))
        for u,v,inc,dec,clear in edges:
            q1 = tuple(((1-j)*pair[k],j*pair[k]) for pair,k,j in zip(q,bits(u),bits(v)))
            # ビット対の全零は各更新で不変。受理に至らない。
            if (0,0) in q1 or (dec is not None and d[dec]==0):
                continue
            d1 = list(d)
            if dec is not None:
                d1[dec]-=1
            if inc is not None:
                d1[inc] = (d1[inc]+1)%fields[inc]
            for j in clear:
                d1[j] = 0
            add((q1,tuple(d1),0))

for h in range(3):
    out = [audit_design(h,b) for b in (1,2,4)]
    print('場所間の移し替えと末尾の照合を含む最短長 h,b=1/2/4',h,out)
    assert out==[[11,10,8],[27,26,23],[71,70,67]][h]
```

```text
CRT・逆向き最短路の照合 85850 周期だけでは決まらない最小例 [(6, 3, 0, 2, 0), (9, 2, 0, 1, 4)]
0 2 3 7 [0, 1, 1, 1, 1, 1]
1 2 4 19 [0, 1, 1, 1, 1, 1]
2 2 8 55 [0, 0, 0, 1, 1, 1]
2 3 24 153 [0, 0, 0, 1, 1, 1]
3 2 2048 12355 [0, 0, 0, 1, 0, 1]
固定実現の反例 (s, D, 最小試験次数)
(1, 1, 1) (2, 1, 2) (3, 1, 3) (4, 1, 4) (8, 1, 8) (16, 1, 16) (32, 1, 32) (64, 1, 64) (128, 1, 128)
場所間の移し替えと末尾の照合を含む最短長 h,b=1/2/4 0 [11, 10, 8]
場所間の移し替えと末尾の照合を含む最短長 h,b=1/2/4 1 [27, 26, 23]
場所間の移し替えと末尾の照合を含む最短長 h,b=1/2/4 2 [71, 70, 67]
```

</details>
