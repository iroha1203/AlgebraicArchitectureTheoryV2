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
