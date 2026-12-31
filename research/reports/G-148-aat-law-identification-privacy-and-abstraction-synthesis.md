# G-148　診断を集めると何が漏れ、観測が切り替わるとき何を残すか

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

<a id="overview"></a>
## 結論と現在地

[開予想] **第9回で大定理の予想を確定した（`grand-conjecture-forged`）。一般の場合は未証明である。**

[紙上証明済み・査読通過] 原因や切替先が判明する前に記録を選ぶ。二つの訂正を共通の基準から重ねる操作を記録だけで行えるとき、設定を固定して同じ記録に入り得る旧状態の差は部分群になる。この部分群に**一つでも入ってはいけない変位**は、診断で原因を違える二状態からも、切替後の観測で区別できない二状態からも直接取り出せる。

[開予想] **予想 P。** 任意の正整数 $b$、素数 $p$、有限次元 $\mathbb F_p$ 空間 $E$ とその上の非空な集合 $B_1,\ldots,B_b$ に対し
$$
 \bigcap_i(B_i-B_i)=\{0\}
 \quad\Longrightarrow\quad
 \dim E\ \le\ \sum_i\max\left\{2,\frac{\max(3,2p-2)}{p^3}
                                \frac{|E|}{|B_i|}\right\}.
$$
[§25](#one-space) で、各組織で選ぶ集合が別の空間にあるときの同値な形を示す。[第4回の認定は撤回した](evidence/G-148-cycles-01-04.md#return4)。その計数予想を今回の根拠に使わない。

| 既存の問い | P によらない到達点 | P が正しければ初めて得る結論 |
| --- | --- | --- |
| 第2問 B、[集約漏洩](#leak9) | 出力・変位保存核の持ち上げ障害と事後分布から漏洩を分解する (47)–(48a) | 私的な値も固定した障害類の必要数と、[公開だけを保つ場合](#public9) の下限。五つのフラグの正常・単一変更を判別する。原本なし、最悪追加漏洩ゼロで必要十分な私的記録は、接続固定の $b$ 件で $3b$ ビット。[接続も秘密にして付け替えを識別](#nonab9) する $k$ 路各 $b$ 件では (48b)、(48d) より $3bk+\lceil\log_2\lvert\Pi\rvert\rceil$ ビット |
| 第7問後半 C、[R16](#allcost9) | 全反転の次元を固定した構成、段ごとの評価。[五件の有限検査](#five9) では最大13ビットを隠せる | 任意の件数での次元と余次元の全範囲 (51)、巡回群の長さごとの式 (53)。元の極限は $8/3$ |
| [運用](#deploy9) | 一件ごとの診断と三件ごとの記録が所定の量に収まる | 発行元をまたぐ共同処理を含めても、これ以上原本保持先を減らせない。追加枠を買う費用比 (56) と §31.3 |

[紙上証明済み・査読通過] **部分結果。** [二件で全素数](#pair9)、三元の六択三件、五元の四択八件で P を示した。[式 (48d)](#leak9) で、合成でき、全旧値に共通の承認済み回答があるときの最小の最悪漏洩量を正規部分群の最小指数で表した。

[有限計算で支持された予想] [二元の三件](#three9) は集合の形を限らず検査した。[R16 の五件](#five9) の最小記録は17ビットとなった。

[反証済み no-go] **証明の壁。** [§27](#walls9) の片側ずつの帰納は、二件で16通りのはずが20通りを許す。禁止差に台を持つ二元多項式は必要な次数 $2b$ に対し最低 $3b$ を要する。

[開予想] **認定の根拠。** 項目別の照合と適用限界を [§32](#audit9) に示す。

| [照合](#audit9) | 1 反証 | 2 一般性 | 3 根拠と壁 | 4 新規性 | 5 波及 | 6 工学 | 7 独立査読 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 第9回　全て充足 | [二対立説を反証](#rival9) | 任意の素数、非線形、非可換 | §§26–27、30 | (41)、(49)–(51) | B と C | [保持数と費用](#prices9) | 三者とも通過 |
| GOAL 固有 | | 1　変更の合成 | | | 2　漏洩と R16 | 3　②診断、③履歴 | [三者の所見](#review9) |

[開予想] **読み順。** 予想と検算は §§25–27、B は §28、C と状態依存の変更は §§29–30、費用は §31、既存研究との比較・査読は §32。[第5〜8回](#past9) は末尾に、[第1〜4回](evidence/G-148-cycles-01-04.md#overview) は別紙に置いた。検算欄はそれぞれ独立した Python 3.12 の標準ライブラリだけの入力と標準出力。長い全探索は分けて実行できる。

<a id="one-space"></a>
## 25　第9回　同時に隠せる変位を一つの空間で測る

[開予想] [三説を検算前に記録した](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8639#issuecomment-8254693805)。第5回は単独で三桁を要する五択を三件、合計八桁で運べた。第6・7回では、同じ値に入る点を自由に選ぶ方法を、別の組織の入力に埋め込めた。第8回では入力を桁にほどき、違う組で出力した。一組ずつでの節約額から合計を決める方法はすべて破れた。そこで、全体で同じ値に入れようとする変位を共通の座標にして、各検査がそのどの変位を禁じるかを見る。

### 25.1　一つの主張と二つの読み方

[開予想] 素数 $p$ に対して
$$
 c_p=\frac{\max\{3,2(p-1)\}}{p^3},\qquad q_p(x)=\max\{2,c_p x\}.
$$
以下 $b$ は任意の正整数とする。第一の読み方では $E$ は任意の有限次元 $\mathbb F_p$ 空間、$B_i$ はその上の任意の非空集合である。検査 $i$ を通る変位は、二つの点がともに $B_i$ にあるときの差である。

[開予想] **予想 P。** 個々には多くの変位を通しても、全検査を通るのが零だけなら
$$
  \bigcap_{i=1}^b(B_i-B_i)=\{0\}
  \quad\Longrightarrow\quad
  \dim E\ \le\ \sum_{i=1}^b q_p\left(\frac{|E|}{|B_i|}\right).        \tag{41}
$$

[開予想] 第二の読み方では $V_i$ は相異なってよい有限次元空間、$A_i\subset V_i$ は任意の非空集合とする。
$$
  W\le \bigoplus_i V_i,\quad W\cap\prod_i(A_i-A_i)=\{0\}
  \quad\Longrightarrow\quad
  \dim W\le\sum_i q_p\left(\frac{|V_i|}{|A_i|}\right).               \tag{42}
$$

[紙上証明済み・査読通過] **同値性。** (42) の $W$ を (41) の共通の空間にする。第 $i$ 射影 $P_i$ の像の剰余類で $A_i$ の密度が最も大きいもの $v_i+\operatorname{im} P_i$ を取り、$B_i=\{w\in W:v_i+P_i w\in A_i\}$ とする。密度は元以上で、全検査を通る変位は零だけである。逆に全 $V_i=E$、$A_i=B_i$、$W$ を対角部分空間にする。従って (41) は各組織が同じ秘密を違う方法で調べる B に、(42) は別々の記録への切替が重なる C に直接使える。

[紙上証明済み・査読通過] **何が新たな制約か。** $X=\prod A_i$ とすると $W\times X$ の和が単射なので、$\dim W\le\sum\log_p x_i,\ x_i=|V_i|/|A_i|$ は常に成り立つ。$x=p^2$ の右で (42) がこれより厳しくなり、$p=2,\ x=32/6$ で差は一件につき $\log_2(4/3)$。$x\ge p^3$ では通常の対数の方が強い。小さい $x$ に対しては、$x$ を $p^2$ 倍してから $q_p$ の値を求め、2を引くこともできる。具体的には $V_i$ に $j$ 次元を足し、$A_i$ は零で延長、$W$ には新たな $j$ 次元を直和する。従って各項は
$$
       \min_{0\le j\le2,\ j\in\mathbb Z} (q_p(p^jx_i)-j)
$$
まで下げられる。$x_i=1$ なら零になる。検査を外すとき、他の項だけを勝手に対数に下げることはできない（[§27](#walls9)）。

[開予想] **係数を決めた理由。** 一件で三次元を丸ごと隠すには $x\ge p^3$ が必要で、単点から $p^3c_p\ge3$ が出る。第8回の道は $p^2 c_p\to2$ を下から強制した。素数個の値を複数の短い桁の積で使い切ることはできない。長さの積が $p-1$ まで使えるとして、二次元の費用に入れるともう一つの値 $2(p-1)$ になる。二元では最良の係数を予測し、奇標数では混合基数の全方式に通る十分な係数を一般化する。後者の有限の $p$ ごとの最適性は求めない。

[紙上証明済み・査読通過] **混合基数での導出。** 各入力が独立な桁の積で、その桁を組み替え、受け取った桁の長さの積が $p$ 以下になるよう出力各座標に割り当てるとする。各出力は非自明な桁を受け取り、桁を逐次重み付けして足す。$n_i=\dim V_i$、長さ $p$ の桁の個数を $j_i$、残る桁の長さの積を $m_i$ とする。奇素数のとき出力座標数は $\sum_i (j_i+\log_{p-1}m_i)$ 以上。これが $\sum_i(n_i-q_p(x_i))$ 以上であることを示す。$r=n_i-j_i-2$ とおき、$m_i\ge(p-1)^r$ なら直ちに従う。他の場合は $r\ge1$ で、$y=(p-1)^r/m_i>1$ とすれば
$$
 q_p(x_i)\ge 2(p-1)p^{r-1}/m_i\ge2y\ge2+\log_{p-1}y .
$$
二元では全ての非自明な桁が一座標を占め、$q_2(2^k)\ge k$ である。各出力に独立な一列があるので (42) を得る。ここで使った桁の独立性は (41) の仮定にはない。

<a id="rival9"></a>
### 25.2　一度の識別、更新できる記録、桁上がり

[紙上証明済み・査読通過] **同じ入力への予測。** 有限可換 $p$ 群 $G_i$、$W\le\prod G_i$、$X=\prod A_i$。$W$ の剰余類までは既に分かるとし、$X$ の異なる候補を区別したい。次の二つを $p$ 進で測る。
$$
 \begin{split}
 \nu&=\left\lceil\log_p\max_z |(z+W)\cap X|\right\rceil,\\
 \mu&=\min_{U\le W,\ U\cap(X-X)=\{0\}}\log_p [W:U].
 \end{split}
$$
$\nu$ は現在の候補に番号を振る費用。$\mu$ は追加した後も任意の平行移動を記録上で実行できる費用。全入力を定義域に持つ決定的な記録では、記録が一致する関係は平行移動で保たれるため、零の同値類が部分群 $U$、他はその剰余類である。各 $W$ 剰余類内で $U$ 剰余類の番号を送れば足りる。乱択と集約については [§28](#leak9) で扱う。$\nu\le\mu$ である。

| 説 | 何を (42) の左辺に使うか | 巡回群 $128$ の三件で差を回避 | 二元六択九件、$\dim W=24$ |
| --- | --- | --- | --- |
| P | 基本可換群で $\log_p\lvert W\rvert-\mu$。一般の有限可換群では位数 $p$ の元と零の空間で検査する | 位数2の検査では絞れず、体積から7桁まで | $\mu\ge6$ |
| C（桁上がりまで一括） | 全ての有限可換 $p$ 群で同じ左辺 | 6桁まで | $\mu\ge6$ |
| L（リストによる識別） | 基本可換群で $\log_p\lvert W\rvert-\nu$ | 対象外 | $\nu\ge6$ |

[紙上証明済み・査読通過] $W$ 自体が差を避けるときは $\mu=\nu=0$。一般の $W$ でも、最小を達成する $U$ に (42) を適用すれば P の表現を得る。逆も成り立つ。C はここの対立説名であり、GOAL の設定 C とは区別する。

[反証済み no-go] **C が破れる。** 各巡回群の連続する24点を $\{0,\ldots,23\}$ とする。三件の $(1,5,26)$ が生成する位数128の群は、非零のどの元も少なくとも一座標が $24,\ldots,104$ に入る。従って七桁。さらに二件、$\mathbb Z/16,\mathbb Z/32$ の最初の3点と5点では、$(3,1)$ の生成群が五桁を隠せる。$x-3y\bmod16$ が15通りを区別するからで、予測の $22/5$ を超える。独立反証でも符号違いの同じ最小例、および $\mathbb Z/27$ の二択三件を $x+2y+4z\bmod9$ で区別して $7>6$ を得た。

[反証済み no-go] **最小性。** $k=\log_p |U|$ とすると $k\ge2b+1$ が必要である。一件なら $x\ge p^k$ で破れない。周囲群の位数が512未満なら $p=2,3$ のみ。三元では $|X|=1$、二元の三件以上なら $|X|\le2$ に限られ、全 $x_i$ が $p$ の冪だから体積で足りる。残る二元二件では $k\ge6$ なら相加相乗平均により右辺は $2\cdot(3/8)2^{k/2}\ge k$。$k=5$ なら $|X|\le8$ で少なくとも一方が二点以下。そちらの $x_i$ は二の冪で、8以上ならその項が3以上、4以下なら他方が8以上となる。

[反証済み no-go] **L が破れる。** 五ビットの零と単位ベクトル五つを六択とする。九件を21ビットへ送る。乱数種を固定した写像で $6^9$ 通りを全て数え、最大21候補を得た。さらに別の写像では各件をまず三ビットの $0,1,3,5,2,4$ に送る。最初の三件のみ下位一ビットを残すと、最大 $3^3=27$ 候補でやはり $\nu=5$。$W$ は24次元で (42) の右辺は18だから L に反する。こちらは捨てた六ビットを戻せばよく、最初の三件を単独で見たときの隠せる次元が6まで（§23.2）なので $\mu=6$。この差は候補を解決する時機だけで生じる。

[反証済み no-go] **独立反証で二件・追加一桁へ。** 二元五次元の下位四桁で $\{0,1,2,4,8\},\{0,1,6,11,14\}$ を取り、下位四桁の差を返す。三元四次元では最初の二座標の平面で、二本の座標軸の和集合と二本の対角線の和集合を取り、最初の二座標の差を返す。どちらも各五点、$\dim W=6$。前者の最大候補数は2、後者は3。従って $\nu=1$ で $6-1>24/5$。一件では $p^{\dim W-\nu}\le x$ なので反例はない。

<details>
<summary>巡回群の差、512未満の全サイズ対、九件での二通りの全候補数、候補番号一桁への縮小</summary>

```python
from fractions import Fraction as Q
from itertools import product
from random import Random
from collections import Counter

def cost(p,n,m):
    return max(2,Q(max(3,2*(p-1))*n,p**3*m))

def check(n,m,gen):
    H={tuple(a*i%r for a,r in zip(gen,n)) for i in range(max(n))}
    D=[{v%r for v in range(1-s,s)} for s,r in zip(m,n)]
    q=sum(cost(2,r,s) for r,s in zip(n,m))
    bad=[x for x in H if all(v in d for v,d in zip(x,D))]
    assert len(H)==max(n) and bad==[(0,)*len(n)]
    assert len(H).bit_length()-1>q
    print(n,m,gen,len(H),q)
check((128,)*3,(24,)*3,(1,5,26))
check((16,32),(3,5),(3,1))
check((32,32),(5,5),(1,5))

count=0
for p in (2,3):
    sizes=[p**k for k in range(10) if p**k<512]
    for r,s in product(sizes,repeat=2):
        if r>s or r*s>=512:continue
        for m,n in product(range(1,r+1),range(1,s+1)):
            count+=1
            k=max(i for i in range(10) if p**i*m*n<=r*s)
            assert k<=cost(p,r,m)+cost(p,s,n)
print('order pairs with sizes:',count)
assert 5**5>512

# Three ternary cyclic groups.
z=lambda u:sum((1<<i)*x for i,x in enumerate(u))%9
assert len({z(x) for x in product(range(2),repeat=3)})==8
print(27**3//9,3*cost(3,27,2))
def rank(xs):
    B={}
    for x in xs:
        while x and (j:=x.bit_length()-1) in B:x^=B[j]
        if x:B[j]=x
    return len(B)

def lists(cols,k):
    n=1<<k
    b=bytearray(n)
    def put(i,v):
        if i:
            j=i-5
            put(j,v)
            for x in cols[j:i]:put(j,v^x)
        else:b[v]+=1
    put(len(cols),0)
    return Counter(b)

rng=Random(148)
ext=[a<<(3*i) for i in range(9) for a in (1,3,5,2,4)]
def project(x):
    return ((x>>9)<<3)+sum(((x>>(3*i))&1)<<i for i in range(3))
assert rank(ext)==27 and all(len(set(ext[j:j+5]))==5 for j in range(0,45,5))
for cols in ([rng.getrandbits(21) for _ in range(45)],list(map(project,ext))):
    counts=lists(cols,21)
    assert rank(cols)==21 and sum(n*r for n,r in counts.items())==6**9
    print('rank, largest list, ties:',rank(cols),max(counts),counts[max(counts)])
    assert 16<max(counts)<=32
print('two factors, no output',4+5-(15-1).bit_length(),cost(2,16,3)+cost(2,32,5))
A=[0,1,2,4,8]
B=[0,1,6,11,14]
N=Counter(i^j for i,j in product(A,B))
assert max(N.values())==2
print('one binary digit',sorted(Counter(N[i] for i in range(16)).items()))
A={(x,y) for x,y in product(range(3),repeat=2) if x*y==0}
B={(x,y) for x,y in product(range(3),repeat=2) if (x*x-y*y)%3==0}
R=Counter(((x-u)%3,(y-v)%3) for (x,y),(u,v) in product(A,B))
assert len(A)==len(B)==5 and max(R.values())==3
print('one ternary digit',sorted(Counter(R.values()).items()))
```

```text
(128, 128, 128) (24, 24, 24) (1, 5, 26) 128 6
(16, 32) (3, 5) (3, 1) 32 22/5
(32, 32) (5, 5) (1, 5) 32 24/5
order pairs with sizes: 3267
2187 6
rank, largest list, ties: 21 21 1
rank, largest list, ties: 21 27 373248
two factors, no output 5 22/5
one binary digit [(0, 1), (1, 5), (2, 10)]
one ternary digit [(1, 1), (3, 8)]
```

</details>

[反証済み no-go] 巡回群では一段の桁から次の段へ情報を渡せる。候補番号なら決定時点の剰余類ごとに別の番号表を使える。どちらも P が必要とする「同じ空間で全ての変位を検査する」条件を実際に外す。

<a id="pair9"></a>
## 26　予想 P が無条件に成り立つ範囲

### 26.1　二件なら空間の次元にも集合の形にも制限は要らない

[紙上証明済み・査読通過] **二件の命題。** 任意の素数で (41) は $b\le2$ のとき成立する。一件なら $\lvert B_1\rvert=1$ であり、$q_p(p^k)\ge k$ が全ての非負整数 $k$ で成り立つ。二件で破れれば $k=\dim E\ge5$ である。同じ空間上の二集合の大きさを $m,n$ とし、$m\le n$ とする。差の共通部分が零だけだから $mn\le p^k$。従って右辺は少なくとも $2c_p p^{k/2}$。$k\ge6$ または $p\ge5$ ならこれは $k$ 以上である（$k=5,6$ で確認し、以後の倍率は $\sqrt p$）。残る $k=5$ の二元・三元は以下のとおり。

[紙上証明済み・査読通過] **二元。** $m\le4$ なら最初の項だけで3以上。両方に五点ずつ残す。第一集合がアフィン三次元に収まれば、その差は三次元空間を埋め、他方は四点以下。四次元を張ればアフィン座標で零と単位ベクトル四つになる。その方向空間の各剰余類で他方はハミング距離3以上、従って二点以下である。実際、四桁で重み3以上の二語の差は重み2以下。どちらも矛盾する。この議論は、任意の二元空間の密度 $1/8$ を超える集合には互いに素な五つの平行移動が存在しないことも示す。

[紙上証明済み・査読通過] **三元。** 独立反証から得た証明である。$E=\mathbb F_3^5$ の非自明指標を共役対につき一つずつ取り、二集合 $A,B$ の指標和の絶対値の二乗を $a,b'$ とする。三乗根の整数和のノルムなのでそれぞれ非負整数であり、$a\equiv m^2,\ b'\equiv n^2\bmod3$。直和性と Parseval から
$$
 2\sum a=m(243-m),\quad 2\sum b'=n(243-n),\quad
 2\sum ab'=mn(243-mn).
$$
$\epsilon_j=\mathbf1_{3\nmid j}$ と置き $(a-\epsilon_m)(b'-\epsilon_n)\ge0$ を足す。$mn\le243$ かつ $\max(2,36/m)+\max(2,36/n)<5$ の七対のうち残るのは $(14,15),(15,15)$。一点削れば前者に帰着する。

[紙上証明済み・査読通過] **一次・二次モーメント。** $x=(a-1)/3$ とすると $\sum x=494,\ \sum xb'=585$。$u=\sum_{v\in B} v,\ d=\dim u^\perp$ とし、$r$ は $A$ のうち $\langle u\rangle$ で割って一致する非順序対の数（$u=0$ なら零）。指標を線形汎関数 $\xi$ で表す。$u^\perp$ 上では $B$ の $\xi$ による $0,1,2$ の各出現数は互いに3を法として等しい。従って $b'$ は9の倍数。零なら出現数は全て5で、$Q(\xi)=\sum_{v\in B}\xi(v)^2=1$ が $\mathbb F_3$ で成立する。$u^\perp$ の外では $b'\ge3$ である。

[紙上証明済み・査読通過] $T=\{\xi\in u^\perp:Q(\xi)=1\}/\{\pm1\}$ とする。$d=5$ なら $\sum_T x\ge494-585/9=429$。$d=4$ なら $u^\perp$ の全指標での $a$ の和は $81(14+2r)$。よって外の共役対での $x$ の和は $27(13-r)$。$3\cdot27(13-r)\le585$ から $6\le r\le13$。外の分を引き、残る $b'$ の非零値が9以上であることを使うと $\sum_T x\ge 195+18r$。

[紙上証明済み・査読通過] **必要な和を達成できない。** 差を $\langle u\rangle$ で割った像を $v$ とし、$S(v)=2\sum_{\xi\in T}\Re\exp(2\pi\mathrm i\,\xi(v)/3)$ とする。$3\sum_T x$ を $A$ の点対に展開し、像が零の $r$ 対を分離すると、残りについて
$$
  \sum_{\text{像が異なる対}} S(v)
     \ \ge\ 3L-(13+2r)|T|,\qquad
       L=429\ (d=5),\quad L=195+18r\ (d=4).                         \tag{43}
$$
階数零では $T$ が空。正の階数 $j$ なら $Q$ の非退化部分は対角成分が $1,\ldots,1,\pm1$ のものを試せばよい（$-1$ の二つ組は和と差に基底を変えて $1,1$ に直せる）。$S$ は最初の $j$ 座標が張る空間の外では零。符号も含め下で整数により全ての値を出す。

[紙上証明済み・査読通過] $A$ のアフィン部分空間内の個数の上限は、次元0から5の順に $1,3,8,9,11,14$。三次元に十点あれば、各方向の平行な直線は九本しかなく、その方向空間全体を差が埋め $B$ が九点以下になる。平面九点とその外の一点でも三次元の全方向が出る。四次元では平行な三つの超平面のどれかに $B$ の五点がある。五点のアフィン次元は2、3、4のいずれか。アフィン基底を固定し、残りの点を動かして、その五点の差を避ける $A$ の点の最大数を各剰余類で調べた結果を使う。

[紙上証明済み・査読通過] 従って差の像が最初の $j$ 座標にある対は、元の次元 $j+5-d$ の剰余類内だけで数えればよい。上の個数の上限まで各類を順に満たすと対数の上限となる。$r$ 対を除き $S$ の最大値を掛けると大半は (43) に足りない。残る上限の強め方を列挙する。以下で辺は $S>0$ の対である。

- $d=4,\ j=2$ で末尾が負なら、正の差は一方向だけ。元の空間での平面の上限8を使える。$j=3$ で末尾が負のとき、問題となるのは $r=6$、最大の類が11点のときだけ。この11点は少なくとも四点に写る。三次元非退化二次形式の等方差による三角形は一直線上にある（独立な二方向なら二次元の全等方空間になる）。四点間に五辺あれば共有辺の直線に四点が載る。ゆえに少なくとも二対は辺にならない。
- $d=5,\ j=2,3$ のときは各類の一点を原点に移し、九点までの全部分集合で重み和を計算する。類ごとの最良値を総数14で最大化する。
- $d=5,\ j=4$ で末尾が正なら類内の重みは $18,-9$。五点の完全部分グラフがあれば、基点からの四つの差の Gram 行列は単位行列と全1行列の和。行列式は $2\bmod3$ で、行列式1の空間の基底になれない。従って最大の類で Turán の定理により欠ける対を少なくともその数だけ引ける。
- $d=j=5$ で末尾が正なら等方差の辺だけが正。五点以上が互いに隣接すれば、それらは全等方アフィン平面に載る。外の一点からは平面上の一次方程式により高々三点に隣接する。平面全体に隣接すれば全等方空間が三次元になってしまう。五点がなければ再び Turán の定理。末尾が負なら全ての対を辺にする必要があるが、13本の差の Gram 行列が、単位行列と全1行列の和の二倍で階数12以上となる。

[紙上証明済み・査読通過] これで (43) の不足は全ての型で少なくとも9。従って三元も含め二件の証明が閉じる。

<details>
<summary>三元の七対の検査、五点を固定した最大数、二次形式18型について (43) の不足の最小値</summary>

```python
"""Two-block direct packing computations over F_3. No dependencies.
A set of size 14 and a set of size 15 cannot add directly in F_3^5.
For signs and thresholds see explanations below.

二ブロックで p=3 の反例があれば、体積と AM–GM から共通群は
F_3^5 だけを見ればよい。二集合 A,B は加法直和、サイズ m≤n と
する。非自明な加法指標を複素共役対ごとに一つずつ取り、
a=|Â|², b=|B̂|² とおく。三つの剰余類の占有数が l_0,l_1,l_2
なら a=(3Σl_i²−m²)/2 は非負整数で、m が3の倍数でなければ
1以上。Parseval により和は Σa=m(243−m)/2, Σb=n(243−n)/2,
Σab=mn(243−mn)/2。最後の式は A+B の全表現が一意なため。
sizes() はこの下限と体積で残る (14,15),(15,15) を確認する。
後者は1点削って前者に帰着する。

certificate() の式で u=ΣB とする。u=0 なら d=5、そうでなければ
d=4 の文字空間 u⊥ 上で Q(χ)=Σ_{y∈B}χ(y)^2 （F_3 値）を作る。
標数が奇数なので座標を選ぶと階数 t ごとに
χ_1²+...+χ_{t−1}²±χ_t² と表せる。具体的には −x²−y² は
(x+y)²+(x−y)² と同じで負号を二つずつ消せる。階数0では
Q=1 上の必要質量が直ちに矛盾。他の18通りは spectral() の
有限和と部分空間ごとの点対の上界を組み合わせて排除する。
r は u 方向の無順序点対数で、1本3点なので14点では最大
4·3+1=13。コード中の非計算的な上界の理由は各分岐の注記を参照。
"""
from collections import Counter
from itertools import product
from math import comb
from fractions import Fraction
from functools import lru_cache

@lru_cache(None)
def vectors(d):
    return tuple(product(range(3), repeat=d))

@lru_cache(None)
def differences(d):
    V = vectors(d)
    index = {v:i for i,v in enumerate(V)}
    return [[index[tuple((x-y)%3 for x,y in zip(a,b))] for b in V] for a in V]

def max_pack(d, points):
    """Exact max independent reps of disjoint translates. Normalize first to zero."""
    D = differences(d)
    bad = {D[x][y] for x in points for y in points}
    adj = [sum(1<<j for j,t in enumerate(row) if t not in bad) for row in D]
    best = [0]
    def visit(clique, avail):
        nonlocal best
        if len(clique)>len(best):
            best = clique
        while len(clique)+avail.bit_count()>len(best):
            x = (avail&-avail).bit_length()-1
            avail &= avail-1
            visit(clique+[x],avail&adj[x])
    visit([0],adj[0])
    return best

def hyperplanes():
    # H any affine 4-space. The opposite set meets some coset of H in >=5 points.
    # Their affine rank 2,3,4 gives three cases. Choose affine basis inside,
    # so remaining fifth point, if any, can be tried exhaustively.
    for d in (2,3,4):
        base = [0]+[3**j for j in range(d)]
        if d == 2:  # all 5-point sets have all nine differences
            cap = 1
        elif d == 3:
            cap = max(len(max_pack(d,base+[x])) for x in range(27) if x not in base)
        else:
            cap = len(max_pack(d,base))
        print('rank',d,'cap per fiber',cap,'in H',cap*3**(4-d))
        assert cap*3**(4-d)<=11

def sizes():
    for a in range(1,16):
        for b in range(a,243//a+1):
            if max(2,Fraction(36,a))+max(2,Fraction(36,b)) >= 5:
                continue
            i,j = int(a%3!=0),int(b%3!=0)
            lhs = a*b*(243-a*b)//2
            rhs = i*b*(243-b)//2+j*a*(243-a)//2-i*j*121
            print('sizes',a,b,'spectral',lhs,rhs,'survives' if lhs>=rhs else 'ruled out')
            assert lhs<rhs or (a>=14 and b>=15)

def spectral(d,rank,sign):
    """For all directions z, S(z)=sum over chars x with Q(x)=1 of Re char_x(z).
    S vanishes off the coordinate rank-subspace. Enumerate exactly.
    """
    def qua(v):
        return (sum(x*x for x in v[:rank-1])+sign*v[rank-1]**2)%3
    E = [v for v in vectors(d) if qua(v)==1]
    def S(v):
        return (3*sum(sum(x*y for x,y in zip(w,v))%3==0 for w in E)-len(E))//2
    counts = Counter((S(v),qua(v),any(v[rank:])) for v in vectors(d)[1:])
    assert all(s==0 for s,q,outside in counts if outside)
    return len(E)//2,counts

def local_data(rank,sign):
    """Scores, rescaled by gcd. Nonzero edges contained inside rank-flats."""
    V=vectors(rank)
    E = [v for v in V if (sum(x*x for x in v[:rank-1])+sign*v[rank-1]**2)%3==1]
    def S(v):
        return (3*sum(sum(x*y for x,y in zip(w,v))%3==0 for w in E)-len(E))//2
    from math import gcd
    scale = gcd(*(S(v) for v in V[1:]))
    return [0]+[S(v)//scale for v in V[1:]]

def profile(rank,sign,cap):
    """Max edge weight inside one coset. For rank<=3 we can visit all subsets."""
    weights=local_data(rank,sign)
    D=differences(rank)
    rows=[[weights[t] for t in row] for row in D]
    n=len(rows)
    pos=[sum(1<<j for j,w in enumerate(row) if w>0) for row in rows]
    neg=[sum(1<<j for j,w in enumerate(row) if w<0) for row in rows]
    p=max(weights)
    m=min(weights)
    best=[0,0]+[-1000]*(cap-1)
    def visit(size,mask,last,score):
        if score>best[size]:best[size]=score
        if size<cap:
            for i in range(last+1,n):
                visit(size+1,mask|(1<<i),i,score+p*(pos[i]&mask).bit_count()+m*(neg[i]&mask).bit_count())
    visit(1,1,0,0)
    # Any partition into cosets, even allowing more cosets than actually available.
    total=[0]
    for i in range(1,15):
        total.append(max(total[i-j]+best[j] for j in range(1,min(i,cap)+1)))
    return best,total[-1]

def max_pairs(n,cap):
    """Maximum number of pairs within parts of a partition of n, each <=cap."""
    return (n//cap)*comb(cap,2)+comb(n%cap,2)

def turan_missing(n,k):
    """Min nonedges if no (k+1)-clique, by Turan."""
    t,s=divmod(n,k)
    return (k-s)*comb(t,2)+s*comb(t+1,2)

def certificate():
    """Here is the reduction underlying all score inequalities.

    A,B have 14,15 points, with direct addition. For one representative of
    each pair of conjugate nontrivial characters let a,b be respectively
    the squared absolute Fourier sums. They are Eisenstein norms, with
    a=1 mod 3, b=0 mod 3. By Parseval (using directness for the third),
    sum a = 1603, sum b = 1710, sum ab = 3465. Put x=(a-1)/3 >=0,
    so sum x=494 and sum xb=585.

    Let u=sum B. On u-perp the counts of B projecting to 0,1,2 modulo 3
    are equal modulo 3. Thus b is divisible by 9. If b=0 those three
    counts are all 5, and Q(chi)=sum_{w in B} chi(w)^2 =1 in F_3, using
    the F_3-valued character parameter. Outside u-perp, b>=3.
    Let E be the nonzero projective characters with Q=1 inside u-perp.

    If u=0 (d=5), sum_E x >=494-585/9=429.
    If u!=0 (d=4), let r count unordered pairs of A colliding mod <u>.
    Orthogonality gives sum_{outside u-perp} x=27*(13-r); so r>=6.
    sum_E x >= 494-27*(13-r)-(585-81*(13-r))/9 = 195+18r.

    Choose coordinates diagonalizing Q on u-perp. Write h=|E|.
    Expanding a=14+2 sum_{pairs} Re chi(delta), we require
        sum_{noncollapsed pairs} S(delta) >= 3*lowerBound-(13+2r)*h,
    where S is computed in spectral(), over both signs of the character.
    For d=5 take r=0. For d=4, delta is the image of the difference
    in F_3^5/<u>. S vanishes off the coordinate rank-subspace.

    Every affine 4-space contains <=11 points of A by hyperplanes().
    A 3-space contains <=9, else its entire direction space is in A-A
    (each line family has nine fibers), forcing |B|<=9.
    A plane contains <=8, since a full plane and any other point
    put a whole 3-subspace into A-A. We use these within-part caps.
    """
    for d in (4,5):
        for rank,sign in product(range(1,d+1),(1,-1)):
            h,counts=spectral(d,rank,sign)
            top=max(t[0] for t in counts)
            res=[]
            for r in ((0,) if d==5 else range(6,14)):
                need=(1287 if d==5 else 585+54*r)-(13+2*r)*h
                cap=[1,3,8,9,11,14][rank+5-d]
                upper=top*(max_pairs(14,cap)-r)
                if d==4 and (rank,sign)==(2,-1):
                    # Only a single projective direction contributes positively.
                    # Its preimage consists of parallel planes.
                    assert sum(num for t,num in counts.items() if t[0]>0)==2
                    upper=top*(max_pairs(14,8)-r)
                if upper>=need and d==5 and rank in (2,3):
                    _,best=profile(rank,sign,9)
                    from math import gcd
                    scale=gcd(*(t[0] for t in counts))
                    upper=scale*best
                if upper>=need and d==5 and (rank,sign)==(4,1):
                    # Positive edges have norm 2. A clique of five would have
                    # four difference vectors with Gram I+J, det=5=2 mod 3,
                    # impossible for a full basis in a det=1 space. Every
                    # missing edge costs 27 in score, by the spectral table.
                    assert all(t[0]==(18 if t[1]==2 else -9) for t in counts if not t[2])
                    upper=max(18*(comb(m,2)+comb(14-m,2))-27*turan_missing(m,4)
                              for m in range(7,12))
                    # If all parts <=7, even the unpenalized bound is only 756.
                    upper=max(upper,18*max_pairs(14,7))
                if upper>=need and d==5 and (rank,sign)==(5,1):
                    # Positive edges are precisely isotropic differences.
                    # A clique lies in a totally isotropic affine plane.
                    # A point outside such a plane sees at most 3 of its 9
                    # points, by the linear equation Q(z-p)=0 on that plane.
                    # If the linear part vanishes, a solution would extend
                    # the plane to an impossible totally isotropic 3-space.
                    assert all((t[0]>0)==(t[1]==0) for t in counts)
                    missing=min(turan_missing(14,4),min((k-3)*(14-k) for k in range(5,10)))
                    upper=9*(91-missing)
                if upper>=need and d==5 and (rank,sign)==(5,-1):
                    # Equality requires a 14-clique with all distances norm 1.
                    # Gram matrix of thirteen differences is 2(I+J), rank>=12.
                    assert all((t[0]>0)==(t[1]==1) for t in counts)
                    upper=9*90
                if upper>=need and d==4 and (rank,sign)==(3,-1):
                    # The only close case is r=6 and parts of sizes 11,3.
                    # Noncollapsed positive edges correspond to isotropic
                    # distances in a nondegenerate ternary 3-space. Eleven
                    # points project to >=4 distinct points. Among any four
                    # of these >=2 edges are nonpositive: even K4 minus one
                    # edge would put 4 points on one line, since an isotropic
                    # triangle is collinear (Witt index 1).
                    assert all((t[0]>0)==(t[1]==0) for t in counts if not t[2])
                    assert r==6
                    upper=max(9*(max_pairs(14,10)-r),9*(max_pairs(14,11)-r-2))
                res.append(need-upper)
                assert upper<need,(d,rank,sign,r,need,upper)
            print('checked',d,rank,sign,'score gap >=',min(res))
    # Rank zero always gives an empty E.

def main():
    sizes()
    hyperplanes()
    certificate()
if __name__=='__main__':
    main()
```

```text
sizes 13 17 spectral 2431 3295 ruled out
sizes 13 18 spectral 1053 2025 ruled out
sizes 14 15 spectral 3465 1710 survives
sizes 14 16 spectral 2128 3298 ruled out
sizes 14 17 spectral 595 3403 ruled out
sizes 15 15 spectral 2025 0 survives
sizes 15 16 spectral 360 1710 ruled out
rank 2 cap per fiber 1 in H 9
rank 3 cap per fiber 3 in H 9
rank 4 cap per fiber 11 in H 11
checked 4 1 1 score gap >= 234
checked 4 1 -1 score gap >= 909
checked 4 2 1 score gap >= 99
checked 4 2 -1 score gap >= 18
checked 4 3 1 score gap >= 216
checked 4 3 -1 score gap >= 9
checked 4 4 1 score gap >= 99
checked 4 4 -1 score gap >= 279
checked 5 1 1 score gap >= 234
checked 5 1 -1 score gap >= 1287
checked 5 2 1 score gap >= 234
checked 5 2 -1 score gap >= 234
checked 5 3 1 score gap >= 288
checked 5 3 -1 score gap >= 207
checked 5 4 1 score gap >= 45
checked 5 4 -1 score gap >= 180
checked 5 5 1 score gap >= 45
checked 5 5 -1 score gap >= 9
```

</details>

<a id="more9"></a>
### 26.2　件数を増やしたときに本当に残る場合

[紙上証明済み・査読通過] **全ての素数。** $k=\dim E,\ b\ge1$ とする。体積と相加相乗平均により反例には
$$
       2<k/b<3,\qquad k/b>\max(3,2(p-1))p^{k/b-3}
$$
が必要である。実際、$p^v/v$ は $v\ge2$ で増加する。$p\ge5,\ b\le5$ の場合、$v\ge11/5$ で二番目は成立しない。$p=5$ で $8\cdot 5^{-4/5}>11/5$ であり、$(p-1)p^{-4/5}$ は増加する。

[紙上証明済み・査読通過] **三元の六択三件を一括で検査する。** 各 $V_i=\mathbb F_3^4$、$|A_i|=6$ なら (42) の右辺は6である。もし $\dim W\ge7$ なら三件の和を高々五次元に単射で送れる。各 $A_i$ への制限自体が単射である。第一集合の像はあるアフィン超平面に五点以上を持つ（五点のアフィン次元は高々4）。残る二件の和を集めた集合は36点、同じ方向の三つの剰余類のどれかに12点を持つ。§26.1 で使った「四次元の五点に対して高々11点」に矛盾する。特に [§29.3](#mix9) の平面を持たない例にも通る。

[紙上証明済み・査読通過] **任意の件数で効く別の検査。** $D_i=A_i-A_i$ 上で原点だけを選ぶ多項式の最小次数を $j_i$ とする。$j_i>0$ のとき、次数 $j_i$ 未満の単項式を並べると、原点の評価行は非零点上の評価行の線形包に入る。さもなければ原点を選別できてしまう。従って $D_i$ に原点で1となる重みを置き、次数 $j_i$ 未満の多項式の重み付き和を零にできる。$j_i=0$ では原点だけに重み1を置く。余次元 $r$ の $W$ を切り出す一次式 $L_a$ に対し、$\prod_{a=1}^r(1-L_a^{p-1})$ の $\prod D_i$ 上の重み付き和は1。一方 $r(p-1)<\sum j_i$ なら各単項式に低次数の因子があり零。従って $r\ge\sum j_i/(p-1)$。§27.2 の試みと違い、ここでは禁止差の**外**での値は問わない。

[紙上証明済み・査読通過] 例として奇素数 $p$ で $V_i=\mathbb F_p^3$ に平面上の $p-1$ 点を置く。$q_p(p^3/(p-1))=2$ だから P が要求する余次元の下限は一件一桁である。達成は別の問題で、例えば五元平面の $\{0,e_1,e_2,(2,2)\}$ の六つの差の方向は傾き $0,\infty,-1,1,2,3$ を尽くす。平面から一桁への線形写像では必ず二点が重なる。共線なら $D_i$ に直線があり、$j_i\ge p-1$。$p=5$ では非共線でも $j_i\ge4$。低次数の選別式を $x,-x$ で平均すれば $1-Q(x)$、$Q$ は二次形式になる。四点の相互の二次形式の値が全て1なら、一点から他の三点への差の Gram 行列は $(I+\mathbf1\mathbf1^\top)/2$ で階数3、平面に入らない。

[有限計算で支持された予想] しかし $p=7$ ではアフィン基底を固定した15,180通り中54通り（一軌道）で次数4以下の選別式が存在し、差を変えずに七点まで増やすこともできない。従ってこの検査だけでも P の全ては出ない。

<details>
<summary>五元・七元の平面でアフィン基底を固定し、選別式、点数を増やせるか、例外の軌道を全数で検査</summary>

```python
from itertools import combinations,product
from collections import Counter


def rank(rows,p):
    basis={}
    for row in rows:
        a=list(row)
        for j in range(len(a)):
            if a[j]==0:continue
            if j not in basis:
                inv=pow(a[j],-1,p)
                basis[j]=[(v*inv)%p for v in a]
                break
            f=a[j]
            a=[(v-f*w)%p for v,w in zip(a,basis[j])]
    return len(basis)

def larger_clique(A,p):
    D={((x-u)%p,(y-v)%p) for x,y in A for u,v in A}
    diff=lambda x,y:((x[0]-y[0])%p,(x[1]-y[1])%p)
    def extend(B,C):
        if len(B)>=p:return B
        while len(C)+len(B)>=p:
            z=C.pop()
            sol=extend(B+[z],[w for w in C if diff(z,w) in D])
            if sol:return sol
    return extend([(0,0)],sorted(D-{(0,0)}))

def affine_orbit(A,p):
    out=set()
    for o in A:
        J=[((x-o[0])%p,(y-o[1])%p) for x,y in A]
        for a,b in J:
            for c,d in J:
                if (a*d-b*c)%p:
                    r=pow((a*d-b*c)%p,-1,p)
                    out.add(frozenset((((d*x-c*y)*r)%p,((a*y-b*x)*r)%p) for x,y in J))
    return out

def check(p):

    vectors=list(product(range(p),repeat=2))
    base=[(0,0),(0,1),(1,0)]
    times=[(a,b) for a in range(p-1) for b in range(p-1-a) if 0<(a+b) and (a+b)%2==0]
    evals={(x,y):[(x**a*y**b)%p for a,b in times] for x,y in vectors}
    stats=Counter()
    first=None
    exceptional=set()
    for ext in combinations([x for x in vectors if x not in base],p-4):
        A=base+list(ext)
        D={((x-u)%p,(y-v)%p) for x,y in A for u,v in A}
        D.discard((0,0))
        D={x for x in D if x<((-x[0])%p,(-x[1])%p)}
        M=[evals[d] for d in D]
        if rank(M,p)==rank([row+[1] for row in M],p):
            first=first or A
            stats['separator']+=1
            if larger_clique(A,p):
                stats['larger clique']+=1
            else:exceptional.add(frozenset(A))
        else:
            stats['weight']+=1
    orbits=[]
    while exceptional:
        sample=min(exceptional,key=sorted)
        normalized=affine_orbit(sample,p)
        orbits.append((len(normalized),sorted(sample)))
        exceptional-=normalized
    print('exceptional normalized orbit sizes and representatives',orbits)
    print('prime',p,'histogram',stats,flush=True)
    return stats,first
if __name__=='__main__':
    for p in (5,7):check(p)
```

```text
exceptional normalized orbit sizes and representatives []
prime 5 histogram Counter({'weight': 22})
exceptional normalized orbit sizes and representatives [(54, [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (6, 1)])]
prime 7 histogram Counter({'weight': 15126, 'separator': 54})
```

</details>

[有限計算で支持された予想] **二元で異なる入力を混ぜる。** 四桁で零と単位ベクトルの五択にはさらに零の一桁を加えると $\dim W$ の上限は一件につき実質 $7/5$、五桁の六択は2。件数3〜5で五択の個数を全て変え、予測を超える最初の整数次元で、非零ベクトルのうち全ての位置で重み2以下のままの個数を下げた。全15構成それぞれで20回ずつ、各24,000回の変更を試した。最少1または3個まで下がり、零は得なかった。零なら射影を合わせた写像は自動的に単射である。探索対象にはその単射性も各位置の階数も課していない。

<details>
<summary>五択と六択、各件の各ビットの線形形式を変えて禁止差に入る非零語を減らす</summary>

```python
"""Linear binary code search for products of Hamming balls of radius 1.
For a 4-bit ball add a fifth constant bit to the alphabet. Projecting
away the extra code coordinates reduces the effective target by one
per such factor. A witness in the reduced dimension extends by free bits.
"""
from random import Random
from math import exp
from fractions import Fraction
from itertools import combinations

from functools import lru_cache

@lru_cache(None)
def functionals(r):
    masks=[0]
    n=1<<r
    for j in range(r):
        m=sum(1<<i for i in range(n) if i>>j&1)
        masks+=[x^m for x in masks]
    return masks

def majority(row):
    # bit positions of words seeing at least three true coordinates
    one=two=three=0
    for x in row:
        three|=x&two
        two|=x&one
        one|=x
    return three

def energy(r,rows):
    return sum(all(sum((u&x).bit_count()%2 for x in row)<3 for row in rows) for u in range(1,1<<r))

def solve(blocks,r,seed,trials,steps):
    M=functionals(r)
    n=1<<r
    universe=(1<<n)-2
    rand=Random(seed)
    randrange=rand.randrange
    best=n
    witness=None
    for trial in range(trials):
        if witness and trial%4==1:
            rows=[[x if rand.random()<.7 else randrange(1,n) for x in row] for row in witness]
        else:
            rows=[rand.sample(range(1,n),d) for d in blocks]
        covers=[majority([M[x] for x in row]) for row in rows]
        inv=universe
        for cover in covers:inv&=~cover
        score=inv.bit_count()
        temp=max(1.5,n/(1<<len(rows))*0.12)
        factor=exp(-5.5/steps)
        for _ in range(steps):
            temp*=factor
            j=randrange(len(rows))
            row=rows[j]
            k=randrange(len(row))
            old=row[k]
            row[k]=randrange(n)
            c=majority([M[x] for x in row])
            miss=universe&~c
            for i,mask in enumerate(covers):
                if i!=j:miss&=~mask
            cost=miss.bit_count()
            if cost>score and rand.random()>exp((score-cost)/temp):
                row[k]=old
            else:
                covers[j]=c
                score=cost
                if cost<best:
                    witness=[row.copy() for row in rows]
                    best=cost
                    if best==0:
                        assert energy(r,witness)==0
                        return best,witness
    assert energy(r,witness)==best
    return best,witness

def main(trials,steps):

    for n in range(3,6):
        for a in range(n+1):
            b=n-a
            r=(7*a+10*b)//5+1
            if 5**a*6**b>1<<(4*a+5*b-r):continue
            blocks=[4]*a+[5]*b
            score,rows=solve(blocks,r,20138+7*a+31*b,trials,steps)
            print('blocks',blocks,'r',r,'min',score,flush=True)
            if score==0:print('counterexample',rows,flush=True)
main(20,24000)
```

```text
blocks [5, 5, 5] r 7 min 1
blocks [4, 5, 5] r 6 min 1
blocks [4, 4, 5] r 5 min 1
blocks [4, 4, 4] r 5 min 1
blocks [5, 5, 5, 5] r 9 min 1
blocks [4, 5, 5, 5] r 8 min 1
blocks [4, 4, 5, 5] r 7 min 1
blocks [4, 4, 4, 5] r 7 min 1
blocks [4, 4, 4, 4] r 6 min 1
blocks [5, 5, 5, 5, 5] r 11 min 1
blocks [4, 5, 5, 5, 5] r 10 min 1
blocks [4, 4, 5, 5, 5] r 9 min 1
blocks [4, 4, 4, 5, 5] r 9 min 3
blocks [4, 4, 4, 4, 5] r 8 min 1
blocks [4, 4, 4, 4, 4] r 8 min 3
```

</details>

[有限計算で支持された予想] **二元で部分空間以外も動かす。** 三集合で次の六つの大きさを選ぶ理由は下で示す。各回、三集合から一つを選び一点を交換した。ある非零差を与える非順序対数を三集合で掛け、全差で足した値を下げる。比較のため、予測を破らない $(20,20,20)$ で共通差を本当に零のみにできる構成も作った。小さい四次元で五点ずつを取り、差の補集合が零以外を三分割するようにする。追加の三軸のうち各集合で別々の一軸を零にし、他の二軸を自由にすればよい。この場合さえ探索だけでは共通の非零差が一つ残った。そこで七次元の全数検査を別に行った。

<details>
<summary>三集合の大きさ、解がある配置、各20回・一回20,000手の集合の交換</summary>

```python
"""Deterministic multistart attack on the common-group binary 3-block problem."""
from random import Random
from math import exp

from fractions import Fraction

def normalized_sizes():
    sizes=[]
    for a in range(17,25):
        for b in range(a,25):
            for c in range(b,25):
                if sum(max(2,Fraction(48,x)) for x in (a,b,c))<7 and b*c<=512:
                    if not any(x<=a and y<=b and z<=c for x,y,z in sizes):
                        sizes.append((a,b,c))
    return sizes

def differences(A):
    r=[0]*128
    for i,x in enumerate(A):
        for y in A[:i]: r[x^y]+=1
    return r

def check(A):
    R=[differences(a) for a in A]
    assert all(len(set(a))==len(a) for a in A)
    return sum(x*y*z for x,y,z in zip(*R)),sum(bool(x*y*z) for x,y,z in zip(*R))

def anneal(sizes,seed,restarts,steps):
    rng=Random(seed)
    rand=rng.randrange
    opt=100000000
    best=None
    overlap=128
    for restart in range(restarts):
        A=[]
        for m in sizes:
            if restart%4==0:
                A.append(rng.sample(range(128),m))
            elif restart%4==1 and best is not None:
                block=best[len(A)]
                A.append(rng.sample(block,m-3)+rng.sample(list(set(range(128))-set(block)),3))
            else:
                span=[0]
                for j in range(7):
                    v=rand(1,128)
                    while v in span:v=rand(1,128)
                    span+=[x^v for x in span]
                pool=[span[x+32*y] for x in [0,1,2,4,8,16] for y in range(4)] if restart%4==2 else span[:32]
                A.append(rng.sample(pool,m))
        R=[differences(a) for a in A]
        energy,common=check(A)
        T=10
        decay=exp(-5.5/steps)
        for i in range(steps):
            T*=decay
            j=rand(3)
            a=A[j];r=R[j];s=R[j-1];t=R[j-2]
            l=rand(len(a));old=a[l];new=rand(128)
            if new in a:continue
            change=0
            for x in a:
                if x==old:continue
                u=x^old;v=x^new
                change+=s[v]*t[v]-s[u]*t[u]
            if change>0 and rng.random()>exp(-change/T):continue
            for x in a:
                if x==old:continue
                r[x^old]-=1
                r[x^new]+=1
            a[l]=new
            energy+=change
            if energy<opt:
                opt=energy
                best=[v.copy() for v in A]
                assert check(best)[0]==opt
                if opt==0:return opt,0,best
            if energy<45 or i%100==0:
                overlap=min(overlap,sum(bool(x*y*z) for x,y,z in zip(*R)))
        assert check(A)[0]==energy
    return opt,overlap,best

from itertools import combinations
def sharp():
    # Three projective 5-circuits partition F2^4 minus 0.
    D=set(range(1,16))
    S={0,1,2,4,8}
    C0=D-{x^y for x in S for y in S}
    Cs=[C0]
    As=[S]
    cover={}
    for a,b,c,d in combinations(range(1,16),4):
        T={0,a,b,c,d}
        C=D-{x^y for x in T for y in T}
        if len(C)==5 and not C&C0:cover[frozenset(C)]=T
    for C,T in cover.items():
        other=frozenset(D-C-C0)
        if other in cover:
            As.extend([T,cover[other]])
            break
    assert len(As)==3
    B=[{x+16*z for x in T for z in range(8) if not z>>i&1} for i,T in enumerate(As)]
    assert [len(b) for b in B]==[20,20,20]
    assert set.intersection(*({x^y for x in b for y in b} for b in B))=={0}
    print('nearby packing',As,'bound',3*Fraction(48,20),'rank',7)


sharp()
for i,sizes in enumerate(normalized_sizes()+[(20,20,21),(20,20,20),(19,20,20),(18,18,18)]):
    score,overlap,witness=anneal(sizes,17391+i,20,20000)
    print(sizes,'minimum energy',score,'least observed overlap',overlap)
    if score==0:print('witness',witness)
```

```text
nearby packing [{0, 1, 2, 4, 8}, {0, 6, 7, 8, 13}, {0, 4, 7, 9, 11}] bound 36/5 rank 7
(18, 21, 24) minimum energy 72 least observed overlap 1
(18, 22, 23) minimum energy 76 least observed overlap 1
(19, 20, 24) minimum energy 96 least observed overlap 1
(19, 21, 22) minimum energy 81 least observed overlap 1
(20, 20, 22) minimum energy 96 least observed overlap 1
(20, 21, 21) minimum energy 98 least observed overlap 1
(20, 20, 21) minimum energy 80 least observed overlap 1
(20, 20, 20) minimum energy 60 least observed overlap 1
(19, 20, 20) minimum energy 44 least observed overlap 1
(18, 18, 18) minimum energy 7 least observed overlap 1
```

</details>

<a id="three9"></a>
### 26.3　二元の三件は任意の集合で検査できる

[有限計算で支持された予想] **結論と範囲。** 二元では $b=3$ でも次元・形の制限なしに (41) が成り立つ。以下の有限検査には、相対配置を乱択で済ませた部分はない。(42) に戻すと射影の階数が小さい場合も含む。二件での直接和の証明と違い、対ごとの共通差がいくらあってもよいのが難点である。

[紙上証明済み・査読通過] **六組までの絞り込み。** $k=7,8$ に限ればよい。サイズを $m_1\le m_2\le m_3$、各費用を $f_i=\max(2,3\cdot2^{k-3}/m_i)$ とする。$m_i>2^{k-3}$ なら、他の二集合のどんな平行移動の交わりも四点以下である。交わりの差は両方の差だから、五点あれば §26.1 の二元の証明に反する。従って平行移動を平均して $m_jm_l\le4\cdot 2^k$。$k=8$ で $m_2\le32$ なら最初の二項だけで6。超えれば $m_1m_3\le1024$ なので $f_1 f_2\ge f_1 f_3\ge9$、三項で $2\sqrt{18}$ 以上。いずれも反例ではない。

[紙上証明済み・査読通過] $k=7$ なら $m_1\ge17$ が必要。各集合は24点にまで切り下げてよい。$m_2m_3\le512$ と $\sum f_i<7$ における成分ごとの極小は
$$
 (18,21,24),\ (18,22,23),\ (19,20,24),\
 (19,21,22),\ (20,20,22),\ (20,21,21).
$$
最初の二組で、後二集合を奇数 $a$ 点の $A$ と偶数 $b'$ 点の $B$ に分ける。$4-\mathbf1_A*\mathbf1_B$ は非負だから、非自明指標で $|\widehat A\widehat B|\le512-ab'$。$u=\sum_{y\in B}y$ とする。

- $(21,24)$ なら積は絶対値8以下。$A$ を和が零になるよう平行移動すれば $\widehat A\equiv1\bmod4$。$u^\perp$ 上で $\widehat B\equiv0\bmod4$ である。従ってそこでは自明指標以外で $(\widehat A-1)\widehat B=0$。$(\mathbf1_A-\mathbf1_{\{0\}})*\mathbf1_B$ を $\langle u\rangle$ で割って押し出すと定数となるが、総和480は64の倍数でない。
- $(23,22)$ なら積は絶対値6以下。今度は $u^\perp$ 上で $\widehat B\equiv2\bmod4$ だから、そこでの非自明指標で $|\widehat A|\le3$。ここに含まれる任意の六次元の指標部分空間で $\widehat A^2$ を足すと高々 $23^2+63\cdot9=1096$。直交関係を用いると、対角の項だけで $64\cdot23=1472$ あり矛盾する。

[有限計算で支持された予想] **超平面上の三角形。** 零を含まない集合が $x,y,x+y$ を含まないとき和自由という。$D_X=X-X$ とし、ある線形超平面 $H$ で $H\setminus D_X$ が和自由となるとき、$X$ に使える超平面があると呼ぶ。次の小さい計算を使う。

1. 六次元でそのような超平面を持たない十点以上の集合は、アフィン変換を除いて
   $A_0=\{0,1,2,4,5,6,32,40,48,56\}$ のみ。さらに $D_{A_0}\cap D_Y$ の非零部が和自由となる十一点の $Y$ はない。
2. 七次元でそのような超平面を持たない集合は、19、20、21点でそれぞれ28、4、0軌道である。

[有限計算で支持された予想] **検査法。** 超平面が使える性質は点を加えても保たれる。どちらのサイズでも全アフィン階数に限れる。超平面に収まれば密度がその中で $1/4$ を超え、差を非零点で避ける二次元空間はあり得ない。アフィン基底から一点ずつ足し、全超平面について、差に触れない非零三点の有無を調べる。重複は、アフィン基底を移す像を選んで実際に集合の一致が確認できたときだけ除いた。$A_0$ に対する十一点の検査では、整数表示を $x+8v+32z$ とし、$x$ は三ビット、$v$ は二ビット。各 $(v,z)$ に三点あれば $D_{A_0}$ に含まれる三角形ができる。$z=0$ に六点以上集まるよう移し、四列を点数順に並べ、一番多い列の一点を原点にできる。二ビットの四値の任意の置換はアフィン変換で、$D_{A_0}$ はその線形部分で保たれる。そこから一つずつ点を加えるたびに共通差の三角形を検出する。

[有限計算で支持された予想] **二組までの絞り込み。** 次の議論は上記1の六次元での有限検査を前提にする。三集合のうち一つが使える超平面 $H$ を持つとする。残り二つの大きさがそれぞれ19以上なら、どちらも $H$ の各剰余類に十点以下である。実際、一方の大きい切片 $X$ は十点以上。他方の切片 $Y$ も含め、平行移動して $H$ 内の集合とみなす。$D_X\cap D_Y$ を作ると非零部は和自由である。$X$ が $H$ の中で使える五次元 $U$ を持てば、$Y$ に $U$ の同じ剰余類内で六点あると、その全ての対の差を $U\setminus D_X$ と $D_X\cap D_Y$ に二色分けできる。六点の完全グラフの二色塗りには単色三角形があり（ある頂点から同色の三辺を取る）、どちらも和自由なので矛盾する。よって $Y$ は十点以下。$X$ に使える五次元がなければ、有限検査で $X$ は $A_0$ とアフィン同型であり、共通差の非零部が和自由になる十一点の相手は存在しない。従ってこの場合も $Y$ は十点以下。二つを入れ替えても同様である。

[有限計算で支持された予想] 残った四組では第三集合は21点以上。よって最初の二つに使える超平面はない。七次元の計算によりこれらは20点以下。残るのは $(19,20,24),(20,20,22)$。今度は第三集合に使える $H$ を取る。最初の二つは $H$ で $10+9$ または $10+10$ に分かれ、両者の差の共通部分は $H$ 内で零を除き和自由でなければならない。

[有限計算で支持された予想] **二つの相対配置を取り尽くす。** 各集合の差を $H$ 内の $R$ と、外側の $O$ に分け、両方とも六ビットの部分集合として書く。外側の原点は自由に移せる。$R$ に四次元が含まれる場合は除いてよい。相手の集合は八つの剰余類のどれかに三点以上あり、共通差が $H$ 内で三角形を持つからである。

- `gettypes` は線形同型の $R$ をまとめ、その同型で移る $O$ を全て残す。$R$ を保つ同型で動いた全ての $O$ も含める。二十点側の $R$ は5種、十九点側は51種。`isos` は基底の像を独立になるよう加え、それまでに張った部分で所属が一致するかを常に調べる。
- 二十点側を固定する。`stack` は他方の $R$ の基底の像を一軸ずつ選ぶ。既に選んだ像を固定し、固定側の集合を保つ変換で移るものは一つだけ残せる。最初に最も多くの点がある四次元を張り、その次に五次元、六次元と進める。共通差の非零部が和自由でなくなれば捨てる。一次元増したときの新しい三角形は必ず二点が新しい半分に、一点が元の半分にある。この検査が `ok` である。
- 内側の配置が同じときも、外側の組合せを全て試し、片側を64通り平行移動してから交わりを取る。得られた外側の交わり自体の平行移動は七次元の基底の取り替えにすぎない。こうして共通差 $E'$ を得たら、二点の差が $E'$ に属さないときにだけ辺を引く。第三集合を平行移動して原点を入れ、必要な点数の完全部分グラフを全探索する。`solve` は候補点を独立集合に分け、その個数で残りの点数を上から押さえる。22点を排除済みなら同じ $E'$ で24点を再検査する必要はない。

[有限計算で支持された予想] **結果。** 配置をまとめた後の探索36,934回に該当する第三集合はなかった。20点三組の対照例では同じ探索が成功する。上の二つの小計算も含めて再現には数分以上かかる。

<details>
<summary>二元三件の全検査。六次元の例外、七次元の軌道、超平面での相対配置、最後の集合の全探索</summary>

```python
# Common differences of three binary sets. Standard library only.
# Integer sets use one bit per vector, including zero unless noted.
# A full run takes several minutes or more. Python 3.10+.
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from multiprocessing import get_context, get_all_start_methods

def normalized_sizes():
    sizes=[]
    for a in range(17,25):
        for b in range(a,25):
            for c in range(b,25):
                if sum(max(2,Fraction(48,x)) for x in (a,b,c))<7 and b*c<=512:
                    if not any(x<=a and y<=b and z<=c for x,y,z in sizes):
                        sizes.append((a,b,c))
    return sizes

def bits(mask):
    while mask:
        x=mask&-mask
        yield x.bit_length()-1
        mask^=x

def packed(items):
    return sum(1<<i for i in items)

def spans(d,k):
    """Enumerate all k-dimensional linear subspaces via RREF."""
    for pivots in combinations(range(d), k):
        free=[(i,j) for i,p in enumerate(pivots) for j in range(p+1,d) if j not in pivots]
        for a in range(1<<len(free)):
            basis=[1<<p for p in pivots]
            for z in bits(a):
                i,j=free[z]
                basis[i]|=1<<j
            U=[0]
            for v in basis: U += [x^v for x in U]
            yield packed(U)

class Search:
    def __init__(self,d):
        self.d=d
        self.q=q=1<<d
        self.init=[0]+[1<<i for i in range(d)]
        self.planes=planes=[U-1 for U in spans(d,2)]
        self.H=H=list(spans(d,d-1))
        self.hits=[packed(i for i,u in enumerate(planes) if u&h==u) for h in H]
        self.P=[packed(i for i,u in enumerate(planes) if u>>x&1) for x in range(q)]
        self.all=(1<<len(planes))-1
        self.occ=[packed(i for i,h in enumerate(H) if h>>x&1) for x in range(q)]
        self.Hbits=[1<<i for i in range(len(H))]
        self.isotests=0

    def signature(self,A):
        # A match does NOT establish equivalence; this only organizes the search.
        r=[0]*self.q
        for i,x in enumerate(A):
            for y in A[:i]: r[x^y]+=1
        S=packed(A)
        n=len(A)
        by_size=[0]*(n+1)
        for h,b in zip(self.H,self.Hbits):
            k=(S&h).bit_count()
            by_size[k]|=b
        levels=[(z,by_size[n-i]) for i,z in enumerate(by_size) if z or by_size[n-i]]
        sig=[tuple((z&self.occ[x]).bit_count()+(w&~self.occ[x]).bit_count() for z,w in levels) for x in A]
        return tuple(sorted(sig)),sig,r

    def equiv(self,A,sig,r,B,big,t):
        # Compare ordered affine frames. Every old point lies in the final span.
        self.isotests+=1
        q=self.q
        AS=[0]*q
        BS=[0]*q
        for x in A:AS[x]=1
        for y in B:BS[y]=1
        options=[[B[j] for j,s in enumerate(big) if s==sig[i]] for i in range(len(A))]
        order=[]
        used={0}
        for i in sorted(range(len(A)),key=lambda i:len(options[i])):
            u=A[i]^q
            if u not in used:
                order.append(i)
                used|={v^u for v in used}
                if len(order)==self.d+1:break
        frame=[A[i] for i in order]
        choices=[options[i] for i in order]
        m=self.d+1
        # Homogeneous rows represented by a point x plus parity bit q.
        src=[0]
        for a in frame:src += [x^a^q for x in src]
        # On even sums use difference multiplicity, on odd sums membership.
        colorA=r+AS
        colorB=t+BS
        colors=[colorA[x] for x in src]
        def search(k,span):
            if k==m:return True
            width=1<<k
            for y in choices[k]:
                z=y^q
                if z in span:continue
                for j,v in enumerate(span):
                    if colorB[v^z]!=colors[width+j]:break
                else:
                    if search(k+1,span+[x^z for x in span]):return True
            return False
        return search(0,[0])

    def initial(self):
        A=self.init
        D={x^y for x in A for y in A}
        planes=self.all
        for v in D:planes&=~self.P[v]
        return (A,planes)

    def next_level(self,previous):
        reps=defaultdict(list)
        attempted=admissible=0
        for A,old in previous:
            for x in range(1,self.q):
                if x in A:continue
                attempted+=1
                planes=old
                for v in A:planes&=~self.P[x^v]
                if not all(planes&mask for mask in self.hits):continue
                admissible+=1
                B=A+[x]
                key,sig,r=self.signature(B)
                candidates=reps[key]
                for C,other,t,_ in candidates:
                    if self.equiv(B,sig,r,C,other,t):break
                else:
                    candidates.append((B,sig,r,planes))
        result=[(A,planes) for bucket in reps.values() for A,sig,r,planes in bucket]
        return result,attempted,admissible,len(reps)

    def run(self,cap):
        reps=[self.initial()]
        for m in range(self.d+2,cap+1):
            self.isotests=0
            reps,tried,admissible,keys=self.next_level(reps)
            print('rank, size, orbits',self.d,m,len(reps),flush=True)
            if not reps:break
        return reps

A=[0,1,2,4,5,6,32,40,48,56]

def find(target=11):
    D=packed({x^y for x in A for y in A})-1
    pointed=[[1<<(x^y) for y in range(64)] for x in range(64)]
    def add(S,T,B,x):
        m=pointed[x]
        new=0
        for y in S:new|=m[y]
        new&=D
        if new&B:return None
        extra=new&~T
        total=T|new
        b=B
        for z in bits(extra):
            row=pointed[z]
            for w in bits(total):b|=row[w]
            if b&total:return None
        return total,b
    def extend(S,T,B,pool,left):
        if not left:
            return S
        choices=[]
        for i,x in enumerate(pool):
            state=add(S,T,B,x)
            if state:choices.append((x,state))
            if len(choices)+len(pool)-1-i<left:return None
        for i,(x,(tt,bb)) in enumerate(choices):
            if len(choices)-i<left:break
            Z=extend(S+[x],tt,bb,[y for y,_ in choices[i+1:]],left-1)
            if Z:return Z
    def normal(S,T,B,col,sizes):
        if col==4:
            return extend(S,T,B,list(range(32,64)),target-len(S))
        for pts in combinations(range(col*8,col*8+8),sizes[col]):
            if col==0 and pts[0]!=0:continue
            s=S
            t=T
            b=B
            for x in pts:
                state=add(s,t,b,x)
                if not state:break
                t,b=state
                s=s+[x]
            else:
                result=normal(s,t,b,col+1,sizes)
                if result:return result
    for sizes in [(2,2,2,2),(2,2,2,1),(2,2,2,0),(2,2,1,1)]:
        z=normal([],0,0,0,sizes)
        if z:return z


def sizes_and_reps():
    sizes=normalized_sizes()
    assert sizes==[(18,21,24),(18,22,23),(19,20,24),(19,21,22),(20,20,22),(20,21,21)]
    for row in sizes[:2]:
        a,b=sorted(row[1:],key=lambda v:v%2,reverse=True)
        eps=1 if a%4==1 else -1
        assert a%2 and b%2==0 and 512-a*b<=8
        if b%4==0:assert (a-eps)*b%64
        else:assert a*a+63*((512-a*b)//2)**2<64*a
    small=Search(6)
    reps=small.run(10)
    assert len(reps)==1 and not small.next_level(reps)[0]
    X,_=reps[0]
    _,sa,ra=small.signature(A)
    _,sx,rx=small.signature(X)
    assert small.equiv(A,sa,ra,X,sx,rx)
    assert find() is None
    print('rank 6 exceptional set: no 11-point partner',flush=True)
    big=Search(7)
    r=big.run(19)
    s=big.next_level(r)[0]
    assert (len(r),len(s),len(big.next_level(s)[0]))==(28,4,0)
    print('rank 7 sizes 19,20,21: 28,4,0',flush=True)
    return [a for a,t in r+s]


# Hyperplanes and their linear coordinates. First 64 bits are the
# intersection with the hyperplane, next 64 bits the opposite half.
Hs=[packed(x for x in range(128) if not (x&v).bit_count()%2) for v in range(128)]
def addall(L):
 M=[0]
 for v in L:M+=[x^v for x in M]
 return M
def convert(i,z):
 b=z&-z
 f=addall([x^(b if z&x else 0) for x in [1<<i for i in range(7)] if x!=b]+[b])
 return packed(j for j,v in enumerate(f) if D[i]>>v&1)
H6=list(spans(6,5))
P6=[t-1 for t in spans(6,2)]
@lru_cache(None)
def key(d):
 d=d&((1<<64)-1)
 return d.bit_count(),tuple(sorted((d&h).bit_count() for h in H6)),tuple(sorted(sum(bool(d&(1<<(x^u))) for x in bits(d)) for u in range(64)))
def show(i):
 n=len(REPS[i])
 J=[z for z in range(1,128) if (S[i]&Hs[z]).bit_count() in (n-10,10)]
 return [convert(i,z) for z in J]
def groups(d):return list({key(x):x for x in d}.values())

L=(1<<64)-1
N=list(spans(6,4))
def keys(S):
    return [(S>>x&1,sum(S>>(x^y)&1 for y in bits(S))) for x in range(64)]
def isos(A,B):
    a,b=keys(A),keys(B)
    if sorted(a)!=sorted(b):return
    to=[list(x for x in range(1,64) if b[x]==key) for key in a]
    src=[0];ch=[]
    for i in sorted(range(1,64),key=lambda i:len(to[i])):
        if i not in src:
            ch.append(to[i])
            src += [x^i for x in src]
    inv=[src.index(i) for i in range(64)]
    want=[a[i] for i in src]
    def expand(m,T):
        if m==6:
            yield bytes(T[j] for j in inv)
            return
        for i in ch[m]:
            if i not in T and all(b[x^i]==want[(1<<m)+j] for j,x in enumerate(T)):
                yield from expand(m+1,T+[x^i for x in T])
    yield from expand(0,[0])

def solve(E,n):
    U=(1<<128)-1
    D=list(bits(E))
    adj=[U^packed(x^y for y in D) for x in range(128)]
    nodes=0
    def expand(mask,k):
        nonlocal nodes
        nodes+=1
        if k==0:return []
        if mask.bit_count()<k:return None
        rest=mask
        order=[]
        t=0
        while rest:
            t+=1
            col=rest
            while col:
                j=(col&-col).bit_length()-1
                if t>=k:
                    order.append(j)
                rest^=1<<j
                col &= ~adj[j]
                col ^=1<<j
        while order:
            j=order.pop()
            r=expand(mask&adj[j],k-1)
            if r is not None:return [j]+r
            mask^=1<<j
        return None
    result=expand(adj[0],n-1)
    return nodes,result

def norm(A):
    # Place all the one or two holes in a densest 4-space first.
    U=max(N,key=lambda U:(A&U).bit_count())
    basis=list(bits(U&~A))
    assert len(basis) in (1,2)
    for i in bits(U):
        if i not in addall(basis):basis.append(i)
    z=addall(basis)
    basis.append(max((v for v in range(64) if v not in z),key=lambda v:sum(A>>(v^u)&1 for u in z)))
    basis.append(next(i for i in range(64) if i not in addall(basis)))
    cod=addall(basis)
    mask=packed(i for i,v in enumerate(cod) if A>>v&1)
    return mask,cod
def reps(G,T):
    avail={x for x in range(64) if x not in T}
    while avail:
        x=min(avail)
        if G:avail-={g[x] for g in G}
        else:avail.remove(x)
        yield x,[g for g in G if g[x]==x]
def prefix(G,T=(0,),n=4):
    if not n:
        yield T,G
        return
    for v,H in reps(G,T):
        yield from prefix(H,T+tuple(x^v for x in T),n-1)
def sf(w):
    if w.bit_count()>8:return False
    for i in bits(w):
        for j in bits(w&((1<<i)-1)):
            if w>>(i^j)&1:return False
    return True
def ok(x,w):
    for i in bits(w):
        for j in bits(w&((1<<i)-1)):
            if x>>(i^j)&1:return False
    return True
def hits(B,T,v=0):
    return packed(j for j,x in enumerate(T) if B>>(x^v)&1)
def stack(AA,B):
    G=list(isos(B,B))
    grp={}
    for i,(A,F) in enumerate(AA):
        grp.setdefault(A&65534,{}).setdefault((A>>16)&65535,[]).append((A>>32,F,i))
    for T,R in prefix(G):
        M=hits(B,T)
        for D,options in grp.items():
            X=D&M
            if not sf(X):continue
            for v,H in reps(R,T):
                L=hits(B,T,v)
                U=T+tuple(x^v for x in T)
                final=None
                for A,arr in options.items():
                    Y=A&L
                    if not ok(X,Y):continue
                    Z=X|(Y<<16)
                    if final is None:
                        final=[(hits(B,U,w),U+tuple(x^w for x in U)) for w,_ in reps(H,U)]
                    for V,F,i in arr:
                        for J,S in final:
                            if ok(Z,J&V):
                                yield i,Z|((J&V)<<32),bytes(S[F.index(x)] for x in range(64))

flip=[];z=1
while z<64:
    flip.append((z,packed(x for x in range(64) if x&z)))
    z*=2
def move(X,g):
    return packed(g[i] for i in bits(X))
def shifts(X):
    Z=[X]
    for v,d in flip:
        Z+=[((x&d)>>v)|((x&~d)<<v) for x in Z]
    return set(Z)
def gettypes(indices,db=None):
    if db is None:db={}
    ss={}
    for i in indices:
        for a in show(i):ss.setdefault(a&L,set()).add(min(shifts(a>>64)))
    out={}
    for A,Os in ss.items():
        if max((A&v).bit_count() for v in N)==16:continue
        M=db.setdefault(key(A),[])
        for B in M:
            if (q:=next(isos(A,B),None)) is not None:break
        else:
            M.append(A);B=A;q=bytes(range(64))
        t=out.setdefault(B,set())
        t.update(min(shifts(move(O,q))) for O in Os)
    for A,t in out.items():
        G=list(isos(A,A))
        kept=set()
        for O in t:
            if O not in kept:kept.update(min(shifts(move(O,g))) for g in G)
        out[A]=sorted(kept)
    return out
def targets():
    db={};B=gettypes(range(28,32),db)
    AA=gettypes(range(28),db)
    return B,AA
def shape(A,B):
    s=[]
    for i,P in enumerate(A):
        s.append(norm(P))
    G=list(isos(B,B));maps=set()
    for i,E,T in stack(s,B):
        V=list(A)[i]
        S=move(V,T)
        assert S&B==(move(move(E,s[i][1]),T)|1) and sfcheck((S&B)-1)
        if S in maps: continue
        maps.update(move(S,g) for g in G)
        yield V,S,T
def sfcheck(E):
    return all(not (E>>(x^y)&1) for x in bits(E) for y in bits(E))


def check(j):
    B=list(b)[j]
    seen=set()
    count=[0,0]
    for idx,(A,n) in enumerate(((b,22),(aa,24))):
        for V,T,f in shape(A,B):
            for O in A[V]:
                r=shifts(move(O,f))
                for P in b[B]:
                    for U in {min(shifts(P&x)) for x in r}:
                        E=(T&B)|(U<<64)
                        if E in seen:continue
                        seen.add(E)
                        count[idx]+=1
                        _,z=solve(E,n)
                        assert z is None,(j,n,E,z)
    return count

if __name__=='__main__':
    REPS=sizes_and_reps()
    S=[packed(a) for a in REPS]
    D=[packed({x^y for x in a for y in a}) for a in REPS]
    b,aa=targets()
    print('slice types',len(b),len(aa),flush=True)
    # The formula allows a near miss of three sets of size 20.
    # Check that the clique solver can see a real packing.
    near=[[x+16*z for x in T for z in range(8) if not z>>i&1]
          for i,T in enumerate([[0,1,2,4,8],[0,6,7,8,13],[0,4,7,9,11]])]
    e1,e2,e3=[packed({x^y for x in t for y in t}) for t in near]
    assert e1&e2&e3==1 and solve(e1&e2,20)[1] is not None
    cases=range(len(b))
    if 'fork' in get_all_start_methods():
        with get_context('fork').Pool(3) as pool:
            rows=pool.map(check,cases,chunksize=1)
    else:
        rows=list(map(check,cases))
    print('exact searches for 22 and 24 points',rows)
    print('total',sum(map(sum,rows)),'solutions',0)
```

```text
rank, size, orbits 6 8 2
rank, size, orbits 6 9 2
rank, size, orbits 6 10 1
rank 6 exceptional set: no 11-point partner
rank, size, orbits 7 9 3
rank, size, orbits 7 10 9
rank, size, orbits 7 11 24
rank, size, orbits 7 12 78
rank, size, orbits 7 13 211
rank, size, orbits 7 14 581
rank, size, orbits 7 15 1296
rank, size, orbits 7 16 2146
rank, size, orbits 7 17 1534
rank, size, orbits 7 18 395
rank, size, orbits 7 19 28
rank 7 sizes 19,20,21: 28,4,0
slice types 5 51
exact searches for 22 and 24 points [[1348, 6313], [2003, 19796], [1097, 2641], [718, 2096], [264, 658]]
total 36934 solutions 0
```

</details>

### 26.4　五元の四択八件では一桁の損失を指標で捉える

[紙上証明済み・査読通過] 一件を $\mathbb F_5^3$ の四点 $A$ とする。どのような四点でも $q_5(125/4)=2$。八件を七桁に送ると $4^8=65536<78125=5^7$。しかし八桁は必要である。特に $A$ が四面体のとき、差の集合はどの一次元空間も含まず、原点を選ぶ多項式の次数も2にしかならない（原点からの三軸に対し Gram 行列を $(I+\mathbf1\mathbf1^\top)/2$ とする）。この場合にも P を別の方法で確かめられる。

[紙上証明済み・査読通過] 四つの五乗根の和の絶対値の二乗は $1/7$ 以上である。実際、重複を許す70通りで最小は $(7-3\sqrt5)/2$。従って
$$
    h_A=\tfrac7{27}\left(\mathbf1_A*\mathbf1_{-A}-\tfrac17\mathbf1_{\{0\}}\right)
$$
は Fourier 変換が非負、台が $A-A$ に含まれ、原点で1、総和 $37/9$。各件でこの関数を作り、積を $W$ 上で足すと1である。指標展開の定数項だけ残しても $|W|(37/9)^8/5^{24}$。よって $|W|<5^{17}$、すなわち $\dim W\le16$。四面体なら三本の基底を $1,2,3$ に送って等号を達成する。これは一件ずつで一致した結果を単純に八倍してよいと仮定した計算ではない。九件へ増やすと同じ不等式だけでは決まらない。

<details>
<summary>五乗根の全組合せでの値と整数での八件の比較</summary>

```python
from itertools import combinations_with_replacement,combinations
# A sum of four fifth roots has squared magnitude
# (a+b sqrt(5))/2. Count each pair once, by its distance.
types=set()
for row in combinations_with_replacement(range(5),4):
    d=[min(j-i,5+i-j) for i,j in combinations(row,2)]
    u,v,w=map(d.count,(0,1,2))
    a=8+4*u-v-w
    b=v-w
    types.add((a,b))
    # (a + b sqrt(5))/2 >= 1/7. Signs of both conjugates.
    assert 7*a-2>0 and (7*a-2)**2>=5*(7*b)**2
assert 4**8<5**7 and 37**8>9**8*5**7
print('squared absolute values as (a+b sqrt(5))/2',sorted(types))
print('volume vs refined test',4**8,5**7,37**8-9**8*5**7)
```

```text
squared absolute values as (a+b sqrt(5))/2 [(2, 0), (7, -3), (7, -1), (7, 1), (7, 3), (12, -4), (12, 4), (17, -3), (17, 3), (32, 0)]
volume vs refined test 65536 78125 149454375796
```

</details>

<a id="walls9"></a>
## 27　なぜ二件の証明をそのまま繰り返せないか

### 27.1　相手を取り替えると非線形な集合の大きさが再び現れる

[紙上証明済み・査読通過] **第一の証明の試み。** (42) の最後の件を除く。残りの差を避ける部分空間の最大サイズ $L$ を帰納法で抑え、最後の件を追加したときの倍率を平行移動で評価したい。ここで §22 の $M,L$ を使う。どの相手をつないでも使える倍率には次の正確な式がある。$A\subset V,\ B\subset Y$ は非空、空間は同じ素体上とする。
$$
   \max_{Y,B}\frac{|B|}{|Y|}\,L(A\times B)
   =\max_{Y,B}\rho(B)\frac{L(A\times B)}{L(B)}=M(A).                  \tag{44}
$$
実際、$A\times B$ の差を避ける空間を、第二成分が $y+B$ に入るよう切る。第一成分は重複なく $A$ の互いに素な平行移動を与えるため高々 $M(A)$ 個。$y$ について平均する。逆に $Y=V$ とし、$B$ を最大の平行移動の中心集合にすれば、対角部分空間がこの値を実現する。

[反証済み no-go] 六択の二件で (44) は20、更新を保つ $L$ は16。三件で96以上と64。したがって、片側の六択だけは一件2として他方は体積の対数に戻す、という補強は偽である。(39) では相手の差をどの線に置くか、(44) では相手の集合をどれだけ詰められるかを問う。いずれでも、指定の二件をつなぐときの値を片側ずつ最適化してしまうのが失敗の原因である。

[紙上証明済み・査読通過] **空きを完全に埋めても倍率の指数は戻らない。** $A^n$ に対して (44) の第二の最大を $\rho(B)=1$ に限っても、その対数と $\log M(A^n)$ との差は $O(\log(n+1))$ に収まる。実際、最大の中心集合 $C$ を $N$ 点とし $k=\lfloor\log_p N\rfloor$。一様な線形写像 $V^n\to\mathbb F_p^k$ で $C$ の像が一致する順序対の期待数は $N+N(N-1)p^{-k}$。従って Cauchy–Schwarz によりある写像の像は少なくとも半分を覆う。未被覆の割合が $a$ なら、被覆集合とその一つの平行移動との和集合で未被覆を $a^2$ 以下にできる（平行移動を平均する）。選んだ方向を全て加えてよい。高々 $O(\log(k+1))$ 方向で未被覆を一点未満にし、それらの張る空間で割ると $C$ はなお全射。この商の各点の原像から一つずつ取った $B$ は $\rho(B)=1$。対角を使うと倍率は $|B|$ 以上である。従って「単独で空きのない相手なら切り離せる」という帰納も指数の差を生む。P は相手の密度を含めて同時に測る。

### 27.2　次数を足す方法と、全反転を使う方法

[反証済み no-go] **第二の証明の試み。** 各 $D_i=A_i-A_i$ に台を持ち原点で1となる多項式を取り、積を $W$ に制限する。積は原点の指示関数である。二元の場合、各変数を一次以下に直すとこの関数の次数は $\dim W$。六択一件で次数2の関数を作れれば (42) の核心が従う。

[反証済み no-go] しかし五桁全てを反転すると、消えるべき点は重み2以下の全点になる。これらの点での評価は次数2以下の全係数を順に決める。従って零多項式しかない。何件まとめても同じで、一枠でも重み2以下なら零だから、残りを固定して係数を読むと各単項式に各枠から三変数以上必要。逆に各枠で固定した三変数の積を掛ければよい。従って $D_6$ を重み2以下の二元五桁の集合とすると
$$
 \min\{\deg f:f(0)=1,\ \operatorname{supp} f\subseteq D_6^b\}=3b.  \tag{45}
$$
これは空間を決める前に禁止差に台を絞る証明の限界であり、全ての多項式による証明を否定してはいない。

[紙上証明済み・査読通過] **第三の試み。** (52) のように全反転の剰余類内で先に長い側を動かしてから次数を数えれば $t\le b+3d$。これで $d\le b/3$ は閉じる。一方 $d>b/3$ では、三件の等号例を切り貼りしただけでも必要な上限より緩い。四件の最後の一桁には指標の非負性が効いた。五件でもこれだけで (51) が出ると仮定せず、次数が大きくなる項の核そのものを検査する。

<a id="leak9"></a>
## 28　設定 B　集約障害と事後分布から漏洩量を決める

[開予想] **いつの何を調べるか。** [n1027 設定4.3a・定理4.3][n27] は、一つの秘密変位が局所では出力を保てても、集約時に持ち上がるとは限らないことを示した。今回は原因の分解能を指定してから、持ち上がらない類がいくつ必要になるかを逆算する。さらに一つの類の中で確率が不均一な場合と、非公開情報を後段へ持ち越せる場合を分ける。以下の対数は基数を省略したときビット単位。

### 28.1　出力を作る実装から、隠せる変位を取り出す

[紙上証明済み・査読通過] 変更の合成が有限可換群 $G$ の加算で表される成分を取る。例えばモジュールの設定フラグの反転や、巡回する世代番号の加算を同時に行う。Atom の実装、版ごとの観測、入力を受理する Law、違反の原因名、観測履歴から返す修復方向はいずれも任意の有限表でよい。以下で群構造を使うのは変更と、その変更に対応して記録を更新する操作である。

1. 後から区別すべき二つの旧状態 $s,t$ を辺で結ぶ。例えば、同じ記録から出発すると、ある二つの許された続きが診断側に同じ入力を与えるのに、正しい原因または指示すべき修復が異なる場合である。各辺について、同じ旧記録なら実際に区別不能になることを要する。全ての辺の差と零の集合を $D$ とする。一般の非線形な変更 $f_c$ でも $f_c(s)=f_{c'}(t)$ で原因 $c,c'$ が違えば、その後の材料が変更後の状態と旧記録だけのとき、この辺がある。
2. 先に方式を決める。内部で共通に使う設定や乱数 $\theta$ ごとに、各 $s\in G$ の有効な旧記録の非空集合 $\mathcal T_\theta(s)$ を取る。記録には、後の診断に使える公開済みの全情報と、内部だけで保持する全情報を入れる。誤りを一件も許さず、どの有効な記録からでも必要な診断ができることを求める。実際の分布で零確率の入力も仕様で受け付けるなら検査に入れる。
3. **合成の要件。** 同じ設定の下で、二つの版 $x,z$ の共通の基準を $y$ として、差分を重ねた $x-y+z$ の記録を三記録だけから作れること。任意の三つの有効な記録に対し、全ての解釈で有効な出力を少なくとも一つ要する。「同じ設定」として固定できる私的な値 $\theta$ は全て持越しに数える。捨てた乱数があれば、三記録でその値を各々独立に動かした全ての解釈を許す。コピーの比較、加算と取消しのできる記録、基準値をずらした記録に適用できる。決定的な記録なら任意の既知の差で更新できるだけでも以下の結論は同じ。乱択の場合、分布だけを復元する弱い更新にはこの仮定を置けない。

[紙上証明済み・査読通過] **帰結。** $J_\theta$ を、同じ有効な記録があり得る二状態の差の集合とする。同じ記録を持つ対は任意の $h$ だけ一緒にずらせる。基準に零、他方に $h$ の有効記録を取ればよい。また二つの対に共通な記録をそれぞれ第一・第三引数に入れ、零を第二引数に入れると、差の和でも同じ記録を持てる。逆は対を交換する。従って $J_\theta$ は部分群であり、
$$
                   J_\theta\cap D=\{0\}.                             \tag{46}
$$
ある差で同じ記録を持てたら、その差を持つどの辺の位置にでもずらせるからである。この導出に内部の乱数の一様性、公開写像の線形性、符号表の共通形式は使わない。

[紙上証明済み・査読通過] **典型例と変形。** 設定差 $s\mapsto s+a$ の原因 $a$ が $X=\prod A_i$ を動き、前後の記録から $a$ を正確に返すとする。二つの原因で変更後の状態を一致させられる差は $D=X-X$。十分性もある。$J\cap D=\{0\}$ なら $G/J$ で前後の値を引けば原因が分かる。原因ごとに複数の修復を許す場合には、許される修復が交わらない二つを辺にできる。三つ以上で初めて共通の修復が消える場合にはこの二点検査は必要条件にとどまる。

[反証済み no-go] **更新についての注意。** 乱択で既知の差を加えるだけなら、§22 の20点集合 $B$ で $s-b$ を記録し、後は指定差を加えられる。$b$ は $B$ から一様に選び捨てる。三版で同じ $b$ だけを使えば差分を重ねることもできるが、そのときは $b$ を私的な設定として数える。変更後の生値 $s+a$ を受け取る側は $a+b$ を得て、六択二件の $a$ を正しく判別できる。同じ記録の下で20状態を許すが、合成を課すと高々16である。従って合成の前提を単に「変更可能」と弱められない。これは旧記録の区別能力の比較であり、生値の公開が秘密を守るという主張は含まない。

### 28.2　持ち上げ障害はいくつ残り、何ビット漏れるか

[紙上証明済み・査読通過] $S\in G$ を旧状態、$Y$ を、旧記録の公開部分を含む任意の時点までの公開履歴とする。どこで問い合わせを止めたか、何を問い合わせたかも含める。$\Theta$ は上の設定、$R$ はその他の非公開の持越し、$P_0=(\Theta,R)$ とする。$D_0$ は公開を認めた背景や原因の列で、以下ではこれを所与に漏洩を測る。原因が $Y$ から確定するなら、総漏洩には原因自体が与える情報も足す必要がある。以降、全て有限とし、同じ乱数の再利用、前の答えを見てから決めた追加の検査、偏った分布、相関を許す。

[紙上証明済み・査読通過] **[n1027 §4.3][n27] の群層を履歴に適用する。** $D_0,\Theta$ の値を固定し、各開領域で、その領域の公開履歴と比較のため固定する非公開記録を保つ変換を $\mathscr K_\ell$ とする。ここでは許容変換が有効な実行を有効な実行に移し、秘密には入力によらない変位を加える場合を扱う。記録、問い合わせ規則、相関する乱数の変換も含める。領域をまたぐ変数は交わりで同じ値に移らなければならない。大域変位群を $G$ とし、
$$
  L=\Gamma\mathscr H_\ell^{\rm loc},\qquad
  W=\operatorname{im}(\Gamma\mathscr K_\ell\longrightarrow L),\qquad
  \mathscr N_\ell=\ker(\mathscr K_\ell\to\mathscr H_\ell^{\rm loc}).
$$
$W\le L\le G$。大域変換を一つの実行に作用させると、旧記録を全て保つ二状態を得るので $W\le J_\theta$。調べた変換で実現できない偶然の一致があってもよい。

[紙上証明済み・査読通過] **障害の個数。** 局所持ち上げを選べる被覆（必要なら細分する）で、$\partial:L\to\check H^1(\mathscr N_\ell)$ は持ち上げのずれが定める torsor 類である。二つの変位の類が等しいことは、その差が $W$ に入ることと同値である。実際、右 $\mathscr N_\ell$-torsor の同型で局所持ち上げ $u$ を $u'$ に送れば、$u'u^{-1}$ は $u$ の選び方によらず貼り合わさる。逆は大域持ち上げを左から掛ける。従って核層が非可換でも像の個数について
$$
 \kappa=\log [G:L]+\log|\operatorname{im}\partial|
       =\log [G:W].                                                \tag{47}
$$
全コホモロジー集合の大きさをそのまま数えてはいけない。

[紙上証明済み・査読通過] $F=(Y,P_0,D_0)$、$Z=S+W$ とし、$W$ は $D_0,\Theta$ で決まるものとする。実際の条件付き分布で計算する三つの補正は
$$
 \begin{aligned}
 \delta &=\log|G|-H(S\mid D_0),\\
 e&=H(Z\mid F),\\
 \eta &=\mathbb E\,D_{\rm KL}(\mathbb P_{S\mid Z,F}\,\|\,{\rm Unif}(Z)).
 \end{aligned}
$$
順に、既にある偏り、調べた大域変換では結べないが実際に同じ情報を返す類の不確かさ、一つの類の中の事後分布の偏りである。$e$ は同じ情報を返す全ての状態が許容変換で結べれば零。等濃度も確率の一様性も仮定していない。

[紙上証明済み・査読通過] **定量式と中心予想が入る箇所。** (46) を満たす任意の部分群に対する指数の対数の下界を $b_D$ とする。以下の式はどの有効な下界でも成り立つ。すると
$$
 \begin{aligned}
 I(S;Y\mid D_0)
   &=\mathbb E\kappa-e+\eta-\delta-I(S;P_0\mid Y,D_0),\\
 \mathbb E\log|\operatorname{im}\partial|-e
   &\ge b_D-\mathbb E\log[G:L],\\
 I(S;Y\mid D_0)&\ge b_D+\eta-\delta-H(P_0\mid Y,D_0).
 \end{aligned}                                                     \tag{48}
$$
実際 $H(S\mid F)=e+\mathbb E\log|W|-\eta$ だから第一式。$F$ を一つ固定するごとに、その下の $S$ は一つの $J_\theta$ 剰余類に入る。従って $e\le\mathbb E\log[J_\Theta:W]$ であり、(47) を使うと第二式と第三式が出る。$b_D$ に無関係な第一式だけなら情報量の分解にとどまる。

[開予想] [§29](#switch9) の検査から P を使って $b_D$ を選べる。P は**局所で全変位が持ち上がる場合にも集約時に必要な異なる障害類の個数**と、そこからはみ出す偶然の一致の費用まで下から押さえる。

[紙上証明済み・査読通過] 第一式は旧記録の公開が終わる前でも、該当時点の $Y$ で $W,Z,e,\eta$ を取り直せば成り立つ。第二、第三式で $b_D$ を課すのは、$Y,P_0$ に旧記録が全て含まれた後に限る。履歴に追加するときは同じ $D_0,P_0$ の下で各時点の (48) の第一式を引けば増分となる。$\kappa$ の増分だけを加算するのは一般には誤り。ある一つの被覆を選んでから次の問い合わせ先を決める場合も、問い合わせ先の選択自体を履歴に含めてから適用する。決定後の枝一つを全員が最初から通るとして測らない。原因列が背景を通して $S$ と相関していれば $\delta$ を更新する。

### 28.3　障害が漏洩に変わる例

[紙上証明済み・査読通過] 可換群の全射準同型 $Q:G\to B_0$ とし、$Q$ は原因を区別できるとする。ここでも変位の持ち上げを調べる間、私的な持越し $\Theta$ を固定する。二組織は一様な共通乱数 $R_0\in B_0$ と非公開で持ち越す値 $\Theta$ を使い、旧状態についてそれぞれ
$$
                   R_0,\qquad R_0+Q(S)+\Theta
$$
を出す。$R_0$ は $S,\Theta$ と外部の原因列を合わせた全体と独立である。各々は零漏洩。共通部分で $(h,r)$ を $S,R_0$ の変位とし、ここには公開値を置かない。第一領域の持ち上げは $(h,0)$、第二は $(h,-Qh)$。両領域での核は零、共通部分での核は $B_0$ 全体。二領域の被覆で、各領域・交わりには非自明な細分がないとする。このとき $\check H^1=B_0$、$\partial(h)=Qh$（向きをこの順に取る）。従って $L=G,\ W=\ker Q$。同じ変位でも二つの乱数を別々に選ぶと貼合せの条件は消え、集約しても旧状態について何も分からない。ただし、前と後でそれぞれ独立に引き直して差を別途持ち越さなければ、前後の値の突合もできなくなる。前後で使う乱数を揃えたり、乱数の差を非公開で保持したりすれば、新たな共有条件または持越し費用が生じる。

[紙上証明済み・査読通過] 変更後も同じ $\Theta$ を使う。各時点 $j$ の $R_j$ は $S,\Theta$ と外部の原因列、およびそれまでの $R_i$ の全体から独立に新たに一様に引く。二組織間の差を前後で引けば $Q(a)$ が分かる。後から既知の変更を合成したときはその像を引く。二組織の報告の差を取った値 $Q(S)+\Theta$ は基準を含む三版の加減に閉じる。原因が順次決まる場合は、過去の原因の和を既知の変更に含められる。$S$ が一様で $\Theta$ が独立なら、原因を所与にして同じ基準の下でこの手順から漏れる量は、原因列も $S,\Theta$ と独立なとき $\log|B_0|-H(\Theta)$。対応する数のビットを私的に持ち越すことで零まで下げられる。異なる基準に同じマスクを流用する保証は含まない。

[紙上証明済み・査読通過] **事後分布の検算。** 一件の六択を三ビットに区別し、その値を $X_1,X_2,X_3$、残り二ビットを $U_1,U_2$ とする。$S$ をこの五座標で記す。各ビットは独立、$X_1$ は確率 $1/3$、$U_1$ は $1/5$ で1、残りは公平。$\Theta$ は第1座標だけを独立に確率 $1/4$ で反転する。まず第1座標を突合し、結果が1なら第2座標、0なら第3座標を突合する。その後に残りを突合する。初めの漏洩は $h_2(5/12)-h_2(1/4)$、次はこれに1、最後は2を足す。$h_2$ は二値エントロピーである。最後の $\eta=1-h_2(1/5)$ は零ではない。さらに許容変換が $U_2$ を変更できない場合、同じ実測値で $e$ が1増える。$L$ や $\partial$ だけを読んで全ての履歴の漏洩が決まるという説にも、$e$ を常に落とせるという説にも反する。

[有限計算で支持された予想] **局所で何が見えるか。** この例では第一組織は乱数三ビットを全て出し、第二組織の履歴には、答えの値のほかに次にどの座標を尋ねたかを入れる。後者の順序そのものから $X_1+\Theta_1$ が読める。従って二つ目の答え以降、第1ビットを変える変位は既に局所で持ち上がらない。全512実行で各履歴を保存する秘密と乱数の変位の組を数えた。通常の最終時点では $(|L|,|W|,|\operatorname{im}\partial|)=(16,4,4)$、$U_2$ を固定すると $(8,2,4)$。前者では局所で一ビット、障害で二ビットが $\kappa$ に寄与する。順序を外から固定した三座標の報告で出る八類とは異なる。事後分布の式は順序も含む実測値と一致する。

<details>
<summary>実際の確率質量と公開順序、事後分布、一致する変位と障害数。小さい全履歴について (48) の両辺を別々に計算する</summary>

```python
from math import log2
from fractions import Fraction as Q
from collections import Counter

# integer masses, bit 0 = X1, bit 3 = U1. The first organisation
# publishes the whole pad. Second publishes one coordinate at a time.
def trace(s,t,r,k):
    u=(s&7)^r^t
    j=1 if (u^r)&1 else 2
    return (r,)+(u&1,(j,(u>>j)&1),((u>>(3-j))&1))[:k]
def ent(table):
    N=sum(table.values())
    return sum(n/N*log2(N/n) for n in table.values())
def h(x):
    return -x*log2(x)-(1-x)*log2(1-x)
def mass(s,t):
    return (1 if s&1 else 2)*(1 if s&8 else 4)*(1 if t else 3)
O=[(s,t,r) for s in range(32) for t in (0,1) for r in range(8)]
def entropy(fn):
    data=Counter()
    for s,t,r in O:data[fn(s,t,r)]+=mass(s,t)
    return ent(data)
H=entropy(lambda s,t,r:s)
delta=5-H
for k in range(4):
    Y=lambda s,t,r:trace(s,t,r,k)
    HY=entropy(Y)
    HSY=entropy(lambda s,t,r:(s,Y(s,t,r)))
    HF=entropy(lambda s,t,r:(t,Y(s,t,r)))
    HSF=entropy(lambda s,t,r:(s,t,Y(s,t,r)))
    info=H+HY-HSY
    carry=HSY+HF-HY-HSF
    expected=(h(5/12)-h(1/4)+k-1) if k else 0
    assert abs(info-expected)<1e-10
    for locked in (0,1):
        # Exact ambiguity under shifts preserving ALL transcripts.
        W=[u for u in range(32) if (not locked or u<16)
           and all(Y(s^u,t,r)==Y(s,t,r) for s,t,r in O)]
        label=[min(s^u for u in W) for s in range(32)]
        HZF=entropy(lambda s,t,r:(label[s],t,Y(s,t,r)))
        e=HZF-HF
        kappa=log2(32//len(W))
        # Compute the posterior KL term directly.
        hist=Counter()
        groups=Counter()
        for s,t,r in O:
            g=label[s],t,Y(s,t,r)
            hist[g,s]+=mass(s,t)
            groups[g]+=mass(s,t)
        eta=sum(n*log2(len(W)*n/groups[g])
                for (g,s),n in hist.items())/sum(groups.values())
        rhs=kappa-e+eta-delta-carry
        assert abs(rhs-info)<1e-10
        # The first organisation alone forces pad shift 0. The second
        # must preserve the query order as well as its reported values.
        lifts={u:[v for v in range(8) if all(
            Y(s^u,t,r^v)[1:]==Y(s,t,r)[1:] for s,t,r in O)]
            for u in range(16 if locked else 32)}
        L=[u for u in lifts if lifts[u]]
        N=lifts[0]
        assert W==[u for u in L if 0 in lifts[u]]
        assert all(set(lifts[u])=={lifts[u][0]^v for v in N} for u in L)
        gaps={min(lifts[u]) for u in L}
        assert len(gaps)==[1,2,4,4][k] and len(L)==len(W)*len(gaps)
        if k>=2:assert all(u%2==0 for u in L)
        if k==3:
            assert abs(eta-(1-h(1/5)))<1e-10 and abs(e-locked)<1e-10
        print('L,W,classes,local kernel',len(L),len(W),len(gaps),len(N))
        print(k,locked,'index, ambiguity, bias, carry, leak',
              *(round(z+1e-13,7) for z in (kappa,e,eta,carry,info)))

# A nonlinear update. D is formed by all pairs which may lead
# to the same new state under two different causes.
A=(0,1,3,5,2,4)
def f(s,a):
    v=s^a
    return v^((v&1 and v&2) << 2)
D={s^t for s in range(32) for t in range(32)
   for a in A for b in A if a!=b and f(s,a)==f(t,b)}
assert D==set(range(1,8))
print('nonlinear update, prohibited differences',sorted(D))
```

```text
L,W,classes,local kernel 32 32 1 8
0 0 index, ambiguity, bias, carry, leak 0.0 0.0 0.3597761 0.0 0.0
L,W,classes,local kernel 16 16 1 8
0 1 index, ambiguity, bias, carry, leak 1.0 1.0 0.3597761 0.0 0.0
L,W,classes,local kernel 32 16 2 4
1 0 index, ambiguity, bias, carry, leak 1.0 0.0 0.2780719 0.7497052 0.1685906
L,W,classes,local kernel 16 8 2 4
1 1 index, ambiguity, bias, carry, leak 2.0 1.0 0.2780719 0.7497052 0.1685906
L,W,classes,local kernel 16 4 4 1
2 0 index, ambiguity, bias, carry, leak 3.0 1.0 0.2780719 0.7497052 1.1685906
L,W,classes,local kernel 8 2 4 1
2 1 index, ambiguity, bias, carry, leak 4.0 2.0 0.2780719 0.7497052 1.1685906
L,W,classes,local kernel 16 4 4 1
3 0 index, ambiguity, bias, carry, leak 3.0 0.0 0.2780719 0.7497052 2.1685906
L,W,classes,local kernel 8 2 4 1
3 1 index, ambiguity, bias, carry, leak 4.0 1.0 0.2780719 0.7497052 2.1685906
nonlinear update, prohibited differences [1, 2, 3, 4, 5, 6, 7]
```

</details>

<a id="nonab9"></a>
### 28.4　局所診断で既に見えた変位を除き、順序のある変更にも使う

[紙上証明済み・査読通過] **局所から集約への増分を直接測る。** この節では $G$ を任意の有限群とし、変更の合成を $xy^{-1}z$、状態の差を $ts^{-1}$ とする。§28.1 の三記録の要件は同じ形でよい。共通の記録を持つ二状態を一緒に左からも右からも動かせる。二つの対を重ねるときにはそれぞれを単位元との対に直せる。従って $J_\theta$ は正規部分群であり、(46) では零を単位元に替えればよい。$W$ は $L$ の正規部分群とは限らない。右 torsor の同型の証明は $h'h^{-1}\in W$ を与えるので、$Z=WS$ とすれば (47)–(48) は変わらない。

[紙上証明済み・査読通過] $e_{\rm in}=H(WS\mid LS,F)$、$e_{\rm out}=H(LS\mid F)$ とすると $e=e_{\rm in}+e_{\rm out}$。任意の群 $M$ について、禁止差を避ける部分群の指数の対数の下界を $b(M,D)$ と書く。このとき
$$
 \mathbb E\log|\operatorname{im}\partial|-e_{\rm in}
       \ \ge\ \mathbb E\,b(L,D\cap L).
 \tag{48a}
$$
$LS$ が決まると、$F$ の下で可能な $S$ は $(J_\theta\cap L)$ の一つの右剰余類に入る。従って $e_{\rm in}\le\mathbb E\log[J_\Theta\cap L:W]$ だからである。(48) の情報量の下界として、$\mathbb E(\log[G:L]+b(L,D\cap L))-e_{\rm out}+\eta-\delta-H(P_0\mid Y,D_0)$ も取れる。全体のうち既に局所診断で観測された部分が大きくても、**残りの部分で**区別しなければならない数を調べられる。

[紙上証明済み・査読通過] **一般の群で使う検査。** $M=M_0\ge\cdots\ge M_d=1$ を各項が直前の項で正規となる列とする。部分群 $J\le M$ の指数は、各商 $M_i/M_{i+1}$ での $J\cap M_i$ の像の指数の積である。$D$ に丸ごと入る剰余類と単位元を商で禁止すれば、これらの像はその非自明な部分を避ける。従って可換な商には [§29](#switch9) の検査が使え、別の段の必要対数を足せる。単に部分群 $V\le M$ に制限しても $[M:J]\ge[V:V\cap J]$。以下では正規性自体も使う。

### 28.5　経路の変更とモジュールの障害が同時に起きるとき

[紙上証明済み・査読通過] **非可換な変更と非可換な核層の例。** $k$ 本の接続路が各々 $b$ 件の五ビット状態を運ぶ。許される付け替えを任意の置換群 $\Pi\le S_k$ とする。旧状態は設定 $v$ と実際の接続 $\pi$ の組。変更はさらに別の接続と各件の正常・一箇所反転を重ねる。群と原因集合は
$$
 G=(\mathbb F_2^5)^{bk}\rtimes\Pi,\quad
 (v,\pi)(w,\sigma)=(v+\pi w,\pi\sigma),\qquad
 X=A^{bk}\times\Pi,\quad A=\{0,e_1,\ldots,e_5\}.
$$
原因 $c$ は $s\mapsto cs$ と作用し、付け替えと反転の**両方**を正しく報告し、逆操作 $c^{-1}$ を渡す。従って $D=X^{-1}X$。接続が同じなら差は $D_6^{bk}$ である。

[紙上証明済み・査読通過] $J_\theta$ は接続を一つも隠せない。もし $\pi\ne1$ の元を含めば、動く路の一ビット反転との交換子も含む。その交換子は二つの路の一ビットずつを反転し $D$ に入る。従って $J_\theta$ はフラグの空間に入る。

[開予想] ここで P は
$$
               \log [G:J_\theta]\ \ge\ \log|\Pi|+3bk               \tag{48b}
$$
を与える。体積なら後項は $bk\log 6$ にとどまる。各五ビットの $Q$ と接続そのものを残す全射準同型 $q:G\to H=(\mathbb F_2^3)^{bk}\rtimes\Pi$ で等号を達成する。$q$ は全ての路で同じ $Q$ を使うので付け替えと両立する。

[紙上証明済み・査読通過] **この数の障害類が実際に出る。** 持ち上げで保つ情報には私的な持越しも含める。私的な値 $\Theta\in H$ を右から掛け、二組織の報告を $R_0,\ R_0^{-1}q(S)\Theta$ とする。各時点 $j$ では $R_0$ を $R_j$ に替え、$S,\Theta$ と外部の原因列、それまでの乱数全体から独立に $H$ 上で一様に引く。一組織ではどちらも旧値と独立。初回の共通部分での変換は $G\times H$ で、秘密と乱数にそれぞれ左から作用する。二領域での持ち上げは $(h,1)$ と $(h,q(h))$。従って $\mathscr N_\ell$ は両領域で自明、交わりでは $H$、ずれは $q(h)$ である。ここでも自明な細分しかない二領域を使う。$L=G$、$W=\ker q$ で、この方式の $\partial$ の像は $|\Pi|8^{bk}$ 類を持つ。事前が一様で $\Theta$ が独立、原因も独立なら、集約して漏れる量は $\log|\Pi|+3bk-H(\Theta)$。$R_0$ を掛け戻した後の値は $xy^{-1}z$ で合成でき、変更後と変更前とをこの順に割るとマスクが消え $q(c)$ になる。このとき後続の実際の原因の積を $c$ として、第二領域では対応する $R_j$ を $q(chc^{-1})$ だけ左から動かせる。初回を含め $m$ 時点を一緒に扱うと、共通部分の変換群は $G\times H^m$、核は $H^m$ である。ずれは先頭の $q(h)$ とその各時点での共役を並べたものなので、像の個数は変わらない。前後で $R_0$ まで流用すると状況が違う。$z=q(S)\Theta$ とすると、第二領域だけで旧報告の逆元と新報告の積 $z^{-1}q(c)z$ が読める。例えば二路、$\Theta=1$ で第一路を反転した場合、旧接続が入れ替わっていれば第二路の反転が見える。これでは局所での零漏洩が保てない。付け替えを先に局所で公開する場合には $L$ がフラグの空間となり、(48a) は残る $3bk$ に対して効く。

[紙上証明済み・査読通過] **どこまでが P にかかっているか。** 一つの路の $b$ 件で (42) の六択の上限を超える空間が仮に見つかれば、各路にその同じ空間を置くと正規部分群になり、(48b) を破る。付け替えを使っても未決の上限は消えない。逆に各路で同じ上限を別々に仮定しても、路を混ぜる部分群の上限はそのままでは出ない。接続、原因、観測履歴から作った $J_\theta$ 全体に適用するのが要点である。

<details>
<summary>二路・三路で原因と像の全数、交換子、二路で全旧状態の更新と障害の像および局所の持ち上げ</summary>

```python
from itertools import permutations,product
from math import factorial
# A group element is (routing permutation, values); permutations act by
# the left action (p.x)[i]=x[p^{-1}(i)]. Values use exclusive or.
def permute(p,x):
    return tuple(x[p.index(i)] for i in unit)
def mult(a,b):
    p,x=a
    q,y=b
    return tuple(p[i] for i in q),tuple(i^j for i,j in zip(x,permute(p,y)))
def inv(a):
    p,x=a
    q=tuple(p.index(i) for i in unit)
    return q,permute(q,x)
def group(A):
    return [(p,x) for p in perms for x in product(A,repeat=k)]
def Q(a):
    return a[0],tuple(code[x] for x in a[1])
def diag(h,s,t,r):
    # First organisation keeps r fixed. Second can absorb the change in r.
    return mult(inv(r),mult(Q(s),t))==mult(inv(mult(Q(h),r)),mult(Q(mult(h,s)),t))
code=[0]
for j in (1,3,5,2,4):code+=[x^j for x in code]
for k in (2,3):
    unit=tuple(range(k))
    zero=unit,(0,)*k
    perms=list(permutations(unit))
    C=group([0,1,2,4,8,16])
    H=group(range(8))
    J=group([i for i in range(32) if code[i]==0])
    J=[x for x in J if x[0]==unit]
    assert len(set(map(Q,C)))==len(C)
    assert all(Q(j)==zero for j in J)
    assert len(H)==factorial(k)*8**k and len(J)==4**k
    for p in perms:
        if p==unit:continue
        a=p,(0,)*k
        v=unit,tuple(int(i==next(j for j in unit if p[j]!=j)) for i in unit)
        d=mult(mult(a,v),mult(inv(a),inv(v)))
        assert d!=zero and d in C
    # Distinct obstructions include a noncommuting pair.
    flip=unit,(1,)+(0,)*(k-1)
    swap=perms[-1],(0,)*k
    assert mult(flip,swap)!=mult(swap,flip)
    if k==2:
        G=group(range(32))
        W=[h for h in G if Q(h)==zero]
        assert W==J
        D={mult(inv(c),d) for c,d in product(C,repeat=2)}
        assert set(J)&D=={zero}
        assert {Q(h) for h in G}==set(H)
        # Actual group operations and the two local lifts.
        for i,s in enumerate(G):
            c=C[i%len(C)];t=H[(i*7)%len(H)];r=H[i%len(H)]
            assert all(diag(h,s,t,r) for h in (c,swap,flip))
            post=mult(Q(mult(c,s)),t)
            pre=mult(Q(s),t)
            assert mult(post,inv(pre))==Q(c)
            f=lambda x:mult(Q(x),t)
            assert mult(f(s),mult(inv(f(c)),f(swap)))==f(mult(s,mult(inv(c),swap)))
        # For a fixed routing subgroup or class size, count local reports.
        for x in H:
            assert {mult(inv(w),x) for w in H}==set(H)
    print('positions, causes, obstruction classes, hidden',k,len(C),len(H),len(J))
    if k==2:
        # Repeat the public randomness with a known change on path 1.
        # The second organisation can now distinguish the old routing.
        seen=[]
        for z in (zero,swap):
            ratios=set()
            for r in H:
                y=mult(inv(r),z)
                y1=mult(inv(r),mult(flip,z))
                ratios.add(mult(inv(y),y1))
            assert ratios=={mult(inv(z),mult(flip,z))}
            seen.append(next(iter(ratios)))
        assert seen[0]!=seen[1]
        print('reused randomness, path differences',*[h[1] for h in seen])
```

```text
positions, causes, obstruction classes, hidden 2 72 128 16
reused randomness, path differences (1, 0) (0, 1)
positions, causes, obstruction classes, hidden 3 1296 3072 64
```

</details>

### 28.6　記録が合成できない場合にも障害数は評価できる

[紙上証明済み・査読通過] **(48) のどこで合成が要るか。** 公開履歴と持越しを固定した $F$ について、可能な旧状態の集合を $C_F$ とする。仕様上の有効な実行には確率零のものも含める。ここでは、合成や既知の訂正を一切要求しない。二状態から同じ旧記録を使っては正しく答えられないという §28.1 の辺と、§28.2 の出力を保つ変換だけを使う。辺は方式が受け付ける全ての続きで調べる。$F$ に含まれる実際の回答だけに限定しない。
$$
 D_F=\{1\}\ \cup\
       \{h\in G:\ \text{ある }s\in C_F\text{ で }s,hs\text{ が辺をなす}\}.
$$
大域持ち上げがあれば、どの $s\in C_F$ からも同じ $F$ の実行へ移る。従って $W\cap D_F=\{1\}$。作用が確率を保つ必要はない。(47) と (48) の第一式から
$$
 \begin{split}
 \log|\operatorname{im}\partial|&\ge b(L,D_F\cap L),\\
 I(S;Y\mid D_0)&\ge\mathbb E\, b(G,D_F)-e+\eta-\delta-H(P_0\mid Y,D_0).
 \end{split}                                                        \tag{48c}
$$
第一式は各 $F$ に対する評価である。$b$ は (48a) と同じ検査を使える。なお $Y,P_0$ に必要な旧記録が全て入っている時点で適用する。

[開予想] 特に §28.5 の原因のように、$h=c'^{-1}c\ne1$ なら全ての $s$ で $cs=c'hs$ となるので $D_F$ は初めから $X^{-1}X$ を含む。§29.4 でも、$h=a-a'$ に対して $s+a=(s+h)+a'$ に入る二辺は必ず異なる名前を持つ。従って $D_F$ への検査が実際の事後分布によらず可能である。例えば六択 $b$ 件で全変位が局所で持ち上がるとき、結合時の障害類は P により少なくとも $8^b$。変換で結べない状態も一緒に収容すればその分だけ漏洩の下限を下げ得る。実際、§28.1 の20点の例で、旧状態を一様、公開は旧記録 $s-b$ と独立な原因だけ、照合は保護された側、持越しは零にする。漏洩は $10-\log 20<6$ だから、合成なしでこの $e$ を常に捨てることはできない。ここで「独立な原因」は旧状態・旧記録と独立に選んだ変更を指す。

[紙上証明済み・査読通過] ここでは $W$ を直接調べたため、(48b) の正規性を使う部分までを (48c) から主張してはいない。合成があるときは、実際の $W$ より大きい $J_\theta$ でそのような偶然の一致も覆うことができ、$e$ を払わずに (48) の最後の下限が出る。

### 28.7　合成できる場合の一般の最小漏洩量

[紙上証明済み・査読通過] **条件と答え。** 有限群 $G$ で §28.4 の合成を課す。保護された照合側へ後から入力 $v$ が届き、旧値 $s$ と $v$ の許容対ごとに返す答えは一意に指定されているとする。ある同じ $v$ で答えが違う二状態を辺とし、その差と単位元の集合を $D$ とする。複数回なら各時点でそのときまでに利用できる入力列ごとに辺を取り、全ての辺を合わせる。合成可能な有効記録は全旧値を対象とし、原本の再読はない。置く量は
$$
        M=\min_{J\triangleleft G,\ J\cap D=\{1\}} [G:J].
$$
記録を公開・私的に分ける前には最低 $M$ 通りが必要であり、$M$ で足りる。同じ有効記録を持つ二状態の差は §28.4 により許された正規部分群に入る。逆に最小の $J$ を取り $q:G\to G/J$ の値を残せば、どの $v$ でも各剰余類内の全ての許容旧値の答えは同じになる。

[紙上証明済み・査読通過] さらに、公開を許す答えの列と背景 $D_0$ を所与に漏洩を測り、私的な記録 $P_0=(\Theta,R)$ を非負整数 $h$ ビット以内とする。共通設定を固定して合成できるという保証に使う私的な値は全てここに含む。非公開の方式内乱数と独立に旧値と外部入力列が決まり、一つの同じ $D_0$ が全旧値で可能とする。例えば正常という同じ原因を全ての旧値で選べればよい。このとき全ての許容事前分布に対する最悪漏洩の最小値は
$$
               \max\{0,\log M-h\}.                                  \tag{48d}
$$
下限はその $D_0$ に固定し旧値を一様にして、各完全な旧記録に入る数が高々 $|G|/M$ であることから従う。上限には $\min(M,2^h)$ 個の商の元を選び、一つを独立一様な $\Theta$ として持ち越し、$q(S)\Theta$ を公開する。旧値と $D_0$ の下でもこの公開値のエントロピーは $\min(\log M,h)$、$D_0$ だけの下では高々 $\log M$。入力 $v$ と私的記録を使って保護された側で照合し、承認された答えだけを追加で公開すればよい。剰余類を復元して三版を合成することもできる。§28.5 の二報告に分けても集約時の量は同じである。

[紙上証明済み・査読通過] 一つの $D_0$ が全入力で可能という仮定は下限に効く。例えば後から届く値が常に同じで、公開する答えが旧値自体なら $M=|G|$ だが、答えを所与にした追加漏洩は零である。一般の (48) はこのとき $\delta$ を引く。(48d) だけでは、$M$ を求めるために全ての正規部分群を比べる問題が残る。

[開予想] P はその最小化を待たずに下限を与え、§28.5、§29.4、§31 で構成と一致することを予測する。

<a id="public9"></a>
### 28.8　公開だけを保つ持ち上げと、私的な記録の通り数

[紙上証明済み・査読通過] **二つの数え方。** (47)–(48c) では旧記録に含めた私的な値も固定した。[n1027 設定4.3a][n27] の公開出力だけを保つ変換に戻すと、私的な値を変えながら持ち上がる変位も増え得る。この場合にも、三版を合成できれば次の評価がある。背景 $D_0$ は固定し、旧記録の公開が済んだ時点で調べる。許容変換は有効な実行全体に作用し、秘密には左から変位を掛ける。$\Theta$ を含む $P_0$ は変えてよい。こうして取り直した (47) の $L,W,\partial$ に添字 $\rm pub$ を付ける。

[紙上証明済み・査読通過] 公開履歴 $Y$ と一つの右剰余類 $L_{\rm pub}s$ を決め、両方に整合する有効な実行が一つ以上あるとする。この中で現れる $P_0$ の値の数を $c$、可能な旧状態が占める $W_{\rm pub}$ の右剰余類の数を $m$ とすると
$$
 \log|\operatorname{im}\partial_{\rm pub}|-\log m
 \ \ge\ b(L_{\rm pub}, D\cap L_{\rm pub})-\log c .                    \tag{48e}
$$
実際、任意の大域持ち上げを作用させても $Y$ と $L_{\rm pub}s$ は変わらない。従って各類が丸ごと現れ、旧状態の数は $m|W_{\rm pub}|$ である。一方、一つの $P_0$ の下では公開・非公開を合わせた旧記録が同じなので、旧状態は $J_\theta\cap L_{\rm pub}$ の一つの右剰余類に入る。これを $c$ 通り足した上限と比べ、$|\operatorname{im}\partial_{\rm pub}|=[L_{\rm pub}:W_{\rm pub}]$ を使えばよい。確率零でも有効な実行は数える。これは実際の漏洩ビット数を与える (48) 第一式とは区別する。

[開予想] 例えば、§28.5 の一路で全ての変位が局所で持ち上がる二元六択 $b$ 件では、私的な持越しを $h$ ビットに限ると P により **公開だけを保つ場合でも** 障害は少なくとも $m\,2^{3b-h}$ 類になる。同じ公開値を返しても大域持ち上げでは行き来できない類が多いほど必要数が増える。

[紙上証明済み・査読通過] **差が出る一件。** §28.3 で $Q$ を §29.4 の二元の写像とし、私的な $\Theta$ の値域を三ビットの非空な集合 $U$ とする。正常と五つの変更を全て受け付け、漏洩を測るときだけ原因列を正常で固定する。$S,R_0,\Theta$ は各々の値域で独立一様とする。初回の二報告で各変数に一定の変位を許す。$\Theta$ への加算は $V=\{v:U+v=U\}$ に限る。各領域単独ならどの秘密変位も許す。合わせると $R_0$ は動かせず、$Q$ が与える変位を $\Theta$ の変位で相殺する必要がある。従って、私的な値を固定すれば障害は八類、動かせば $W_{\rm pub}=Q^{-1}V$ なので $8/|V|$ 類である。公開値を固定して可能な $Q(S)$ は $U$ の平行移動だから $m=|U|/|V|,\ c=|U|$。一件なら $G/J$ は六択を含む二元空間なので、$Q$ による達成と合わせて $b(G,D)=3$ と取れ、(48e) は等号になる。値を二進表記の整数で表す。漏洩は $3-\log|U|$ なので $U=\{0,1,2,3\}$ と $\{0,1,2,4\}$ はどちらも一ビットだが、公開だけで数えた障害は二類と八類に分かれる。

<details>
<summary>私的な値域255通りについて、二報告を変えない変位、同じ公開を生む全旧状態、障害の像と漏洩を別々に集計する</summary>

```python
from collections import Counter,defaultdict
from itertools import product
from math import log2

Q=[0]
for col in [1,3,5,2,4]:
    Q.extend([x^col for x in Q])
G=range(32)
B=range(8)
assert len(set(Q[x] for x in (0,1,2,4,8,16)))==6
seen=Counter()
for mask in range(1,256):
    U={t for t in B if mask>>t&1}
    V={v for v in B if {t^v for t in U}==U}
    # Translations preserving each public report separately.
    a,b=set(),set()
    for h,r,v in product(G,B,V):
        if r==0:a.add((h,r,v))
        if r^Q[h]^v==0:b.add((h,r,v))
    assert {h for h,r,v in a}=={h for h,r,v in b}==set(G)
    W={h for h,r,v in a&b}
    fixed={h for h,r,v in a&b if v==0}
    assert len(fixed)==4
    classes={x:min(x^h for h in W) for x in G}
    obstacles=len(set(classes.values()))
    # One run for each choice of the old state and both random values.
    fibers=defaultdict(list)
    for x,r,t in product(G,B,U):
        fibers[r,r^Q[x]^t].append((x,t))
    assert len(fibers)==64
    info=0
    for f in fibers.values():
        c=len({t for x,t in f})
        m=len({classes[x] for x,t in f})
        counts=Counter(x for x,t in f)
        assert len(counts)==m*len(W) and obstacles*c==8*m
        info+=sum(n*log2(32*n/len(f)) for n in counts.values())
    info/=32*8*len(U)
    assert abs(info-(3-log2(len(U))))<1e-10
    if len(U)==4:seen[obstacles,m]+=1
    if U in ({0,1,2,3},{0,1,2,4}):
        print(sorted(U),'fixed, public, m, I',32//len(fixed),obstacles,m,info)
print('checked',mask,'supports, 64 reports each')
print('four values: (obstacles,m), number',sorted(seen.items()))
```

```text
[0, 1, 2, 3] fixed, public, m, I 8 2 1 1.0
[0, 1, 2, 4] fixed, public, m, I 8 8 4 1.0
checked 255 supports, 64 reports each
four values: (obstacles,m), number [((2, 1), 14), ((8, 4), 56)]
```

</details>

<a id="switch9"></a>
## 29　設定 C　観測切替の前に残す記録を選ぶ

### 29.1　有限可換群でどの変位を何段まで持ち上げられるか

[紙上証明済み・査読通過] 履歴の変更を表す有限可換群 $G$ の元を保存する。後で観測が決まる。観測が同じになり得る二元の差の全体を $D$ とし、零も加える。後から判明する観測の種類は復元側に与える。例えば観測が部分群による剰余なら $D$ はそれら部分群の和集合。一件ごとに独立に切り替わると $D=\prod D_i$。まとめて切り替わるなら一般にこの積より小さい。決定的な記録に任意の既知の変更を作用させられるとき、同じ記録に入る差の部分群 $J$ は (46) を満たす。逆にそのような $J$ なら剰余記録で足り、最小記号数は $\min_J[G:J]$ となる。乱択でも §28.1 の合成を要するなら、各記録の意味は一つの剰余類に含まれるので同じ結論。最小応答を選ぶ時機を復元後に動かしてはいない。

[紙上証明済み・査読通過] **段ごとの検査。** $G_p$ を $p$ 成分、$E_p=G_p[p]$ を $p$ 倍して零になる部分、$T_{pt}=p^tG_p\cap E_p$（$t=0,1,\ldots$）、$W_p=J\cap E_p$ と置く。任意の $D$ で
$$
 \log_p|J\cap G_p|\le\sum_{t\ge0}\dim(W_p\cap T_{pt}),\qquad
 W_p\cap D=\{0\}.                                                    \tag{49}
$$
実際、左辺は $p^t(J\cap G_p)$ を順に $p$ 倍するときの核次元の和で、その核は右辺の各交わりに含まれる。

[紙上証明済み・査読通過] $D$ が部分群の和集合なら、(49) の右辺を各 $W_p$ で最大化して等号が得られる。深い段から順に $W_p$ の基底を延ばし、深さ $t$ の基底ベクトルを $p^t$ 倍でそれに写る元まで持ち上げる。得た位数 $p^{t+1}$ の元は独立な巡回直和を生成する。関係式があれば、各項の最大位数が $p^k$ のとき $p^{k-1}$ 倍して元の基底の関係が出る。この直和の位数 $p$ の部分はちょうど $W_p$ である。$J$ がある禁止部分群と非自明に交われば、その中には素数位数の元があり矛盾する。一般の $D$ でこの逆は成り立たない。例えば $\mathbb Z/4$ の $D=\{0,1,3\}$ では位数2だけを検査しても群全体を隠すことはできない。

[開予想] **合成の前に計算できる下界。** $T=T_{pt}$ 内に直和 $V=\bigoplus V_i$ と非空集合 $A_i\subset V_i$ を取り、$\prod(A_i-A_i)\subset D$ を確かめる。P は $W_p\cap V$ を上から抑える。従って
$$
 \begin{split}
 \beta_p(T,D)&=\max\Big\{0,\ \sum_i\big(\dim V_i-q_p(|V_i|/|A_i|)\big)\Big\},\\
 \log [G:J]&\ge\sum_{p,t}\beta_p(T_{pt},D)\log p .
 \end{split}                                                     \tag{50}
$$
最大は全てのそのような検査にわたる。$W_p\cap T$ を $V$ に制限すると次元の損失は高々 $\dim T-\dim V$ だからである。各項では §25.1 の零による延長も許せる。$A_i=V_i$ の場合は延長で $\dim V_i$ 全てを要求できる。段を同時に達成する一つの $W_p$ が必要であり、(50) に単独の上限を代入しただけでは最適にならないことがある。(48) には (50) または次に示す同時の評価を $b_D$ として使う。

<a id="allcost9"></a>
### 29.2　R16 の全ての本数と全反転の数

[紙上証明済み・査読通過] **[n1034 R16 (12a)][n34] の未決部分。** 一件は $G_s=\mathbb Z/2^s\oplus\mathbb F_2^4,\ s\ge1$。観測は、零でない $y$ を一つ選び、$(2^{s-1}\phi(y),y)$ の生成する部分群で割る。復元時にはどれで割ったかも分かる。$\phi$ の台を $F_2=\{1,2,4,8,15\}$ とする。ビット列は下位から並べる。$b$ 件の $G_s[2]$ を $E^b$ とする。ここでは $E$ を五桁で書く。単位ベクトルを順に $(1,y)$（$y$ は上記の五点）に送れば同型。長い巡回群の位数2の元は $u=11111$、禁止差は $D_6=\{0,e_1,\ldots,e_5\}+\{0,e_1,\ldots,e_5\}$ となる。従って (42) の $x=32/6$ がそのまま現れる。

[紙上証明済み・査読通過] $W\le E^b,\ W\cap D_6^b=\{0\}$ に対して
$$
 t=\dim W,\quad T=\langle u\rangle^b,\quad d=b-\dim(W\cap T).
$$
段は一段目が $E^b$、残りは全て $T$。この $W$ で達成できる $\log|J|$ の最大は $t+(s-1)(b-d)$ である。

[開予想] **P の帰結は二つの整数の全範囲である。**
$$
 0\le d\le b,\qquad b-d\le t\le\min\{2b,b+3d\}.                     \tag{51}
$$
上限の $2b$ が P による部分である。

[紙上証明済み・査読通過] もう一方は [n1034 の次数の議論][n34] である。実際、短い四桁への射影の像は次元 $m=t-b+d$。像を $z\in\mathbb F_2^m$ で書き、各成分を $P_i z$ とする。長い側を $W\cap T$ で割る写像の第 $i$ 列を $g_i\in\mathbb F_2^d$ とすれば、長い側の値は商で $Lz$ と書ける。
$$
        F(z)=Lz+\sum_i g_i\phi(P_i z),\qquad F^{-1}(0)=\{0\}.         \tag{52}
$$
零点は、長い成分を $W\cap T$ で調節して禁止差にできる点だからである。$\prod_j(1+F_j)$ は原点の指示関数なので $m\le4d$。逆に $P_i$ が合わせて単射で (52) を満たせば、指定の長い成分の全持ち上げが $W$ を与える。

[紙上証明済み・査読通過] **範囲内は全て無条件に実現する。** $d=1$ で $t=2b$ となる一・二・三件の構成を使う。一件は $\langle7,25\rangle$。二件は §22.2 の基底 $1023,7,57,218$。三件は [n1034 §3.4][n34] の
$$
 P=(0,0,15,12),\quad Q=(15,12,3,3),\quad l(y)=y_1+y_3
$$
を使う。括弧内は基底の像。$\phi(y)+\phi(Py)+\phi(Qy)+l(y)=\mathbf1_{y\ne0}$ が成り立つ。射影を $(y,Py,Qy)$、長い側の和を $l(y)$ とするとよい。$3d\le b$ なら三件を $d$ 組、残りで全反転だけを許す。$d\le b\le3d$ なら各一〜三件の $d$ 組に分ける。いずれも (51) の上端を実現し、$W\cap T$ を保ったまま基底を減らして下端まで全て出せる。

[開予想] 従って P が正しければ
$$
 \max\log |J|=sb+\max_{0\le d\le b,\ d\in\mathbb Z}
        \min\{b-(s-1)d,(4-s)d\}
   =\begin{cases}
      2b&s=1,\\
      \lfloor8b/3\rfloor&s=2,\\
      3b+\lfloor b/3\rfloor&s=3,\\
      sb&s\ge4 .
    \end{cases}                                                     \tag{53}
$$
実数では折れ目は $b/3$。整数ではその両隣を比べる。$s\ge4$ は次数だけで分かる。$s=2$ で記録に要るのは $\lceil10b/3\rceil$ ビット、極限の核率は $8/3$。全反転の数を問わない $s=1$ の上限を逆に全ての $b$ で知れば (51) も得るが、$s=2$ の極限だけからは (51) を得ていない。

[紙上証明済み・査読通過] **同じ次数の二表が違う理由。** [n1034][n34] の $F_1=\{1,2,3\}$ も制限余次元は $(2,2,1,0)$ である。こちらは短い側で $\langle e_1,e_2,e_3\rangle$、長い側で第三成分を取り、一件で $d=1,t=3$。従って五次元のどこに置いても、この禁止差が六点以上の集合の差を丸ごと含むことはない。実際にその六択と八点の和は32通りに入らない。次数だけでは見えなかった差の形を同じ座標で検出する。さらに $F_2$ で $t$ の上限だけを代入しても、$t=2b,d=0$ を排除できず $s=2$ で三桁まで隠せるという弱い上限に戻る。次数と P の両方が要る。

[紙上証明済み・査読通過] **三件用記録の実装。** 入力を $(a_i,y_i)$、$a_i$ を4で割った値とする。以下の三項をそれぞれ2、4、4ビットで格納する。
$$
 (a_1-a_2-a_3+2l(y_1)\bmod4,\quad y_2+Py_1,\quad y_3+Qy_1).          \tag{54}
$$
全射であり、核の位数2の部分は上の $W$。各観測から二つずつ候補を読み、最大八通りで記録を照合する。15通りずつの観測と、零の場合を含む全ての差を検査した。記録を加減して再び同じ形式にできる。

<details>
<summary>一〜三件の基底、実際の三件用記録、二表の違い、段の重みを変えた整数最適値の全検査</summary>

```python
from itertools import product
def addall(cols):
    r=[0]
    for y in cols:r+=[x^y for x in r]
    return r
P=addall([0,0,15,12])
Q=addall([15,12,3,3])
p=lambda x: (x&5).bit_count()%2
f=lambda x:int(x in {1,2,4,8,15})
assert all((p(x)^f(x)^f(P[x])^f(Q[x]))==int(x!=0) for x in range(16))
assert all(int(x in (1,2,3))!=(x>>2) for x in range(1,8))
# Table from five-bit coordinates to (short,long) encoded as short+16*long.
psi=addall([17,18,20,24,31])
assert len(set(psi))==32 and psi[31]==16
D=[x for x in range(32) if x.bit_count()<=2]
assert {psi[x] for x in D}=={x+16*f(x) for x in range(16)}
def stats(b,W):
    H=addall([31<<(5*j) for j in range(b)])
    bad={sum(x<<(5*j) for j,x in enumerate(t)) for t in product(D,repeat=b)}
    assert set(W)&bad=={0}
    print('blocks, hidden vectors, flips',b,len(W),len(set(H)&set(W)))
    assert len(set(W))==4**b and len(set(H)&set(W))==2**(b-1)
stats(1,addall([7,25]))
stats(2,addall([1023,7,57,218]))
# raw=a*16+y, stored=(low quartet, high quartet, value mod 4)
def enc(i,j,k):
    x,y,z=i&15,j&15,k&15
    return (y^P[x]) | ((z^Q[x])<<4) | ((((i>>4)-(j>>4)-(k>>4)+2*p(x))%4)<<8)
def pack(*xs):
    return sum(x<<(5*j) for j,x in enumerate(xs))
def lift(u):
    v=psi[u]
    return (v&15)+2*(v&16)
stats(3,[pack(x,y,z) for x,y,z in product(range(32),repeat=3)
         if enc(lift(x),lift(y),lift(z))==0])
assert len({enc(*v) for v in product(range(64),repeat=3)})==1024
for xs in product(range(1,16),repeat=3):
    assert len({enc(*(v*(x+32*f(x)) for x,v in zip(xs,r)))
                for r in product(range(2),repeat=3)})==8
print('switches and collisions:',15**3,0)
for b in range(301):
    for s in range(1,10):
        best=max(min(2*b,b+3*d)+(s-1)*(b-d) for d in range(b+1))
        claim={1:2*b,2:8*b//3,3:3*b+b//3}.get(s,s*b)
        assert best==claim
        if s<=3:
            z,r=divmod(b,3)
            assert claim==z*(6+2*(s-1)) + [0,max(s,2),max(2*s,4+s-1)][r]
print('all b=0..300, s=1..9')
```

```text
blocks, hidden vectors, flips 1 4 1
blocks, hidden vectors, flips 2 16 2
blocks, hidden vectors, flips 3 64 4
switches and collisions: 3375 0
all b=0..300, s=1..9
```

</details>

<a id="mix9"></a>
### 29.3　異なる組織の検査を混ぜる

[開予想] **三元での例。** $\mathbb F_3^4$ の $A=\{0,e_1,e_2,e_3,e_4,(2,2,2,2)\}$ なら $x=81/6,\ q_3(x)=2$。$A-A$ は零と十五本の直線で、平面を含まない。一方 $(0,0,1,1),(1,2,0,1)$ を基底とする平面がこの差を原点以外で避ける。従って P が正しければこの入力を何件合わせても二桁ずつを要し、達成できる。部分空間を含むことからは一桁、体積では $\log_3 6$ 桁である。各直線で割って復元する C と、この六つを原因とする B の両方で使える。

[有限計算で支持された予想] **何を同じ入力と見てはいけないか。** 最後の点を $(1,1,1,1)$ に替えると、個数も差の個数も変わらないが、差には平面が四つある。こちらは平面で切る初等的な証明が通る。最初の例では $A-A$ 上に台を持ち原点で1となる三元多項式の最小次数が6で、二桁を要求するための次数4を超える。これは §27.2 の壁が別の標数でも生じる例である。

[開予想] **非線形で順序の効く変更。** 先の二元または三元の例で原因を $i$、対応する差を $a_i$、達成する商を $Q$ とする。元の状態 $s$ に任意の長さ $n$ の設定 $u\in\mathbb F_p^n$ を加える。原因は $(i,d)$、変化は
$$
 (s,u)\longmapsto (s+a_i,\ H_{i,Q(s)}(u+d)).
$$
$H$ は一般の置換表である。$s$ に応じて切り替わってよい。同じ新状態に至り得る異なる原因を全て区別すると、禁止差は $(A-A)\times\mathbb F_p^n$。第一成分の原因が違えば第二成分は $d$ を選んで一致させられ、同じなら旧設定の違いを $d$ で相殺するからである。よって同じ $x$ に対し P が要求する指数の対数は二元なら $3+n$、三元なら $2+n$ 桁。元の $Q(s),u$ があれば変更後の値から原因を確定できる。複数件をまとめる場合に、これを下回る方式を排除するのに P が要る。非公開で処理できる場合、この最小の記録を保持して原因だけ公開すれば、原因を所与に零漏洩となる。非線形な場合にマスクした前後の値を公開しても安全という結論は出していない。

[開予想] **混合。** 各素数ごとに適用できる例を選び、こちらの設定拡張を含む六択、全ての変位を区別する成分、全く区別不要な成分を任意の件数入れる。全てを区別する成分だけに台がある $J$ の元は零なので、その成分を落とす射影は $J$ 上で単射である。ほかの成分の禁止差に入る像も零しかない。区別不要な成分には全空間を自由に直和できる。従って P の下で各件の下界の和を (50) で得て、件ごとの写像の積で達成する。素数の違いだけで分かれる部分は初めから直積に分解できる。一方、同じ標数内での組替えは §21–24 で示したとおり一般には利得を生む。R16 で深さが混じる場合には (49) の同一の $W_p$ に対する検査までを主張する。

<details>
<summary>平面、差の全数、必要な次数、全旧状態・全原因での復元と順序交換の失敗</summary>

```python
from itertools import product

def plus(x,y,c=1):
    return tuple((a+c*b)%p for a,b in zip(x,y))
def linear(a,b,i,j):
    return tuple((i*x+j*y)%p for x,y in zip(a,b))
def span(x,y):
    return frozenset(linear(x,y,i,j) for i in range(p) for j in range(p))
def rank(rows):
    basis={}
    for row in rows:
        v=list(row)
        for j in range(len(v)):
            b=v[j]
            if b==0:continue
            if j not in basis:
                basis[j]=[(t*pow(b,-1,p))%p for t in v]
                break
            v=list(plus(v,basis[j],-b))
    return len(basis)
def simplex(n):
    return [(0,)*n]+[tuple(int(i==j) for i in range(n)) for j in range(n)]
def diffs(A):
    return {plus(a,b,-1) for a in A for b in A}
def mon(x,powers):
    t=1
    for a,b in zip(x,powers): t=t*a**b%p
    return t
p=3
V=list(product(range(p),repeat=4))
for value in (2,1):
    A=simplex(4)+[(value,)*4]
    D=diffs(A)
    planes={span(x,y) for x in D for y in D}
    count=sum(len(S)==9 and S<=D for S in planes)
    assert (len(D),count)==(31,0 if value==2 else 4)
    print('last, differences, planes',value,len(D),count)
    if value!=2:continue
    assert D&span((0,0,1,1),(1,2,0,1))=={V[0]}
    for d in (4,5,6):
        powers=[a for a in V if sum(a)<=d]
        rows=[[mon(x,a) for a in powers] for x in V if x not in D]
        r=rank(rows)
        ok=rank(rows+[[mon(V[0],a) for a in powers]])>r
        assert ok==(d==6)
        print('degree, rank, possible',d,r,ok)

for p in (2,3):
    n=5 if p==2 else 4
    A=simplex(n) if p==2 else simplex(n)+[(2,)*4]
    V=list(product(range(p),repeat=n))
    U=list(product(range(p),repeat=3))
    def Q(x):
        if p==2:
            return tuple(sum(a*(v>>j&1) for a,v in zip(x,[1,3,5,2,4]))%2
                         for j in range(3))
        return ((x[0]+x[2]-x[3])%3,(x[1]-x[2]+x[3])%3)
    assert len({Q(a) for a in A})==len(A)
    def H(i,q,u):
        if i==1 and q[0] and u in U[:2]:
            return U[1] if u==U[0] else U[0]
        return u
    def step(s,u,i,d):
        return plus(s,A[i]),H(i,Q(s),plus(u,d))
    def solve(q,u,t,v):
        i=next(j for j,a in enumerate(A) if Q(a)==plus(Q(t),q,-1))
        return i,plus(H(i,q,v),u,-1)
    states=0
    sources={}
    for s,u,i,d in product(V,U,range(6),U):
        t,v=step(s,u,i,d)
        assert solve(Q(s),u,t,v)==(i,d)
        states+=1
        sources.setdefault((t,v),[]).append(((s,u),(i,d)))
    # Every difference is already witnessed at one fixed final state.
    pre=sources[(V[0],U[0])]
    D={(plus(s,t,-1),plus(u,v,-1)) for (s,u),i in pre for (t,v),j in pre}
    assert D==set(product(diffs(A),U))
    x=next(s for s in V if Q(s)[0])
    f=lambda z: step(*z,1,U[0])
    g=lambda z: step(*z,0,U[p])
    z=(x,U[0])
    assert f(g(z))!=g(f(z))
    # A transposition of two points in dimension three is not affine.
    K=lambda u: H(1,Q(x),u)
    assert any(plus(K(plus(u,v)),K(U[0]))!=plus(K(u),K(v))
               for u,v in product(U,repeat=2))
    print('p, recoveries, prohibited including zero, order matters',p,states,len(D),True)
```

```text
last, differences, planes 2 31 0
degree, rank, possible 4 45 False
degree, rank, possible 5 50 False
degree, rank, possible 6 50 True
last, differences, planes 1 31 4
p, recoveries, prohibited including zero, order matters 2 12288 128 True
p, recoveries, prohibited including zero, order matters 3 354294 837 True
```

</details>

### 29.4　原因モジュールと実際に変わった箇所が一致しない場合

[紙上証明済み・査読通過] **状態によって変更箇所が入れ替わる Law。** 追加の変数を使わず、旧状態と新状態を結ぶ二部グラフを取る。旧状態 $s$ と新状態 $t$ は $t-s\in A$ のときだけ結ぶ。各頂点で接する六辺に、原因モジュールの六つの名前を重複なく付ける。名前ごとに可逆な変更 $f_i$ が定まる。どんな名付けでも、固定した新状態 $t$ の下の六つの旧状態は $t-A$。そのうちどの二つを一緒にしても原因を誤る。従って $D=A-A$ は変更の結果から必然的に出る。逆に $Q(s)$ と $t$ だけで該当辺が決まり、原因と、元の状態へ戻す具体的な逆操作が求まる。各組織、各時刻で別の名付けをしても同じである。任意の二部グラフでも、各 $t$ の下で違う回答を要する代表集合を選び、その全ての差の和集合を (50) の検査に使える。

[紙上証明済み・査読通過] 二元なら $Q$ の列を $1,3,5,2,4$、三元なら $Q(x)=(x_1+x_3-x_4,x_2-x_3+x_4)$ とする。元の名前は $A$ 中の番号で、零は正常。ある旧状態で $e_1,e_2$ に対応する名前を入れ替える。二元では $Q$ の第1・第3ビットが両方1のとき、三元では $Q$ の二成分の和が1のときである。条件は $e_1-e_2$ 方向に不変だから新状態側でもこの二本が同時に入れ替わる。変更は非線形で、名前を固定しても順序を交換できない。状態の番号を一括で付け替えても可換な平行移動にはならない。二元では差に三次元空間はなく、三元では差に平面がない。従ってこの場合にも、部分空間の含有だけで必要な三桁・二桁を導くことはできない。

[紙上証明済み・査読通過] **公開方式の選び分け。** 変更前後の $Q$ の差は原因1だけを固定しても二種類の値を取る。§28.3 の共通マスクで両時点を公開すれば、原因を所与にしても旧状態の情報が漏れる。このときは保護された側で旧記録と新しい入力を照合し、原因とその逆操作の名前だけを出す。旧状態そのものを公開の出力に加えるなら、その分も漏洩に入る。

<details>
<summary>変わる箇所の分岐、非可換性、変更からの全復元、前後を公開したとき残る二通りの区別</summary>

```python
from itertools import product
def add(x,y,c=1):
    return tuple((u+c*v)%p for u,v in zip(x,y))
def directions(B):
    return {add(x,y,-1) for x,y in product(B,repeat=2)}
for p,n in ((2,5),(3,4)):
    X=list(product(range(p),repeat=n))
    A=[X[0]]+[tuple(int(i==j) for i in range(n)) for j in range(n)]
    if p==3:A.append((2,)*4)
    def Q(x):
        if p==2:
            return tuple(sum(a*(v>>j&1) for a,v in zip(x,[1,3,5,2,4]))%2
                         for j in range(3))
        return ((x[0]+x[2]-x[3])%3,(x[1]-x[2]+x[3])%3)
    def switch(x):
        q=Q(x)
        return (q[0]*q[2] if p==2 else sum(q)%3==1)
    def step(i,x):
        if i in (1,2) and switch(x):i=3-i
        return add(x,A[i])
    maps=[{step(i,x):x for x in X} for i in range(6)]
    assert all(len(m)==len(X) for m in maps)
    assert any(add(step(1,add(x,y)),step(1,X[0]))!=add(step(1,x),step(1,y))
               for x,y in product(X,repeat=2))
    assert any(step(i,step(j,x))!=step(j,step(i,x))
               for x in X for i,j in product(range(1,6),repeat=2))
    D=set()
    for t in X:
        pre=[m[t] for m in maps]
        D|=directions(pre)
        assert len(set(map(Q,pre)))==6
        for j,x in enumerate(pre):
            answers=[i for i,m in enumerate(maps) if Q(m[t])==Q(x)]
            assert answers==[j] and maps[j][t]==x
    assert D==directions(A)
    # A shared mask before/after would reveal state-dependent changes.
    deltas={add(Q(step(1,x)),Q(x),-1) for x in X}
    assert len(deltas)==2
    print('p, exact repairs, differences, distinct public changes per cause 1',
          p,6*len(X),len(D),len(deltas))
```

```text
p, exact repairs, differences, distinct public changes per cause 1 2 192 16 2
p, exact repairs, differences, distinct public changes per cause 1 3 486 31 2
```

</details>

<a id="five9"></a>
## 30　R16 の五件を、極限予想を使わず調べる

### 30.1　原点を残す二つの式

[有限計算で支持された予想] **五件の値。** $s=2$ で最大の $\log|J|$ は13、従って最小記録は17ビット。ここではこの主張だけを、(41) の一般形も極限の値も仮定せずに検査する。既知の一、二、三、四、六件の間で残っていた一件である。三件と二件を並べれば13になる。以下は14を排除するための手順であり、五件の全ての $d$ で $t\le10$ を確かめるものではない。

[紙上証明済み・査読通過] **[n1034 §12.2][n34] から使う上限。** 四件で $t\ge9$ なら (52) より $d\ge2$ なので、全反転と零だけの非零語は高々3。そこでの指標の非負性から
$$
       0\le 587454528+3\cdot6415008-(2^9-4)1199688<0 .
$$
従って四件では $t\le8$。六件の同種の上限と一件の追加により、五件で14に達するなら $d=2,t=11,m=8$ である。ここからは列の分類を改めて行う。

[紙上証明済み・査読通過] **列の多重度は三種類。** (52) の二出力を $F^{(1)},F^{(2)}$ とすると $(1+F^{(1)})(1+F^{(2)})$ の八変数全てを含む項の係数は1である。$\phi$ の最高次項は四変数の積なので、この係数は
$$
   \sum_{i<j}\det(g_i,g_j)\det\begin{pmatrix}P_i\\P_j\end{pmatrix}=1
       \quad\text{in }\mathbb F_2 .
$$
二つの射影で八次元に単射になる対があり、その列も独立である。零列があればその一件を落としてもこの対と (52) は残り、四件で $t=8+4-2=10$ となり矛盾する。同じ非零列が四本以上なら、それを消す一次形式を出力に掛けると、高々一項の $\phi$ と一次式になる。残った短い射影を $\phi$ が消える平面 $\langle e_1+e_2,e_1+e_3\rangle$ に制限し、一次式も消せば五次元以上ある。残る一出力は次数4以下だから、その空間の原点だけを零点にはできない。従って同じ列は高々三本である。

[反証済み no-go] **原典の列挙に足す場合。** [n1034 §12.2][n34] 末尾の列挙では $(3,2,0),(2,2,1)$ が挙がるが、ここまでの条件では $(3,1,1)$ も残る。実際、列を $(1,0)$ 三本、$(0,1),(1,1)$ の順に取り、四ビットずつの $x,y$ に対し射影を $x,x,x,y,x+y$ とすれば、上の和には1が七回現れる。一次項を零にすれば $x=0,y=e_1+e_2$ も零点になるので、これは (52) の解ではない。行列式の必要条件から二種類に限る推論だけを退ける。

[紙上証明済み・査読通過] **残る検査の分け方。** $(3,2,0)$ では三項と二項に分け、$(2,2,1)$ では一つしかない列を二つの出力に共通な $(1,1)$ とする。これらは第一式が三項、第二式が残る二項と高々一項の共有分なので §§30.2–3 で扱える。$(3,1,1)$ は [§30.4](#three-one-one) で別に扱う。

[紙上証明済み・査読通過] **五射影全てが全射。** 一つでも $W$ の像が $E$ の超平面に入れば、六択のうち三点以上がその超平面の同じ剰余類にある。その三点の差は超平面内に二次元空間を張り、その全点が禁止差。五件のうちこの位置の値をそこへ制限しても $W$ の次元は高々2しか下がらない。この一件を捨てる写像は単射であり、残る四件で禁止差を避ける。すると四件で9次元以上となり矛盾する。従って全ての短い射影 $P_i$ も階数4である。

[紙上証明済み・査読通過] **写像を選ばず核と極形式を選ぶ。** $\chi_U$ を部分空間の指示関数とする。四桁の表は
$$
 \phi(x)=1+\chi_{\{0\}}(x)+\sum_{i<j}x_i x_j .
$$
二次の部分の極形式は対角が零、他が1の非退化交代形式である。従って $K_i=\ker P_i$ を決めると、$\phi(P_i z)$ は一次式を除いて $1+\chi_{K_i}+q_i$。ここで $q_i$ は極形式の根基が $K_i$ の二次形式で、八つの標準基底で零になるものを選ぶ。この正規化の後に $q_i$ 自身が $K_i$ 上で零になるとは限らない。極形式の同じ二次式の差は一次式で、二出力それぞれの自由な一次項に吸収できる。商の四基底で上三角を $a,b,c,d',e,f$ の順に取れば非退化の条件は $af+be+cd'=1$。28通りであり、全て交代形式の基底の取り替えで実現できる。

### 30.2　三つの核を同時に調べる

[紙上証明済み・査読通過] **41型。** 最初の三つの核を並べる。三重共通部分の次元を $a$、$K_i$ 以外の二つの交わりで三重共通部分を除いた次元を $t_i$ とする。共通部分の基底を取り、各対だけで共有する軸を取る。これらは独立。例えば三つの対から一項ずつ取った和が共通部分に入るなら、どの二項も残り一項が外れていた核に入るから、残りも共通部分に入る。

[紙上証明済み・査読通過] これらの軸で割ると三つの像のうちどの二つも交わりは零である。実際、二つの代表の差が先の軸の和なら、各軸をどちらか一方に振り分けて元の共通部分に戻せる。三つの像から一つずつ取って和が零となる関係の空間の次元を $h$ とすると、この空間はどの像にも単射で写る。関係ごとに代表を調整して元の空間でも和を零にできる。よって関係の基底一つにつき二軸 $v,w$ を置き、三つの核に $v,w,v+w$ を入れる。各核で今までの軸を基底まで延ばすと他の関係はない。必要な個別の軸と未使用の軸の数はそれぞれ
$$
 4-a-\sum_{j\ne i}t_j-h,\qquad 2a+\sum_i t_i+h-4 .
$$
両方とも非負で、$t_i$ を小さい順にすると41型。どの核の項を共有するかは後から三通り全てを検査する。

[紙上証明済み・査読通過] **第一式。** $q=q_1+q_2+q_3$ の相異なる値を全て取り、一次式 $\lambda$ は256通り。第一式の零点集合 $Z$ の指示関数は
$$
           \chi_Z=\chi_{K_1}+\chi_{K_2}+\chi_{K_3}+q+\lambda .
$$
各基底変換は核三つを置換し、二度行うと恒等になることを検査してから使った。`orbits` はまず一次式を除いて $q$ を動かす。その際、既に訪問した値へ行く道が二本あれば、行きと帰りをつないで出発点の256通りの一次式のうち同一視できる組を得る。`back` は訪問した値での一次式の番号を出発点での番号に戻す置換。対称性を全て発見する必要はない。各代表で共有項を置くときには、同じ $q$ を与える分解の中でその項にあり得る $q_i$ を全て取り直す。

### 30.3　第二式の全探索を小さくする

[紙上証明済み・査読通過] **四次元の早期除外。** 共有がなければ $Z$ がどれかの $K_i$ を含むとき、共有があればその $K_i$ を含むときに除外できる。第二式はその四次元空間上で二つの $\phi$ と一次式だけで原点を切り出す必要がある。これは §26.1 に反する。実際、その二つの写像と一次式を合わせると単射であり（二つの写像だけで単射とは限らない）、四変数を短い二枠に送り、長い二ビットの和を一次式にして両方の持ち上げを取ると、禁止差を避ける五次元が二件で得られてしまう。

[紙上証明済み・査読通過] **残る二核の照合。** 新しい核を $U,V$、共有があるときの添字を $i$ とする。$Z$ 上で第二式は $1+\chi_{\{0\}}$ と一致しなければならない。従って $Z$ への制限を取り、アフィン関数を法として
$$
    (\chi_U+q_U)+(\chi_V+q_V)
       \equiv\chi_{\{0\}}+
       \begin{cases}
           0&\text{共有なし},\\
           \chi_{K_i}+q_i&\text{共有あり}.
       \end{cases}                                                  \tag{55}
$$
定数項は原点で指定される。次の三段階で候補を落とす。

1. $Z$ との交わりの大きい超平面を選ぶ。$U,V$ がこの超平面に切り出すのは三次元または四次元で計23,622通り。二次以下の関数を法とすれば、切片の指示関数だけで比較できる。各残りに対し足して右辺になる相手を探す。
2. 通った切片だけを八次元に戻す。三次元の切片には16通り、四次元なら一通りで、候補総数は片側200,787通り。$Z$ 全体で再び二次以下を法として照合する。
3. さらに残った組で、各28通りの二次形式と、共有があれば許された全ての $q_i$ を使い、アフィン関数だけを法として (55) を調べる。いずれも制限した真理値表を二元の行基本変形で簡約する。

[有限計算で支持された予想] **多重度 $(3,2,0),(2,2,1)$ の検算結果。** 41型の第一式の代表は計22,473個。うち 22,305個で (55) の探索まで進み、解は零。比較のため、解があるように作った右辺八つを同じ三段階で全て通した。また六項に増やすと、前半四変数と後半四変数に三つずつ、和の消える非退化極形式を使って原点を切り出せることも確かめた。五件で最も難しい組を含めて、検算は数十分を要することがある。`CASES` を一つに絞って各型を別々に再現できる。

<details>
<summary>五件の核三つの分類、対称性、一次項、残る二核の照合、解がある対照入力の再現</summary>

```python
"""F2^8. A function is an integer with its value at x in bit x.
Kernels of rank-four maps have dimension four. Index 1 as a mask
means the indicator of {0}, low the constant one. Python 3.10+.
A full run can take tens of minutes. For a slice change CASES below.
"""
from itertools import combinations_with_replacement, product, combinations, permutations
from functools import lru_cache, reduce
from operator import xor
from multiprocessing import get_context, get_all_start_methods

CASES=range(41)

xs=range(256)
e=[1<<i for i in range(8)]
low=(1<<256)-1
def addall(v):
    a=[0]
    for x in v:a+=[y^x for y in a]
    return a
def mask(S):return sum(1<<i for i in S)
lin=addall([mask(x for x in xs if x&b) for b in e])
pm=bytes(xs)
def linear(q):return sum(b for b in e if q>>b&1)

# Canonical triples of kernels. t[i] counts axes in the other two only.
def triples():
    for a in range(5):
        for t in combinations_with_replacement(range(5-a),3):
            for h in range(5-a-t[1]-t[2]):
                if 2*a+sum(t)+h>=4:yield a,t,h

def subspaces(a,t,h):
    K=[list(e[:a]) for _ in range(3)]
    n=a
    for i,c in enumerate(t):
        for j in range(3):
            if j!=i:K[j]+=e[n:n+c]
        n+=c
    for i in range(3):
        c=4-len(K[i])-h
        K[i]+=e[n:n+c];n+=c
    for i in range(h):
        K[0].append(e[n+i])
        K[1].append(e[n+i+h])
        K[2].append(e[n+i]^e[n+i+h])
    return K,n

def dual(k):
    c=[]
    for b in xs:
        if all((x&b).bit_count()%2==0 for x in k) and b not in addall(c):c.append(b)
    return c

@lru_cache(None)
def forms(k):
    l=dual(k);assert len(l)==4
    p=[lin[i]&lin[j] for i,j in combinations(l,2)]
    result=[]
    for i,q in enumerate(addall(p)):
        if (((i>>0)&(i>>5))^((i>>1)&(i>>4))^((i>>2)&(i>>3)))&1:
            result.append(q^lin[linear(q)])
    assert len(set(result))==28
    return set(result)

# Use any subgroup preserving the unordered triple. Every proposed
# generator below is checked to permute the three kernels.
def basegens(K,h,n):
    A=e[:n]+e[n+2*h:]
    B=[e[n+i] for i in range(2*h)]
    C=[B[i]^B[i+h] for i in range(h)]
    S=[set(addall(k)) for k in K]
    for u,l in product(A+B+C,repeat=2):
        if (u&l).bit_count()%2:continue
        if all(u in v or all(not ((l&x).bit_count()%2) for x in k) for k,v in zip(K,S)):
            yield [(u,l)]
    for i,j in permutations(range(h),2):
        yield [(B[i],B[j]),(B[i+h],B[j+h])]

@lru_cache(None)
def gen(x):
    data=[(tuple(w for w in e if w&u),lin[l]) for u,l in x]
    def trans(q):
        for swaps,g in data:
            a=q
            for b in swaps:
                a=(a>>b)&(low^lin[b]) | ((a<<b)&lin[b])
            q^=g&(q^a)
        return q
    p=bytes(linear(trans(q)) for q in lin)
    table=[bytes(y^z for y in p) for z in xs]
    return trans,table

def sym(K,h,n):
    yield from basegens(K,h,n)
    S=[set(addall(k)) for k in K]
    sig=lambda x:tuple(i for i in range(3) if x in S[i])
    for i,j in combinations(range(3),2):
        if len(S[i]&S[3-i-j])!=len(S[j]&S[3-i-j]):continue
        q=[]
        for both in (False,True):
            u,v=([x for x in e[:n] if (k in sig(x))!=both and len(sig(x))==1+both] for k in (i,j))
            assert len(u)==len(v)
            q.extend((a^b,a^b) for a,b in zip(u,v))
        for a,b in zip(e[n:n+h],e[n+h:n+2*h]):
            q.append({(0,1):(a^b,a^b),(0,2):(b,a),(1,2):(a,b)}[i,j])
        if q:yield q

# First take orbits modulo linear functions, then orbits of the 256
# linear additions. back[q] transports their labels to the orbit root.
# Each edge joining two visited vertices identifies root labels.
def orbits(K,h,n):
    G=[gen(tuple(x)) for x in sym(K,h,n)]
    a=sorted(mask(addall(k)) for k in K)
    for tr,T in G:
        assert sorted(tr(v) for v in a)==a
        assert all(tr(tr(v))==v for v in lin)
    S={0}
    for k in K:S={x^y for x in S for y in forms(tuple(k))}
    while S:
        base=min(S)
        back={base:pm}
        labels=pm
        Q=[base]
        for q in Q:
            S.remove(q)
            for tr,T in G:
                y=tr(q)
                j=linear(y)
                r=y^lin[j]
                if r not in back:
                    Q.append(r)
                    back[r]=T[linear(tr(r))].translate(back[q])
                else:
                    a=back[q].translate(labels)
                    b=T[j].translate(back[r]).translate(labels)
                    if a!=b:
                        for v,w in zip(a,b):
                            i,j=labels[v],labels[w]
                            if i!=j:
                                if i<j:i,j=j,i
                                labels=labels.replace(bytes([i]),bytes([j]))
        yield base,sorted(set(labels))

# All subspaces from echelon bases and their sections at bit 7 = 0.
def spaces(m,d):
    for piv in combinations(range(m),d):
        masks=[addall([1<<j for j in range(i+1,m) if j not in piv]) for i in piv]
        for v in product(*masks):
            yield tuple(x|(1<<i) for i,x in zip(piv,v))

def setup():
    global sections,all8,masks,extensions
    sections=[v for d in (3,4) for v in spaces(7,d)]
    all8=list(spaces(8,4))
    assert len(sections)==23622 and len(all8)==200787
    masks=[mask(addall(s)) for s in all8]
    index={mask(addall(s)):i for i,s in enumerate(sections)}
    extensions=[[] for _ in sections]
    for j,w in enumerate(masks):
        extensions[index[w&((1<<128)-1)]].append(j)
    assert all(len(ls)==(16 if len(s)==3 else 1) for s,ls in zip(sections,extensions))

# Change coordinates to put many points of Z on a hyperplane.
def reorder(Z):
    a=max(range(1,256),key=lambda x:(Z&~lin[x]).bit_count())
    h=a&-a
    return addall([x^(h if x&a else 0) for x in e if x!=h]+[h])
def change(table,p):
    return sum(((table>>y)&1)<<i for i,y in enumerate(p))

# Residue of a truth table modulo restricted low degree polynomials.
def pivots(Z,m=8,degree=2):
    rows=[]
    for d in range(degree+1):
        for t in combinations(e[:m],d):
            v=reduce(lambda x,i:x&lin[i],t,Z)
            for p,w in rows:
                if v&p:v^=w
            if v:rows.append((v&-v,v))
    return rows
def proj(Z,v,rows):
    v&=Z
    for p,w in rows:
        if v&p:v^=w
    return v

# On a hyperplane, bucket all possible sections by their residue.
# For 4-spaces in dimension 8, a section has dimension 3 or 4.
def initial(Z,targets):
    H=Z&((1<<128)-1)
    rows=pivots(H,7)
    V=[proj(H,1<<i,rows) for i in range(128)]
    values=[]
    for s in sections:
        x,y,z=s[:3]
        a=V[0]^V[x]^V[y]^V[x^y]^V[z]^V[x^z]^V[y^z]^V[x^y^z]
        if len(s)==4:
            u=s[3]
            a^=V[u]^V[u^x]^V[u^y]^V[u^x^y]
            u^=z
            a^=V[u]^V[u^x]^V[u^y]^V[u^x^y]
        values.append(a)
    S=set(values)
    pairs=[]
    for w in targets:
        b=proj(H,w,rows)
        pairs.extend((w,x,x^b) for x in S if x<=(x^b) and (x^b) in S)
    if not pairs:return
    need={x:[] for _,a,b in pairs for x in (a,b)}
    for j,a in enumerate(values):
        if a in need:need[a].extend(extensions[j])
    for w,x,y in pairs:yield w,need[x],need[y]

# Compute all 28 possible quadratic parts from the dual echelon basis.
@lru_cache(None)
def options(j):
    s=all8[j]
    b=[k&-k for k in s]
    A=[x+sum(t for y,t in zip(s,b) if y&x) for x in e if x not in b]
    pairs=[lin[x]&lin[y] for x,y in combinations(A,2)]
    return [q^lin[linear(q)] for i,q in enumerate(addall(pairs))
            if ((i&(i>>5))^((i>>1)&(i>>4))^((i>>2)&(i>>3)))&1]

# Recheck candidates in dimension 8 modulo degree two, then with
# their permitted quadratic parts modulo affine functions.
def possible(Z,targets):
    rows=pivots(Z)
    rr=pivots(Z,degree=1)
    coarse={};fine={}
    def bucket(ids):
        out={}
        for j in ids:
            if j not in coarse:
                coarse[j]=proj(Z,masks[j],rows)
            out.setdefault(coarse[j],[]).append(j)
        return out
    def choices(ids):
        for j in ids:
            if j not in fine:
                fine[j]=[proj(Z,masks[j]^q,rr) for q in options(j)]
            yield from fine[j]
    wanted={w:[proj(Z,w^q,rr) for q in C] for w,C in targets.items()}
    for w,lhs,rhs in initial(Z,targets):
        a,b=bucket(lhs),bucket(rhs)
        if len(a)>len(b):a,b=b,a
        t=proj(Z,w,rows)
        for x,I in a.items():
            J=b.get(t^x)
            if not J:continue
            if len(I)>len(J):I,J=J,I
            allowed=set(choices(J))
            if any((u^v) in allowed for u in choices(I) for v in wanted[w]):
                return True
    return False

def maincase(i):
    a,t,h=list(triples())[i]
    K,n=subspaces(a,t,h)
    A=[mask(addall(k)) for k in K]
    pools=[forms(tuple(k)) for k in K]
    count=queries=0
    for q,labels in orbits(K,h,n):
        Cs=[]
        for j in range(3):
            Q,R,S=pools[j],pools[(j+1)%3],pools[(j+2)%3]
            Cs.append({v for v in Q if any(q^v^x in S for x in R)})
            assert Cs[-1]
        for j in labels:
            count+=1
            Z=reduce(xor,A)^q^lin[j]
            p=reorder(Z)
            targets={}
            if not any(v&Z==v for v in A):
                targets[1]={0}
            for v,C in zip(A,Cs):
                if v&Z!=v:
                    targets.setdefault(change(v^1,p),set()).update(change(c,p) for c in C)
            if not targets:continue
            queries+=1
            assert not possible(change(Z,p),targets),(i,q,j)
    return count,queries

def selftest():
    # Positive controls with a prescribed nonconstant right hand side.
    from random import Random
    rng=Random(148)
    for _ in range(8):
        a,b,c=(rng.randrange(len(all8)) for _ in range(3))
        for j in (a,b,c):assert set(options(j))==forms(all8[j])
        v,w,r=(rng.choice(options(j)) for j in (a,b,c))
        Z=rng.getrandbits(256)|1
        target=masks[a]^masks[b]^v^w^r^lin[rng.randrange(256)]
        assert possible(Z,{target:{r}})
    # Six terms can isolate the origin. Put three on each half,
    # each time with three nonsingular forms whose sum is zero.
    axes=[tuple(e[:4]),tuple(e[4:])]
    for s in axes:
        Q=forms(s)
        assert any(r^t in Q for r in Q for t in Q)
    assert mask(addall(axes[0]))&mask(addall(axes[1]))==1

if __name__=='__main__':
    setup()
    selftest()
    print('positive controls OK',flush=True)
    if 'fork' in get_all_start_methods():
        with get_context('fork').Pool(3) as pool:
            counts=pool.map(maincase,CASES,chunksize=1)
    else:
        counts=list(map(maincase,CASES))
    print('representatives', [c for c,q in counts])
    print('total, searched, successful',sum(c for c,q in counts),sum(q for c,q in counts),0)
```

```text
positive controls OK
representatives [101, 616, 400, 79, 14, 1396, 1089, 80, 168, 1153, 205, 766, 545, 108, 277, 35, 1657, 108, 3552, 784, 334, 382, 42, 1606, 1223, 439, 601, 142, 184, 1180, 1063, 114, 1070, 375, 84, 225, 37, 163, 24, 42, 10]
total, searched, successful 22473 22305 0
```

</details>

<a id="three-one-one"></a>
### 30.4　残る多重度 $(3,1,1)$ は、二項の式から調べる

[紙上証明済み・査読通過] 三本ある列を $(1,0)^\top$ に取り、残る二つを $(0,1)^\top,(1,1)^\top$ とする。今度は二項と四項。二項の式の零点集合を $Z$ とすると、$Z$ 上で四項の式が $1+\chi_{\{0\}}$ と一致することが必要である。二項に使う核を順に $K_4,K_5$ とすると
$$
 \begin{aligned}
 \chi_Z &= 1+\chi_{K_4}+\chi_{K_5}+q_4+q_5+\lambda,\\
 \sum_{i=1}^3(\chi_{K_i}+q_i)
   &\equiv \chi_{\{0\}}+\chi_{K_5}+q_5
       \quad\text{（} Z \text{ 上、アフィン関数を法として）}.
 \end{aligned}                                                       \tag{55a}
$$
第一式の $\lambda$ は任意の一次式。第二式では定数項は原点で決まる。$q_5$ は第一式で使ったものを再度使う。

1. 二つの核を順序付きで固定する。共通の基底を各々の基底に延ばせば、同時の座標変換を除いて交わりの次元 $0,\ldots,4$ だけで決まる。各々28個の二次形式と256個の一次式で $\chi_Z$ の全候補を作る。両方の核を各々保つ座標加算によって移り合う真理値表は、代表を一つ残せばよい。変換によって二次形式に生じる一次項は $\lambda$ に入る。各代表では和 $q_4+q_5$ に整合する全ての $q_5$ を取り直す。
2. 六次元、七次元、八次元の順に、二次以下を法として第二式を調べる。入れ子にした各空間と $Z$ との交わりで比較する。四次元の核が切り出す部分空間の次元は、$n$ 次元では $n-4$ 以上4以下。六次元での2,697通りを同じ剰余ごとにまとめ、二個を足して必要な第三の剰余を探す。重複も許す。次に各剰余を与える全ての切片の延長を試す。大きい方での一致は制限しても保たれるから、この検査で必要な組は消えない。
3. 八次元まで残った各剰余の三つ組に対して、それぞれの剰余を与えた**全ての核**に戻る。極形式を各28通り試して一次以下を法とした集合を作り、二つの値と右辺から求めた第三の値が集合にあるかを調べる。元の $Z$ 上で (55a) そのものを課すのはこの最後の段階である。

[有限計算で支持された予想] **結果。** 交わりの次元ごとに4、11、30、20、10、計75個の代表を得た。六、七、八次元の検査を通る代表は順に15、13、5個。最後の5個で二次以下を法とした剰余の三つ組は、順に28、810、810、113,152、113,152組。一つも (55a) を満たさなかった。検査の向きを確かめるため、三つの核、許される二次形式とアフィン関数から作った右辺で、解のある三つの対照も通した。これと (55) で列の**三種類の多重度**を尽くす。従って五件で14を達成する解は見つからず、構成の13と一致した。この有限計算を (51) の前提には用いていない。

<details>
<summary>多重度 (3,1,1) の全探索。二項の真理値表の全軌道と四項の照合、既知の解を入れた対照</summary>

```python
# R16. Three copies of 10, one of 01, one of 11.
# Coefficient i of a truth table is stored in bit i, including i=0.
from itertools import combinations,product
from functools import lru_cache
from collections import defaultdict,Counter
e=[1<<i for i in range(8)]
def span(bs):
    a=[0]
    for b in bs:a+=[x^b for x in a]
    return a
def mask(A):return sum(1<<x for x in A)
low=mask(range(256))
lin=span([mask(x for x in range(256) if x&b) for b in e])

def spaces(n,d):
    for piv in combinations(range(n),d):
        free=[span([1<<j for j in range(i+1,n) if j not in piv]) for i in piv]
        for v in product(*free):
            yield tuple(x|(1<<i) for i,x in zip(piv,v))

# Obtain a dual basis of the quotient from an echelon basis.
def forms(K):
    P=[v&-v for v in K]
    A=[x+sum(t for y,t in zip(K,P) if y&x) for x in e if x not in P]
    parts=[lin[u]&lin[v] for u,v in combinations(A,2)]
    for i,q in enumerate(span(parts)):
        if ((i&(i>>5))^((i>>1)&(i>>4))^((i>>2)&(i>>3)))&1:
            yield q^lin[sum(v for v in e if q>>v&1)]

# Fix the two kernels K_4,K_5 individually. Traverse the orbit
# of each actual first function under elementary coordinate additions.
def cases():
    for a in range(5):
        K=[tuple(e[:4]),tuple(e[:a]+e[4:8-a])]
        A,B=[mask(span(k)) for k in K]
        X,Y=[set(forms(k)) for k in K]
        assert len(X)==len(Y)==28
        moves=[]
        for v in e:
            for u in e:
                if u!=v and all(u not in k or v in k for k in K):
                    M=lin[u]&(low^lin[v])
                    moves.append((v,M))
        seen=set()
        S={x^y for x in X for y in Y}
        for q in sorted(S):
            targets=[1^B^y for y in Y if q^y in X]
            for l in lin:
                f=A^B^q^l
                if f in seen:continue
                orbit=[f];seen.add(f)
                for g in orbit:
                    for v,M in moves:
                        t=(g^(g>>v))&M
                        w=g^t^(t<<v)
                        if w not in seen:
                            seen.add(w);orbit.append(w)
                yield a,low^f,targets
        assert len(seen)==len(S)*256

def putfirst(Z,C):
    for n in (8,7):
        H=Z&((1<<(1<<n))-1)
        a=max(range(1,1<<n),key=lambda b:(H&~lin[b]).bit_count())
        h=a&-a
        p=span([v^(h if a&v else 0) for v in e[:n] if v!=h]+[h]+e[n:])
        assert len(set(p))==256
        def ch(w):return mask(i for i,x in enumerate(p) if w>>x&1)
        Z=ch(Z);C=list(map(ch,C))
    return Z,C

# Project to the quotient by polynomials of degree <= d on H.
def reduce_on(H,n,d):
    rows={}
    for i in range(d+1):
        for c in combinations(e[:n],i):
            v=H
            for j in c:v&=lin[j]
            while v:
                p=v&-v
                if p not in rows:
                    rows[p]=v;break
                v^=rows[p]
    E=sorted(rows.items())
    def red(v):
        v&=H
        for p,w in E:
            if v&p:v^=w
        return v
    return red

def lift(vals,t):
    A,B,C=sorted(vals,key=len)
    for u in A:
        a=t^u
        for v in B:
            w=a^v
            if w in C:yield tuple(sorted((u,v,w)))

@lru_cache(None)
def level(n):
    d={mask(span(k)):k for i in range(n-4,5) for k in spaces(n,i)}
    assert len(d)=={6:2697,7:23622,8:200787}[n]
    return d

def check(Z,C):
    Z,C=putfirst(Z,C)
    counts=[0]*4
    prev=None
    for n in (6,7,8):
        H=Z&((1<<(1<<n))-1)
        red=reduce_on(H,n,2)
        t=red(C[0])
        assert all(red(c)==t for c in C)
        vals={v:red(v) for v in level(n)}
        if n==6:
            V=set(vals.values())
            A=sorted(V)
            triples=set()
            for j,u in enumerate(A):
                b=t^u
                for v in A[j:]:
                    w=b^v
                    if v<=w and w in V:triples.add((u,v,w))
        else:
            ext=defaultdict(set)
            for v,x in vals.items():ext[prev[v&small]].add(x)
            triples={z for k in triples for z in lift([ext[x] for x in k],t)}
        counts[n-6]=len(triples)
        if not triples:return counts
        prev=vals;small=(1<<(1<<n))-1

    red=reduce_on(Z,8,1)
    need={x for k in triples for x in k}
    choices={x:set() for x in need}
    for v,x in vals.items():
        if x in need:
            choices[x].update(red(v^q) for q in forms(level(8)[v]))
    T={red(c) for c in C}
    for k in triples:
        A,B,D=sorted([choices[x] for x in k],key=len)
        for t in T:
            if any((a^b^t) in D for a in A for b in B):
                counts[3]=1
                return counts
    return counts

def positive():
    from random import Random
    R=Random(311)
    keys=list(level(8))
    for _ in range(3):
        Z=1|R.getrandbits(256)
        v=lin[R.randrange(256)]^low
        for u in R.sample(keys,3):
            v^=u^R.choice(list(forms(level(8)[u])))
        assert check(Z,[v])[3]==1

if __name__=='__main__':
    P=list(cases())
    print('pair types',sorted(Counter(a for a,z,c in P).items()),flush=True)
    hits=[0]*4
    for i,(a,z,c) in enumerate(P):
        v=check(z,c)
        for j,x in enumerate(v):hits[j]+=int(x>0)
        if v[2]:print(i,a,z.bit_count(),v,flush=True)
        assert not v[3]
    print('nonempty tests by level',hits,flush=True)
    positive()
    print('positive controls OK')
```

```text
pair types [(0, 4), (1, 11), (2, 30), (3, 20), (4, 10)]
0 0 130 [3996, 923, 28, 0]
1 0 122 [880, 315, 810, 0]
2 0 122 [880, 315, 810, 0]
26 2 112 [3228, 10880, 113152, 0]
35 2 112 [3228, 10880, 113152, 0]
nonempty tests by level [15, 13, 5, 0]
positive controls OK
```

</details>

<a id="deploy9"></a>
## 31　実装の選択　どの発行元まで原本を残すか

### 31.1　固定する仕事と選択肢

[開予想] **先に決めたいこと。** [第5回](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8639#issuecomment-8253984093) と [第7回](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8639#issuecomment-8254330246) の費用規則で、発行元を移行後に廃止してよいかを問う。一つの発行元が一件でも必要なら、権限、読出し口、過去の版を保持し、障害訓練で応答できなくてはならない。通常時の転送量が小さくてもこの責任は残る。次の二業務を別々に評価する。両方とも主な判断は **原本の保持が必要な発行元の最小数** と、それを実現するのに組織をまたいで記録を作る必要があるかである。数値は設計例であり、導入実績や料金調査ではない。

[開予想] $N$ 発行元、各 $T$ 時点、$b=NT$。各時点は別々の機器・版の検査結果でもよく、全ての組合せを受け付ける。訂正の二枝と共通の基準から、差分を重ねた結果を元の記録と同じ型で作る（§28.1）。例えば、ある時刻に遡って設定差を反映させた二つの集計から、重複する基準分を一度引く。全版でこの操作を提供し、後でどの版を照合するか決まる。ここで数えるのは各確定版の必要量で、生成中の入力版と出力版は別に数える。二つの訂正が意味上衝突するかの検出は別の仕事である。

| | B　結合障害の診断 | C　移行先からの復元 |
| --- | --- | --- |
| 元の情報 | 五つの非公開フラグ。旧値 $s$、正常または一箇所の変更。新値は保護された側に入る | 世代番号を4で割った余りと四つのフラグ。元の六ビットは記録後に廃棄可 |
| 後で判明するもの | 正常を含む六つのうちどの原因だったかを新値と旧記録から返す。各時点で異なってよい | 一件ずつ R16 の15通りのうちどれで割ったかと、五ビットの剰余が届く。選択は各件独立に任意 |
| 必須の出力 | 許可された原因名・取消し操作。公開した全履歴からの追加漏洩を $I_*$ ビット以下 | 全件の元の値。切替列を先取りしない |
| 持越し | 公開全履歴のほかに、最大 $h$ ビットの私的な記録。保持するマスク、内部の対応表、別部署に移した分も含む | 全方式を合わせ最大 $K$ ビット。別の機器への退避や復元用の副表も含む |
| 退避先 | 最大 $r$ 発行元について各 $5T$ ビットの旧原本を残せる | 最大 $r$ 発行元について各 $6T$ ビットの旧原本を残せる |

[開予想] **どちらでも使えるもの。** 全件の一括処理、圧縮、分岐、可変長表現、非線形な対応付け、乱択、中央処理、複数機関での共同計算、再照会を許す。長さ、位置、索引、選択、別版を含め、将来の処理が区別に利用できる状態を全て計上する。固定枠なら未使用位置の印も枠内に含める。再照会とは保持を約した発行元のその時点の原本を使うこと。そこに任意の他組織の情報や追加の共有乱数を置けば、その分も持越しに入る。過去の復元ができるバックアップが他にあれば、それも記録か原本である。保持先の選択がデータに依存してもよく、所在を公開すれば B の履歴に、内部だけで扱えば持越しに含める。下界では当該 $r$ 発行元の原本をいつでも全て無償で利用できるとして有利に扱う。

[開予想] B の漏洩は、公開を許す背景・原因列 $D_0$ を所与とした旧フラグ全体について、事前分布を変えたときの最悪値。原因は旧値と相関してよい。公表前に定まる外部の原因列は、旧値を与えたとき方式の私的な乱数に依存しない。公開履歴に応じてそのうち何をどういう順に調べるかは変えてよい。既知の訂正は背景に含め、別の秘密を含む版には新しく枠を取る。保護された新値自体を外に出すことは要求しない。公開するならその分も測る。誤診は許さない。信用する内部への移送を情報理論的に安全な外部公開と同一視してはいない。

<a id="prices9"></a>
### 31.2　件数や費用比を選ぶ前に得られる答え

[開予想] **P の下での必要十分条件。** $u=T(N-r)$ とすると
$$
 \boxed{\quad \text{B}\quad h+I_*\ge 3u,\qquad
              \text{C}\quad K\ge\lceil 10u/3\rceil .\quad}            \tag{56}
$$
$h,K$ は記録に利用できる非負整数のビット数である。合成時に共通とする私的な設定も全て枠に含める。捨てた乱数については §28.1 と同じく各版で独立に全解釈を許す。B は単一箇所反転と §29.4 の分岐版のどちらでも同じ。C は $u$ が3の倍数でなければ一件・二件の組も使う。$T$ が3の倍数なら **B は一件ずつ、C は同じ発行元の三件ずつ** 処理して、全件をまたぐどの圧縮と比べても原本保持数を最小にできる。C で各記録が独立な二件以下の組に限られると一件平均少なくとも $7/2$ ビットを要する。同じ最小量を全ての規模で保証する最小の組は三件である。

[開予想] **下からの証明。** B で旧情報を一様、外部の原因列を一定にして試す。診断方式は他の全ての原因でも正しいことを要する。公開と私的な記録を固定してから、所在の分かっている原本 $r$ 発行元分を固定する。このとき同じ完全な旧記録に入る旧値の差は、(46) の部分群をその $rT$ 件で零になるように切ったものに含まれる。残る $u$ 件に射影すると、そこにおける禁止差を避ける。また元の差はこの射影から一意に戻る。P により B では $2u$ 次元まで。従って $H(S\mid Y,P_0,D_0)\le5rT+2u$（ここで $P_0$ は原本を除く）。これを $H(S\mid D_0)=5NT$ から引くと B を得る。C では各記録に属する元の数が同様に (53) から $2^{6rT+\lfloor8u/3\rfloor}$ 以下。全入力を覆うには C が必要である。実際の保持先が少なければ余分に原本を与えてもよい。全原本を与えた上での不可能性なので、読出し順を変えても下限を下回れない。

[紙上証明済み・査読通過] **達成側は無条件。** 保持先を最初から固定し、残る B の各旧値に §29.4 の三ビットの $Q$ を使う。全体のうち $\min(h,3u)$ ビットを独立な公平ビットで覆って私的にそのマスクを保持し、残りはそのまま送る。公開側は §28.3 の二組織の報告に分けてもよい。保護された処理側で照合すれば、公開の原因を所与に情報を与え得るのは覆わなかった分だけである。独立な新たな乱数と公開済みの材料で順序を選ぶ限り、後続の選択によってこの上限を超えない。単一箇所反転では共通マスクで前後を二組織から公開してもよい。零漏洩では $Q$ 全体を内部にだけ置く標準の処理でも達成する。C では (54) を使う。保持先は原本を使って同じ照合ができる。どちらも原本の残る箇所の訂正は原本で、他は記録で処理できる。

[開予想] **何が未決だったか。** P を外したとき、既知の体積と [n1034 の指標・次数][n34] から必要と分かるのはそれぞれ一件あたり $\log 6\simeq2.585$、$6-[2+\frac23(\log(16/3)-1)]\simeq3.057$ ビット。§26、§30 の有限の値を知っても、任意の件数での最適性は出ない。一方、二件までの C に三件方式が勝つこと、(56) を満たす枠で実装できることは P によらない。全件に広げた方式がさらに有利である可能性を消し、**原本への依存をこれ以上減らせないこと**まで決めるのが P である。

### 31.3　原本の保持数と追加枠の比較

[開予想] **一回の記録と一か月の記録。** 第7回の30〜3,000件の範囲で、一回に2,048発行元から各一件を受け取る。B はまず $I_*=0$ とする。原本を残さない場合、$T=1$ の本体だけでも既知の下界は B が662バイト、C が783バイト。P の下での最小量は B が768バイト、C が854バイトで、全件をまとめてからバイトに切り上げた。C は三件ずつと最後の二件を使う。目録4,096バイトとその時刻の欄16バイトも加えれば、後二者は4,880バイトと4,966バイトである。同じ管理情報で原本を一度複写しても B が5,392バイト、C が5,648バイト。どちらも一つの64 KiB 区画で原本への依存を解消できる。ここでは採否は変わらない。

[開予想] 以下では、この一回分を毎時一枚、30日間残す設計を調べる。$T=720$、全部で1,474,560件。一発行元あたり B は原本450バイト、三桁記録270バイト。C は原本540バイト、三件ずつで300バイト。ビットを詰めればどちらも発行元ごとにバイトで割り切れる。表は、固定長の管理用領域として版ごとに4,096バイトと毎時16バイトを引く場合。発行元の選択は固定順で足りる。左二列の数字は、各方式を採ったときの必要な保持先の数である。

| 業務と一版の総枠 | 原本をそのまま枠に複写 | 既知の小さい組で格納 | 既知の全件下界が要求する数 | P が要求する数 |
| --- | ---: | --- | ---: | ---: |
| B、512 KiB | 918 | 一件ずつ165 | 0 | **165** |
| C、576 KiB | 985 | 一件ずつ453、二件ずつ226、三件ずつ134 | 0 | **134** |

[開予想] 例えば B では、$524288-4096-720\cdot16=508672$ バイトで1,883発行元を収め、原本は残る165発行元に計74,250バイト。C の134発行元の原本は計72,360バイト。この二方式の空きは順に262バイト、8バイトである。管理領域が今よりそれぞれ263バイト、9バイト増えれば必要な保持先は166、135に変わる。以下で増設の判断が変わらない範囲を調べる際も、保持先の**数**にはこの感度がある。「0」は既知の下界で保持なしを排除できないという意味で、方式があるという意味ではない。原本を一切残さない場合に初めて必要十分と分かる総枠は B が555.25 KiB、C が615.25 KiB。B で512 KiB のまま原本を全て消す場合、最悪で最低354,304ビット分の追加漏洩を許す必要がある。例えば許容量が65,536ビットなら134発行元、262,144ビットなら43発行元は保持する。

[開予想] 管理情報自体にデータを埋め込めるときは、全バイトを使えるとした場合の必要数と、別枠で管理する場合の達成数の間に入る。容量は実装単位の例として8区画と9区画、各区画64 KiB とし、その前後も動かした。KiB は1,024バイト。

| 総枠 | 全て自由に使えても必要 | 毎時8バイトと目録 | 毎時16バイトと目録 | 毎時32バイトと目録 |
| --- | ---: | ---: | ---: | ---: |
| B　496 KiB | 167 | 204 | 225 | 268 |
| B　512 KiB | 107 | 143 | 165 | 207 |
| B　528 KiB | 46 | 83 | 104 | 147 |
| C　560 KiB | 137 | 170 | 189 | 227 |
| C　576 KiB | 82 | 115 | 134 | 173 |
| C　592 KiB | 28 | 61 | 80 | 118 |

[開予想] **追加枠を買う判断。** 期間を同じにして、発行元一つに読出し義務を残す費用を1、追加区画一つの費用を $c>0$ とする。固定の目録等を引いた残りが $M$ バイトなら、追加区画 $j$ のとき $r_j$ は次のとおり。
$$
 \begin{split}
 r_j^{\rm B}&=\max\{0,N-\lfloor(8(M+65536j)+I_*)/(3T)\rfloor\},\\
 r_j^{\rm C}&=\max\{0,N-\lfloor24(M+65536j)/(10T)\rfloor\}.
 \end{split}
$$
$r_j+cj$ を最小にする。従ってこの例の中央では零漏洩の B は $c<165$、C は $c<134$ なら一つ増やし、逆の不等号なら増やさない。等しければ同額。増設費は当該期間の運用、必要な複製、付帯処理込みの差額、保持費には原本の保管も入れる。比を仮定する前に、この選択の区分自体が得られる。

[開予想] 中央から総枠を上下8 KiB 動かし、管理領域を全て流用したとしても、増設なしでは B は76、C は55以上の発行元が残る。逆に毎時32バイトと目録を取っても一区画増でどちらも全廃できる。従って例えば $0<c\le32$ の範囲全体で一つ増やすことが最適となる。増設後に全廃できることは既知の構成で分かる。**増設しない方式を全て退けられること**が新しい判断である。中央の総枠と毎時16バイトでは、既知の下界のままだと増設不要の可能性も残った。大きい枠を自由に用意できるなら初めから原本なしを選べる。その場合でも (56) はどこまで他の用途に枠を戻してよいかを決める。

[有限計算で支持された予想] **規模を変える。** $T=720$、目録4,096バイト、毎時16バイトで全廃するとき、$N=1,\ldots,3000$ を全て調べた。従来の下界と P による下界をそれぞれ64 KiB 区画単位に切り上げると、P がより多くの区画を要求する発行元数は B で2,122通り、C で1,684通り。ここでは各方式に総枠を先に与えず、全廃に幾つの区画が要るかを比較した。従来の下界に合う実装があるとは限らない。

### 31.4　位置、作業量、公開したものの費用

[有限計算で支持された予想] 達成例は発行元、時刻の順で置く。2,048発行元は11ビット、時刻は10ビット。原本保持先のビット列256バイト、64発行元ごとの先頭までの個数32個を各2バイト、時刻と形式、版や範囲を示す数を4 KiB の目録に置ける。毎時の欄は例えば時刻・改訂番号・長さ・検査値を各4バイトとする。可変の値を索引に隠すことは要らない。発行元内の第 $i$ 件は三ビット刻み、または三件組番号 $\lfloor i/3\rfloor$ ごとに十ビット刻み。次の費用も生じる。

- B で二組織による単一反転の前後を両方公開すれば、一件あたり各時点三ビットの報告二つと、原因三ビットで計15ビット、全件で2,764,800バイト。単一の全件照合なら四つの報告と一つの結果に同じ管理領域を各々足しても4 MiB に入る。追加一回につき新しい二報告と原因なら九ビットずつと三つの管理領域を追加する。発行元への再照会では一発行元あたり元の450バイトまでを内部で読み、全ての新値の処理には最大921,600バイトが入力される。原因だけを出す方式なら公開は三ビットずつと管理領域で済む。マスクは独立な分だけ新たに調達し、残す分の全量を $h$ に入れる。
- C の後着入力は外部から提供される。原本を廃棄した記録装置自身が後から全ての剰余を作る仕事は含めない。切替番号四ビットと剰余五ビットで計1,658,880バイト。出力は1,105,920バイト。いずれにも同じ目録と毎時の欄を追加できる。一発行元の原本は最大540バイト読み出す。全件を三件組にしたときでも491,520組、突合は各八候補、計3,932,160回以内。(54) は四桁の線形写像二つと一ビットの和で計算でき、各切替では消える一方向を使って二候補を作れる。
- どちらも一回の照合を順次処理できる。入力が並べ替えられていれば位置で読むか、別途入力を並べ替える。全てのビット位置と個数が32ビットに入り、目録四つ、発行元一つ分ずつの入出力、上の固定の小表を含め64 KiB の作業枠で足りる。合成時は保存枠以外に三入力版を読む。全廃時に毎時16バイトの例なら入力三版だけで B は1,705,728バイト、C は1,890,048バイトを要する。出力に残すものを作業枠側に置き続ければ、それも持越しとなる。

[開予想] これは情報量と原本への依存、処理の組の大きさを比較する。応答時間、障害率、計算量に基づく秘匿の強さは最適化していない。一回だけの照合で訂正の合成を要さないときは、§28.1 の20点の例のように別の選択肢が開く。任意の近似、誤診を許す率、別の原因分布だけに合わせる平均費用にも (56) を使わない。

<details>
<summary>全発行元数・時点数、管理情報の幅、増設区画、既知下界、方式別保持先、漏洩許容量の変更を実数と整数で照合</summary>

```python
from math import ceil,log2
N,T=2048,720
b=N*T
oldB=log2(6)
oldC=6-(2+2*(log2(16/3)-1)/3)
print('old bit bounds per event',round(oldB,6),round(oldC,6))
def fees(header):
    return 4096+header*T
def payload(b):
    return [3*b,(10*b+2)//3,(7*b+1)//2,4*b,5*b,6*b]
def by(bits):
    return (bits+7)//8
def count(k,cap,loss=0):
    # Fixed length in bytes. loss is a permitted information disclosure (bits).
    assert not loss or k==0
    bits=8*cap+loss
    per=payload(T)[k]
    r=max(0,N-bits//per)
    assert payload((N-r)*T)[k]<=bits
    if r:assert payload((N-r+1)*T)[k]>bits
    return r
# One observation per issuer. The previous lower bounds inside a byte
# are log2(6) and 2+(2/3)log2(3) bits, respectively.
oldonce=[((6**N-1).bit_length()+7)//8, ((576**N-1).bit_length()+23)//24]
once=[by(x) for x in payload(N)[:2]]
print('one snapshot: old bounds, at P, with metadata',oldonce,once,
      [x+4096+16 for x in once])
assert oldonce==[662,783] and once==[768,854]
print('full payload bytes',list(map(by,payload(b))))
for k,cap0,old in [(0,512,oldB),(1,576,oldC)]:
    for d in (-16,0,16):
        gross=(cap0+d)*1024
        hs=[0,8,16,24,32]
        room=[gross-(fees(h) if h else 0) for h in hs]
        print('BC'[k],cap0+d,'KiB, r (free fields then 8/16/24/32)',
              [count(k,v) for v in room],
              'old r',[max(0,N-int(8*v/(old*T))) for v in room])
    cap=cap0*1024-fees(16)
    print('r by method',[count(j,cap) for j in ([0,4] if not k else [1,2,3,5])])
    full=fees(16)+by(payload(b)[k])
    print('full gross bytes and KiB',full,full/1024)
    for h in (8,16,24,32):
        for gross in range((cap0-16)*1024,(cap0+16)*1024+1):
            room=gross-fees(h)
            assert count(k,room)>=count(k,gross)>0
    if not k:
        print('B r, additional permitted bits',
              [(count(0,cap,loss),loss) for loss in (0,1024,2**16,2**18,2**19)])
        print('minimum disclosure if no live sites',3*b-8*cap)
print('B public bytes, C new input bytes',by(15*b),by(9*b))
for s in [32,128,512,1024,2048,3000]:
    print('owners, payload B C and B-raw C-raw',
          s,*(by(payload(s*T)[k]) for k in (0,1,4,5)))

# Pay for one more 64 KiB block or retain the original source.
# Worst possible extra space at no cost, then worst charged overhead.
bank=65536
for k,cap0 in enumerate([512,576]):
    low=(cap0-8)*1024
    high=(cap0+8)*1024
    stay=count(k,high)
    extra=count(k,low-fees(32)+bank)
    print('BC'[k],'fewest even free, most with extra bank',stay,extra)
    assert stay>32 and extra==0
    print('source retention bytes at center',count(k,cap0*1024-fees(16))*[450,540][k])
# All pairs of T and N including incomplete triples.
for t in (1,12,23,24,168,719,720,721):
    for n in range(1,3001):
        z,u=divmod(t*n,3)
        assert payload(t*n)[1]==10*z+[0,4,7][u]
print('payload, snapshots and scratch')
for k in (0,1):
    base=by(payload(b)[k])+fees(16)
    print('BC'[k],'three inputs, output, scratch',3*base,base,65536)

# For every N in 1..3000, compare the whole number of blocks.
# Rigorous upper and lower rational bounds for log2(3).
q=1<<20
a=(3**q).bit_length()-1
def banks(den,num):
    return (fees(16)*8*den+num+8*bank*den-1)//(8*bank*den)
for k,cap0 in enumerate([512,576]):
    cap=cap0*1024-fees(16)
    used=by(payload((N-count(k,cap))*T)[k])
    print('BC'[k],'bytes left',cap-used,'r after using up the spare bytes and one more',count(k,used-1))
    changed=0
    for n in range(1,3001):
        z=n*T
        old=[banks(q,(q+x)*z) if k==0 else banks(3*q,(6*q+2*x)*z)
             for x in (a,a+1)]
        assert old[0]==old[1]
        need=banks(1,payload(z)[k])
        assert old[0]<=need
        changed+=int(old[0]<need)
    print('BC'[k],'different block counts',changed,'of 3000')
```

```text
old bit bounds per event 2.584963 3.056642
one snapshot: old bounds, at P, with metadata [662, 783] [768, 854] [4880, 4966]
full payload bytes [552960, 614400, 645120, 737280, 921600, 1105920]
B 496 KiB, r (free fields then 8/16/24/32) [167, 204, 225, 247, 268] old r [0, 0, 0, 0, 0]
B 512 KiB, r (free fields then 8/16/24/32) [107, 143, 165, 186, 207] old r [0, 0, 0, 0, 0]
B 528 KiB, r (free fields then 8/16/24/32) [46, 83, 104, 125, 147] old r [0, 0, 0, 0, 0]
r by method [165, 918]
full gross bytes and KiB 568576 555.25
B r, additional permitted bits [(165, 0), (164, 1024), (134, 65536), (43, 262144), (0, 524288)]
minimum disclosure if no live sites 354304
C 560 KiB, r (free fields then 8/16/24/32) [137, 170, 189, 208, 227] old r [0, 0, 21, 42, 63]
C 576 KiB, r (free fields then 8/16/24/32) [82, 115, 134, 154, 173] old r [0, 0, 0, 0, 3]
C 592 KiB, r (free fields then 8/16/24/32) [28, 61, 80, 99, 118] old r [0, 0, 0, 0, 0]
r by method [134, 226, 453, 985]
full gross bytes and KiB 630016 615.25
B public bytes, C new input bytes 2764800 1658880
owners, payload B C and B-raw C-raw 32 8640 9600 14400 17280
owners, payload B C and B-raw C-raw 128 34560 38400 57600 69120
owners, payload B C and B-raw C-raw 512 138240 153600 230400 276480
owners, payload B C and B-raw C-raw 1024 276480 307200 460800 552960
owners, payload B C and B-raw C-raw 2048 552960 614400 921600 1105920
owners, payload B C and B-raw C-raw 3000 810000 900000 1350000 1620000
B fewest even free, most with extra bank 76 0
source retention bytes at center 74250
C fewest even free, most with extra bank 55 0
source retention bytes at center 72360
payload, snapshots and scratch
B three inputs, output, scratch 1705728 568576 65536
C three inputs, output, scratch 1890048 630016 65536
B bytes left 262 r after using up the spare bytes and one more 166
B different block counts 2122 of 3000
C bytes left 8 r after using up the spare bytes and one more 135
C different block counts 1684 of 3000
```

</details>

<a id="audit9"></a>
## 32　何が前進し、何が残るか

### 32.1　反例から次の問いへの推移

[反証済み no-go] **差戻しの反映。** [別モデル査読の三件](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/pull/8640#issuecomment-8253836475) を受けた。第4回は共通の添字を数えても各問題の既知の障害はそのままだった。既知特徴と根の切断、および比例校正での無条件の計算を今回の達成項目から外した。旧 §18 の費用判定も取り下げた。

| 議論の移り方 | 退けた説明 | 残る区別 |
| --- | --- | --- |
| [第5回](#round5) → [第6回](#cap6) | 一件ごとの桁を丸めて足す。三件の五択が八桁に入る | 任意の集合と、更新を保つ部分群の差 |
| [第6回](#cap6) → [第7回](#press7) | 一件での使用率が高ければ節約しない | (37) の20点自体を他件の原因にできる。相手を選べる利得 (39) |
| [第7回](#press7) → [第8回](#rate8) | 空きのない相手なら合計の桁で相殺できない | 情報の入る形と、差の入る形が違う。桁の組替えは任意に大きな素数でも効く |
| [第8回](#rate8) → [第9回](#one-space) | 全標数に共通の一定の割引 | 全変位を同一の空間で試す。三件の等号例と大標数での必要係数の両端を合わせる |
| [第9回](#rival9) | 桁上がりまで一括する C、候補数だけの L | C は位数の積512、L は二件で破れた。残る P を素数位数の変位に適用し、何段上へ持ち上がるかを別に数える |

[有限計算で支持された予想] 第6回 (38) の保留点も決まる。§30.1 より $L(A^4)=256$ なので、補助集合 $T$ の九桁の像そのものと組むと、像の差は全空間を埋め、追加の自由な座標まで含めて個別の最適値の積しか得られない。$T$ のままなら (38) により全体で一桁減る。同じ数、同じ単独費用でも、相手を置き換えたときに何が違うかが実際の全体費用に表れる。

### 32.2　最も近い既知の方法との比較

[開予想] **代数と符号。** 部分群による更新、群層の完全列、エントロピーの連鎖則、指標の非負性、次数による零点の数え上げは既存の方法として使った。(42) は、差を辺とする Cayley グラフの強積における線形な独立集合を問う。特に二元の同じ六択を重ねる部分は [n1034 (12a)][n34] の同時訂正の問題そのものである。これを新しい翻訳とは数えない。一方、P は頂点集合も件数も変えた積全体の不等式である。各入力を一度ずつ使う場合の個別の最大値 $L$ を知っても、(38) と §32.1 の比較のとおり、結合後の $L$ は決まらない。

[紙上証明済み・査読通過] 通常の Shannon 容量や、それを上から抑える Lovász の $\vartheta$ の積だけで六択一件あたり4という上限を出すことはできない。二件に20点の一般の独立集合があるからである。逆に P はその20点の存在と両立する。線形部分空間に限った積の上限のうち、二元では定数 $3/8$ が単点で必要であり、同じ定数で問題の六択での整数値まで予測する。奇標数では §24.1 が $p^2c_p$ の下極限を少なくとも2とし、P の係数でこの極限が2になる。標数ごとの最良値は確定していない。

[反証済み no-go] **仮定を外す。** 一件なら体積なので異なる組をつなぐ効果はない。部分群より広い集合を許せば二件の20点、基本可換の条件を外して一括すれば §25.2 の巡回群が反例である。差が重なってよいなら、二元五次元で同じ六択を二つ取ると共通差があって $5>4$ となる。三版の合成を単なる乱択の平行移動に弱めると §28.1 の例で下界を失う。局所の乱数を貼り合わせる条件を外せば §28.3 の公開は独立になり、事後分布を無視すれば同節の $e,\eta$ を落とす。C で切替を先に教えればその部分群内の二元を一ビットで区別でき、15通りを同時に守る上限とは異なる。全反転の重みを消すと §22.2 の二件で最適な記録を選べない。

[開予想] **結果の強さと未調査範囲。** P には、R16 の極限に加えて、§29.2 の二元六択 $A=\{0,e_1,\ldots,e_5\}$ を任意の $b$ 件重ねた場合に隠せる最大次元を $2b$ とする、極限値だけより細かい主張が含まれる。任意の六点に対する P は上限を述べる。例えば $\{0,1,2,4,8,15\}$ を五桁に置くと低い四桁の空間が差で埋まり、一件で隠せる最大次元は1である。証明のないまま情報量の言い換えで置き換えられないことは §§26–27 の計測と (53) の二本の上限に現れる。比較したのは上記の標準的な方法、[n1027][n27]、[n1034][n34] と関連する本リポジトリの議論である。線形符号に制限した零誤り容量、有限加法群の集合の和、同時訂正と集約時の情報漏洩に関する外部文献の網羅的な優先権調査はできていない。

### 32.3　GOAL 固有の要件と横断点検

[開予想] 事前の H1 は B と C の共通の必要条件として具体化した。H2 が指摘する別々の要素は B の確率と局所持ち上げ、C の各段の重みであり、(41) の代わりにはならない。H3 の下界を (48) と (53) に具体化し、(54) と §28.3 で達成できる範囲を示す。この評価では第2問に B、第7問後半に C の観測切替を選ぶ。

| 固有要件 | 検査と適用限界 |
| --- | --- |
| 1　一般性 | Atom の状態と変更、診断・復元の Law、合成可能な記録を持つ実現。変更順で変わる原因と修復が §29.4、非可換群の変更が §28.5、任意の有限の事後分布・反復は (48)。合成なしの障害数は (48c)。任意の有限群の全ての商で鋭いとは主張しない。更新の合成のない診断も区別する |
| 2　第2問 B | [n1027 §4.3][n27] で局所変位が貼れないかを判定するものから、何類のずれが不可避か、幾ら持ち越して何ビット漏れるかへ。情報量の恒等式は無条件。P が (48)、(48a) の下限に入り (48b) で全件数の最小数を要求する。私的な値の変更も許した公開出力の障害に [式 (48e)](#public9) が効く |
| 2　第7問後半 C | [n1034 R16][n34] の既存の $F_2$ をそのまま使う。別の診断器は加えない。P が (51) の一方を与え、次数と合わせて (53) を出す。次数だけでは届かない。五件を極限の証明には使わない |
| 3　②・③の判断 | §31 の原本保持、漏洩枠と履歴の配分、追加枠の採否。正常を含む原因の識別、復元する内容と切替の時機は固定。①の一般 Law 発見や、中間抽象による硬直化の解消は今回の達成に含めない |

[開予想] **ほかの問いとの関係。**

- [G-143 §29.2][g143] の変更先行試験のように後続を分けてから同じ応答にできる条件を調べる。今回は原本を消す前に保持方式を決める。(46) は後から使い分ける方式に対する必要条件であり、有限精度から一つの無限級数実現を選ぶ主張は含まない。
- [G-144 (16.3)、(12.1)][g144] の訂正半径や三部門の承認の通信量とは費用が異なる。今回は既存の接続に対し公開を集めた後で何が漏れるかを問う。未知の接続でも交換できるかを有限の案数で判定する [A13](../../docs/note/n1032_exchange_invariants_and_the_geometry_of_repair.md) の打切りは得ていない。
- [G-147][g147] と [第5問 (92)][n40] が扱う最小階数の漸近問題に対し、ここでは切替後の復元が許す部分群の指数を測る。[I1 (II)–(II-d)][n33] は全ての位置容量に対し同じ非負結合で価格を近似する主張で、これが固定入力ごとの B18 を含意する。特定の入力族で記録量と下界が一致しても I1 に戻せない。
- A の [単一周期 (20.1)、K2・K3][n36]、混合系の有限語決定、(304)、問題16.18・[20.12][ch20]・[21.10][ch21] の一般解、C の I1、超局所的な分岐、最適導来ブローアップ中心は未決のままである。

<a id="review9"></a>
### 32.4　独立検査と認定状況

[反証済み no-go] **D2 の反証。** 三者に命題だけを渡し、共通空間の集合と三元指標、一般可換群と桁上がり、候補数と部分空間を別々に調べた。C と L は [§25.2](#rival9) の独立反例でも退けた。

[有限計算で支持された予想] P では、七次元の大きさの絞り込みに際し22点の場合の合同式を直した後、[§26.3](#three9) の相対配置まで検査した。

[有限計算で支持された予想] **D3 での追加反証試行。** [§29.3](#mix9) の平面を含まない差を持つ三元六択を四件使い、九次元を隠そうとした。全ての位置で禁止差に入る直線を数えた。制限のない8回各30,000手で最少一本。最良の例の連結写像は階数8で、その一本は核であった。各射影が全射でどの三つを合わせても単射とした4回各16,000手では最少72本。最良の二例は全点で直接数え直した。探索なので四件についての証明にはならない。

<details>
<summary>三元六択四件の九次元、乱数種を固定し二つの条件で探索、最良値と全点での再計算</summary>

```python
from itertools import product
from collections import Counter
from random import Random
from math import exp
from functools import reduce
from operator import and_
def ternary(r,shapes,trials,steps,full):
 rng=Random(20261231)
 n=3**r
 m=(1<<n)-1
 universe=m-1
 vectors=list(product(range(3),repeat=r))
 def scalar_mod(a,b):return sum(i*j for i,j in zip(a,b))%3
 def parts(c):return [sum((1<<i) for i,v in enumerate(vectors) if v[c]==y) for y in (1,2)]
 def add(A,B):
    a,b=A;c,d=B;z=m^a^b; w=m^c^d
    return ((a&w)|(z&c)|(b&d)),((b&w)|(z&d)|(a&c))
 masks=[(0,0)]
 for c in range(r):
    pair=parts(c)
    masks=[w for v in masks for w in (v,add(v,pair),add(v,pair[::-1]))]
 for _ in range(300):
    i=rng.randrange(n);j=rng.randrange(n)
    assert scalar_mod(vectors[i],vectors[j])==sum(k*(x>>j&1) for k,x in enumerate(masks[i],1))
 def rowpat(row):
    (a,b),(c,d),(e,f),(g,h)=[masks[i] for i in row]
    u,v=add(add((a,b),(c,d)),add((e,f),(g,h)))
    i=a|b;j=c|d;k=e|f;l=g|h;t=u|v
    low=(i^j^k^l^t)
    med=(i&j)^(k&l)^((i^j)&(k^l))^((i^j^k^l)&t)
    # Hamming weight 0,2,5 means forbidden: weights 2 or 5 yield norm one.
    return (med&~low) | ((i&j&k&l&t)^((i|j|k|l|t)^m)),((i|j|k|l)^m)
 S=[(0,)*4]+[tuple(int(i==j) for i in range(4)) for j in range(4)]+[(2,)*4]
 D={tuple((a-b)%3 for a,b in zip(x,y)) for x,y in product(S,repeat=2)}
 assert len(D)==31
 assert D=={x for x in product(range(3),repeat=4)
            if sum(a!=0 for a in x+(sum(x)%3,)) in (0,2,5)}
 best=n
 hist=[]
 for trial in range(trials):
    rows=[rng.sample(range(1,n),4) for _ in range(shapes)]
    blocks,zeros=map(list,zip(*map(rowpat,rows)))
    if full:
       assert all(z.bit_count()==243 for z in zeros)
       assert all(reduce(and_,zeros[:i]+zeros[i+1:])==1 for i in range(4))
    score=(universe&reduce(and_,blocks)).bit_count()//2
    tmp=score/7;grad=exp(-7/steps)
    opt=score
    for t in range(steps):
       tmp*=grad
       i=rng.randrange(shapes);j=rng.randrange(4);old=rows[i][j];new=rng.randrange(n)
       rows[i][j]=new
       nxt,z=rowpat(rows[i]);res=nxt&universe
       # All single projections onto. Triple projections jointly injective.
       if full and (z.bit_count()!=243 or any((z&zeros[(i+j)%4]&zeros[(i+k)%4])!=1 for j,k in ((1,2),(1,3),(2,3)))):
          rows[i][j]=old;continue
       for k,blk in enumerate(blocks):
          if k!=i:res &= blk
       now=res.bit_count()//2
       if now>score and rng.random()>exp((score-now)/tmp):rows[i][j]=old
       else:
          blocks[i]=nxt;zeros[i]=z;score=now
          opt=min(score,opt)
          if now<best:
            best=now;witness=[row[:] for row in rows]
            if now==0:print('COUNTEREXAMPLE',witness);break
    hist.append(opt)
    print(trial,r,shapes,opt,flush=True)
    if best==0:break
 bad=[x for x in vectors[1:] if all(tuple(scalar_mod(vectors[i],x) for i in row) in D for row in witness)]
 print('best lines, by direct computation',best,len(bad)//2,'optima',Counter(hist))
 print('witness',witness)
 assert len(bad)==2*best
 common=reduce(and_,[rowpat(row)[1] for row in witness])
 print('points of joint kernel',common.bit_count())
ternary(9,4,8,30000,False)
ternary(9,4,4,16000,True)
```

```text
0 9 4 1
1 9 4 4
2 9 4 1
3 9 4 4
4 9 4 17
5 9 4 1
6 9 4 1
7 9 4 1
best lines, by direct computation 1 1 optima Counter({1: 5, 4: 2, 17: 1})
witness [[9997, 17657, 10576, 1317], [15709, 11620, 1921, 19258], [13338, 19403, 7803, 6609], [7811, 5740, 6852, 4194]]
points of joint kernel 3
0 9 4 107
1 9 4 128
2 9 4 72
3 9 4 111
best lines, by direct computation 72 72 optima Counter({107: 1, 128: 1, 72: 1, 111: 1})
witness [[8493, 1353, 10778, 2050], [16555, 17879, 9940, 11981], [14857, 5678, 3684, 18385], [8826, 11938, 2797, 11145]]
points of joint kernel 1
```

</details>

[有限計算で支持された予想] **持越しの扱いを独立に調べた例。** §28.7 の $S_3$ で、禁止差の選び方32通り（逆元を加える前）、私的記録0〜3ビット、三つの事前分布について、公開した商からの情報量を測った。384条件で上限を満たし、一様な場合は等号であった。一方、§28.1 の20点を使う方式で、捨てた乱数が三入力で同じだとしてしまうと、漏洩は6ビット未満で合成できるように見える。三入力で独立に解釈すれば、合成後の差は260通りもある。これが設定を私的な記録に含める理由である。

<details>
<summary>非可換な商と事前分布、§26.2 の四点と §29.3 の対角、20点を三版で共有できるかの比較</summary>

```python
from itertools import product, permutations
from math import log2
from collections import Counter
def h(c):
 n=sum(c.values())
 return sum(m*log2(n/m) for m in c.values())/n
G=list(permutations(range(3)))
mul=lambda x,y:tuple(x[j] for j in y)
inv=lambda x:tuple(x.index(j) for j in range(3))
normal=[{G[0]}, {G[0],G[3],G[4]},set(G)]
assert all(mul(mul(x,y),inv(x)) in N for N in normal for x in G for y in N)
tests=0
for mask in range(32):
 D={g for i,g in enumerate(G[1:]) if mask>>i&1}
 D|={inv(x) for x in D}
 N=max((N for N in normal if not N&D),key=len)
 q=lambda x:min(mul(x,n) for n in N)
 vals=sorted({q(x) for x in G});M=len(vals)
 for bits in range(4):
    keys=vals[:1<<bits]
    for masses in ([1]*6,[1,2,3,4,5,6],[3,2,1,1,2,3]):
      S=Counter();Y=Counter();SY=Counter()
      for (x,m),k in product(zip(G,masses),keys):
        y=q(mul(x,k))
        S[x]+=m;Y[y]+=m;SY[x,y]+=m
      I=h(S)+h(Y)-h(SY)
      bound=max(0,log2(M)-bits)
      assert I<=bound+1e-10
      if masses==[1]*6:assert abs(I-bound)<1e-10
      tests+=1
print('S3 quotient masks checked',tests)

A={(0,0),(1,0),(0,1),(2,2)}
assert max(len({(a*x+b*y)%5 for x,y in A}) for a,b in product(range(5),repeat=2))==3
D={(x,0) for x in range(2)}
J={(x,x) for x in range(2)}
assert D&J=={(0,0)} and {x for x,y in J}=={0,1}
print('plane: maximum image 3, diagonal: first projection onto')
def ext(i,j):return (1<<i)|(8<<j)
T=[(0,0)]+[(ext(i,j),63^ext((i+j)%3,(i-j)%3)) for i,j in product(range(3),repeat=2)]
B={(x&31)+32*(y&31) for x0,y0 in T for r in (0,63) for x,y in [(x0^r,y0^r)]}
A={x+32*y for x,y in product((0,1,2,4,8,16),repeat=2)}
assert len(B)==20 and len({b^a for b,a in product(B,A)})==len(B)*len(A)
assert all(b^b^b==b for b in B)
assert any(x^y^z not in B for x,y,z in product(B,repeat=3))
print('apparent leakage if a shared mask is uncharged',10-log2(len(B)))
print('mask varying across all interpretations: possible xor outputs',len({x^y^z for x,y,z in product(B,repeat=3)}))
```

```text
S3 quotient masks checked 384
plane: maximum image 3, diagonal: first projection onto
apparent leakage if a shared mask is uncharged 5.678071905112637
mask varying across all interpretations: possible xor outputs 260
```

</details>

[反証済み no-go] **[PR の追加照合](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/pull/8640#issuecomment-8256087723) で退けた説明。** [§30.1](#five9) の行列式の必要条件だけから多重度を二種類に絞れない。極形式の根基上で二次形式そのものが零になるとも限らない。§32.2 の二つの六点集合は、差の数は同じで、隠せる平面が15個と零個に分かれる。§21 の二組織で $R=S$ を公平な一ビットとすれば、二つ目の乱数を引き直しても一報目から秘密が読める。これらを別々に検算した。

<details>
<summary>三種の列の数、行列式と共通零点、極形式の根基、六択に許される平面および一様性と独立性の違い</summary>

```python
from itertools import combinations, product
from collections import Counter
from math import log2
# Looking only at nonzero columns, the determinant condition and at most 3 copies.
mult=set()
for gs in product((1,2,3),repeat=5):
    a=tuple(sorted((gs.count(j) for j in range(1,4)),reverse=True))
    if a[0]<=3:mult.add(a)
assert mult=={(3,2,0),(2,2,1),(3,1,1)}
g=(1,1,1,2,3);p=[(x,x,x,y,x^y) for x,y in product(range(16),repeat=2)]
assert all(len({r[i] for r in p})==16 for i in range(5))
T=[(i+1,j+1) for i,j in combinations(range(5),2) if g[i]!=g[j] and len({(r[i],r[j]) for r in p})==256]
phi={1,2,4,8,15}
S=[r for r in p if (r[0] in phi)==(r[3] in phi)==(r[4] in phi)]
print('multiplicities',sorted(mult),'leading terms',len(T),'common zeros',len(S))
assert len(T)==7 and (0,0,0,3,3) in S
# Polar radical after removing the linear terms.
def q(x):
    a,b,c,d,f=[(x>>i)&1 for i in (0,1,2,6,7)]
    return ((a^c)&(b^c))^(d&f)^c
U=range(256)
K=[x for x in U if all(q(x)^q(y)==q(x^y) for y in U)]
assert K==sorted(i*7+j*8 for i in range(2) for j in range(8))
assert q(7)==1 and all(q(1<<i)==0 for i in range(8))
print('polar radical',len(K),'quadratic vanishes',sum(not q(x) for x in K))
# Same cardinality, two different optima.
lines=[frozenset((a,b,a^b)) for a,b in combinations(range(1,32),2)]
for A in ((0,1,2,4,8,16),(0,1,2,4,8,15)):
    D={x^y for x,y in product(A,repeat=2)}
    print('D, planes',len(D),len({c for c in lines if not (c & D)}))
# No unconditional claim for a shared R=S.
def entropy(counts):
    n=sum(counts.values())
    return sum(a*log2(n/a)/n for a in counts.values())
for tied in (True,False):
    for reuse in (True,False):
        X=[(s,s if tied else r,v) for s,r,v in product((0,1),repeat=3)]
        Y=[(s,(r,s^(r if reuse else v))) for s,r,v in X]
        I=1+entropy(Counter(y for s,y in Y))-entropy(Counter(Y))
        print('R=S, reused, leakage',tied,reuse,I)
        assert I==int(tied or reuse)
```

```text
multiplicities [(2, 2, 1), (3, 1, 1), (3, 2, 0)] leading terms 7 common zeros 91
polar radical 16 quadratic vanishes 8
D, planes 16 15
D, planes 16 0
R=S, reused, leakage True True 1.0
R=S, reused, leakage True False 1.0
R=S, reused, leakage False True 1.0
R=S, reused, leakage False False 0.0
```

</details>

[開予想] **第9回の最初の独立査読。** 判定は予想としての水準に対するもの。一般の P を証明済みとして扱わない。

| D3 | 中心 P | 部分結果 | 検査した点と反映した修正 |
| --- | --- | --- | --- |
| 厳密性と反証 | No major findings | No major findings | 二件の指標、三件の軌道と探索、五件の核の分類、(48c)–(48d)。§26.2 の一桁を奇素数での下限とし、§29.3 の射影の向き、三版で固定する私的設定、複数時点の核を明記して再確認 |
| 新規性と二つの問い | No major findings | No major findings | [n1027 §4.3][n27] の一変位ごとの判定と (48a)–(48c)、[n1034 R16][n34] と (51)–(53) を比較。§28.3 で次の座標の選択も局所で見えることを反映し、最終的な障害数を四類と再確認 |
| ソフトウェア工学 | No major findings | No major findings | 乱数の独立性と流用の反例、保持先が変わる場合、費用と三件の復元を検査。§28.5 の各時点の乱数と、§28.3 の公開順序、§28.7 の仮定を再確認 |

[反証済み no-go] **[PR 第3回の指摘](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/pull/8640#issuecomment-8256425771) と再開。** 最初の査読で §30.1 の多重度の漏れを見逃したため、停止判断を保留した。行列式の条件から二種類に絞る議論を取り下げ、[§30.4](#three-one-one) の検査を加えた。極形式の根基、等号を実現する六択の指定、§21 の乱数の独立性、§31 の事前予測への参照も改めた。

[開予想] **追加検査後の最終判定。** 新たな三者が独立に中心予想と部分結果を検査した。[公開だけを保つ変換](#public9) と [規模ごとの区画数](#prices9) も照合した。

| D3 再確認 | 中心 P | 部分結果 | 反証試行と結果 |
| --- | --- | --- | --- |
| 厳密性と反証 | No major findings | No major findings | [n1034 §12.2][n34] の四・六件の指標和と列の分類を再計算。元の表の基底を替えて28通りを作り、三核の22,473代表と二核の75代表を照合。§30.4 の通過数は15、13、5、0。五件の値から一般の上限は出ない |
| 新規性と二つの問い | No major findings | No major findings | [n1027 設定4.3a][n27] の公開出力だけを保つ場合に (48e) を照合。非正規な部分群でも右剰余類で数えられる。R16 の二表は一件の最大次元が3と2。§32.2 で個別の最大値と漸近容量を区別した |
| ソフトウェア工学 | No major findings | No major findings | 私的な値域255通りと各64履歴、三件の復元、保持先の選択と再読を確認。一時点では採否が変わらず、720時点では従来の下界と必要区画数が変わる規模が2,122通りと1,684通り。保持数の感度と増設判断を区別した |

[開予想] **停止判定。** 第9回で七条件と GOAL 固有三項目を満たし、`grand-conjecture-forged` とした。以後の証明を試みるなら、二元六択で相手を任意に取り替えずに、指定された全ての差を同時に扱う上限が第一の課題である。三元四件での反証探索も独立に進められる。前回の指摘への回答は [§32.1](#audit9)、残る範囲は §32.2–3 にまとめた。

<a id="past9"></a>
<details>
<summary>第5～8回の仮説、反証と検算　§§21–24</summary>

<a id="past-overview"></a>
## 何を秘密にして、何を記録に残すか

[反証済み no-go] **[第4回の完了判定は撤回した](evidence/G-148-cycles-01-04.md#return4)。** [別モデル査読](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/pull/8640#issuecomment-8253836475) のとおり、(26) が (25) を (13) に戻す。観測と変更の二つの問題に同じ添字を付けても、元の問題に固有な幾何的障害は残る。さらに旧 §18 の全件保証は送信時の付帯情報一バイトでも変わり、両方式とも同じ自由度を回復していた。

[開予想] **残す結果と次の問い。** [第1〜4回の証拠](evidence/G-148-cycles-01-04.md#overview) に、未決の計数予想 (13) とその部分証明、既知特徴に対する (27)、一般点での必要条件 (29)、比例校正の (30)–(34)、部分保存での通信量を収めた。次は第2問の B と第7問後半の C で、同じ数の入力を扱っても必要な漏洩量や記録量が違う理由を調べる。第4回で扱った A の一般化は別の問いとして残す。

<a id="state5"></a>
## 21　同じ報告を許す変位と、同じ記録を許す変位

[開予想] **第5回の比較。** 観測で区別できなくてよい二状態は、後から許された変更や観測まで含めて決める。公表前に方式を選び、後から原因や復元用の観測が判明する。

| 設定 | 同じ応答と異なる結果 | 出発点と今回の扱い |
| --- | --- | --- |
| A | [n1036 §18.8][n36] の $uv-w^2=0$ と $1$。全周回は同じでも、基準点への変更試験が分ける | [問題20.12][ch20]・[21.10][ch21] は同定後の切断等も求める。既知の有限特徴に対する (27) のみでこれを満たすとはしない |
| B | [n1027 §4.3][n27]。秘密 $S$ と独立な一様乱数 $R$ を使うと $R$ と $R+S$ は各々 $S$ と独立。二件目で同じ $R$ を使うか、$(S,R)$ と独立な一様乱数 $R'$ に替えるかで、公開後の漏洩は全量と零に分かれる | 定理4.3 の持ち上げ障害は定性的。複数組織で原因を特定できることから、隠せる変位と漏洩量の限度を逆算したい。内部履歴は公開者が用意し、受け手は実際に出た履歴から判定する |
| C | [n1034 §3.4 R16][n34]。二表とも全部の次数制限余次元は $(2,2,1,0)$。$F_1$ は一件で核率3、$F_2$ は何件でも3未満 | 忘れる前に記録し、復元時に一件ごとの消失位置と剰余が届く。記録は変更の合成を保つ。$F_2$ の三件・六件と極限の間、特に五件の値が残る |

<a id="rate8"></a>
## 24　第8回　使い残した分は、別の入力の桁に渡せる

[反証済み no-go] [検算前の二説](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8639#issuecomment-8254506693)。どちらも、同じ値に入る変位の空間 $W\le\bigoplus V_i$ が $\prod(A_i-A_i)$ を原点以外で避ける場合を扱う。$p$ は素数、$V_i$ は有限次元 $\mathbb F_p$ 空間、$A_i\subset V_i$ は空でなければよい。$x_i=|V_i|/|A_i|$ と置く。次の不等式の係数を争った。
$$
 \dim W\le \sum_i\max\{2,a_p x_i/p^2\}.                            \tag{40}
$$
一件で三次元を隠せる最初の点 $x=p^3$ から決めると $a_p=3/p$、この値の全標数での最大は $3/2$ となる。

[反証済み no-go] **判別。** 以下の各件の入力は三次元。余った座標は零に固定する。出力の写像は線形で各出力に一つずつ独立な列を持つ。入力の直積に制限して単射であれば、その核が求める $W$ となる。

| 素数・入力 | 第1説の上限 | 第2説の上限 | 得た次元 |
| --- | --- | --- | --- |
| 11、三点二件（事前指定） | 4 | 11 | 5 |
| 5、二点二件 | 4 | $15/2$ | 5 |
| 67、二つの桁を持つ24件 | 48 | 48 | 49 |
| 37、二つの桁を持つ13件 | 26 | $26+397/450$ | 27 |
| 11、非長方形を含む13件 | 26 | $26+3/8$ | 27 |

[反証済み no-go] 最初の二行は $0\le i,j<m$ のとき $i+mj$ 一つに収める。$m=3,2$ の順。第1説は一件では次元 $k\ge3$ のとき $x\ge p^k$ より成立。単点の因子は他への射影で除ける（落とす次元はその因子の項以下）。従って二件・積4は最小である。

[反証済み no-go] 第2説は離れた桁の組替えで破れる。長さ $d$ の桁というとき値は $0,\ldots,d-1$。いくつかの桁の長さの積が $p$ 以下なら、順に先行する長さの積を掛けて足すと一つの座標に入る。

* $p=37$ では $(3,9),(4,7),(5,5)$ の桁の対を4件、6件、3件。これを $(3,3,4)$ 二組、$(4,9)$ 四組、$(5,7)$ 六組に組み替える。計12座標。
* $p=11$ では出力二座標ごとに $b+(x,y)+z(1,2)$ を使う。$b$ は下記の非長方形の八点、$x,y$ は二択、$z$ は三択。96通りの和が異なる。この組を六組。入力では $b$ を六件、二択三つの積を四件、三択二つの積を三件にする。独立反証で得たこの機構では六組が最小である。各入力を三次元とし、八点を二次元、他の桁を各一次元として、入力への全配分で (40) の超過を最大化した。機構によらない最小性は未決。

### 24.1　大きい標数で必要になる係数

[開予想] **次に残す計算。** (40) が全ての有限入力で成り立つ最小の非負係数を $a_p^*$ とする。一件の単点で $a_p^*\ge3/p$。一方 $|W|\prod |A_i|\le\prod |V_i|$、$\log_p x\le\max(2,2x/p^2)$ より $a_p^*\le2$。後者は $x=p^2 y,\ y\ge1$ で $\log_p y\le(y-1)/\log_e p\le2(y-1)$ による。許される係数の集合は閉で最小値を持つ。

[開予想] 二つの端を三本の道で結ぶ。各辺が一件の入力で、両端の頂点に一桁ずつ渡す。頂点ごとに桁をまとめると、辺が $N$ 本なら $N-1$ 座標で足りる。$p=67$ なら各道の桁の長さは順に
$$
 (4,13),(5,11),(6,9),(7,8),(8,7),(9,6),(11,5),(13,4).
$$
どの辺でも積は52以上。一般に $h=\lfloor p^{1/3}\rfloor\ge2$ とし、一つの道に
$(s,\lfloor p/(s+1)\rfloor)$ を $s=h,\ldots,\lfloor p/h\rfloor$ の順に並べる。内点では受け取る桁の積が $p$ 以下、両端では $h^3$ 以下である。各辺での積 $m$ は
$$
 \frac m p\ge \frac{s}{s+1}-\frac{s}{p}
      \ge 1-\frac1{h+1}-\frac1h.
$$
$2N+1$ 次元を隠せるから $a_p^*>2\min m/p$。従って $0\le 2-a_p^*=O(p^{-1/3})$ である。

<details>
<summary>二説の反証、長さの積、非長方形の写像、入力の全配分による縮小、三本の道の検算</summary>

```python
from fractions import Fraction as Q
from itertools import product
from math import prod
from collections import Counter

def test(p,blocks,rows,extra=(),t=0):
    assert +Counter(d for r in rows for d in r)+Counter(extra)==Counter(
        d for r in blocks for d in r)
    assert all(0<len(r)<=3 for r in blocks)
    for row in set(rows):
        totals={0}
        base=1
        for a in row:
            totals={(x+base*y)%p for x in totals for y in range(a)}
            base*=a
        assert len(totals)==base
    # One pivot per ordinary row and two per special row.
    n=3*len(blocks)-len(rows)-2*t
    a=sum(max(2,Q(3,prod(row))) for row in blocks)
    b=sum(max(2,Q(3*p,2*prod(row))) for row in blocks)
    print(p,len(blocks),n,a,b)
    assert n>a and (n>b)==(len(blocks)>2)
    return n-b

for p,d in [(11,3),(5,2)]:
    test(p,[(d,)]*2,[(d,d)])
test(37,[(3,9)]*4+[(4,7)]*6+[(5,5)]*3,
        [(3,3,4)]*2+[(4,9)]*4+[(5,7)]*6)
B={(0,0),(0,5),(2,0),(3,7),(5,2),(5,7),(7,2),(8,9)}
sums={((u+x+z)%11,(v+y+2*z)%11)
      for (u,v),x,y,z in product(B,range(2),range(2),range(3))}
assert len(sums)==96
print('two outputs:',len(sums))
test(11,[(8,)]*6+[(2,2,2)]*4+[(3,3)]*3,[],(8,2,2,3)*6,6)
# The special row uses B as a two-dimensional symbol of size 8.

def three_paths(p,path):
    assert path[0][0]**3<=p and path[-1][1]**3<=p
    assert all(b*x<=p for (a,b),(x,y) in zip(path,path[1:]))
    low=min(prod(z) for z in path)
    return 3*len(path),Q(2*low,p)
print(67,three_paths(67,[(4,13),(5,11),(6,9),(7,8),(8,7),(9,6),(11,5),(13,4)]))
for p in (997,10007,100003,1000003):
    assert all(p%i for i in range(2,int(p**0.5)+1))
    h=1
    while (h+1)**3<=p:h+=1
    b,low=three_paths(p,[(a,p//(a+1)) for a in range(h,p//h+1)])
    assert low>=2*(1-Q(1,h+1)-Q(1,h))
    print('p, blocks, lower bound:',p,b,low)

from functools import lru_cache

@lru_cache(None)
def gain(a,b,c):
    if a+b+c==0:return 0
    return max(3-max(2,Q(33,2*8**i*2**j*3**k))+gain(a-i,b-j,c-k)
               for i,j,k in product(range(min(1,a)+1),
                                    range(min(3,b)+1),range(min(3,c)+1))
               if 1<=2*i+j+k<=3)
for t in range(1,7):
    v=gain(t,2*t,t)-2*t
    print('rows, excess',t,v)
    assert (v>0)==(t==6)
```

```text
11 2 5 4 11
5 2 5 4 15/2
37 13 27 26 12097/450
two outputs: 96
11 13 27 26 213/8
67 (24, Fraction(104, 67))
p, blocks, lower bound: 997 306 1760/997
p, blocks, lower bound: 10007 1368 19040/10007
p, blocks, lower bound: 100003 6384 195570/100003
p, blocks, lower bound: 1000003 29703 1980000/1000003
rows, excess 1 -1/16
rows, excess 2 -1/8
rows, excess 3 -3/16
rows, excess 4 -1/4
rows, excess 5 -1/4
rows, excess 6 3/8
```

</details>

[開予想] **引継ぎ。** 一件の整数次元で引いた直線と、全標数に同じ節約を許す直線の双方を退ける。道の構成が強制する極限2を残す。素数なら一座標を複数の短い桁に割り当てると必ず一通り以上空く。この空きを相殺する仕組みが、任意の加法的な合成でも働くかを判別する。条件1で両説を棄却。条件2〜6と固有1〜3は未達、7の三者査読は未実施。

<a id="press7"></a>
## 23　第7回　空きのない入力でも他の入力の情報を一緒に運べる

[反証済み no-go] [二説の事前固定](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8639#issuecomment-8254330246)。第6回の $T$ を単独で圧縮したときに残る空きと、他の四件の差を避ける力の違いを測る。

### 23.1　相手の隠せる変位を固定する

[開予想] 素数 $p$、有限次元 $\mathbb F_p$ 空間 $V$。$D\subset V$ を零と任意個の直線の和集合とする。区別する必要があるのはこのうち零以外の差である。変更後にどの観測が残るか分からず、失われ得る差が各線であればこうなる。各件で一つずつ選べるなら区別すべき差は直積から零を除いたものになる。診断の可能な原因が $A$ なら $A-A\subset D$ という条件が出る。二元では $A-A$ 自体を取れる。

[開予想] $\ell(D)$ は $D$ を原点以外で避ける部分空間の最大次元、$f(D)$ は $D$ が丸ごと含む部分空間の最大次元とする。$P\le V$ に対し $f_P=f(P\cap D)$ と置く。
$$
 g_D(j)=\max_{P\le V,\ f_P\le j}(\dim P-f_P)
       =\max_{\ell(D')\le j}\big(\ell(D\times D')-\ell(D')\big).
                                                                        \tag{39}
$$
右辺は任意の有限次元の相手を許す。左辺は $V$ 内だけの計算である。$j$ は相手が同じ値に入れられる独立な変位数の上限。

[開予想] **導出。** 同時に避ける空間 $W$ を $V$ に射影して $P$ とし、射影の核の次元を $s$ とする。$P\cap D$ 内の最大部分空間の逆像は相手に単射に写り、$D'$ を原点以外で避ける。よって $s+f_P\le\ell(D')$。逆に $P$ 自体を相手の空間にして $D'=\{0\}\cup(P\setminus D)$ とすれば、$\ell(D')=f_P$ で対角部分空間が使える。特に $g_D(0)=\ell(D)$、$g_D(\dim V)=\dim V-f(D)$。後者は $P$ を一つ拡大しても $f_P$ は高々1しか増えないことから従う。

[反証済み no-go] 五択と六択では $g_D(0),g_D(1),g_D(2)$ がそれぞれ $(1,1,2),(2,2,3)$ となる。どちらも最初の利得には相手に二方向が要る。これは相手を選べるときに限る。六択を二つ合わせても利得は零だった。

### 23.2　相手を指定した場合の二説

[反証済み no-go] $U_i\le V_i$、$n_i=\dim U_i$、$f_i=f_{U_i}$、$A_i\subset U_i$、$A_i-A_i\subset D_i$ とする。整数 $f_i\le r_i\le n_i$ を取り $p^{r_i-1}<|A_i|\le p^{r_i}$。空きの割合を $e_i=1-|A_i|/p^{r_i}$ とする。次のどちらか一方が全件で成立するとき、$\operatorname{codim}W\ge\sum_i r_i$ と予測した。$W$ は $\prod D_i$ を原点以外で避ける。

| 検査 | 第6回の384択の $r=9$ で何を問題にするか |
| --- | --- |
| S　$e_i p^{2(r_i-f_i)}\le1$ | 相手を自由にしたときの余地 $r_i-f_i$ |
| Q　$e_i^2p^{n_i-r_i}\le p^{-2}$ | 同じ値に入り得る変位の数で割り当てた二乗誤差。実際には $128>1/4$ |

[反証済み no-go] **判別入力。** 先の六択の $D$ を六件。これと $D'=\{0\}\cup(\mathbb F_2^{30}\setminus D^6)$ を一件。後者には (37) の三組8,000点を取り、$f'\ge12$。$f'\ge13$ ならその13次元を使えばよく、$f'=12$ でも $r'=13$ で S を満たす。六択はどちらも等号。従って S は31桁以上を要求する。しかし二つの30桁の列の和は、核が対角部分空間であり30桁で済む。指定の8,000点で $r'=13$ の Q は $72>1/4$ で適用外。

[反証済み no-go] **独立反証で96点まで圧縮。** 六択三件の差 $D^3$ に対して、96点の集合 $C$ を下に示す。二点の差のうち少なくとも一枠は重み3以上である。$D^\vee=\{0\}\cup(\mathbb F_2^{15}\setminus D^3)$ に含まれる部分空間は、各枠の平面三つの直積で六次元を取れる。逆に最初の二枠を $A^2$ の一つの平行移動に制限すると最終枠の値が全て違って高々4個になるので $36|W|\le32^2\cdot4$。七次元は入らない。従って $f(D^\vee)=6$。

* 相手を $D^\vee$、$A'=C$ とすれば $r'=7$ で S の等号、合計16桁の予測に対し和は15桁。三枠を二枠に減らせば $M=20<24$ でこの方法は使えない。
* 相手を $(D^\vee)^2$ とし、$C^2$ の9,216点から8,192点を取る。$f'=12$、$r'=13$、**空きは零**で S、Q とも成立。合計31桁の予測に対し和は30桁。相手の差をこの8,192点の差だけにしても破れる。空き零の一つの入力に同じ仕組みを使うには20点の二枠なら四組、96点の三枠なら二組が最少である。全ての入力での最小性は未決である。

<details>
<summary>独立反証。96点を24個の代表と二つの全反転から作り、一つの差も見落としていないことを検査する</summary>

```python
"""Python 3.10+ standard library.  Binary, fields represented by bit strings."""
from itertools import product
from fractions import Fraction
L=[0,2958,3188,3526,1365,3803,1719,2625,2713,2156,1814,3135,1178,2509,389,740,1580,211,2295,3934,1090,3592,687,797]
def make():
    for v in L:
        x,y,z = v&15, v>>4 & 15, v>>8
        s = (x.bit_count()>=3) ^ (y.bit_count()>=3) ^ (z.bit_count()>=3) ^ (v!=0)
        for a,b in product(range(2), repeat=2):
            c=s^a^b
            yield (x^(31*a)) + 32*(y^(31*b)) + 1024*(z^(31*c))
B=list(make())
assert len(B)==len(set(B))==96 and all(0<=b<32768 for b in B)
A=(0,1,2,4,8,16)
D={x^y for x in A for y in A}
assert D=={x for x in range(32) if x.bit_count()<=2}
# f(D)=2. A 3-space would have a vector of weight >=3 via pivot coordinates.
assert set(range(4))<=D
e=1-Fraction(len(A),8)
assert e*4==1 and e**2*4==Fraction(1,4)
DDD={x+32*y+1024*z for x,y,z in product(D,repeat=3)}
E=(set(range(32768))-DDD)|{0}
assert {x^y for x in B for y in B}<=E
assert E & DDD=={0}
P={0,7,25,7^25}
assert P & D=={0} and {x+32*y+1024*z for x,y,z in product(P,repeat=3)}<=E
# Hence f(E)>=6. If T<=E, restrict its first two blocks to any translate
# of A^2. The last blocks have distance >=3. At most 4 such blocks exist:
# for 5 codewords extended to even parity, total distance is >=4*C(5,2)
# but <=6*2*3 by summing over the six coordinates. Double counting gives
# |T|*36 <= 32^2 * 4, whence dim(T)<=6.
assert 4*10>6*2*3 and 2**7*len(A)**2>32**2*4
# D_0=E^k gives f_0=6k by projection and P^(3k).
for k in [1,2]:
    r0=6*k+1
    A0=list(product(B,repeat=k))[:2**r0]
    e0=1-Fraction(len(A0),2**r0)
    assert 2**(r0-1)<len(A0)<=2**r0
    assert e0*4<=1
    if k==2:
        assert e0==0 and e0**2*2**(15*k-r0)<=Fraction(1,4)
    # W is diagonal between the central world and the 3*k leaves.
    codim=15*k
    total_r=r0+3*3*k
    assert codim<total_r
    print('worlds, size A0, e0, codim W, sum r:',3*k+1,len(A0),e0,codim,total_r)
```

```text
worlds, size A0, e0, codim W, sum r: 4 96 1/4 15 16
worlds, size A0, e0, codim W, sum r: 7 8192 0 30 31
```

</details>

<details>
<summary>別の20点からの同時反例と、五択・六択および相手の全ての部分空間による (39) 左辺</summary>

```python
from itertools import product
def subspaces(n):
    result={tuple([0])}
    cur=result
    while cur:
        cur={tuple(sorted(P+tuple(v^u for u in P))) for P in cur for v in range(1<<n) if v not in P}
        result=result|cur
    return sorted(result,key=len)
def profile(n,D):
    allp=subspaces(n)
    fs=[P for P in allp if set(P)<=D]
    values={}
    for P in allp:
        f=max(len(F) for F in fs if set(F)<=set(P)).bit_length()-1
        values[f]=max(values.get(f,0),len(P).bit_length()-1-f)
    return [max(v for h,v in values.items() if h<=j) for j in range(n+1)]
A={0,1,2,4,8,16}
D={x^y for x in A for y in A}
print('5,6',profile(4,{x for x in D if x<16}),profile(5,D))
print('duals',profile(4,{0}|(set(range(16))-D)),
             profile(5,{0}|(set(range(32))-D)))
B=[0,39,124,154,207,241,285,339,362,452,571,661,684,
   738,782,816,869,899,984,1023]
BB={x^y for x,y in product(B,repeat=2)}
D2={x+32*y for x,y in product(D,repeat=2)}
assert BB&D2=={0} and len(set(B))==20
assert 2**5*len(A)**2>1024
for k in range(1,5):
    print(k,len(B)**k,2**(4*k+1))
    assert (len(B)**k>=2**(4*k+1))==(k==4)
# Full linear dimension is also checked for the truncated subset.
X=[sum(x<<(10*i) for i,x in enumerate(t)) for t in product(B,repeat=4)][:2**17]
assert len(set(X))==2**17
base={}
for x in X:
    while x:
        i=x.bit_length()
        if i not in base:base[i]=x;break
        x^=base[i]
print('size, rank, required, actual', len(X),len(base),8*3+17,40)
print('S: six and thirty dimensions',len(B)**3,2**13,
      (8192-len(B)**3)*2**2,8192)
```

```text
5,6 [1, 1, 2, 2, 2] [2, 2, 3, 3, 3, 3]
duals [2, 3, 3, 3, 3] [2, 3, 3, 3, 3, 3]
1 20 32
2 400 512
3 8000 8192
4 160000 131072
size, rank, required, actual 131072 40 41 40
S: six and thirty dimensions 8000 8192 768 8192
```

</details>

[開予想] **引継ぎ。** (39) と96点の配置を残す。相手の空きが零なら自由な選択の効果は消える、という説明を退ける。相手が一件で隠せる変位の数と、実際に同じ値に集めてよい集合の数の関係を問う。条件1で中心二説は棄却、条件2〜6と固有要件1〜3は再検査。認定の三者査読（7）は未実施。

<a id="cap6"></a>
## 22　第6回　同じ公開値に集められる数は、更新を保つかで変わる

[開予想] **[三説の事前固定](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8639#issuecomment-8254092012)。** 有限ベクトル空間 $V$ と非空集合 $A$ に対し、和写像 $A\times B\to V$ が単射となる最大の $|B|$ を $M(A)$、部分空間に限るときを $L(A)$ と書く。$r=\log_p(|V|/L)$ とし、一件で使う割合を $\rho=|A|/p^r$ とする。積の場合は空間も集合も直積とする。

[反証済み no-go] **前回の差。** 差が平面を埋めれば残る集合をその商に単射に投影できる。二元三点は $\rho=3/4$、前回の五点 $X$ は $\rho=5/8$ である。$X+X$ の補集合に二点とその和はないので $M=L=2$。しかし三件では $L\ge16>2^3$ だった。今回は、各件で余りの割合 $(p^r-\lvert A\rvert)/p^r$ が $p^{-2}$ 以下、すなわち $\rho\ge1-p^{-2}$ のときを判別する。

| 予測 | 二元 $A=\{0,e_1,\ldots,e_5\}\subset\mathbb F_2^5$ を二件 | 結果 |
| --- | --- | --- |
| 任意集合も各件の $L$ の積まで | $M=16$ | 20個の配置で反証 |
| 部分空間のみ積。さらに $M=L$ で $A-A$ が $r$ 次元部分空間を含まなければ二件で利得 | $L=16,\ M>16$ | この入力では成立。利得の一般則は八点で反証 |
| 利得は平行移動で数える上限 $\lfloor M(A)\lvert V\rvert/\lvert A\rvert\rfloor$ に到達 | $M=21$ | 21個は不可能 |

### 22.1　20個の構成と上限

[反証済み no-go] 五ビットに偶数パリティの一ビットを足し、六ビットの偶数重み空間 $E$ と同一視する。$A+A$ は重み0と2。$B$ で任意の異なる二点の差は重み4以上を要する。$n$ 点の二点間距離の総和は各座標により高々 $6n^2/4$、必要量は $4\binom n2$ なので $n\le4$。六座標を三対に分け、二対ずつを合わせた重み4の三語と零は平面を成す。従って $L=M=4$。差集合中に三次元部分空間はない。五桁に戻して三つの独立な座標を指定すれば、その全てを1にできるからである。

[反証済み no-go] 二件での独立反証による構成は短い。六座標を三つずつに分けて $a_{ij}=(e_i,e_j)$ と置き、添字を $\mathbb F_3$ とする。$u$ は全て1。
$$
 B=\big(\{(0,0)\}\ \cup\
   \{(a_{ij},u+a_{i+j,i-j}):i,j\in\mathbb F_3\}\big)
       +\langle(u,u)\rangle .                                      \tag{37}
$$
二つの添字の一方だけが違うことと両方違うことが、添字の変換で入れ替わる。二枠の距離は $(2,4),(4,2),(6,6)$ に限る。従って20点。別の探索から得た20点でも差を直接検算した。

[反証済み no-go] 任意の $B$ の第1枠を $z+A$ に制限すると、第2枠の値は重ならず高々4個。
$t_z=4-\#\{(x,y)\in B:x\in z+A\}$ とすれば
$\sum_z t_z=128-6|B|$。21個なら余りは2。
どの $w+A$ 上で足しても、二つの平行移動の交わりが常に偶数個だからこの和は偶数。異なる二点ならどちらか一方を含む平行移動があるので、余りは一点に集中する。一方、$\chi(x)=(-1)^{x_1+x_2+x_3}$ は $A$ で総和零、従って $\sum_z\chi(z)t_z=0$ となって矛盾する。これで $M=20$。部分空間の大きさは二の冪なので $L=16$ となる。

[反証済み no-go] **利得がない例。** $A=\{0,e_1,\ldots,e_7\}$ に変える。差集合はやはり重み2以下、三次元部分空間を含まない。しかし三桁の非零列を並べた行列の核は重み1も2も含まず、$8\cdot16=128$ に達する。二件でも16の二乗を超せない。

<details>
<summary>二組の20点、距離の内訳、全平行移動と余りの全配置、八点に対する検査行列</summary>

```python
from itertools import combinations,product
from collections import Counter
A=[0,1,2,4,8,16]
D={a^b for a in A for b in A}
def ok(S,n):
    return all(any(((x^y)>>(5*i))&31 not in D for i in range(n))
               for x,y in combinations(S,2))
def space(basis):
    W={0}
    for x in basis:
        W.update([v^x for v in W])
    return W
T=31
# Omit the sixth bit in the parity extension.
def e(i,j):
    return ((1<<i)|(8<<j))&31
H={0}|{(e(i,j)<<5)^(T^e((i+j)%3,(i-j)%3))
       for i,j in product(range(3),repeat=2)}
H|={1023^x for x in H}
assert ok(H,2) and len(H)==20
J={0,78,117,219,281,318,355,391,468,488,
   535,555,632,668,705,742,804,906,945,1023}
assert ok(J,2)
print('sizes and periods',[(len(Y),[x for x in Y if {x^z for z in Y}==Y])
                            for Y in [H,J]])
print('distances',sorted(Counter(tuple((d:=((x^y)>>(5*i)&31).bit_count())
  +(d%2) for i in (0,1)) for x,y in combinations(H,2)).items()))
Cs = [space((i,j)) for i,j in combinations(range(1,32),2)]
Cs = {tuple(sorted(S)) for S in Cs if ok(S,1)}
assert all(not ok([*S,x],1) for S in Cs for x in set(range(32))-set(S))
print('planes, pair',len(Cs),max(map(len,Cs))**2,all(ok([x*32+y for x,y in product(c,d)],2)
                                                    for c,d in product(Cs,Cs)))
print('slack',Counter(len(set(A)&{x^y for x in A}) for y in range(32)),
       sum((-1)**((x&7).bit_count()) for x in A))
# Each pair of distinct possible deficits gives a translate of A
# cutting their support in one point. A double deficit fails the sign check.
def bad(a,b):
    if a==b:
        return sum((-1)**((u&7).bit_count()) for u in (a,b))!=0
    return any(((a^x) in A)!=((b^x) in A) for x in range(32))
print('deficit pairs excluded',sum(bad(a,b) for a in range(32) for b in range(a,32)))
# Last 3-bit axis group. Columns for 1..7 make a single perfect code.
C=[x for x in range(128) if all(sum((x>>(j-1)&1)*(j>>i&1) for j in range(1,8))%2==0
                                   for i in range(3))]
assert all((x^y).bit_count()>=3 for x,y in combinations(C,2))
print('perfect',len(C),8*len(C),len(C)**2)
```

```text
sizes and periods [(20, [0, 1023]), (20, [0, 1023])]
distances [((2, 4), 90), ((4, 2), 90), ((6, 6), 10)]
planes, pair 15 16 True
slack Counter({0: 16, 2: 15, 6: 1}) 0
deficit pairs excluded 528
perfect 16 128 256
```

</details>

<a id="transfer6"></a>
### 22.2　非線形な集合を別の入力にすると、加法を守っても積を超す

[反証済み no-go] **第2説前半への独立反証。** (37) の20点を二組並べ400点を得る。10点の代表を先頭の零から辞書式順に $b_0,\ldots,b_9$、$h=(u,u)$ とする。$b_1,\ldots,b_9,h$ が基底を成すことを下で検査する。各整数を七桁の二元ベクトルとして
$$
 \begin{aligned}
 X&=(93,78,68,35,124,4,33,108,120,102),\\
 Y&=(111,4,31,69,76,121,18,25,104,63).
 \end{aligned}
$$
$(b_i+sh,b_j+th)$ を $(X_i+X_0+Y_j+Y_0,s,t)$ に送る線形写像の像は、この400点上で $96\cdot4=384$ 点。像ごとに一つずつ残す。得た $T\subset E^4$ は $L(T)=2^{11}$。九桁で分離でき、八桁では足りない。各件で $\rho=3/4$ である。

$A^4$ と $T$ の各元の和から両方を一意に戻せる。このため40次元から20次元への加法の核により
$$
 L(A^4\times T)\ge2^{20}>2^{19}=L(A)^4 L(T).                         \tag{38}
$$
等号まで決まる。他の四因子で同時に読める集合の各平行移動に制限すると最初の一件には4点までしかない。平行移動について足すと $M(A^4\times T)\le4\cdot32^3\cdot 2^{20}/(6^3\cdot384)<2^{21}$。従って左辺の $L$ は $2^{20}$。ここでは別々の最適値の積が破れる。$T$ を九桁の像そのものに置き換えると、その差が九次元全体を埋めるため、$A^4$ とその像の間に追加の節約はない。両方式の総量まで違うかを決めるには $A^4$ だけで何桁必要かを検査する必要がある。

[反証済み no-go] **他の標数と、使い切らない例。** $\mathbb F_7$ 上の値 $(0,0,0,1,1,1,2)$ のグラフには、差に直線がなくても二件での利得が出ない。縦軸を使い一件で全て埋まる。さらに二元10桁で重み $0,2,4,7,9$ の386点を $J$ とする。差に単位ベクトルと全1は現れず、従って超平面もない。$M(J)=L(J)=2$ で $\rho=193/256$。もし二件で5点を詰められれば、そのうち4点がアフィン平面を成す場合は残り1点との差で別の平行な平面も使え、8点になって体積に反する。他の場合はアフィン独立なので四次元に移すと零と単位ベクトル4個。各剰余類にある $J^2$ の点は距離3以上で高々2点となり、$386^2>2\cdot2^{16}$ に反する。よって $M(J^2)=4$ で、こちらでも二件の利得はない。

<details>
<summary>独立反証の配置、全ての差と像、他の標数と重みを変えた例</summary>

```python
"""Exact checks, no non-standard dependencies. Run with Python 3.10 or later."""
from itertools import combinations, product


def span(vectors):
    table = {0}
    for v in vectors:
        table |= {a ^ v for a in table}
    return table


def differences(S):
    return {x ^ y for x in S for y in S}


def e(i, j):
    # In E6 (length-six even weight space) puncture the final bit.
    return ((1 << i) | (8 << j)) & 31


def example20():
    A = [0, 1, 2, 4, 8, 16]
    D = differences(A)
    assert D == {i for i in range(32) if i.bit_count() <= 2}
    assert not any(len(S := span(U)) == 8 and S <= D
                   for U in combinations(D - {0}, 3))
    # L >= 4, while the Plotkin inequality 4*C(m,2) <= 6*floor(m^2/4)
    # on parity-extended words excludes m = 5.
    assert span([7, 25]) & D == {0}
    assert 4 * 10 > 6 * (5**2 // 4)

    base = [0] + [e(i, j) | ((31 ^ e((i+j) % 3, (i-j) % 3)) << 5)
                  for i, j in product(range(3), repeat=2)]
    B = [v ^ (1023 * t) for v in base for t in range(2)]
    assert len(set(B)) == 20
    assert all((z & 31) not in D or (z >> 5) not in D
               for z in differences(B) - {0})
    assert len(span(base + [1023])) == 1024
    assert (4 * 32) // len(A) == 21
    # A putative 21-packing has 2 units of unused capacity t(z) over
    # all translates z+A.  All sums of t over these translates are even.
    # Further, its signed sum using this character must vanish.
    chi = lambda v: (-1)**((v & 7).bit_count())
    assert sum(map(chi, A)) == 0
    assert all(len(set(A) & {x ^ v for x in A}) % 2 == 0 for v in range(32))
    assert all(any((x ^ v) not in A for x in A) for v in range(1, 32))
    assert not any(chi(x) + chi(y) == 0 and
                   all(((x ^ z) in A) == ((y ^ z) in A) for z in range(32))
                   for x in range(32) for y in range(x, 32))
    print('I, III: |V|=32, |A|=6, L=M=4, M(A^2)=20; proposed 16 and 21')
    return A, D, base


def linear_counterexample(A, D, base):
    # Both arrays are found by a search over pairs of 10-subsets of F2^7.
    # Arbitrary labels on base are affine-linear, independently of the
    # remaining generator 1023, since base[1:] + [1023] is a basis.
    X = [93, 78, 68, 35, 124, 4, 33, 108, 120, 102]
    Y = [111, 4, 31, 69, 76, 121, 18, 25, 104, 63]
    assert len({x ^ y for x in X for y in Y}) == 96
    H = {}
    for i, j, s, t in product(range(10), range(10), range(2), range(2)):
        label = (X[i] ^ X[0] ^ Y[j] ^ Y[0]) | (s << 7) | (t << 8)
        v = (base[i] ^ (1023*s)) | ((base[j] ^ (1023*t)) << 10)
        H.setdefault(label, v)
    T = set(H.values())
    assert len(T) == 384 and len(H) == 384
    # Rank 9, since the image contains 384 > 256 points.
    assert len(span(H)) == 512
    # T is a packing for A^4, so the sum map into F2^20 is one-to-one
    # on A^4 x T. Its kernel has dimension 40 - 20 = 20.
    assert all(any(((w >> j) & 31) not in D for j in (0, 5, 10, 15))
               for w in differences(T) - {0})
    assert len(A)**4 * len(T) == 497664
    # Slice by a translate of the last four factors. Each such fiber
    # contributes at most M(A)=4, so the upper bound is <2^21.
    assert 4 * 32**3 * 2**20 < 2**21 * 6**3 * len(T)
    print('II(a): 5 binary factors, all densities 3/4. L(T)=2^11, '
          'L(A^4 x T) = 2^20 > 2^19 = L(A)^4 L(T)')


def small_odd():
    # For |V| < 49, p odd, a possible obstruction has (p,n,r) =
    # (5,2,1) or (3,3,2), since any 2 points give a line over F3.
    # Normalize away the affine part of each graph.
    for p in (3, 5, 7):
        count, first = 0, None
        for rest in product(range(p), repeat=p-2):
            f = (0, 0) + rest
            slopes = [{(f[(i+t) % p] - f[i]) * pow(t, -1, p) % p
                       for i in range(p)} for t in range(1, (p+1)//2)]
            if not set.intersection(*slopes):
                count += 1
                if first is None:
                    first = f
        assert count == {3: 0, 5: 0, 7: 924}[p]
        if p == 7:
            print('II(b): F7^2 graph', first, 'M=L=7, M(A^2)=49')
    for full in [False, True]:
        P = [(1, 0), (0, 1), (1, 1)]
        P.extend(q for q in product(range(3), repeat=2)
                 if (full or q != (0, 0)) and q not in P)
        for vec in product(range(3), repeat=len(P)-3):
            f = (0, 0, 0) + vec
            D = {((x-u) % 3, (y-v) % 3, (z-w) % 3)
                 for (x, y), z in zip(P, f) for (u, v), w in zip(P, f)}
            assert any(all((x, y, (a*x+b*y) % 3) in D
                           for x, y in product(range(3), repeat=2))
                       for a, b in product(range(3), repeat=2))


def strict_counterexample():
    # V=F2^10, choose even weight below 5 and odd weight above 5.
    A = {x for x in range(1024) if x.bit_count() in (0, 2, 4, 7, 9)}
    D = differences(A)
    assert len(A) == 386
    assert all((1 << i) not in D for i in range(10)) and 1023 not in D
    # Any hyperplane avoiding all e_i is exactly the even-weight plane
    # and contains 1023. In a 5-packing a 4-point affine plane would
    # imply an 8-packing. Otherwise, the 5 points form an affine simplex.
    # Each 4-space fiber of A^2 then has min distance 3, hence size <=2.
    assert len(A)**2 > 2 * 2**16
    assert all((x ^ y).bit_count() < 3 for x, y in combinations(
        [z for z in range(16) if z.bit_count() >= 3], 2))
    assert 2*1024 // len(A) == 5
    print('II(b), III: strict example |V|=1024, |A|=386, '
          'rho=193/256, M=L=2, M(A^2)=4 < 5')


if __name__ == '__main__':
    A, D, base = example20()
    linear_counterexample(A, D, base)
    small_odd()
    strict_counterexample()
```

```text
I, III: |V|=32, |A|=6, L=M=4, M(A^2)=20; proposed 16 and 21
II(a): 5 binary factors, all densities 3/4. L(T)=2^11, L(A^4 x T) = 2^20 > 2^19 = L(A)^4 L(T)
II(b): F7^2 graph (0, 0, 0, 1, 1, 1, 2) M=L=7, M(A^2)=49
II(b), III: strict example |V|=1024, |A|=386, rho=193/256, M=L=2, M(A^2)=4 < 5
```

</details>

[反証済み no-go] **反例の縮小と限度。** 二件では $2(3/4)^2>1$ より体積だけで第2説前半は破れない。(38) の構成で六択を二件に減らし、残りを一つの補助入力にまとめた場合にも、1桁節約には $2(3/4)4^2=24$ 点が必要で20を超える。実際、補助入力の平行移動について足すと、二件側の上限20に補助空間の大きさを掛けたものが、全体の詰められる数と補助入力数の積以上となる。同じ理由で二件の六択と他の二件なら $2(3/4)^2 4^2=18$ 点が必要となる。五件の絶対最小性は未決。反例そのものは、後ろの代表を一つでも落とすと $\rho\ge 3/4$ が九桁では崩れるところまで縮めた。

[反証済み no-go] **全反転を落としてはいけない。** [R16 (12a)][n34] の二件で $H=\langle u\rangle^2$、$W$ を同じ記録に入る差の空間とし、$d=2-\dim(W\cap H)$ とする。$d=0$ なら $H+(A+A)^2=E^2$ より $W=H$ に限る。$d=1,2$ はどちらでも $|W|=16$ が可能。よって $\log_2 |W|+\dim(W\cap H)$ の各最大値は順に4、5、4。通常の次元だけの最大化では二件の最適性を決められない。

<details>
<summary>二件で全反転が何個独立に残るかを変え、上限に達する基底を探す</summary>

```python
from itertools import product,combinations
def span(t):
    S={0}
    for v in t:S|={x^v for x in S}
    return S
D={x for x in range(32) if x.bit_count()<=2}
pair={x+32*y for x,y in product(D,repeat=2)}
def ok(W): return W&pair == {0}
u=31
H=span([u,u<<5])
for d in range(3):
    if d==0:
        print('both',len(H),ok(H),len({i^x for i in H for x in pair}))
    else:
        cols=[1023] if d==1 else []
        def dfs(L,S,start):
            if len(S)==16:
                print('d',d,L,len(S&H));return True
            for v in range(start,1024):
                if v in S:continue
                T=S|{x^v for x in S}
                if ok(T) and len(T&H)==2**(2-d) and dfs(L+[v],T,v+1):
                    return True
        assert dfs(cols,span(cols),1)
```

```text
both 4 True 1024
d 1 [1023, 7, 57, 218] 2
d 2 [7, 25, 224, 800] 1
```

</details>

[開予想] **引継ぎ。** 第6回は独立反証で三説を退け、部分空間と任意集合の差、平行移動での数え上げ、(37)–(38) を残す。全体の利得を一件の使用率だけで抑える説明は捨てる。次は別の入力が同時に隠せる変位の規模を変えると、いつ利得が現れるかを問う。条件1で棄却。一般性（2、固有1）・根拠と壁（3）・新規性（4）・二問への適用（5、固有2）・採否（6、固有3）は未認定。認定の三者査読（7）は未実施。

<a id="round5"></a>
### 21.1　第5回　組織ごとに丸めるか、一括で丸めるか

[反証済み no-go] [検算前の三説](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8639#issuecomment-8253984093)。素数 $p$、各件の原因数 $m_i\ge1$。$\mathbb F_p^k$ に各 $m_i$ 点の集合 $A_i$ を自由に置き、和から各項を一意に戻せるときの最小 $k$ を測る。個別説は $u_i=\log_p m_i$ を各々切り上げて足す。総数説は総和の切上げ、半桁説はこれと $\sum\lfloor u_i+1/2\rfloor$ の大きい方を取る。

| 二元・三件 | 個別 | 総数 | 半桁 | 実際 |
| --- | --- | --- | --- | --- |
| 各3点 | 6 | 5 | 6 | 6 |
| 各5点 | 9 | 7 | 7 | 8 |

三点の差集合は平面全体であり、その平面同士が直和でなければならない。五点なら一組を平行移動して零を含め、張る空間の次元を $r$ とすると $3\le r\le4$。残る二組の和25点は各剰余類に高々 $\lfloor 2^r/5\rfloor$ 個。七桁なら計16または24で足りない。

八桁での三組は、各整数を二進表示して
$$
 \{0,113,182,139,94\},\quad \{0,1,2,4,8\},\quad \{0,16,32,64,128\}.
$$
四桁の $X=\{0,1,2,4,8\}$ について $X+X$ の外の五点を $C$ とする。非零十五点を $C,U^{-1}C,V^{-1}C$ に三等分できる可逆写像 $U,V$ を取った。三項の差の和が零なら、ある $x$ について $x,Ux,Vx$ が全て $X+X$ に入るので $x=0$。同じ125通りを、和そのものでも再検査した。

<details>
<summary>三つの五点集合と衝突の検査。巡回群で二点ずつを合わせたときの値の種類数も比較する</summary>

```python
from itertools import product, combinations
def span(rows):
    s = {0}
    for x in rows:
        s |= {x ^ y for y in s}
    return s

def direct(sets):
    x = [0]
    for a in sets:
        x = [v ^ z for v in x for z in a]
        if len(set(x)) < len(x):
            return False
    return True

# 5 choices. A linear map on the first five slots can be written
# on four independent differences and projected onto span dimension r.
def single_bound(m,k):
    return max((2**r//m)*2**(k-r) for r in range(min(k,m-1)+1))
print("cosets", single_bound(5,7), 5**2)
# For 3, the three pair differences in any one block fill a plane.
print("planes", all(len(span([x,y])) == 4
                    for x,y in combinations(range(1,64),2)))
print("3", direct([[0,1<<(2*i),2<<(2*i)] for i in range(3)]))
X = [0,1,2,4,8]
D = {x^y for x in X for y in X}
C = set(range(16))-D
def ev(A,x):
    y = 0
    for i,v in enumerate(A):
        if x>>i & 1:
            y ^= v
    return y
# Quotient by the graph of a four-bit variable and two bijections.
T = {}
for A in product(range(1,16), repeat=4):
    if len(span(A)) == 16:
        T.setdefault(frozenset(x for x in range(1,16)
                               if ev(A,x) in C), A)
for U,A in T.items():
    if C.isdisjoint(U) and (V:=frozenset(range(1,16))-C-U) in T:
        B=T[V]
        break
print("caps", len(T), sorted(C), sorted(U), sorted(V))
# Output (a(x)+y,b(x)+z). Check (x,y,z) directly.
Y = [[ev(A,v) ^ ev(B,v)<<4 for v in X], X, [v<<4 for v in X]]
print("5", A, B, Y, direct(Y))
# Check pair sums in cyclic groups of several exponents.
for m in (3,4,5,6,7,8):
    print("pair",m,max(len({(x+y)%m for x in (0,a) for y in (0,b)})
                       for a,b in product(range(1,m),repeat=2)))
```

```text
cosets 24 25
planes True
3 True
caps 168 [7, 11, 13, 14, 15] [3, 4, 6, 8, 9] [1, 2, 5, 10, 12]
5 (1, 6, 11, 14) (7, 11, 8, 5) [[0, 113, 182, 139, 94], [0, 1, 2, 4, 8], [0, 16, 32, 64, 128]] True
pair 3 3
pair 4 4
pair 5 4
pair 6 4
pair 7 4
pair 8 4
```

</details>

[反証済み no-go] **独立反証と小さな反例。** 積 $P=\prod m_i$ を小さくする。$p=5$ の二点二組は $\{0,1\},\{0,2\}$ を使い一桁、個別説は二桁。$p=3$ の二点三組の総数説と、二点・四点の半桁説はどちらも二桁を予測する。二点の差が直線全体を埋め、他の組はその商でも全ての和を区別する必要があるので、実際にはどちらも三桁になる。$P<8$ で単点以外の複数組は二点二組と二点・三点だけ。$p\ge P$ では混合基数で一桁、$p<P$ なら二元の二点・三点で三桁、他は二桁で、後二説の予測に合う。
逆向きにも、$p=7$ の三点三組は半桁説の三桁を要しない。$0,1,2$ を $e_1,e_2,(2,3)$ の各方向に取る。最後の差の係数が $\pm1$ なら第2座標、$\pm2$ なら第1座標を他の二つで消せない。

三説を同時に破る最小積24の例は $p=5$ の二点・二点・六点。予測は4、2、2だが、三桁で初めの二組を一桁に、残りを二桁に収めるのが最適。二桁で初めの二方向が従属なら和四点の差が直線を埋め、剰余類が五つしかない。独立なら和を単位正方形にできる。六点を置くとき、上下に隣接する二行では同列・隣列が禁止され計二点まで。行・列とも巡回的に数え、五対で延べ十点以下では六点に足りない。

<details>
<summary>独立反証。各集合を平行移動し、和で衝突した枝を打ち切る。最小性は積26以下の全サイズ列で照合する</summary>

```python
"""Small additive packing counterexamples. Run with python3 a5ref.py.

Only the standard library is used. The search normalizes by translation and
prunes on actual collisions. There is no assumption of linear factors,
arithmetic progressions, pairwise independence, or a coordinate normal form.
"""

from itertools import product
from math import isqrt, prod


def ceil_log(p, m):
    d, bound = 0, 1
    while bound < m:
        d, bound = d + 1, bound * p
    return d


def nearest(p, m):
    # floor(log_p m + 1/2) >= d iff m^2 >= p^(2d-1).
    d, threshold = 0, p
    while m * m >= threshold:
        d, threshold = d + 1, threshold * p * p
    return d


def conjectures(p, sizes):
    lo = ceil_log(p, prod(sizes))
    hi = sum(ceil_log(p, x) for x in sizes)
    return hi, lo, max(lo, sum(nearest(p, x) for x in sizes))


def feasible(p, sizes, k):
    """Decide existence by constructing disjoint translates of all partial sums."""
    if prod(sizes) > p**k:
        return False
    points = list(product(range(p), repeat=k))
    index = {x: i for i, x in enumerate(points)}
    n = len(points)
    plus = [[index[tuple((x + y) % p for x, y in zip(a, b))]
             for b in points] for a in points]

    def visit(i, sums):
        if i == len(sizes):
            return True
        # Translate this factor so that it contains 0. Other elements can be
        # chosen in increasing order. Each new translate must avoid all others.
        masks = [sum(1 << row[s] for s in sums) for row in plus]

        def extend(start, remaining, used):
            if remaining == 0:
                if i + 1 == len(sizes):
                    return True
                return visit(i + 1, [j for j in range(n) if used & (1 << j)])
            for a in range(start, n - remaining + 1):
                if not used & masks[a] and extend(
                    a + 1, remaining - 1, used | masks[a]
                ):
                    return True
            return False

        return extend(1, sizes[i] - 1, masks[0])

    return visit(0, [0])


def certify(p, sizes, k, factors, expected):
    """Check an upper witness by enumerating actual tuples, then rule out k-1."""
    assert tuple(map(len, factors)) == sizes
    assert all(len(set(a)) == len(a) for a in factors)
    assert all(len(v) == k and all(0 <= x < p for x in v)
               for a in factors for v in a)
    sums = {tuple(sum(col) % p for col in zip(*t)) for t in product(*factors)}
    assert len(sums) == prod(sizes)
    assert not feasible(p, sizes, k - 1)
    assert conjectures(p, sizes) == expected
    print(f"p={p}  m={sizes}  P={len(sums)}  K={k}  predictions={expected}")


def line(p, v, count):
    return [tuple((i * x) % p for x in v) for i in range(count)]


def examples():
    certify(5, (2, 2), 1, [[(0,), (1,)], [(0,), (2,)]], (2, 1, 1))
    axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    certify(3, (2, 2, 2), 3, [line(3, v, 2) for v in axes], (3, 2, 3))
    certify(3, (2, 4), 3,
            [line(3, axes[0], 2), [(0, a, b) for a, b in product(range(2), repeat=2)]],
            (3, 2, 2))
    certify(2, (3, 5), 5,
            [[(0, 0, 0, 0, 0), (1, 0, 0, 0, 0), (0, 1, 0, 0, 0)],
             [(0, 0, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 1, 0),
              (0, 0, 0, 0, 1), (0, 0, 0, 1, 1)]], (5, 4, 4))
    certify(7, (3, 3, 3), 2,
            [line(7, v, 3) for v in [(1, 0), (0, 1), (2, 3)]], (3, 2, 3))
    pair = [line(5, v, 2) for v in [(1, 0, 0), (2, 0, 0)]]
    certify(5, (2, 2, 6), 3,
            pair + [line(5, axes[1], 5) + [axes[2]]], (4, 2, 2))
    certify(5, (2, 2, 2, 3), 3,
            pair + [line(5, axes[1], 2), line(5, axes[2], 3)], (4, 2, 2))


def size_lists(limit, first=2):
    """All nondecreasing lists of factors >=2 with product <= limit."""
    for x in range(first, limit + 1):
        yield (x,)
        for tail in size_lists(limit // x, x):
            yield (x,) + tail


def minimality():
    # Remove singleton factors. One remaining factor gives all three predictions.
    # For p >= P, the digits in mixed radix give K=1. At most one factor can
    # round up to 1, since the prime p is not a square. Thus predictions 2 and
    # 3 are exact in that entire infinite tail. For conjecture 1, P>=4 is
    # necessary for any failure, and p=2,3 at P=4 have a forced value K=2.
    small_primes = [p for p in range(2, 27)
                    if all(p % q for q in range(2, isqrt(p) + 1))]
    conflicts = []
    over_candidates = []
    for sizes in size_lists(26):
        P = prod(sizes)
        if len(sizes) == 1:
            continue
        for p in small_primes:
            if p >= P:
                continue
            hi, lo, third = conjectures(p, sizes)
            assert lo <= third <= hi
            if P < 8:
                assert hi == lo
            if P < 24 and hi - lo >= 2:
                conflicts.append((p, sizes))
                assert feasible(p, sizes, lo)
            if third > lo:
                over_candidates.append((p, sizes))
                assert not feasible(p, sizes, third - 1)
    assert set(conflicts) == {(p, (2, 2, 2, 2)) for p in (5, 7, 11, 13)}
    assert set(over_candidates) == {
        (3, (2, 2, 2)), (3, (2, 2, 2, 2)), (3, (2, 2, 2, 3)), (3, (2, 2, 6))
    }
    print("Before P=24, hi-lo >= 2 and p<P:", conflicts)
    print("Before P=27, third > lo:", over_candidates)
    print("Minimum products: C1=4, C2=8, C3-low=8, C3-high=27, all=24.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable verification.")
    examples()
    minimality()
```

```text
p=5  m=(2, 2)  P=4  K=1  predictions=(2, 1, 1)
p=3  m=(2, 2, 2)  P=8  K=3  predictions=(3, 2, 3)
p=3  m=(2, 4)  P=8  K=3  predictions=(3, 2, 2)
p=2  m=(3, 5)  P=15  K=5  predictions=(5, 4, 4)
p=7  m=(3, 3, 3)  P=27  K=2  predictions=(3, 2, 3)
p=5  m=(2, 2, 6)  P=24  K=3  predictions=(4, 2, 2)
p=5  m=(2, 2, 2, 3)  P=24  K=3  predictions=(4, 2, 2)
Before P=24, hi-lo >= 2 and p<P: [(5, (2, 2, 2, 2)), (7, (2, 2, 2, 2)), (11, (2, 2, 2, 2)), (13, (2, 2, 2, 2))]
Before P=27, third > lo: [(3, (2, 2, 2)), (3, (2, 2, 2, 2)), (3, (2, 2, 2, 3)), (3, (2, 2, 6))]
Minimum products: C1=4, C2=8, C3-low=8, C3-high=27, all=24.
```

</details>

[開予想] **引継ぎ。** 三説とも棄却。残すのは全ての和を区別する条件と上の最小例。個数を対数で丸める方法は、差が部分空間を埋めるか、その補集合で空間を分けられるかを見失う。次は、他の入力が一意に読めるまま詰められる集合の大きさを一件で調べることが、複数件でどこまで効くかを問う。中心が反証されたためこの回で認定の査読は行わない。

[開予想] **第5回の照合。** 条件1は三説とも反証。条件2（一般性、固有1）・3（根拠と壁）・4（新規性）・5（二問への適用、固有2）・6（工学、固有3）は後継で再検査する。条件7は未審査。位置をまたぐ合成が必要な B、C の同時解決はまだ主張しない。

</details>
