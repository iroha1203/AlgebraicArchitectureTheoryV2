<a id="fourtests"></a>
# G-147　第17回の独立反証と検算記録

[本編の判定](../G-147-aat-asymptotic-cost-and-arithmetic-batch-gap.md#press17) ・ [事前の本試験](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626#issuecomment-8248029404) ・ [事前の追試](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8626#issuecomment-8248175516)

[有限計算で支持された予想] 各コードを一つずつ標準入力に渡し `python3 -I -B -` で実行する。標準ライブラリだけを用いる。直下はその出力。各担当の記号はコード内で閉じる。分割不能な最大高さを B または W、(68) の上限を H または境界と呼ぶ。A、B、甲、乙は各試験の候補名である。一般の予想の証明とはしない。

[錐と格子](#cone17) ・ [実在列](#ids17) ・ [読解半径](#radius17) ・ [共有予約](#pool17)

<a id="cone17"></a>
## 面、格子と分割不能点

<details>
<summary>三次元の錐、位数分布、追加一行</summary>

```python
"""python3 -I -B - で標準入力から実行。計算は整数のみ。"""
from collections import Counter
from itertools import combinations, product
from math import gcd, lcm, prod


def bound(d, delta, b):
    # B ≤ H と同値な整数比較
    return b <= d or 2 ** (2 * (b - d)) * d**d <= delta**d


def points(n):
    return [(x, y, n-x-y) for x in range(n+1) for y in range(n-x+1)]


def dot(p, q):
    return sum(a*b for a, b in zip(p, q))


def cross(u, v):
    x, y, z = u
    a, b, c = v
    return y*c-z*b, z*a-x*c, x*b-y*a


def normal(u, v):
    a = cross(u, v)
    return tuple(x // gcd(*a) for x in a)


def polygons(rays, limit):
    # 高さ1 の断面を12倍し、辞書順最小の端から反時計回りに狭義凸な多角形を作る。
    r = sorted(rays, key=lambda v: (12*v[0]//sum(v), 12*v[1]//sum(v)))
    edges = {(i, j): normal(x, y) for i, x in enumerate(r) for j, y in enumerate(r) if i != j}

    def good(row, rows):
        return max(row)-min(row) <= limit and all(abs(sum(cross(row, a))) <= limit for a in rows)

    def walk(path, rows):
        a, b = path[0], path[-1]
        if len(path) >= 3:
            tail = edges[b, a]
            if dot(r[path[-2]], tail) > 0 and dot(r[path[1]], tail) > 0 and good(tail, rows):
                signed = [v for v in rows+[tail] if min(v) < 0]
                if len(signed) <= 6:
                    yield tuple(r[i] for i in path), signed
        if len(path) == 9:
            return
        for c in range(a+1, len(r)):
            if c in path:
                continue
            if len(path) >= 2 and (dot(r[c], edges[a, b]) <= 0 or dot(r[c], rows[-1]) <= 0):
                continue
            row = edges[b, c]
            if good(row, rows):
                yield from walk(path+[c], rows+[row])

    for i in range(len(r)-2):
        yield from walk([i], [])


def lattices(m):
    # 列操作で取る上三角の標準形
    for a in range(1, m+1):
        for b in range(1, m//a+1):
            if m % (a*b):
                continue
            c = m//(a*b)
            for u, v, w in product(range(a), range(a), range(b)):
                def member(p):
                    x, y, z = p
                    if z % c:
                        return False
                    y -= w*(z//c)
                    return not y % b and not (x-u*(y//b)-v*(z//c)) % a
                yield (a, b, c, u, v, w), member


def rank_three():
    stats = Counter()
    best = {}
    for m in range(1, 17):
        for hnf, member in lattices(m):
            rays = [p for j in range(1, 5) for p in points(j) if member(p) and not any(
                member(tuple(a//g for a in p)) for g in range(2, j+1) if gcd(*p) % g == 0)]
            if len(rays) < 3:
                continue
            allpts = [p for j in range(1, 12) for p in points(j) if member(p)]
            allowed = {}
            for r, rows in polygons(rays, 16//m):
                delta = m * max(abs(sum(cross(x, y))) for x, y in combinations(rows+points(1), 2))
                assert delta <= 16
                d = max(map(sum, r))
                valid = (1 << len(allpts))-1
                for a in rows:
                    if a not in allowed:
                        allowed[a] = sum(1 << i for i, p in enumerate(allpts) if dot(a, p) >= 0)
                    valid &= allowed[a]
                # 独立な端3本以下の正係数和を使うと、非端の原子は高さ 3D 未満
                atoms, seen = [], set()
                while valid:
                    bit = valid & -valid
                    valid -= bit
                    p = allpts[bit.bit_length()-1]
                    if sum(p) >= 3*d:
                        break
                    x, y, z = p
                    if not any((x-i, y-j, z-k) in seen for i, j, k in atoms):
                        atoms.append(p)
                    seen.add(p)
                b = sum(atoms[-1])
                # 2次元以下は原始端の高さ以内で生成。全錐は3次小行列式の最大公約数で判定。
                for j in range(d, b+1):
                    small = [q for q in atoms if sum(q) <= j]
                    if gcd(*(dot(x, cross(y, z)) for x, y, z in combinations(small, 3))) == m:
                        break
                else:
                    raise AssertionError
                assert bound(d, delta, b)
                stats[d, delta, b, j, len(r)>3, m] += 1
                if b > j:
                    best.setdefault((d, delta, b, j), (r, rows, hnf, atoms))
    print('階数3 総数', sum(stats.values()), '非単体', sum(v for k, v in stats.items() if k[4]),
          '指数に異なる素因数あり', sum(v for k, v in stats.items() if k[5] in (6, 10, 12, 14, 15)))
    for d in range(1, 5):
        s = [(k, v) for k, v in stats.items() if k[0] == d]
        print('D', d, '件数', sum(v for k, v in s), '最大B', max(k[2] for k, v in s),
              'B>J', sum(v for k, v in s if k[2] > k[3]))
        keys = [k for k in best if k[0] == d]
        if keys:
            print('最小 (D,Δ,B,J)', min(keys), '端・追加行・標準形・原子', best[min(keys)])


def groups(m, lower=2):
    if m == 1:
        yield ()
    for d in range(lower, m+1):
        if m % d == 0 and (m == d or (m//d) % d == 0):
            for tail in groups(m//d, d):
                yield (d,)+tail


def table(g):
    x = list(product(*map(range, g)))
    order = [lcm(*(a//gcd(a, b) for a, b in zip(g, u))) for u in x]
    add = [[x.index(tuple((a+b) % c for a, b, c in zip(u, v, g))) for v in x] for u in x]
    return x, order, add, [a.index(0) for a in add]


def weighted(g):
    # 零和を含まない整列列に総和の逆元を加え、極小零和列の位数分布を集計。
    x, order, add, inv = table(g)
    profiles = Counter()

    def walk(sums, total, lo, seq):
        profiles[tuple(sorted(seq + [order[total]]))] += 1
        for z in range(lo, len(x)):
            if inv[z] not in sums:
                walk(sums | {add[z][a] for a in sums}, add[total][z], z, seq+[order[z]])

    walk({0}, 0, 1, [])
    # s=max(重み)/D。区分ごとに Σ min(s,1/o)−1−log₂(ms)/2 は凸、端点 s=1/t で検査。
    m = len(x)
    for seq in profiles:
        for t in set(order):
            u = sum(m//max(t, o) for o in seq)
            assert u <= m or 2**(2*(u-m)) <= (m//t)**m
    return sum(profiles.values()), len(profiles)


def signed(g, a, b):
    # 追加1行。正側最大a、負側絶対値最大b。末尾の (−1,0) は余りの変数。
    x, order, add, inv = table(g)
    m = len(x)
    pos = [(p, i) for p in range(a+1) for i in range(m) if order[i] <= 4 and (p or i)]
    neg = [(-q, j) for q in range(1, b+1) for j in range(m)] + [(-1, 0)]

    def height(p, i, q, j):
        if not p:
            return 1
        h = gcd(p, q)
        y = tuple((-q//h*u + p//h*v) % c for u, v, c in zip(x[i], x[j], g))
        return (p-q)//h * order[x.index(y)]

    edge = [[height(*p, *q) for q in neg[:-1]]+[1] for p in pos]
    hist = Counter()

    def walk(left, right, d, s, z, sums):
        # 両側を別々に整列。整数成分の部分和は −b より大、a 以下。
        side, labels = (left, pos) if s <= 0 else (right, neg)
        for k in range(side[-1] if side else 0, len(labels)):
            t, u = labels[k]
            if s <= 0:
                dd = max([d, order[u]]+[edge[k][j] for j in right])
                lft, rgt = left+(k,), right
            else:
                dd = max([d]+[edge[i][k] for i in left])
                lft, rgt = left, right+(k,)
            if dd > 4:
                continue
            if (-t, inv[u]) in sums:
                if s+t == 0 and add[z][u] == 0 and lft and rgt:
                    real = [j for j in rgt if j != len(neg)-1]
                    if real and max(pos[i][0] for i in lft) == a and min(neg[j][0] for j in real) == -b:
                        n = len(lft)+len(real)
                        assert bound(dd, m*(a+b), n)
                        hist[n] += 1
                continue
            walk(lft, rgt, dd, s+t, add[z][u], sums | {(w+t, add[u][v]) for w, v in sums})

    walk((), (), 1, 0, 0, {(0, 0)})
    return hist


def examples():
    # 一般の最小例。0 ≤ x,y ≤ t は三つの不等式から従う。
    g = [(2, -1, 0), (-1, 2, 0), (-2, -2, 3)]
    assert max(abs(cross(u, v)[2]) for u, v in combinations(g, 2)) == 6
    small = [(x, y, t) for t in range(1, 4) for x in range(t+1) for y in range(t+1)
             if all(dot((x, y, t), a) >= 0 for a in g)]
    assert [p for p in small if p[2] == 1] == [(0, 0, 1)]
    assert (2, 2, 3) in small and (2, 2, 2) not in small
    assert gcd(*(dot(x, cross(y, z)) for x, y, z in combinations([p for p in small if p[2] <= 2], 3))) == 1
    print('一般の3次元例、全点を高さ3まで列挙', small)
    # (D,Δ,J,B)=(3,9,4,5)。軸の剰余類での比較。
    reps = [(x, y, z) for x, y, z in product(range(3), repeat=3)
            if x == y == (-z) % 3 and x+y+z]
    assert reps == [(1, 1, 2), (2, 2, 1)]
    assert tuple(2*t % 3 for t in reps[0]) == reps[1]
    print('3次元合同条件、軸以外の原子', reps)
    # 非負象限の4対を x_i ≥ y_i で切り、全 y_i は同じ偶奇。別の4変数 z に z_1+z_2 ≥ z_3 を課す。
    # x_i−y_i と y_i に移すと、後者の4次元にだけ偶奇条件が残る。
    reps = [v for v in product(range(2), repeat=4) if len(set(v)) == 1 and any(v)]
    assert reps == [(1, 1, 1, 1)] and 2*sum(reps[0]) == 8
    assert bound(4, 16, 8) and not bound(4, 16, 9)
    # 3変数成分は軸2本と斜めの端2本をもち、全小行列式の最大値1、kを入れると2。
    rows = points(1)+[(1, 1, -1)]
    assert max(abs(dot(a, cross(b, c))) for a, b, c in combinations(rows, 3)) == 1
    assert max(abs(sum(cross(a, b))) for a, b in combinations(rows, 2)) == 2
    print('非単体12次元の等号例、偶奇条件の非零代表', reps[0], '高さ', 2*sum(reps[0]))


examples()
rank_three()
codes = [weighted(g) for m in range(1, 25) for g in groups(m)]
print('位数24以下の有限可換群', len(codes), '列の延長', sum(c[0] for c in codes),
      '群別の位数分布総数', sum(c[1] for c in codes))
# a+b=2 では基本の半群を重み1の軸・重み2の対で生成できる。weighted に含まれる。
for m in range(1, 6):
    for g in groups(m):
        hist = Counter()
        for a in range(1, 16//m):
            for b in range(1, 16//m+1-a):
                if a+b >= 3:
                    hist.update(signed(g, a, b))
        print('追加1行 a+b≥3 群', g, '型の分解不能な多重集合数', sum(hist.values()), '最大高さ', max(hist))
print('検査した全対象で B≤H')
```

```text
一般の3次元例、全点を高さ3まで列挙 [(0, 0, 1), (0, 0, 2), (1, 1, 2), (1, 2, 2), (2, 1, 2), (0, 0, 3), (1, 1, 3), (1, 2, 3), (2, 1, 3), (2, 2, 3)]
3次元合同条件、軸以外の原子 [(1, 1, 2), (2, 2, 1)]
非単体12次元の等号例、偶奇条件の非零代表 (1, 1, 1, 1) 高さ 8
階数3 総数 12073 非単体 8024 指数に異なる素因数あり 120
D 1 件数 1 最大B 1 B>J 0
D 2 件数 77 最大B 3 B>J 0
D 3 件数 1322 最大B 5 B>J 159
最小 (D,Δ,B,J) (3, 9, 4, 3) 端・追加行・標準形・原子 (((0, 1, 2), (1, 0, 2), (1, 1, 1), (0, 1, 1)), [(2, 2, -1), (-2, 1, 1), (0, -1, 1)], (1, 1, 1, 0, 0, 0), [(0, 1, 1), (0, 1, 2), (1, 0, 2), (1, 1, 1), (1, 1, 2)])
D 4 件数 10673 最大B 7 B>J 1032
最小 (D,Δ,B,J) (4, 8, 5, 4) 端・追加行・標準形・原子 (((0, 1, 3), (1, 0, 3), (1, 0, 2), (1, 1, 2), (0, 1, 2)), [(3, 3, -1), (-2, 0, 1), (0, -2, 1)], (1, 1, 1, 0, 0, 0), [(0, 1, 2), (1, 0, 2), (0, 1, 3), (1, 0, 3), (1, 1, 2), (1, 1, 3)])
位数24以下の有限可換群 37 列の延長 658904 群別の位数分布総数 3377
追加1行 a+b≥3 群 () 型の分解不能な多重集合数 42 最大高さ 5
追加1行 a+b≥3 群 (2,) 型の分解不能な多重集合数 65 最大高さ 5
追加1行 a+b≥3 群 (3,) 型の分解不能な多重集合数 64 最大高さ 6
追加1行 a+b≥3 群 (2, 2) 型の分解不能な多重集合数 249 最大高さ 7
追加1行 a+b≥3 群 (4,) 型の分解不能な多重集合数 112 最大高さ 6
追加1行 a+b≥3 群 (5,) 型の分解不能な多重集合数 3 最大高さ 3
検査した全対象で B≤H
```

</details>

<a id="ids17"></a>
## 原票ごとに絞った列と独立な錐の探索

<details>
<summary>四件と十三件、幅2での選択、法2、3、5の格子</summary>

```python
"""整数分割の反証と有限検査。Python 標準ライブラリのみ、標準出力のみ。

    python3 -I -B -

最初の例の役割の順は a,b,c。各列は個体番号の組。合同式は法ごとに
任意の線形結合を許す。全素数冪で整数線形結合に入ることは、列格子による
商が有限生成アーベル群であることから、符号付き整数解と同値。
以下では必要な符号付き整数解を実際の個体ごとに検算する。

A は非負実解と全素数冪での解から非負整数解を予想する。A' ではさらに
実解で全列の重みを正にする。B は原始端の最大高さ D と、個数和の行 k に
不等式の d−1 行を添えた格子基底上の絶対行列式の最大値 Δ を用いる。
候補の十分幅は floor(D (1 + log2(Δ/D)/2))。B の数値検査は有限の
範囲のみであり、一般の証明ではない。格子ラベル (q, 指数) は、指数 p
なら q の直交超平面、それ以外なら q の張る直線の法 p での逆像。

最小性の理由
* 型の階数が 2 以下なら非負実解と整数解の存在で足りる。型の張る錐の両端の
  原始点 u,v を考える。格子は型の生成するものを取る。基底でない
  場合、半開基本平行四辺形内に非零格子点 y がある。y と u+v−y の
  うち係数和が 1 以下の方の原始点は高さが幅以下。これを挿入すると
  両小錐で格子指数が真に下がる。基底に細分すれば整数分割を得る。
  どの挿入点も元の錐・格子に属する。目標の表示で実際に使う点は
  目標以下なので個体を割り当てられる。階数 1 なら原始点だけで足りる。
* 個体列行列の階数が 3 以下なら、独立な行のみに射影し必要なら
  行を複製して 3 行にする。射影後の解は実行可能性から全行の解。
  同じ列はまとめる。零列は無視する。空の目標は初めから分割可能。
  全体列なら直ちに完了。単独列が 2 本以上なら残る行を覆う任意の
  列に不足分の単独列を足せばよい。単独列が 1 本だけなら他 2 行の
  ペアがない場合、他 2 行を覆うために単独列の行が重み 2 以上に
  なってしまう。最後に全列がペアなら行和 3 で整数解はない。
  階数 4 以上かつ 4 列以下では独立なので実解と整数解が同一になる。
  同様に型が 3 種以下ならその階数が 2 以下か型が独立である。
  よって下の 3役・4個体・4型・5列は各数量について最小。
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd, prod


def require(ok):
    if not ok:
        raise AssertionError("検算不一致")


def coverage(people, weights):
    total = dict.fromkeys(people, 0)
    for col, t in weights.items():
        require(len(set(col)) == len(col) > 0)
        for i in col:
            total[i] += t
    return set(total.values())


def exact_count(people, columns):
    """第1未使用行を含む列で分岐し、順序を無視して完全被覆を数える。"""
    bit = {i: 1 << j for j, i in enumerate(people)}
    edges = [sum(bit[i] for i in c) for c in columns]

    @lru_cache(None)
    def rec(mask):
        if not mask:
            return 1
        first = mask & -mask
        return sum(rec(mask ^ c) for c in edges if c & first and c & mask == c)

    return rec((1 << len(bit)) - 1)


def people_for(x):
    return tuple(k + str(i) for k, n in zip("ABC", x) for i in range(n))


def counts(col):
    return tuple(sum(i[0] == k for i in col) for k in "ABC")


def valid(x):
    a, b, c = x
    return 2 * a <= 2 * b + c and 2 * b <= 2 * a + c and c <= 2 * a + 2 * b


U, P, R, S = (1, 1, 0), (1, 1, 1), (1, 0, 2), (0, 1, 2)


def columns_for(people):
    return tuple(c for n in (1, 2, 3) for c in combinations(people, n)
                 if valid(counts(c)))


def check_lifts(people, columns):
    """正の有理解と整数解を個体の行へ持ち上げる。"""
    a, b, c = counts(people)
    kinds = {col: counts(col) for col in columns}
    multiplicity = Counter(kinds.values())
    require(set(multiplicity) == {U, P, R, S})

    # R の係数を t とする全ての実解。非負線形結合の可能範囲は [lo,hi]。
    def coeff(t):
        return {U: 3 * t - a + 2 * b - c, P: c + 2 * a - 2 * b - 4 * t,
                R: t, S: t - a + b}

    lo = max(0, a - b, Q(a - 2 * b + c, 3))
    hi = Q(c + 2 * a - 2 * b, 4)
    require(lo < hi and lo // 1 == hi // 1 and lo.denominator != 1)
    totals = coeff((lo + hi) / 2)
    real = {e: totals[p] / multiplicity[p] for e, p in kinds.items()}
    require(min(real.values()) > 0 and coverage(people, real) == {1})

    # t=0 で各型の最初の実在列を使う。その後、ABC のうち一役だけを
    # 入れ替えた列との差を加え、同役内で各行の総和を 1 にそろえる。
    z = dict.fromkeys(columns, 0)
    for kind, t in coeff(0).items():
        first = next(e for e in columns if kinds[e] == kind)
        z[first] += t
    root = next(e for e in columns if kinds[e] == P)
    for i in people:
        if i not in root:
            take = 1 - sum(z[e] for e in columns if i in e)
            alt = tuple(i if j[0] == i[0] else j for j in root)
            z[alt] += take
            z[root] -= take
    require(all(isinstance(t, int) for t in z.values()))
    require(coverage(people, z) == {1})
    return lo, hi


def three_roles():
    print("A, A'　制約 2|a−b| ≤ c ≤ 2(a+b)　幅3。以下の整数解は負の係数を許す")
    x = (1, 1, 2)
    people = people_for(x)
    cols = columns_for(people)
    require(valid(x) and len(cols) == 5 and exact_count(people, cols) == 0)
    lo, hi = check_lifts(people, cols)
    pos = {e: Q(2 if counts(e) in (R, S) else 1, 5) for e in cols}
    signed = {e: {U: -1, P: 1, R: 0, S: 0}[counts(e)] for e in cols}
    require(coverage(people, pos) == coverage(people, signed) == {1})
    print(f"  x={x}　R の総係数は [{lo},{hi}]　完全被覆数 0")
    for e in cols:
        print("   ", " ".join(e), " 正の重み", pos[e], " 整数重み", signed[e])

    x = (3, 3, 7)
    people = people_for(x)
    cols = columns_for(people)
    require(valid(x) and len(cols) == 198 and exact_count(people, cols) == 0)
    lo, hi = check_lifts(people, cols)
    require(coverage(people, dict.fromkeys(cols, 1)) == {45})
    print(f"  x={x}　R の総係数は [{lo},{hi}]　完全被覆数 0")
    print("  全198列を各 1/45 で使用して全行1")

    # 4 重被覆 T。45·1 + 4·(−11) = 45·(−3) + 4·34 = 1。
    four = {("A0", "B0"), ("A1", "B1")}
    for j, i in enumerate((0, 1, 2, 6)):
        four.add((f"A{min(j, 2)}", f"B{min(j, 2)}", f"C{i}"))
    for j in range(6):
        for k, shift in (("A", 0), ("B", 2)):
            pair = sorted(((j + shift) % 7, (j + shift + 1) % 7))
            four.add((f"{k}{j % 3}", f"C{pair[0]}", f"C{pair[1]}"))
    require(len(four) == 18 and four <= set(cols))
    require(coverage(people, dict.fromkeys(four, 1)) == {4})
    print("  4重被覆 T")
    for e in sorted(four):
        print("   ", " ".join(e))
    factors = []
    for out_t, in_t in ((1, -10), (-3, 31)):
        z = {e: in_t if e in four else out_t for e in cols}
        require(coverage(people, z) == {1})
        factors.append(prod(set(z.values())))
        print(f"  整数解 T外 {out_t}, T内 {in_t}")
    require(gcd(*factors) == 1)
    print("  任意の素数冪で一方の整数解の全198係数が単元")
    after = Counter()
    for chosen in cols:
        rem = tuple(i for i in people if i not in chosen)
        residual = tuple(e for e in cols if set(chosen).isdisjoint(e))
        require(residual == columns_for(rem))
        after[counts(chosen), check_lifts(rem, residual)] += 1
    for (p, (lo, hi)), n in sorted(after.items()):
        print(f"  {p} を使用した残り {n}件　正の実解あり、整数解あり、"
              f"R の総係数は [{lo},{hi}]")


def graph_stress(h):
    """幅 2 でも任意の h−1 回の局所選択を通過できる。

    独立な中心 h 点の全てを、互いに素な h+2 個の奇数完全グラフの
    全頂点につなぐ。各頂点の制約を z_v ≤ Σ_{u隣接v} z_u とすると、
    各役 1 個体で許される列は辺のみ。完全被覆では各奇数成分が
    少なくとも 1 個の中心を使うので不可能。
    """
    size = 2 * h + 1
    hubs = tuple(range(h))
    blocks = tuple(tuple(range(h + size*i, h + size*(i+1))) for i in range(h+2))
    outer = sum(blocks, ())
    people = hubs + outer
    edges = set(product(hubs, outer))
    for block in blocks:
        edges.update(combinations(block, 2))
    adj = {i: {j for j in people if tuple(sorted((i, j))) in edges} for i in people}
    require(all(adj.values()))
    require(edges == {e for k in (1, 2) for e in combinations(people, k)
                      if all(adj[i].intersection(e) for i in e)})
    seen = set()
    checks = []
    for k in range(h):
        count = 0
        for choice in combinations(sorted(edges), k):
            used = set().union(*choice)
            if len(used) != 2 * k:
                continue
            count += 1
            H = tuple(i for i in hubs if i not in used)
            B = tuple(tuple(i for i in b if i not in used) for b in blocks)
            # 中心の置換・成分の置換・成分内の置換で同型になる残りは一度だけ。
            key = len(H), tuple(sorted(map(len, B)))
            if key in seen:
                continue
            seen.add(key)
            O = sum(B, ())
            r, s = len(H), len(O)
            require(0 < r < s and min(map(len, B)) >= 3 and (s-r) % 2 == 0)
            real = dict.fromkeys(product(H, O), Q(1, s))
            for b in B:
                real.update(dict.fromkeys(combinations(b, 2), Q(s-r, s*(len(b)-1))))
            require(set(real) == {e for e in edges if used.isdisjoint(e)})
            require(min(real.values()) > 0 and coverage(H + O, real) == {1})
            z = dict.fromkeys(real, 0)
            for i in O:
                z[H[0], i] = 1
            for j in H[1:]:
                z[j, O[0]] = 1
                z[H[0], O[0]] -= 1
            # 残る中心 H[0] の余り s−r を三角形で打ち消す。
            for i in O[:2]:
                z[H[0], i] -= (s-r) // 2
            z[O[:2]] += (s-r) // 2
            require(coverage(H + O, z) == {1})
        checks.append(count)
    print(f"A, A'　幅2、中心{h}、奇数成分{h+2}、各{size}人　"
          f"0..{h-1}列選択の全件数 {checks}、残り {len(seen)} 型すべてに正の実解と整数解")


@lru_cache(None)
def bound(D, delta):
    """B の切り捨てを 2^(2(h−D)) D^D ≤ Δ^D だけで判定。"""
    require(delta >= D > 0)
    h = D
    while (D ** D << (2 * (h + 1 - D))) <= delta ** D:
        h += 1
    return h


def parity_family():
    # M={x | x_i は全部同じ偶奇} の基底は 1, 2e_2, ..., 2e_d。
    # 原始端は 2e_i。k と任意の d−1 本の座標行の行列式の絶対値は
    # 基底変換前 1、変換後 2^(d−1)。全1は非零の真部分和を許さない。
    for d in range(2, 101):
        require(bound(2, 1 << (d - 1)) == d)
        if d <= 16:
            full = (1 << d) - 1
            require(all((m ^ (m >> 1)) & (full >> 1) for m in range(1, full)))
    print("B　全座標同偶奇　D=2, Δ=2^(d−1), 境界=d")
    print("  d=2..100 で境界確認、d=2..16 で全1の全非空真部分集合を照合")


def points_of_height(h, d):
    if d == 1:
        yield (h,)
    else:
        for a in range(h + 1):
            for tail in points_of_height(h-a, d-1):
                yield (a,) + tail


def probe_lattices(p, d, points, rays, rows, all_bits):
    """p=1 は通常格子。p が素数なら F_p 上の直線と超平面の逆像を全て使う。"""
    if p == 1:
        yield "通常", 1, (), (), all_bits
        return
    require(p in (2, 3, 5))
    groups = defaultdict(lambda: bytearray((all_bits.bit_length()+7)//8))
    for i, v in points:
        groups[tuple(x % p for x in v)][i >> 3] |= 1 << (i & 7)
    masks = [(v, int.from_bytes(bits, "little")) for v, bits in groups.items()]
    for q in product(range(p), repeat=d):
        if not any(q):
            continue
        j = next(i for i, x in enumerate(q) if x)
        if q[j] != 1:
            continue

        def line(v):
            return all((x - v[j]*y) % p == 0 for x, y in zip(v, q))

        def plane(v):
            return sum(x*y for x, y in zip(v, q)) % p == 0

        for inside, annihilator, index in ((line, plane, p**(d-1)), (plane, line, p)):
            # p Z^d ⊂ M。Z^d 上で原始の行が M 上で p で割れるのは、
            # その剰余が M mod p を消すときに限る。行だけを原始化し k は保つ。
            heights = [sum(v)*(1 if inside(v) else p) for v in rays]
            content = [p if annihilator(v) else 1 for v in rows]
            resident = sum(bits for v, bits in masks if inside(v))
            yield (q, index), index, heights, content, resident


def cone_test(d, limit, p=1, *, full=False):
    """d=3,4。非負条件 d 行を含み、通常格子で Δ≤limit の全充実錐。

    単体を真に切る原始整数行の最小値は負、最大値は正で、座標行との
    行列式から差は limit 以下。冗長行を落とすと Δ は増えない。
    各非座標行が面を支える場合だけ残す。追加しても冗長行は復活しない。
    独立な原始端 r≤d 本による非負有理表示があり、高さ≥dD の点には
    係数≥1 の端が存在する。full=True では高さ dD−1 まで検査する。

    通常は次の初等的な短縮で高さ (d−1)D−1 までとする。端以外の分解
    不能点 x の係数を 0<a_i/m<1、m を最小共通分母とする。r≤2 なら
    高さは 2D 未満。r≥3 で係数和が r−1 以上と仮定する。0≤t<m のうち
    t a_i mod m が a_i を超える個数は m−a_i−gcd(a_i,m)。和集合の
    大きさは m−r 以下で、全 i で超えない t が 0,1 以外にもある。
    t x の各係数から整数部を引いた点は格子点で、分母の最小性と端の
    独立性から 0,x と異なる。係数ごとに x 以下なので x は分解でき、
    矛盾。従って高さは (r−1)D 未満。
    """
    require(d in (3, 4))
    rows = [r for r in product(range(1-limit, limit), repeat=d)
            if min(r) < 0 < max(r) and max(r)-min(r) <= limit and gcd(*r) == 1]
    m = len(rows)
    idx = {v: i for i, v in enumerate(rows)}
    action = [tuple(idx[tuple(v[j] for j in perm)] for v in rows)
              for perm in permutations(range(d))]
    axes = tuple(range(m, m+d))
    rows.extend(tuple(int(i == j) for i in range(d)) for j in range(d))
    projected = [tuple(v[i]-v[-1] for i in range(d-1)) for v in rows]

    def det(i, j, *rest):
        # k を第1行に加えた小行列式の絶対値。最終列を他列から引く。
        if d == 3:
            a, b = projected[i]
            x, y = projected[j]
            return abs(a*y - b*x)
        a, b, c = projected[i]
        x, y, z = projected[j]
        p, q, r = projected[rest[0]]
        return abs(a*(y*r-z*q) - b*(x*r-z*p) + c*(x*q-y*p))

    def compatible(i, j):
        return det(i, j) <= limit if d == 3 else all(det(i, j, k) <= limit for k in axes)

    after = [frozenset(j for j in range(i+1, m) if compatible(i, j)) for i in range(m)]
    # 各端は d−1 行の余因子列の原始化なので高さ≤Δ。
    rays = [v for h in range(1, limit+1) for v in points_of_height(h, d) if gcd(*v) == 1]
    val = [[sum(x*y for x, y in zip(v, r)) for r in rays] for v in rows]
    ok = [sum(1 << i for i, f in enumerate(t) if f >= 0) for t in val]
    zero = [sum(1 << i for i, f in enumerate(t) if f == 0) for t in val]

    def vertices(A, allowed):
        # r を含む全ての等号面の共通部分に他の候補がなければ端。
        # 端でなければこの共通部分には異なる端が少なくとも二つある。
        result = 0
        todo = allowed
        while todo:
            single = todo & -todo
            todo ^= single
            face = allowed
            for j in A:
                if zero[j] & single:
                    face &= zero[j]
            if face == single:
                result |= single
        return result

    # 混合基数で (高さ,x_1,...,x_{d-1}) をビット位置へ。高さが n 未満なら
    # 加算に桁上がりはない。高さ n 以上の和は対象のビットに混ざらない。
    factor = d if full else d-1
    n = factor * limit * p
    stride = n ** (d-1)
    masks = [(1 << (h * stride)) - 1 for h in range(n + 1)]
    points = [(h*stride + sum(x*n**i for i, x in enumerate(v[:-1])), v)
              for h in range(1, n) for v in points_of_height(h, d)]
    data = bytearray((n*stride+7)//8)
    for i, _ in points:
        data[i >> 3] |= 1 << (i & 7)
    all_bits = int.from_bytes(data, "little")
    lattices = tuple(probe_lattices(p, d, points, rays, rows, all_bits))

    @lru_cache(None)
    def good(row):
        # バイト配列で構築し、疎な大整数を一度だけ生成する。
        bits = bytearray((n*stride+7)//8)
        a, b, c, e = (rows[row]+(0,))[:4]
        for i, v in points:
            if a*v[0] + b*v[1] + c*v[2] + (e*v[3] if d == 4 else 0) >= 0:
                bits[i >> 3] |= 1 << (i & 7)
        return int.from_bytes(bits, "little")

    stats, heights, gaps, examples = Counter(), Counter(), Counter(), []
    best = None
    classes = 0

    def check(A, E, orbit, label, D, delta, local, bits):
        nonlocal best
        w = bound(D, delta)
        valid_bits = bits & masks[factor*D]
        small = valid_bits & masks[(factor*D-1)//2 + 1]
        # 分解可能な点には高さ半分以下の分解不能な加数がある。
        # 加数候補は高さの昇順に取り、既に分解できた候補を同時に除く。
        sums = 0
        while small:
            term = small & -small
            made = valid_bits << (term.bit_length()-1)
            sums |= made
            small &= ~(term | made)
        atoms = valid_bits & ~sums
        W = (atoms.bit_length()-1) // stride
        if not D <= W <= w:
            raise AssertionError(([rows[i] for i in A], label, D, delta, w, W))
        if W > bound(D, local):
            examples.append((tuple(rows[i] for i in A), label, D, local, delta, W))
        if W == w and W > D and delta**D > (D**D << (2*(W-D))):
            if best is None or W-D > best[0]:
                index = atoms.bit_length()-1
                coords = tuple(index // n**i % n for i in range(d-1))
                x = coords + (W-sum(coords),)
                best = (W-D, tuple(rows[i] for i in A), label, D, delta, x)
        stats[E.bit_count()] += orbit
        heights[W-D] += orbit
        gaps[w-W] += orbit

    def visit(A, E, choices, allowed, bits, orbit):
        nonlocal classes
        classes += 1
        # 領域外の交点も含む。対照として、端で交わる組だけの場合も計測。
        minors = []
        for subset in combinations(axes + A, d-1):
            value = det(*subset)
            on_edge = E
            for i in subset:
                on_edge &= zero[i]
            if value:
                minors.append((value, subset, on_edge))
        for label, index, height, content, resident in lattices:
            if p == 1:
                D = sum(rays[E.bit_length()-1])
                scaled = minors
            else:
                D = max(h for i, h in enumerate(height) if E & (1 << i))
                scaled = []
                for value, subset, edge in minors:
                    denom = prod(content[i] for i in subset)
                    require(value * index % denom == 0)
                    scaled.append((value * index // denom, subset, edge))
            delta = max(v for v, _, _ in scaled)
            local = max(v for v, _, edge in scaled if edge)
            check(A, E, orbit, label, D, delta, local, bits & resident)
        for v in sorted(choices):
            if not (E & ~ok[v] and E & ok[v] & ~zero[v]):
                continue
            if d == 4 and any(det(i, j, v) > limit for i, j in combinations(A, 2)):
                continue
            new_A = A + (v,)
            # 座標の置換で辞書順最小の行集合だけを残す。最小集合の
            # 各先頭部分も最小なので、途中の枝刈りで最終代表を失わない。
            images = set()
            for perm in action:
                other = tuple(sorted(perm[i] for i in new_A))
                if other < new_A:
                    break
                images.add(other)
            else:
                new_allowed = allowed & ok[v]
                new_E = vertices(axes + new_A, new_allowed)
                # d≤4 では断面の異なる3頂点が一直線に並ぶことはない。
                if any((new_E & zero[i]).bit_count() < d-1 for i in new_A):
                    continue
                visit(new_A, new_E, choices & after[v], new_allowed, bits & good(v), len(images))

    first = sum(1 << i for i, r in enumerate(rays) if sum(r) == 1)
    visit((), first, frozenset(range(m)), (1 << len(rays))-1, all_bits, 1)
    family = "通常格子" if p == 1 else f"法{p}の直線・超平面の逆像 {len(lattices)} 格子"
    print(f"B　d={d}、座標行を含み通常格子で Δ≤{limit}　候補行 {m}、"
          f"座標置換を除く錐 {classes}、{family}、置換込み {sum(stats.values())} 組、反例0")
    for name, result in (("端の本数", stats), ("最大の分解不能高さ W と D の差 W−D", heights),
                         ("境界と W の差", gaps)):
        print(" ", name, dict(sorted(result.items())))
    print("  比較用に Δ を端で交わる行だけに制限した場合の反例数（錐は同型を除く）", len(examples))
    if examples:
        print("  例（非座標行, 格子, D, 制限したΔ, Δ, W）", examples[0])
    if best:
        # 切り捨て後の境界を達成する例を、ビット集合を使わず全分割で再確認。
        _, extra, label, D, delta, x = best

        def admissible(y):
            if any(sum(a*b for a, b in zip(r, y)) < 0 for r in extra):
                return False
            if p == 1:
                return True
            q, index = label
            if index == p:
                return sum(a*b for a, b in zip(q, y)) % p == 0
            return any(all((a*t-b) % p == 0 for a, b in zip(q, y)) for t in range(p))

        require(admissible(x) and sum(x) == bound(D, delta))
        for y in product(*(range(i+1) for i in x)):
            if any(y) and y != x and admissible(y):
                require(not admissible(tuple(a-b for a, b in zip(x, y))))
        print(f"  切り捨て境界を達成　追加行 {extra}、格子 {label}、D={D}, Δ={delta}, "
              f"分解不能点 {x}（高さ {sum(x)}）")
    return classes * len(lattices), sum(stats.values())


if __name__ == "__main__":
    three_roles()
    for centers in (1, 2, 3):
        graph_stress(centers)
    parity_family()
    cases = ((3, 7), (4, 4), (3, 5, 2), (3, 3, 3), (3, 2, 5), (4, 3, 2))
    checked = tuple(cone_test(*case) for case in cases)
    print(f"B　錐と格子の組を直接検算 {sum(x for x, _ in checked)} 件、"
          f"座標置換を含めると {sum(y for _, y in checked)} 件、反例0")
```

```text
A, A'　制約 2|a−b| ≤ c ≤ 2(a+b)　幅3。以下の整数解は負の係数を許す
  x=(1, 1, 2)　R の総係数は [1/3,1/2]　完全被覆数 0
    A0 B0  正の重み 1/5  整数重み -1
    A0 B0 C0  正の重み 1/5  整数重み 1
    A0 B0 C1  正の重み 1/5  整数重み 1
    A0 C0 C1  正の重み 2/5  整数重み 0
    B0 C0 C1  正の重み 2/5  整数重み 0
  x=(3, 3, 7)　R の総係数は [4/3,7/4]　完全被覆数 0
  全198列を各 1/45 で使用して全行1
  4重被覆 T
    A0 B0
    A0 B0 C0
    A0 C0 C1
    A0 C3 C4
    A1 B1
    A1 B1 C1
    A1 C1 C2
    A1 C4 C5
    A2 B2 C2
    A2 B2 C6
    A2 C2 C3
    A2 C5 C6
    B0 C2 C3
    B0 C5 C6
    B1 C0 C6
    B1 C3 C4
    B2 C0 C1
    B2 C4 C5
  整数解 T外 1, T内 -10
  整数解 T外 -3, T内 31
  任意の素数冪で一方の整数解の全198係数が単元
  (0, 1, 2) を使用した残り 63件　正の実解あり、整数解あり、R の総係数は [4/3,7/4]
  (1, 0, 2) を使用した残り 63件　正の実解あり、整数解あり、R の総係数は [1/3,3/4]
  (1, 1, 0) を使用した残り 9件　正の実解あり、整数解あり、R の総係数は [5/3,7/4]
  (1, 1, 1) を使用した残り 63件　正の実解あり、整数解あり、R の総係数は [4/3,3/2]
A, A'　幅2、中心1、奇数成分3、各3人　0..0列選択の全件数 [1]、残り 1 型すべてに正の実解と整数解
A, A'　幅2、中心2、奇数成分4、各5人　0..1列選択の全件数 [1, 80]、残り 3 型すべてに正の実解と整数解
A, A'　幅2、中心3、奇数成分5、各7人　0..2列選択の全件数 [1, 210, 18900]、残り 9 型すべてに正の実解と整数解
B　全座標同偶奇　D=2, Δ=2^(d−1), 境界=d
  d=2..100 で境界確認、d=2..16 で全1の全非空真部分集合を照合
B　d=3、座標行を含み通常格子で Δ≤7　候補行 612、座標置換を除く錐 8532、通常格子、置換込み 49694 組、反例0
  端の本数 {3: 4777, 4: 17430, 5: 20499, 6: 6295, 7: 663, 8: 30}
  最大の分解不能高さ W と D の差 W−D {0: 49681, 1: 13}
  境界と W の差 {0: 46677, 1: 3017}
  比較用に Δ を端で交わる行だけに制限した場合の反例数（錐は同型を除く） 0
  切り捨て境界を達成　追加行 ((-2, -1, 2), (4, 1, -2))、格子 通常、D=3, Δ=6, 分解不能点 (1, 1, 2)（高さ 4）
B　d=4、座標行を含み通常格子で Δ≤4　候補行 802、座標置換を除く錐 3705、通常格子、置換込み 79286 組、反例0
  端の本数 {4: 9105, 5: 16110, 6: 20290, 7: 13586, 8: 11239, 9: 4532, 10: 2828, 11: 1200, 12: 396}
  最大の分解不能高さ W と D の差 W−D {0: 79252, 1: 34}
  境界と W の差 {0: 79196, 1: 90}
  比較用に Δ を端で交わる行だけに制限した場合の反例数（錐は同型を除く） 0
B　d=3、座標行を含み通常格子で Δ≤5　候補行 228、座標置換を除く錐 914、法2の直線・超平面の逆像 14 格子、置換込み 71596 組、反例0
  端の本数 {3: 14434, 4: 31794, 5: 22512, 6: 2730, 7: 126}
  最大の分解不能高さ W と D の差 W−D {0: 70674, 1: 712, 2: 132, 3: 60, 4: 18}
  境界と W の差 {0: 36795, 1: 8391, 2: 4536, 3: 5163, 4: 3487, 5: 13224}
  比較用に Δ を端で交わる行だけに制限した場合の反例数（錐は同型を除く） 0
  切り捨て境界を達成　追加行 ((-3, -2, 2), (3, 3, -2))、格子 ((0, 1, 0), 2)、D=5, Δ=10, 分解不能点 (1, 2, 4)（高さ 7）
B　d=3、座標行を含み通常格子で Δ≤3　候補行 48、座標置換を除く錐 42、法3の直線・超平面の逆像 26 格子、置換込み 5252 組、反例0
  端の本数 {3: 2678, 4: 2106, 5: 468}
  最大の分解不能高さ W と D の差 W−D {0: 4796, 1: 198, 2: 180, 3: 27, 4: 39, 5: 12}
  境界と W の差 {0: 2740, 1: 345, 2: 115, 3: 54, 4: 495, 5: 156, 6: 171, 7: 1176}
  比較用に Δ を端で交わる行だけに制限した場合の反例数（錐は同型を除く） 0
  切り捨て境界を達成　追加行 ()、格子 ((1, 1, 2), 9)、D=3, Δ=9, 分解不能点 (2, 2, 1)（高さ 5）
B　d=3、座標行を含み通常格子で Δ≤2　候補行 12、座標置換を除く錐 5、法5の直線・超平面の逆像 62 格子、置換込み 1178 組、反例0
  端の本数 {3: 992, 4: 186}
  最大の分解不能高さ W と D の差 W−D {0: 983, 1: 30, 2: 33, 3: 39, 4: 45, 5: 21, 6: 18, 7: 9}
  境界と W の差 {0: 574, 1: 9, 2: 30, 3: 3, 4: 9, 5: 40, 6: 117, 7: 36, 8: 39, 9: 30, 10: 30, 11: 261}
  比較用に Δ を端で交わる行だけに制限した場合の反例数（錐は同型を除く） 0
B　d=4、座標行を含み通常格子で Δ≤3　候補行 270、座標置換を除く錐 367、法2の直線・超平面の逆像 30 格子、置換込み 198030 組、反例0
  端の本数 {4: 44310, 5: 52920, 6: 42300, 7: 27000, 8: 19080, 9: 8280, 10: 3060, 11: 1080}
  最大の分解不能高さ W と D の差 W−D {0: 182155, 1: 9108, 2: 4607, 3: 1748, 4: 280, 5: 132}
  境界と W の差 {0: 93570, 1: 19194, 2: 4450, 3: 27581, 4: 19490, 5: 5236, 6: 28509}
  比較用に Δ を端で交わる行だけに制限した場合の反例数（錐は同型を除く） 0
  切り捨て境界を達成　追加行 ((-2, -2, 1, 1), (2, 2, -1, 0))、格子 ((0, 0, 0, 1), 2)、D=3, Δ=6, 分解不能点 (0, 1, 1, 2)（高さ 4）
B　錐と格子の組を直接検算 37445 件、座標置換を含めると 405036 件、反例0
```

</details>

<a id="radius17"></a>
## 三つの長さと観測の限界

<details>
<summary>位置を持つ道の球、内部最小費用と追加の障害</summary>

```python
"""3,6,9 頂点の道と印を持つ修正問題の有限検査。

Python 3.10 以上。標準ライブラリだけを使う。
    python3 -I -B -
位置は端から 0 始まり。反転の同型を直接確認して短い側を代表とする。
球の比較、修正費用、組の可否は互いに独立に計算する。全称命題の証明は含まない。
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, groupby, permutations, product
from math import gcd, lcm


TYPES = tuple((n, p) for n in (3, 6, 9) for p in range((n + 1) // 2))
EDGE, EXTRA = -1, -2


def graph(roles, paths, obstacles):
    """印の候補を障害頂点に直接つなぐ。障害の台は個体のビット集合。"""
    colors, adj, marks = [], [], []

    def add(color, neighbors=()):
        v = len(adj)
        colors.append(color)
        adj.append(set(neighbors))
        for w in adj[v]:
            adj[w].add(v)
        return v

    for role, (n, p) in zip(roles, paths, strict=True):
        vertices = [add(2 * role + (i == p)) for i in range(n)]
        marks.append(vertices[p])
        for pair in zip(vertices, vertices[1:]):
            add(EDGE, pair)
    for o in obstacles:
        add(EXTRA, (v for i, v in enumerate(marks) if o >> i & 1))
    return colors, adj


def ball(colors, adj, root, radius):
    """誘導球の完全な符号。切断前の次数は含めない。

    障害頂点を除くと道の集合になり、各道に印は高々一つ。
    根の有無を含む道の色列を反転で割り、同型の道の全置換で
    障害頂点の台の多重集合を最小化する。球内の閉路もそのまま残る。
    """
    visible = frontier = {root}
    for _ in range(radius):
        frontier = set().union(*(adj[v] for v in frontier)) - visible
        visible = visible | frontier
    extra = {v for v in visible if colors[v] == EXTRA}
    forest = visible - extra
    unused, pieces = forest.copy(), []
    for start in forest:
        if start not in unused or len(adj[start] & forest) > 1:
            continue
        word, mark, v = [], -1, start
        while True:
            unused.remove(v)
            word.append((colors[v], v == root))
            if colors[v] >= 0 and colors[v] % 2:
                assert mark == -1
                mark = v
            nxt = adj[v] & unused
            if not nxt:
                break
            v, = nxt
        pieces.append((tuple(min(word, word[::-1])), mark))
    assert not unused
    pieces.sort()
    shapes = tuple(word for word, _ in pieces)
    index = {v: i for i, (_, v) in enumerate(pieces) if v >= 0}
    supports = [(v == root, tuple(index[w] for w in adj[v] & forest)) for v in extra]

    def label(mapping):
        return tuple(sorted((flag, tuple(sorted(mapping[j] for j in members)))
                            for flag, members in supports))

    identity = list(range(len(shapes)))
    best = label(identity)
    if not supports:
        return shapes, best
    ties = []
    for _, group in groupby(identity, shapes.__getitem__):
        ids = tuple(group)
        # 隣接互換で不変な組は全置換でも不変。
        for a, b in zip(ids, ids[1:]):
            swap = identity.copy()
            swap[a], swap[b] = b, a
            if label(swap) != best:
                ties.append(ids)
                break
    if ties:
        for perm in product(*(permutations(ids) for ids in ties)):
            mapping = identity.copy()
            for ids, permuted in zip(ties, perm):
                for i, j in zip(ids, permuted):
                    mapping[i] = j
            best = min(best, label(mapping))
    return shapes, best


def observation(g, r):
    return Counter(ball(*g, root, r) for root in range(len(g[0])))


def cover_costs(n, p):
    """修正する候補の全列挙。添字は 0 が印の修正、1 が印を残す場合。"""
    best = [n + 1, n + 1]
    for mask in range(1 << n):
        if all(mask >> i & 3 for i in range(n - 1)):
            keep = 1 - (mask >> p & 1)
            best[keep] = min(best[keep], mask.bit_count())
    return tuple(best)


COST = {t: cover_costs(*t) for t in TYPES}
BASE = {t: min(c) for t, c in COST.items()}
OFFSET = {t: (a - BASE[t], b - BASE[t]) for t, (a, b) in COST.items()}


def kernel(columns):
    """全根の多重度ベクトルを有理数上で消去し、整数関係を返す。"""
    rows = sorted(set().union(*(c.keys() for c in columns)))
    basis, relations = {}, []
    for i, col in enumerate(columns):
        v = [Fraction(col[k]) for k in rows]
        v += [Fraction(i == j) for j in range(len(columns))]
        for k in sorted(basis):
            if v[k]:
                v = [a - v[k] * b for a, b in zip(v, basis[k])]
        pivot = next((j for j in range(len(rows)) if v[j]), None)
        if pivot is not None:
            basis[pivot] = [a / v[pivot] for a in v]
        else:
            values = v[len(rows):]
            scale = lcm(*(a.denominator for a in values))
            nums = [int(a * scale) for a in values]
            relations.append(tuple(a // gcd(*nums) for a in nums))
    return len(basis), relations


def statistics(n, p, radius):
    """道の両端への距離の個数と、両端の次数が見える短い道の個数。"""
    f = Counter(q=1, N=n)
    for d in range(radius):
        f[f"B{d}"] = int(p == d) + int(n - 1 - p == d)
    if n <= radius:
        f[f"T{n},{p}"] = 1
    return f


def short_radius_certificates():
    """自由と強制の場合の線形推定の上限を各列で検算する。"""
    for (n, p), costs in COST.items():
        b0, b1 = statistics(n, p, 2)["B0"], statistics(n, p, 2)["B1"]
        assert abs(Fraction(13*n, 24) - Fraction(1, 2) - min(costs)) <= Fraction(n, 24)
        forced = (Fraction(n, 2),
                  Fraction(8*n - 6 + 9*b0, 15),
                  Fraction(6*n + 4*b0 - 3*b1, 12))
        for estimator, denom in zip(forced, (6, 15, 18)):
            assert abs(estimator - costs[0]) <= Fraction(n, denom)
    print("各列での上限を確認。自由 R=0..2 は 1/24、強制 R=0,1,2 は 1/6,1/15,1/18")


def one_path_columns(max_q):
    """各球型に別の桁を割り当て、桁上がりのない整数加算で多重集合を合併する。"""
    result = []
    for r in range(7):
        cols = []
        for n, p in TYPES:
            col = observation(graph([0], [(n, p)], []), r)
            assert col == observation(graph([0], [(n, n - 1 - p)], []), r)
            assert COST[n, p] == cover_costs(n, n - 1 - p)
            cols.append(col)
        rank, relations = kernel(cols)
        summaries = [statistics(*t, r) for t in TYPES]
        assert rank == kernel(summaries)[0]
        # 一方の核の基底をもう一方に掛けて、階数だけの一致を排除する。
        for v in relations:
            for k in set().union(*(s.keys() for s in summaries)):
                assert sum(a * s[k] for a, s in zip(v, summaries)) == 0
        print(f"R={r} 行列階数={rank} 核の次元={len(relations)} 距離統計と核が一致")
        if r >= 3:
            for relation in relations:
                print("   ", relation)
        keys = sorted(set().union(*(col.keys() for col in cols)))
        base = 17 * max_q + 1
        result.append({t: sum(col[k] * base ** i for i, k in enumerate(keys))
                       for t, col in zip(TYPES, cols)})
    return result


def single_role(columns, max_q):
    # 同じ役割だけを使い、印を自由に残せる場合と全修正を要する場合を双方調べる。
    for r, col in enumerate(columns):
        first, worst, checked = [None] * 2, [Fraction(0)] * 2, 0
        for q in range(1, max_q + 1):
            table = {}
            for paths in combinations_with_replacement(TYPES, q):
                checked += 1
                key = sum(map(col.__getitem__, paths))
                free = sum(map(BASE.__getitem__, paths))
                forced = sum(COST[t][0] for t in paths)
                costs = free, forced
                n = sum(t[0] for t in paths)
                if key not in table:
                    table[key] = (n, list(costs), list(costs))
                    continue
                size, lo, hi = table[key]
                assert size == n
                for i in range(2):
                    lo[i] = min(lo[i], costs[i])
                    hi[i] = max(hi[i], costs[i])
                    if hi[i] > lo[i]:
                        worst[i] = max(worst[i], Fraction(hi[i] - lo[i], 2 * n))
                        first[i] = min(first[i] or (q, n), (q, n))
        print(f"R={r} 道の多重集合={checked} 最初の相違(q,N)={first}"
              f" 最大半幅(自由,強制)={tuple(map(str, worst))}")


def feasible(x, in_s, width):
    """個体を区別して組の和集合を列挙し、残余を検査後、印を残せる集合を全部求める。"""
    assert in_s(*x)
    roles = tuple(i for i, n in enumerate(x) for _ in range(n))
    full = (1 << len(roles)) - 1

    def counts(mask):
        return tuple(sum(mask >> j & 1 for j, role in enumerate(roles) if role == i)
                     for i in range(len(x)))

    valid = {m for m in range(full + 1) if in_s(*counts(m))}
    groups = [m for m in valid if 0 < m.bit_count() <= width]
    packed = {0}
    for group in groups:
        packed |= {m | group for m in packed if not m & group}
    packed = {m for m in packed if (full ^ m) in valid}
    allowed = {m for m in range(full + 1) if any(m & b == m for b in packed)}
    return roles, allowed, set(map(counts, packed))


def minimal_forbidden(q, allowed):
    return tuple(m for m in range(1 << q) if m not in allowed and all(
        m ^ (1 << j) in allowed for j in range(q) if m >> j & 1))


def optimizer(allowed):
    """印を残す全選択について費用を最小化。個体ごとの固定費を外して結果を再利用する。"""
    @lru_cache(None)
    def extra(costs):
        return min(sum(c[m >> j & 1] for j, c in enumerate(costs)) for m in allowed)

    def tau(paths):
        return sum(map(BASE.__getitem__, paths)) + extra(tuple(map(OFFSET.__getitem__, paths)))
    return tau


def predicted(x, packed, r):
    """R=4,5 に対する差の不等式から、固定した x で予測する最大半幅。"""
    alpha, beta = {4: (1, 9), 5: (2, 24)}[r]

    @lru_cache(None)
    def deficit(z):
        return min(sum(max(0, a - b) for a, b in zip(z, y)) for y in packed)

    best = Fraction(0)
    for h in product(*(range(v + 1) for v in x)):
        limits = [min(a // alpha, (v - a) // (2 * alpha - 1)) for a, v in zip(h, x)]
        for k in product(*(range(n + 1) for n in limits)):
            low = tuple(a - b for a, b in zip(h, k))
            gap = deficit(h) - deficit(low)
            best = max(best, Fraction(gap, 2 * (3 * sum(x) + beta * sum(k))))
    return best


def exhaustive(x, in_s, width, columns):
    roles, allowed, packed = feasible(x, in_s, width)
    tau = optimizer(allowed)
    tables = [{}, {}]
    worlds = 0
    choices = []
    for count in x:
        choices.append([(paths, *(sum(map(col.__getitem__, paths)) for col in columns[4:6]))
                        for paths in combinations_with_replacement(TYPES, count)])
    for pieces in product(*choices):
        worlds += 1
        paths = sum((part[0] for part in pieces), ())
        cost = tau(paths)
        n = sum(t[0] for t in paths)
        for i, table in enumerate(tables, 1):
            key = tuple(part[i] for part in pieces)
            if key in table:
                v = table[key]
                v[0], v[1] = min(cost, v[0]), max(cost, v[1])
                assert v[2] == n
            else:
                table[key] = [cost, cost, n]
    found = []
    for r, table in enumerate(tables, 4):
        half = max((Fraction(hi - lo, 2 * n) for lo, hi, n in table.values() if hi > lo),
                   default=Fraction(0))
        assert half == predicted(x, packed, r)
        found.append(str(half))
    print(f"x={x} W={width} 全列挙数={worlds} 残せる印集合数={len(allowed)}"
          f" 最大半幅(R4,R5)={tuple(found)}")


# 各対は役割一つで使用する。追加障害のある直接計測には他の役割や道も入れる。
PAIRS = {
    1: (((3, 0), (3, 0), (9, 2)), ((3, 1), (6, 0), (6, 0))),
    2: (((3, 0), (9, 0)), ((6, 0), (6, 0))),
    3: (((9, 3),), ((9, 4),)),
    4: (((6, 0), (9, 1)), ((6, 1), (9, 0))),
    5: (((6, 0), (6, 2), (9, 1), (9, 1), (9, 4)),
        ((6, 1), (6, 1), (9, 0), (9, 2), (9, 3))),
}
SECOND_R4 = (((6, 0), (9, 2), (9, 3)), ((6, 2), (9, 0), (9, 4)))


def compare(roles, paths, obs, radius, next_radius=False):
    a, b = (graph(roles, p, obs) for p in paths)
    assert observation(a, radius) == observation(b, radius)
    if next_radius:
        assert observation(a, radius + 1) != observation(b, radius + 1)


def measured_pair(x, in_s, width, r, pad=(), repeat=1):
    roles, allowed, _ = feasible(x, in_s, width)
    obs = minimal_forbidden(len(roles), allowed)
    tau = optimizer(allowed)
    paths = tuple(p * repeat + pad for p in PAIRS[r])
    for obstacles in ((), obs):
        compare(roles, paths, obstacles, r, True)
    costs = tuple(map(tau, paths))
    n = sum(t[0] for t in paths[0])
    ranks = dict(sorted(Counter(m.bit_count() for m in obs).items()))
    half = Fraction(abs(costs[0] - costs[1]), 2 * n)
    print(f"R={r} x={x} W={width} N={n} τ={costs} 半幅={half}"
          f" 障害の台の大きさ別個数={ranks} 両観測で一致、R+1 で相違")


def all_ideals():
    """個数 (5,2) で役割内対称な非空の下方閉族すべて。S からの実現は要求しない。"""
    roles = (0,) * 5 + (1,) * 2
    count, checked, most = 0, 0, 0
    for z, y, x in combinations_with_replacement(range(-1, 6), 3):
        if x < 0:
            continue
        count += 1
        allowed = {m for m in range(128)
                   if (m & 31).bit_count() <= (x, y, z)[(m >> 5).bit_count()]}
        obs = minimal_forbidden(7, allowed)
        most = max(most, len(obs))
        for r, pair in [*PAIRS.items(), (4, SECOND_R4)]:
            pad = ((3, 0), (9, 1), (3, 1), (6, 2))[:5 - len(pair[0])]
            paths = tuple(p + pad + ((3, 1), (9, 2)) for p in pair)
            compare(roles, paths, obs, r)
            checked += 1
    print(f"下方閉族={count} 追加障害つきで一致した対={checked} 最大障害数={most}")


def compare_all_costs(columns):
    """個数 (5,5) の役割内対称な非空下方閉族をすべて調べる。

    一役割の全配置について、印を残す個数の上限ごとに最小修正数を求める。
    同じ観測を持つ対では自由時の費用が等しいことを検査して相殺する。
    同じ費用差を与える対の中では最小の分母だけを残せばよい。
    """
    for r in (4, 5):
        fibers = {}
        for paths in combinations_with_replacement(TYPES, 5):
            n = sum(t[0] for t in paths)
            obs = sum(map(columns[r].__getitem__, paths))
            costs = [sum(COST[t][mask >> j & 1] for j, t in enumerate(paths))
                     for mask in range(32)]
            row = tuple(min(c for mask, c in enumerate(costs) if mask.bit_count() <= k)
                        for k in range(6))
            fibers.setdefault((n, obs), set()).add(row)
        pairs = {}
        for (n, _), rows in fibers.items():
            assert len({row[-1] for row in rows}) == 1
            adjusted = [tuple(c - row[-1] for c in row) for row in rows]
            for key in product(adjusted, repeat=2):
                pairs[key] = min(n, pairs.get(key, n))
        possible = {a for a, b in pairs}
        both = [((a, b), (c, d), 2*(n+m))
                for (a, c), n in pairs.items() for (b, d), m in pairs.items()]
        hist = Counter()
        # limits[j] は第 2 役割の印を 5-j 個残すときの第 1 役割の上限。
        for limits in combinations_with_replacement(range(-1, 6), 6):
            if limits[-1] < 0:
                continue
            maximal = [(v, 5-j) for j, v in enumerate(limits)
                       if v >= 0 and (j == 0 or limits[j-1] < v)]
            fee = {(a, b): min(a[i] + b[j] for i, j in maximal)
                   for a, b in product(possible, repeat=2)}
            half = max(Fraction(fee[u] - fee[v], den) for u, v, den in both)
            assert half == predicted((5, 5), maximal, r)
            hist[half] += 1
        counts = {str(k): v for k, v in sorted(hist.items())}
        print(f"R={r} x=(5,5) 下方閉族={sum(hist.values())} 最大半幅別の族数={counts}")


def sharp_threshold():
    """S = {x : ある t=0,1 で全 i につき x_i ≡ t a_i (mod 2 a_i)}。

    a = (m,m,m,1,...,1)、W=2m、x=a。小さい組の有無を和の集合で調べる。
    """
    for r, m, inactive in ((4, 2, 35), (5, 5, 11)):
        alpha, beta = {4: (1, 9), 5: (2, 24)}[r]
        for d in range(inactive - 1, inactive + 2):
            x = (m,) * 3 + (1,) * d
            q = sum(x)
            for t in (0, 1):
                sizes = {0}
                for a in x:
                    sizes = {s + j for s in sizes for j in range(a + 1)
                             if (j - t * a) % (2 * a) == 0}
                assert sizes == {t * q} and q > 2 * m
            roles = tuple(i for i, v in enumerate(x) for _ in range(v))
            paths = tuple(p * 3 + ((3, 1),) * d for p in PAIRS[r])
            for obs in ((), tuple(1 << j for j in range(q))):
                compare(roles, paths, obs, r, True)
            n = sum(t[0] for t in paths[0])
            costs = tuple(sum(COST[t][0] for t in p) for p in paths)
            half = Fraction(abs(costs[0] - costs[1]), 2 * n)
            # 任意の個数で残余の最小値は t a。増分が正なら
            # (2 alpha - 1) k_i < a_i であり、該当するのは最初の 3 役割の k_i=1 のみ。
            assert sum((a - 1) // (2*alpha - 1) for a in x) == 3
            assert half == max(Fraction(j, 2*(3*q + beta*j)) for j in range(4))
            print(f"R={r} a=({m},{m},{m},1×{d}) W={2*m} N={n} τ={costs} 半幅={half}")


def main():
    print("道の型", TYPES)
    short_radius_certificates()
    columns = one_path_columns(8)
    single_role(columns, 8)

    def parity(a, b, c):
        return a % 2 == b % 2 == c % 2

    def mod_three(a, b, c, d):
        return a % 3 == b % 3 == c % 3 == d % 3

    def cone(a, b):
        return b <= a <= 4*b and (a - b) % 3 == 0

    def coupled(a, b, c):
        return c <= a + b <= 5*c and (a + b - c) % 4 == 0

    cases = [
        ((5,), lambda a: a % 5 == 0, 4),
        ((6,), lambda a: True, 1),
        ((3, 3), lambda a, b: (a + b) % 2 == 0, 2),
        ((4, 2), lambda a, b: a <= 2*b and b <= 2*a, 2),
        ((2, 1, 2), lambda a, b, c: c <= a + b <= 2*c, 2),
        ((5, 2), cone, 2),
        ((5, 1, 1), parity, 2),
    ]
    for case in cases:
        exhaustive(*case, columns)
    measured_pair((3,), lambda a: a % 3 == 0, 2, 1)
    measured_pair((2,), lambda a: True, 1, 2)
    measured_pair((1,), lambda a: True, 0, 3)
    measured_pair((2,), lambda a: a % 2 == 0, 1, 3, ((3, 1),))
    measured_pair((2,), lambda a: a % 2 == 0, 1, 3, repeat=2)
    measured_pair((2,), lambda a: a % 2 == 0, 1, 4)
    measured_pair((5,), lambda a: a % 5 == 0, 4, 5)
    measured_pair((5, 1, 1), parity, 2, 5, ((3, 0),) * 2)
    measured_pair((2, 2, 2, 2), mod_three, 3, 4, repeat=4)
    measured_pair((5, 2, 2, 2), mod_three, 3, 5, ((3, 0),) * 6)
    measured_pair((5, 1, 2), coupled, 2, 5, ((3, 1),) * 3)
    measured_pair((6, 1, 3), coupled, 2, 5, ((3, 1), (3, 0)) + ((3, 1),) * 3)
    all_ideals()
    compare_all_costs(columns)
    sharp_threshold()
    print("全検査完了")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assert を有効にして実行してください。")
    main()
```

```text
道の型 ((3, 0), (3, 1), (6, 0), (6, 1), (6, 2), (9, 0), (9, 1), (9, 2), (9, 3), (9, 4))
各列での上限を確認。自由 R=0..2 は 1/24、強制 R=0,1,2 は 1/6,1/15,1/18
R=0 行列階数=2 核の次元=8 距離統計と核が一致
R=1 行列階数=3 核の次元=7 距離統計と核が一致
R=2 行列階数=4 核の次元=6 距離統計と核が一致
R=3 行列階数=7 核の次元=3 距離統計と核が一致
    (0, 0, 1, -1, 0, -1, 1, 0, 0, 0)
    (0, 0, 1, 0, -1, -1, 0, 1, 0, 0)
    (0, 0, 0, 0, 0, 0, 0, 0, -1, 1)
R=4 行列階数=8 核の次元=2 距離統計と核が一致
    (0, 0, 1, -1, 0, -1, 1, 0, 0, 0)
    (0, 0, -1, 0, 1, 1, 0, -1, -1, 1)
R=5 行列階数=9 核の次元=1 距離統計と核が一致
    (0, 0, 1, -2, 1, -1, 2, -1, -1, 1)
R=6 行列階数=10 核の次元=0 距離統計と核が一致
R=0 道の多重集合=43757 最初の相違(q,N)=[(2, 12), (1, 3)] 最大半幅(自由,強制)=('1/24', '1/6')
R=1 道の多重集合=43757 最初の相違(q,N)=[(2, 12), (1, 9)] 最大半幅(自由,強制)=('1/24', '1/15')
R=2 道の多重集合=43757 最初の相違(q,N)=[(2, 12), (1, 9)] 最大半幅(自由,強制)=('1/24', '1/18')
R=3 道の多重集合=43757 最初の相違(q,N)=[None, (1, 9)] 最大半幅(自由,強制)=('0', '1/18')
R=4 道の多重集合=43757 最初の相違(q,N)=[None, (2, 15)] 最大半幅(自由,強制)=('0', '1/30')
R=5 道の多重集合=43757 最初の相違(q,N)=[None, (5, 39)] 最大半幅(自由,強制)=('0', '1/78')
R=6 道の多重集合=43757 最初の相違(q,N)=[None, None] 最大半幅(自由,強制)=('0', '0')
x=(5,) W=4 全列挙数=2002 残せる印集合数=1 最大半幅(R4,R5)=('1/33', '1/78')
x=(6,) W=1 全列挙数=5005 残せる印集合数=64 最大半幅(R4,R5)=('0', '0')
x=(3, 3) W=2 全列挙数=48400 残せる印集合数=64 最大半幅(R4,R5)=('0', '0')
x=(4, 2) W=2 全列挙数=39325 残せる印集合数=1 最大半幅(R4,R5)=('1/30', '0')
x=(2, 1, 2) W=2 全列挙数=30250 残せる印集合数=12 最大半幅(R4,R5)=('1/48', '0')
x=(5, 2) W=2 全列挙数=110110 残せる印集合数=18 最大半幅(R4,R5)=('1/39', '1/90')
x=(5, 1, 1) W=2 全列挙数=200200 残せる印集合数=31 最大半幅(R4,R5)=('0', '0')
R=1 x=(3,) W=2 N=15 τ=(9, 7) 半幅=1/15 障害の台の大きさ別個数={1: 3} 両観測で一致、R+1 で相違
R=2 x=(2,) W=1 N=12 τ=(5, 6) 半幅=1/24 障害の台の大きさ別個数={} 両観測で一致、R+1 で相違
R=3 x=(1,) W=0 N=9 τ=(4, 5) 半幅=1/18 障害の台の大きさ別個数={1: 1} 両観測で一致、R+1 で相違
R=3 x=(2,) W=1 N=12 τ=(5, 6) 半幅=1/24 障害の台の大きさ別個数={1: 2} 両観測で一致、R+1 で相違
R=3 x=(2,) W=1 N=18 τ=(8, 10) 半幅=1/18 障害の台の大きさ別個数={1: 2} 両観測で一致、R+1 で相違
R=4 x=(2,) W=1 N=15 τ=(7, 8) 半幅=1/30 障害の台の大きさ別個数={1: 2} 両観測で一致、R+1 で相違
R=5 x=(5,) W=4 N=39 τ=(19, 20) 半幅=1/78 障害の台の大きさ別個数={1: 5} 両観測で一致、R+1 で相違
R=5 x=(5, 1, 1) W=2 N=45 τ=(22, 22) 半幅=0 障害の台の大きさ別個数={1: 2, 5: 1} 両観測で一致、R+1 で相違
R=4 x=(2, 2, 2, 2) W=3 N=60 τ=(28, 32) 半幅=1/30 障害の台の大きさ別個数={1: 8} 両観測で一致、R+1 で相違
R=5 x=(5, 2, 2, 2) W=3 N=57 τ=(30, 30) 半幅=0 障害の台の大きさ別個数={1: 6, 4: 5} 両観測で一致、R+1 で相違
R=5 x=(5, 1, 2) W=2 N=48 τ=(21, 22) 半幅=1/96 障害の台の大きさ別個数={2: 16} 両観測で一致、R+1 で相違
R=5 x=(6, 1, 3) W=2 N=54 τ=(23, 24) 半幅=1/108 障害の台の大きさ別個数={3: 36} 両観測で一致、R+1 で相違
下方閉族=83 追加障害つきで一致した対=498 最大障害数=35
R=4 x=(5,5) 下方閉族=923 最大半幅別の族数={'0': 5, '1/78': 132, '1/48': 533, '1/44': 4, '1/38': 241, '1/33': 8}
R=5 x=(5,5) 下方閉族=923 最大半幅別の族数={'0': 156, '1/108': 738, '1/78': 29}
R=4 a=(2,2,2,1×34) W=4 N=147 τ=(55, 58) 半幅=1/98
R=4 a=(2,2,2,1×35) W=4 N=150 τ=(56, 59) 半幅=1/100
R=4 a=(2,2,2,1×36) W=4 N=153 τ=(57, 60) 半幅=1/102
R=5 a=(5,5,5,1×10) W=10 N=147 τ=(67, 70) 半幅=1/98
R=5 a=(5,5,5,1×11) W=10 N=150 τ=(68, 71) 半幅=1/100
R=5 a=(5,5,5,1×12) W=10 N=153 τ=(69, 72) 半幅=1/102
全検査完了
```

</details>

<a id="pool17"></a>
## 共有予約での最小化と最良誤差

<details>
<summary>四件の例の探索、全ての下方閉集合族と役割分割</summary>

```python
"""共有容量の小さい反例と、全根の誘導球を直接比較する有限検査。

再現コマンドは python3 -I -B -
仮定は有限個の役割、非負整数の容量とメニュー、正の総数 q、絶対誤差。
幅を q で測る。道の頂点数と印の位置は各個体で自由に選べる。
テストしない個体も予約を共有する。球には外次数を付けない。
位置の番号は 0 から数える。集合族は空集合を含む下方閉集合とする。

甲への反例の錐は 2a <= 2b+c, c <= 2a+b, b <= a+c。
幅 3 以下の元は 3 本の原始半直線ベクトルと (1,1,1)。
全テストでは機種 1 の使用数は 2b + {0,1,3} の a 回の和で、
予約数 q に一致する必要がある。(1,1,2) で初めて 1 件不足する。

乙にはテスト可能な個体集合の下方閉性だけを課して各 q <= 5 で検査。
実現可能なメニューの有無にかかわらず全ての下方閉集合族を含める。
有限探査の範囲と、無理係数を許す場合の最大値の非達成を区別する。
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd
from fractions import Fraction


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def cross(x, y):
    return tuple(x[i-2]*y[i-1] - x[i-1]*y[i-2] for i in range(3))


def det(cols):
    if not cols:
        return 1
    return sum((-1)**i * column[0] * det(tuple(
        c[1:] for j, c in enumerate(cols) if i != j))
        for i, column in enumerate(cols))


def cone_contains(gens, x):
    """独立な列を選び、正規方程式を整数の行列式で検査する。"""
    for k in range(1, len(x) + 1):
        for cols in combinations(gens, k):
            gram = tuple(tuple(dot(a, b) for b in cols) for a in cols)
            den = det(gram)
            if den == 0:
                continue
            rhs = tuple(dot(x, a) for a in cols)
            coeff = [det(gram[:j] + (rhs,) + gram[j+1:]) for j in range(k)]
            if min(coeff) >= 0 and all(dot(row, coeff) == den * val
                                       for row, val in zip(zip(*cols), x)):
                return True
    return False


def smaller():
    """q <= 3 の反例を排除する。群の必要条件だけを使う。

    最初に d > 0 となる点 x は q > J。x の台に制限した座標面上で、
    幅 q-1 以下の元の集合 G を全列挙。x は cone(G) に入り、
    mod 2 の張る空間にも入る。x-g が錐に入れば差は合同式を満たす
    整数であり、二つの小点で全テストを結合できる。
    """
    cases = necessary = 0
    for q in (1, 2, 3):
        for k in range(1, q + 1):
            for x in combinations_with_replacement(range(1, q + 1), k):
                if sum(x) != q:
                    continue
                points = [g for g in product(range(q), repeat=k) if 0 < sum(g) < q]
                for bits in range(1 << len(points)):
                    cases += 1
                    gs = [g for i, g in enumerate(points) if (bits >> i) & 1]
                    parity = lambda y: sum((a % 2) << j for j, a in enumerate(y))
                    span = {0}
                    for g in gs:
                        span |= {s ^ parity(g) for s in span}
                    if parity(x) not in span or not cone_contains(gs, x):
                        continue
                    necessary += 1
                    assert any(cone_contains(gs, tuple(a-b for a, b in zip(x, g)))
                               for g in gs), (gs, x)
    print("q<=3 の台と小点集合", cases, "錐と mod 2 を通過", necessary, "分割不能 0")


def search():
    """幅 3 以下の 3 本の原始半直線、合同式なし、x=(1,1,2) で再探索。

    予約は各役割共通で (1,2)。機種 1 の使用数を 0..3 から選ぶ
    空でない各メニューを、3 役割合計で選択肢 5 個まで全て試す。
    """
    x = (1, 1, 2)
    short = [z for z in product(range(4), repeat=3) if 0 < sum(z) <= 3]
    rays = [z for z in short if gcd(*z) == 1]
    cones = []
    for basis in combinations(rays, 3):
        if not det(basis):
            continue
        cols = basis if det(basis) > 0 else basis[::-1]
        walls = [cross(cols[i-2], cols[i-1]) for i in range(3)]
        inside = lambda z: all(dot(z, h) >= 0 for h in walls)
        if not inside(x):
            continue
        small = [z for z in short if inside(z)]
        if any(inside(tuple(a-b for a, b in zip(x, z))) for z in small):
            continue
        if gcd(*(det(cs) for cs in combinations(small, 3))) != 1:
            continue
        if any(gcd(*(gcd(*cross(u, v)) for u, v in combinations(
                [z for z in small if dot(z, h) == 0], 2))) != 1 for h in walls):
            continue
        cones.append(frozenset(small))
    menus = [m for k in (1, 2, 3) for m in combinations(range(4), k)]
    hits = Counter()
    selected = False
    for opts in product(menus, repeat=3):
        size = sum(map(len, opts))
        if size > 5:
            continue
        def full(z):
            totals = {0}
            for r in population(z):
                totals = {a+b for a in totals for b in opts[r]}
            return sum(z) in totals
        if full(x):
            continue
        good = {z for z in short if full(z)}
        for small in cones:
            if small <= good:
                hits[size] += 1
                if (small == {(0,1,1), (1,1,0), (1,0,2), (1,1,1)}
                        and opts == ((0,1,3), (2,), (0,))):
                    selected = True
    assert selected and min(hits) == 5
    print("x=(1,1,2) を分割できない対象錐", len(cones), "選択肢総数ごとの反例数", sorted(hits.items()))


def check_cone():
    """3 本の独立な原始半直線。各面について小点の群の指数を検算。"""
    u, v, w = rays = ((0, 1, 1), (1, 1, 0), (1, 0, 2))
    t, x = (1, 1, 1), (1, 1, 2)
    normals = ((-2, 2, 1), (2, 1, -1), (1, -1, 1))
    coordinates = lambda z: tuple(dot(h, z) for h in normals)
    assert [coordinates(y) for y in rays] == [(3, 0, 0), (0, 3, 0), (0, 0, 3)]
    small = [z for z in product(range(4), repeat=3)
             if 0 < sum(z) <= 3 and min(coordinates(z)) >= 0]
    assert set(small) == {*rays, t}
    assert all(gcd(*a) == 1 for a in rays)
    assert all(gcd(*cross(a, b)) == 1 for a, b in combinations(rays, 2))
    assert gcd(*(det(cols) for cols in combinations(small, 3))) == 1
    # 各座標は 3 本の半直線ベクトルの同じ座標の和未満。
    box = [z for z in product(*(range(sum(row)) for row in zip(*rays)))
           if all(0 <= n < 3 for n in coordinates(z))]
    assert set(box) == {(0, 0, 0), t, x}
    assert all(min(coordinates(tuple(a-b for a, b in zip(x, g)))) < 0 for g in small)
    print("全 8 面で小点の群の指数 1, 最大の原始半直線の幅 J=3")
    print("小点", small, "半開基本平行六面体の格子点", box, "分割不能", x)
    return small, x


def population(x):
    return tuple(r for r, n in enumerate(x) for _ in range(n))


def feasible(x, reserve, menu):
    """全てのスキップと機種別使用数の直積を、個体ごとに列挙。"""
    roles = population(x)
    limits = tuple(map(sum, zip(*(reserve[r] for r in roles))))
    choices = [(None,) + menu[r] for r in roles]
    allowed = 0
    for plan in product(*choices):
        used = tuple(sum(z[j] for z in plan if z is not None) for j in range(len(limits)))
        if all(a <= b for a, b in zip(used, limits)):
            mask = sum(1 << i for i, z in enumerate(plan) if z is not None)
            allowed |= 1 << mask
    return allowed


@cache
def cover(n, p):
    """修正する頂点集合そのものを全列挙。印を直す場合と自由な場合。"""
    costs = [n, n]
    for mask in range(1 << n):
        if any((mask >> i) & 3 == 0 for i in range(n-1)):
            continue
        k = mask.bit_count()
        if (mask >> p) & 1:
            costs[0] = min(costs[0], k)
        costs[1] = min(costs[1], k)
    return tuple(costs)


def obstruction_sets(family, q):
    return [s for s in range(1, 1 << q) if not (family >> s) & 1 and
            all((family >> (s ^ (1 << i))) & 1 for i in range(q) if s >> i & 1)]


def balls(paths, roles, obstructions=()):
    """二部接続グラフを作り、全根から BFS で半径 3 の誘導球を得る。

    外部頂点を含む球は、印からの相対位置と個体番号まで保存して比較。
    これは無名の彩色同型より強い十分条件。外部頂点を含まない球は
    根の左右に並ぶ色列を反転まで比較する。
    """
    adj, colors = defaultdict(set), {}

    def link(a, b):
        adj[a].add(b)
        adj[b].add(a)

    for i, (n, p) in enumerate(paths):
        for t in range(2*n - 1):
            node = (i, t-2*p)
            colors[node] = (-1, 0) if t % 2 else (roles[i], int(t == 2*p))
            if t:
                link(node, (i, t-2*p-1))
    for s in obstructions:
        colors[-1, s] = (-2, 0)
        for i in range(len(paths)):
            if (s >> i) & 1:
                link((-1, s), (i, 0))
    hist = Counter()
    for root in colors:
        seen = layer = {root}
        for _ in range(3):
            layer = {w for v in layer for w in adj[v]} - seen
            seen = seen | layer
        if any(i < 0 for i, _ in seen):
            nodes = frozenset((v, colors[v]) for v in seen)
            edges = frozenset((v, w) for v in seen for w in adj[v] if v < w and w in seen)
            hist[1, root, nodes, edges] += 1
        else:
            i, t = root
            arms = [tuple(colors[i, t+d*k] for k in (1, 2, 3) if (i, t+d*k) in seen)
                    for d in (-1, 1)]
            hist[0, colors[root], *sorted(arms)] += 1
    return hist


def path_checks():
    """道の中央の候補から両側に長さ 2 の腕が見えれば 3 頂点の道。

    この根の印の有無で 3 頂点の道の節約個体数も読める。
    候補総数 N、個体数 q、3 頂点の道の本数 m から 9 頂点の道の
    本数が (N - 6q + 3m)/3 と分かる。以下は個体ごとの恒等式を検査。
    """
    for n in (3, 6, 9):
        for p in range(n):
            hist = balls([(n, p)], [0])
            center = [color for (_, color, left, right), count in hist.items()
                      for _ in range(count) if color[0] == 0 and len(left) == len(right) == 2]
            assert len(center) == int(n == 3)
            assert n - 6 + 3*len(center) == 3*int(n == 9)
            force, free = cover(n, p)
            assert free == n//2
            assert force-free == center.count((0, 0)) + int(n == 9 and p % 2 == 0)
    print("全 18 通りの道で 3, 9 頂点の本数の観測式と費用式を確認")


def collision(roles, family):
    q = len(roles)
    allowed = [s for s in range(1 << q) if (family >> s) & 1]
    top = max(allowed, key=int.bit_count)
    d = q - top.bit_count()
    obs = obstruction_sets(family, q)
    worlds = [[(3, 0) if top >> i & 1 else (9, p) for i in range(q)] for p in (3, 4)]
    for extra in ([], obs):
        assert balls(worlds[0], roles, extra) == balls(worlds[1], roles, extra)
    costs = [min(sum(cover(*path)[(s >> i) & 1] for i, path in enumerate(world))
                 for s in allowed) for world in worlds]
    size = sum(n for n, _ in worlds[0])
    error = Fraction(abs(costs[1] - costs[0]), 2 * size)
    assert error == Fraction(d, 6*q + 12*d)
    return worlds, obs, costs, size, error


def example():
    small, x = check_cone()
    reserve = ((1, 2),) * 3
    menu = (((0, 3), (1, 2), (3, 0)), ((2, 1),), ((0, 3),))
    assert all(sum(a) == sum(reserve[r]) for r, m in enumerate(menu) for a in m)
    for y in small:
        assert feasible(y, reserve, menu) == (1 << (1 << sum(y))) - 1
    family = feasible(x, reserve, menu)
    assert family == (1 << 15) - 1
    worlds, obs, costs, size, error = collision(population(x), family)
    assert error > Fraction(1, 100)
    print("予約", reserve, "メニュー", menu, "小点の d は全て 0")
    print("x", x, "d=1, 極小障害のビットマスク", obs, "道 (長さ, 印の位置)", worlds)
    print("通常球と障害付き球が各々一致。最小修正数", costs, "候補数", size, "誤差下限", error)


@cache
def downsets(q):
    """最後の元を含む側が、含まない側の部分族となる再帰。空の族も含める。"""
    if q == 0:
        return (0, 1)
    return tuple(a | (b << (1 << (q-1))) for a in downsets(q-1)
                 for b in downsets(q-1) if b & ~a == 0)


def partitions(n, hi):
    if n == 0:
        yield ()
    for a in range(1, min(n, hi) + 1):
        for tail in partitions(n-a, a):
            yield (a,) + tail


@cache
def role_profiles(m):
    """同一役割の全ての道の多重集合。各球型で費用と節約個体数を記録。"""
    types = [(n, p) for n in (3, 6, 9) for p in range((n+1)//2)]
    profiles = [balls([(n, p)], [0]) for n, p in types]
    for (n, p), h in zip(types, profiles):
        assert balls([(n, n-1-p)], [0]) == h
        assert cover(n, n-1-p) == cover(n, p)
    table = defaultdict(set)
    for ix in combinations_with_replacement(range(len(types)), m):
        h = Counter()
        base = useful = size = 0
        for i in ix:
            h.update(profiles[i])
            n, p = types[i]
            a, b = cover(n, p)
            assert a-b in (0, 1)
            base += a
            useful += a-b
            size += n
        table[frozenset(h.items())].add((size, base, useful))
    # 同じ球の対のうち、費用差と節約個体数が同じなら候補数最小の対で十分。
    pairs = {}
    for group in table.values():
        for (n, a, i), (n2, b, j) in product(group, repeat=2):
            assert n == n2
            key = a-b, (1 << i)-1, (1 << j)-1
            pairs[key] = min(pairs.get(key, n), n)
    return [(n, *key) for key, n in pairs.items()]


def differences(x):
    """役割色を保つので、各役割の球の対を独立に組み合わせられる。"""
    for selections in product(*(role_profiles(m) for m in x)):
        n = diff = a = b = 0
        for m, (length, delta, i, j) in zip(x, selections):
            n += length
            diff += delta
            a, b = (a << m) | i, (b << m) | j
        if a < b or (a == b and diff > 0):
            yield n, diff, a, b


def verify_profiles(q):
    profiles = []
    masks = range(1 << q)
    for x in partitions(q, q):
        classes = defaultdict(int)
        for s in masks:
            counts = tuple(sum((s >> j) & 1 for j, r in enumerate(population(x[::-1])) if i == r)
                           for i in range(len(x)))
            classes[counts] |= 1 << s
        profiles.append(([z for z in classes.values() if z.bit_count() > 1], list(differences(x))))
    tested = pairs = augmented = 0
    spectrum = Counter()
    for f in downsets(q)[1:]:
        allowed = [s for s in masks if (f >> s) & 1]
        rank = [max((s & u).bit_count() for s in allowed) for u in masks]
        d = q-rank[-1]
        spectrum[d] += 1
        if q <= 4 or f % 31 == 1 or d in (0, q):
            collision(tuple(range(q)), f)
            augmented += 1
        for classes, comparisons in profiles:
            if any(f & c not in (0, c) for c in classes):
                continue
            tested += 1
            pairs += len(comparisons)
            best, denom = 0, 1
            for n, delta, a, b in comparisons:
                spread = abs(delta-rank[a]+rank[b])
                if spread * denom > best * n:
                    best, denom = spread, n
            assert best*(6*q+12*d) == 2*denom*d, (q, f, d, best, denom)
    print("q", q, "下方閉集合族", sum(spectrum.values()), "役割分割込み", tested,
          "費用差の比較", pairs, "障害付きの直接照合", augmented, "d 別", sorted(spectrum.items()))


def universal_obstructions(q):
    """全ての非空部分集合に番号付き外部頂点を置き、全ての上限達成例を検査。

    任意の番号の外部頂点を削除してから各球内で距離を取り直すと、
    残る根の半径 3 の球が得られる。削除前の球は外部頂点番号を保って
    一致するので、任意の極小障害族への制限でも一致する。
    個体ごとに別の役割を付け、一部を同色にする場合も含めて検査する。
    """
    for top in range(1 << q):
        worlds = [[(3, 0) if top >> i & 1 else (9, p) for i in range(q)] for p in (3, 4)]
        extra = range(1, 1 << q)
        assert balls(worlds[0], range(q), extra) == balls(worlds[1], range(q), extra)
    return 1 << q


def atoms():
    """2 役割と 2 機種。各予約の総数を 2 としてメニューを全列挙。"""
    vectors = [(0, 2), (1, 1), (2, 0)]
    options = [(r, m) for r in vectors for k in (1, 2, 3) for m in combinations(vectors, k)]
    points = [(q-b, b) for q in range(1, 11) for b in range(q+1)]
    laws = [lambda a, b: True, lambda a, b: (a-b) % 3 == 0,
            lambda a, b: 2*a >= b and 3*b >= a and (a+2*b) % 4 == 0,
            lambda a, b: a == 2*b, lambda a, b: (a+b) % 5 == 0]
    tests = strict = 0
    for (r, m), (s, n) in combinations_with_replacement(options, 2):
        states = {(0, 0): {(0, 0, 0)}}
        deficits = {}
        for x in points:
            a, b = x
            prev, menu = ((a-1, b), m) if a else ((a, b-1), n)
            states[x] = states[prev] | {(k+1, i+u, j+v)
                                       for k, i, j in states[prev] for u, v in menu}
            cap1, cap2 = (a*u+b*v for u, v in zip(r, s))
            deficits[x] = a+b - max(k for k, i, j in states[x] if i <= cap1 and j <= cap2)
        for law in laws:
            inside = {x for x in points if law(*x)}
            values = {}
            for x in inside:
                d = deficits[x]
                values[x] = Fraction(d, 6*sum(x)+12*d)
            simple = []
            for a, b in inside:
                splits = [((i,j), (a-i,b-j)) for i,j in inside if (a-i,b-j) in inside]
                if not splits:
                    simple.append(values[a,b])
                for y, z in splits:
                    assert deficits[a,b] <= deficits[y]+deficits[z]
                    strict += int(deficits[a,b] < deficits[y]+deficits[z])
            assert max(simple) == max(values.values())
            tests += 1
    print("2 役割, q<=10, 5 種の制約。分割不能点への最大値の帰着", tests, "件, 劣加法性で等号不成立", strict, "件")


def irrational():
    """有理多面錐や有限の J を仮定しない場合だけの反例。

    a <= sqrt(2)b, b > 0。全員の予約は (1,0)、A は (0,1)、
    B は (1,0) を使用するので d=a。任意の許容点に対し
    (u,v)=(3a+4b,2a+3b) は u^2-2v^2=a^2-2b^2 < 0 で、
    ub-av=2(2b^2-a^2)>0。従って誤差式は最大値を持たない。
    """
    checked = 0
    for b in range(1, 101):
        for a in range(2*b):
            if a*a > 2*b*b:
                continue
            u, v = 3*a+4*b, 2*a+3*b
            assert u*u-2*v*v == a*a-2*b*b < 0
            assert u*b-a*v == 2*(2*b*b-a*a) > 0
            assert Fraction(u, 18*u+6*v) > Fraction(a, 18*a+6*b)
            checked += 1
    print("有限の J を外した無理係数の例。誤差式を厳密に増やす変換を確認", checked, "点")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("検査には最適化オプションを外す必要がある")
    smaller()
    search()
    example()
    path_checks()
    for q in range(1, 6):
        verify_profiles(q)
    print("外部頂点の全ての削除に共通な球の一致", sum(universal_obstructions(q) for q in range(1, 6)), "組")
    atoms()
    irrational()
```

```text
q<=3 の台と小点集合 555 錐と mod 2 を通過 342 分割不能 0
x=(1,1,2) を分割できない対象錐 11 選択肢総数ごとの反例数 [(5, 38)]
全 8 面で小点の群の指数 1, 最大の原始半直線の幅 J=3
小点 [(0, 1, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1)] 半開基本平行六面体の格子点 [(0, 0, 0), (1, 1, 1), (1, 1, 2)] 分割不能 (1, 1, 2)
予約 ((1, 2), (1, 2), (1, 2)) メニュー (((0, 3), (1, 2), (3, 0)), ((2, 1),), ((0, 3),)) 小点の d は全て 0
x (1, 1, 2) d=1, 極小障害のビットマスク [15] 道 (長さ, 印の位置) [[(3, 0), (3, 0), (3, 0), (9, 3)], [(3, 0), (3, 0), (3, 0), (9, 4)]]
通常球と障害付き球が各々一致。最小修正数 [7, 8] 候補数 18 誤差下限 1/36
全 18 通りの道で 3, 9 頂点の本数の観測式と費用式を確認
q 1 下方閉集合族 2 役割分割込み 2 費用差の比較 2 障害付きの直接照合 2 d 別 [(0, 1), (1, 1)]
q 2 下方閉集合族 5 役割分割込み 8 費用差の比較 39 障害付きの直接照合 5 d 別 [(0, 1), (1, 3), (2, 1)]
q 3 下方閉集合族 19 役割分割込み 32 費用差の比較 691 障害付きの直接照合 19 d 別 [(0, 1), (1, 10), (2, 7), (3, 1)]
q 4 下方閉集合族 167 役割分割込み 254 費用差の比較 24400 障害付きの直接照合 167 d 別 [(0, 1), (1, 53), (2, 97), (3, 15), (4, 1)]
q 5 下方閉集合族 7580 役割分割込み 8804 費用差の比較 4046552 障害付きの直接照合 274 d 別 [(0, 1), (1, 686), (2, 5443), (3, 1418), (4, 31), (5, 1)]
外部頂点の全ての削除に共通な球の一致 62 組
2 役割, q<=10, 5 種の制約。分割不能点への最大値の帰着 1155 件, 劣加法性で等号不成立 38427 件
有限の J を外した無理係数の例。誤差式を厳密に増やす変換を確認 7192 点
```

</details>
