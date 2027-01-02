# G-150-aat-abstraction-redundancy-geometry　重複した検査を消すと、どの更新が変わるか

[GOAL](../goals/G-150-aat-abstraction-redundancy-geometry.md) ・ [追跡 Issue #8651](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/issues/8651)

## 1. 結論と判定

**再探索中。軸 A・B とも未達。** [差し戻し](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/pull/8652#issuecomment-8294133885)を受けて第 5 回の成立判定を撤回した。第 6 回は仕様変更で古いデータが不適合になった場面に戻り、重複検査を消す、残す、分けるという選択の差を調べた。

[反証済み・不可能性] 同じ状態集合を受け入れる二つの検査でも、既存の不適合を残したまま別の部分を直せるかは異なる。検査が読んだ範囲を全て固定する方針では、後の修正を難しくする編集を通し、修正自体は拒むことがある。[第 6 回の反例と再現コード](#c6)に示す。全ての修正範囲を残すことについては、既存の直接検算でも同じ答えを得た。

| 合格条件 | 判定 | 根拠 |
| --- | --- | --- |
| 1. 既存手法との差と AAT 固有性 | 未達 | §4 |
| 2. SE 価値と一般性 | 未達 | §3 |
| 3. 入力と実装 | 小例まで | §5 |
| 4. 証明・反例・実在根拠・独立査読 | 未達 | §§2, 3, 6 |

## 2. 数学的結果と壊れる条件

[反証済み・不可能性] 2 項目の例で、作成時の合否だけから更新時の不適合の扱いを復元することはできない。全ての修正範囲を保存する条件、局所検査を追加するだけで実現できる条件と証明は[第 6 回](#c6)にある。

## 3. 実在事例への適用

[需要確認済み] 仕様強化後も更新を継続したいという要求は [Kubernetes #64841](https://github.com/kubernetes/kubernetes/issues/64841) にある。[需要未確認] 全ての修正範囲を保存する追加要求は別である。

## 4. 最強の既存手法との同一入力比較

[計算検証済み] [第 6 回](#c6)では、二項目をそれぞれ単独で直せるか確かめる直接検算が簡単である。一般の修正可能範囲と極小の禁止部分の関係も既存の診断理論の双対で説明できる。

## 5. 入口と ArchSig での実装見通し

二項目の定義を Atom 定義に、上限と大小関係を Law に、実際に各検査が比較する項目を出典付きで ArchMap に対応させる。一般の規則で全ての射影を列挙すれば、項目数に対して指数個になる。

## 6. 独立 2 レーン査読の記録と残課題

第 5 回の旧判定は[履歴](#c5)に移した。第 6 回の独立反証で必要な二つの検査を特定した。E4 で退けたため E5 の認定対象外。次は別々に効力を持つ規則を合成・分割するとき、作成と更新の両方を保つための最小限の区別を問う。

## 7. 数学的副産物・未解決課題

[未証明予想・副産物] 第 5 回の特殊な測定条件での定理と第 6 回の全修正範囲の保存条件を分離した。どちらも成功の根拠には使わない。

## 8. 探索履歴・補助コード

各コードを個別に保存し、Python 3.12 の標準ライブラリで `python3 -I ファイル名` を実行する。各コードの直後に標準出力を示す。

<a id="c5"></a>
<details>
<summary>第 1〜5 回　剛性理論からの移転と、第 5 回の成立判定を撤回した理由</summary>

[反証済み・不可能性] 原点での二次情報だけで任意の仕様変更への追従を判断する H1 は成り立たない。[第 1 回の証明と検算](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/blob/9b54f980f65c6a1a4d207066254f397835bd11e2/research/reports/G-150-aat-abstraction-redundancy-geometry.md#c1)で比べた
$`\displaystyle F_0=(z-t)^2,\qquad F_1=(z-t)^2+t^4`$
は原点で一次・二次の全微分が同じでも、実数上で $`F_0=0`$ は全要求 $`t`$ に追従でき、$`F_1=0`$ は $`t=0`$ に限られる。また $`2z=t`$ は整数上で $`t=1`$ に解がなく、一致を保つ二つの真偽値は 00 から 11 へ一項目ずつ変更できない。係数の選択と、途中を含めどの変更を一度に許すかが効く。

[計算検証済み] [第 2 回](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/blob/9b54f980f65c6a1a4d207066254f397835bd11e2/research/reports/G-150-aat-abstraction-redundancy-geometry.md#c2)では累積度数の順序を直接検査できた。[第 3 回](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/blob/9b54f980f65c6a1a4d207066254f397835bd11e2/research/reports/G-150-aat-abstraction-redundancy-geometry.md#c3)の金額照合の限界は Helly の定理でも分かり、[第 4 回](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/blob/9b54f980f65c6a1a4d207066254f397835bd11e2/research/reports/G-150-aat-abstraction-redundancy-geometry.md#c4)の再検査は既存の被覆配列と直接計算が強かった。各リンクに当時の査読指摘または反証、成立条件と再現手順を残した。

[未証明予想・副産物] [第 5 回の定理 A〜D と計算](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/blob/9b54f980f65c6a1a4d207066254f397835bd11e2/research/reports/G-150-aat-abstraction-redundancy-geometry.md)は、和・平方和を保存し固定した線形測定を追加する場合の結果である。剛性理論の応力を反復して観測の最小本数を導き、[豪州 425 系列](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/blob/9b54f980f65c6a1a4d207066254f397835bd11e2/research/reports/G-150-aat-abstraction-redundancy-geometry.md#observed)では今の本数を優先すると総数 124、先まで考慮すると 121 になった。元の配列が使えれば直接計算できる。[需要未確認] この制限の下で厳密な保証を求める需要を示せず、通常の実装で重複や抽象化を選ぶ問いにも答えていない。旧基準の 2 レーン査読後、[別モデルの Major findings](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/pull/8652#issuecomment-8294133885)を受け、軸 B の成立判定を撤回した。[改訂](https://github.com/iroha1203/AlgebraicArchitectureTheoryV2/pull/8653)後は両軸とも実在需要を必須とする。

</details>

<a id="c6"></a>
<details>
<summary>第 6 回　無関係な修正まで拒む検査と、後からの修正を難しくする更新</summary>

**問い。** 仕様を厳しくした後で、既存の不適合をどこまで残して更新してよいか。検査ごとに不合格部分の不変を要求すれば、後で直す手段が保たれると予想した。対立案は、書き直せる範囲を固定して全ての直し方を調べる方法である。

[未証明予想・副産物] **修正できる範囲についての同値。** 有限個の項目 $`I`$ の直積の中で、新仕様に適合する状態を非空集合 $`S`$ とする。$`R(x)`$ を $`x`$ のうち書き直してよい項目を $`U`$ に限っても $`S`$ に到達できるような全ての $`U`$ の族とする。値を $`y`$ と同じに固定すると $`S`$ に延長できなくなる包含極小の項目集合を全て集めて $`B(y)`$、その和集合を $`L(y)`$ と書く。$`x`$ から $`y`$ で値を変えた項目を $`D`$ とすると
```math
\bigl(\forall U\in R(x),\ U\setminus D\in R(y)\bigr)
\ \Longleftrightarrow\ D\cap L(y)=\varnothing .
```

実際、$`U\in R(y)`$ は $`U`$ が $`B(y)`$ の全要素と交わることと同値。右辺が成立すれば $`B(y)`$ の各要素では $`x,y`$ が一致するので左辺を得る。逆に $`T\in B(y)`$ が $`D`$ と交わるとする。$`T\setminus D`$ 上で $`x,y`$ は一致し、極小性からこの部分は延長できる。従って $`U=I\setminus(T\setminus D)`$ は $`R(x)`$ に属するが、$`U\setminus D=I\setminus T`$ は $`R(y)`$ に属さない。

$`L(y)`$ は包含極小の修正範囲の和集合にも等しい。実際、そこにない項目は修正範囲から除ける。$`i\in T\in B(y)`$ なら $`(I\setminus T)\cup\{i\}`$ は極小性により全要素と交わり、この中の極小修正範囲は $`i`$ を含む。右辺は値を添えた組 $`(T,y|_T)`$ の集合が更新前の部分集合になることと同値なので推移的である。

[反証済み・不可能性] **独立反証で得た最小例。** 2 ビット $`(a,b)`$ で $`a=0`$ と $`a=b`$ をともに検査すると、正しい状態は 00 だけ。検査ごとに、合格か、読んだ項目が全て不変なら許すとする。10 から 11 は通るが、以前は $`a`$ だけで直せたものを $`a`$ だけでは直せなくなる。逆の 11 から 10 は拒まれるが、変更した $`b`$ を保ったまま残りを直せる。1 項目では全ての失敗がその項目の不変を要するため差は出ない。1 検査だけなら極小の禁止部分は検査範囲に含まれ、前者の見逃しは起きない。

失敗した検査の範囲の和集合を $`C(y)`$ とする。各項目に少なくとも 2 値があるなら、検査を追加するだけで上式の許可判定を得られる必要十分条件は全ての $`y`$ で $`C(y)\subseteq L(y)`$。差があればその項目だけ変えると余計な拒否が残る。逆に各 $`T`$ の値が極小の禁止部分となる場合だけ失敗する検査をその $`T`$ に追加すればよい。

**適用と比較。** [需要確認済み] [Kubernetes の提案 #4008](https://github.com/kubernetes/enhancements/issues/4008) は変更されていない不適合項目のために更新が止まる問題を扱う。[cloud-vinyl #139](https://github.com/bluedynamics/cloud-vinyl/pull/139) は Varnish がコンパイルできない設定を防ぐため、実効値で $`1\le t\le w\le64`$ を要求し、$`t`$ の上限 64 も明示した。ここで $`w`$ は `window`、$`t`$ は `threshold`。両方を明示した正整数に限り、他の値を固定して二項目の検査を比較する。実サーバーの全挙動は対象外である。

上限を外しても作成時の合否は同じだが、$`(65,64)`$ から $`(65,65)`$ は $`t`$ の上限がなければ検査ごとの方式を通る。逆に $`(65,65)`$ から $`(63,65)`$ は $`t\le w`$ が拒む。後者は上式なら許可する。$`t`$ は元から上限超過で、$`t`$ だけの修正が引き続き可能だからである。これを許すと比較式の新しい違反は生じる。どちらを要求するかは別途決める必要がある。

[需要未確認] 全ての修正範囲の保存を優先する要求は確認できなかった。さらに直接検算で、上限を超えた項目があればそれらが $`L`$、なければ $`t\gt w`$ のときだけ両方が $`L`$ と分かる。各値を残して他方だけで直せるかを見るだけでよい。一般の有限集合でも極小の衝突と修正範囲の双対は診断理論の極小ヒッティング集合で説明できる。直接検算と同じ二つの値と規則を使い、検査の変更時には射影を計算し直す。この例で AAT 独自の優位性はなく、E4 で主成果から外した。E5 は実施していない。次は、独立の規則を合成・分割するときどんな区別まで残す必要があるかを問う。

[計算検証済み] 最初のコードは全ての非空な $`S`$ と順序付き状態対を試し、組数と許可数を出す。二つ目は 1〜66 の全ての項目値について直接計算と比較し、明示的な $`t`$ の上限がない場合とある場合に、上式より余分に許した組数と余分に拒んだ組数を出す。変更項目ごとに以前の値は 65 通り。項目集合は $`w`$ が 1、$`t`$ が 2 のビットで表す。

```python
from itertools import product

def audit(alphabet):
    X = list(product(*(range(k) for k in alphabet)))
    I = (1 << len(alphabet)) - 1
    Q = range(I+1)
    diff = {(a,b):sum(1<<i for i,(v,w) in enumerate(zip(a,b)) if v!=w)
            for a in X for b in X}
    def least(A):
        return {t for t in A if not any(u!=t and u&t==u for u in A)}
    def union(A):
        z = 0
        for u in A:
            z |= u
        return z
    count = ok = 0
    for mask in range(1,1<<len(X)):
        S = [s for i,s in enumerate(X) if mask>>i&1]
        R,B,L = {},{},{}
        for x in X:
            R[x] = {u for u in Q if any(not diff[x,s]&~u for s in S)}
            B[x] = least({t for t in Q if all(diff[x,s]&t for s in S)})
            L[x] = union(B[x])
            assert L[x] == union(least(R[x]))
        for x,y in product(X,repeat=2):
            d = diff[x,y]
            a = all(u&~d in R[y] for u in R[x])
            b = all(t in B[x] and not t&d for t in B[y])
            assert a == b == (d&L[y]==0)
            count += 1
            ok += a
    print(alphabet,count,ok)
audit([2,2,2])
audit([3,2,2])
```

```text
[2, 2, 2] 16320 10216
[3, 2, 2] 589680 342900
```

```python
from itertools import product

V = range(1, 67)
S = [(w,t) for w in V for t in V if t<=w<=64]
def mask(w,t):
    if t<=w<=64:
        return 0
    if w>64 or t>64:
        return (w>64) + 2*(t>64)
    return 3

def direct(w,t):
    # 1, 2, 3 are sets of editable fields.
    if (w,t) in S:
        return 0
    z = any(a==w for a,b in S)*2 + any(b==t for a,b in S)
    return z or 3

for w,t in product(V, repeat=2):
    assert mask(w,t)==direct(w,t)

def checks(w,t,both):
    return (3 if t>w else 0) | int(w>64) | (2 if both and t>64 else 0)

for both in (False,True):
    n = [0,0]
    for w,t in product(V, repeat=2):
        U,L = checks(w,t,both),mask(w,t)
        for d in range(4):
            if bool(d&U)!=bool(d&L):
                n[bool(d&U)] += (len(V)-1)**d.bit_count()
    print(both, n)
for w,t in [(65,65),(63,65),(64,63)]:
    print((w,t),checks(w,t,False),checks(w,t,True),mask(w,t))
```

```text
False [195, 8320]
True [0, 8320]
(65, 65) 1 3 3
(63, 65) 3 3 2
(64, 63) 0 0 0
```

</details>
