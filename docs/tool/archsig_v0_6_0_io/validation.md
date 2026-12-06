# 入出力例と適合条件

以下の Atom 定義、Law、ArchMap、変種表を、[宣言](law.md)、[核の構成](computations.md)、
[実行](execution.md)に対する規範例とする。いずれも仕様の有限モデルであり、
原始値・候補と、核が導出する値・成立判定を分けて示す。

## 最小の一周

[Counter の Atom 定義](examples/counter.atoms.json)は `Counter.State` と属性 `count:Z`
（保持する件数）を定義する。[Law](examples/counter.law) の CountCheck と CountAudit は
同じ namespace=Counter、version=1、digest=`sha256:388baddb5f87b80f4448ce9be21a4800c92a11001ab356936b14b6d5fb438a11` を参照する。
CountCheck は非負、CountAudit は10以下という条件を持つ。原始型は一つのままである。
[ArchMap](examples/counter.archmap.json) は同じ binding と、`@v/s` の存在、count=2 を記録する。

次は、このディレクトリを cwd として、run 一回で入力を検査し、値と Law の成立を計算する規範例である。

```sh
archsig run --atom-definition examples/counter.atoms.json \
  --law examples/counter.law --archmap examples/counter.archmap.json \
  --ask 'n=evaluate(CountCheck.amount,s=@v/s)' \
  --ask 'ok=check(CountCheck.nonnegative,s=@v/s)' \
  --ask 'audit=check(CountAudit.bounded,s=@v/s)' --out result-counter-run
```

標準出力の receipt は `result-counter-run/result.json` を指す。
同じファイルから、例えば jq で各回答の状態と n の値を読む。

```sh
jq '.answers[] | {id, status}' result-counter-run/result.json
jq -r '. as $r | .answers[] | select(.id == "n")
  | .outputs.value.node as $id
  | $r.nodes[] | select(.id == $id) | .value' result-counter-run/result.json
```

最初のコマンドは n・ok・audit の status がいずれも established と示し、次のコマンドは `2` を返す。
値の node は元の型 Z と導出を保持し、表示のために別の計算を追加する必要はない。

run は n の値を型 Z・payload `"2"`、ok と audit を established として返し、complete/0。
元の定義・Law・観測位置に導出を持つ。count を `"12"` に変えれば ok は成立、audit は反証となる。
このとき定義と binding は同じで、run は complete/1。count Atom を除けば subject は残り、
n・ok・audit は missing_observation、missing は `(v,s,Counter.State.count)`、run は partial/2。
共通定義を使っても、観測値を変更すれば観測結果とその評価は変わる。

### 入力作者向けの検査

入力だけを確認したい場合は check を使う。通常の run の前に実行する必要はない。

```sh
archsig check --atom-definition examples/counter.atoms.json \
  --law examples/counter.law --out result-counter-definition
```

check の結果は complete/0、requests/answers/nodes は空。
inputs は definition0（inputs/definitions/0.json）と law を持ち、ArchMap も検査したい場合は `--archmap` で指定する。
vocabularies は Counter 一件の manifest・上記 digest・定義への location を持つ。
declarations の `Counter.State` の位置は definition0 の `/vocabularies/0/declarations/0`、
`CountCheck.nonnegative` は law の元 span、parameter の型は `["Ref","Counter.State"]`。
reading の定義参照は DeclarationInfo.vocabularies に保持する。

| 小さい不正例 | code / status / exit |
| --- | --- |
| 定義を指定せず check | usage / invalid / 64 |
| Counter の定義を二ファイルから重複登録 | duplicate_id / invalid / 65 |
| import または binding の digest だけを変更 | vocabulary_mismatch / invalid / 65 |
| 未登録 namespace の import または dependency | reference / invalid / 65 |
| 定義の dependency が自己参照 | cycle / invalid / 65 |
| 定義の meaning を空にする | syntax / invalid / 65 |
| 定義の未知 format/semantics | unsupported_version / unsupported / 69 |

### 未使用情報と検査の段階

[共通ライブラリの定義例](examples/counter-library.atoms.json) は同じ Counter 定義に
未使用の Extras.Note と、Extras が列挙する未使用 dependency Counter を加えてまとめた例である。
Extras の宣言は Counter の型を使わないが、dependency は登録済み Counter の正しい binding を指す。
Counter の manifest・版・digest は変えず、定義ファイル全体の model_digest は変わる。
Law と ArchMap は基本例のまま使う。

```sh
archsig check --atom-definition examples/counter-library.atoms.json \
  --law examples/counter.law --archmap examples/counter.archmap.json --out result-counter-library
```

この check は complete/0、manifest は Counter と Extras の二件。
Extras.Note を観測していなくても受理し、その宣言と未使用 dependency を結果に保持する。
基本例と同じ run の三問は amount=2、両条件成立のままで、Extras の値を要求しない。
未使用 import や過剰な ArchMap binding を追加する場合も、登録先の版・digest を正しく明記すれば受理する。

| 変種 | 期待結果 |
| --- | --- |
| Extras.Note が未使用、Extras が Law から未参照、dependency Counter も型・alignment から未使用 | 入力検査成功。未使用情報を結果に保持 |
| Extras の dependency binding の digest だけを変更 | vocabulary_mismatch / invalid / 65。未使用でも明示された版付き参照は照合する |
| Extras の dependency を未登録 namespace へ変更 | reference / invalid / 65。明示した参照先が欠けている |
| 定義の未知欄 meanng に意味を記録 | syntax / invalid / 65。未使用だからという理由で typo を許容しない |
| Counter の count Atom を除く | 静的検査成功、値を必要とする run の三問は missing_observation |

### reading 間の宣言対応

次の二つの reading は同じ Reservations 定義を参照する。Law ファイルの宣言片であり、
基本例と同じ header を付けて使用する。

```text
reading Before {
  use vocabulary Reservations version "1" digest "sha256:8427a2712c22d6eed1cdd5f48258bea102904173558a7087bb82c7d95665c9ff";
  law required nonnegative(s: State): s.free >= 0;
}
reading After {
  use vocabulary Reservations version "1" digest "sha256:8427a2712c22d6eed1cdd5f48258bea102904173558a7087bb82c7d95665c9ff";
  law required nonnegative(t: State): t.free >= 5;
}
```

`map(Reservations.Migration,on=@v/m,reading=Before,to_reading=After,kind=object_algebra)` では
短名 nonnegative・kind law・parameter 位置と型から、Before.nonnegative と After.nonnegative が対応候補となる。
束縛名 s/t の違いは除く。実際の p↦r では2>=0は成立、4>=5は偽なので、Law 保存は反証される。
共通の State 型と同名の条件は、条件の保存証拠にならない。
After の短名だけを bounded に変えると、この固定規則では対応が揃わず condition_failed。
同名のまま parameter を増やす変種も署名不適合の condition_failed とする。
いずれも Law 自体は有効な入力であり、構成の保存失敗を入力不正にしない。

## 1. 状態の保存と移行の保存

[Atom 定義](examples/reservations.atoms.json) は状態・予約操作・移行候補の語彙、型、意味を持つ。
[Law](examples/reservations.law) はそれを参照し、数量の読取り、保存要求、局所読取り、許す変更を宣言する。
[ArchMap](examples/reservations.archmap.json) の全原始値は次のとおり。

| 種別 | 原始値 |
| --- | --- |
| System | A, B |
| State | p:A=(2,0), q:A=(1,1), r:B=(4,0), s:B=(3,1)。組は(free,held) |
| Reserve | e:A, p→q ／ f:B, r→s |
| Migration | m:A→B、states={p↦r,q↦s}、reserves={e↦f} |

```sh
archsig run --atom-definition examples/reservations.atoms.json \
  --law examples/reservations.law --archmap examples/reservations.archmap.json \
  --ask 'value=evaluate(Reservations.holdings,s=@v/p)' \
  --ask 'operation=check(Reservations.conserved,e=@v/e)' \
  --ask 'structure=map(Reservations.Migration,on=@v/m,reading=Reservations)' \
  --ask 'migration=check(Reservations.retained,m=@v/m)' --out result-reservations
```

`value` は型付き数量対 `(2,0)`、`operation` は残差0を伴う成立、`migration` は反証を返す。
`structure` は候補の全域性と構造保存を確認し、configuration mapを返す。
m の候補対応は端点を保存するが、pでは `(4,0)≠(2,0)`、qでは `(3,1)≠(1,1)` となる。
各 instance の残差は `(2,0)`。反例は束縛した状態、両方の値、原式、使用した Atom を持つ。
f の `conserved` も成立する。二つの操作の保存と、m による数量対の保存は別に判定する。
この呼出し全体は反証を含むため exit1 とする。

同じ Law に対し、次の変種を用いる。変更欄以外の原始値と参照は固定する。

| 変種 | 変更する原始値 | 期待結果 |
| --- | --- | --- |
| 成立 | r=(2,0), s=(1,1) | retainedは有限な二状態について成立、両残差 `(0,0)` |
| 欠測 | 成立版から `r-free` Atomだけを除く | 未決。missingは `(v,r,Reservations.State.free)` |
| 対応の未観測 | 成立版から `m-states` Atomを除く | mを保持し、同じslotの不足を返す |
| 全域性違反 | 成立版のstatesからqの行だけを除く | 提示したMapが始域全体を覆わないため不正入力 |
| 端点不保存 | states={p↦s,q↦r}、reserves={e↦f} | mapの構造保存が反証され、candidateと反例を保持。configuration map・Operationを構成しない |

欠測版の `r.free` を2で補完すれば成立し、4で補完すれば反証になる。
この補完対は追加観測が必要な理由であり、観測した対象の反例としては出力しない。
反証版から `r-free` だけを除いた場合は、qの既知反例が残るので反証を保持する。

### 宣言の記述と意味の確認

Reservations の `conserved` は、次の短い条件宣言である。

```text
law required conserved(e: Reserve):
  e.to.free + e.to.held = e.from.free + e.from.held;
```

同じ reading 内のこの宣言を次へ置き換えると、型の完全名と標準の guard を明示できる。

```text
law required conserved(e: Reservations.Reserve) when true:
  e.to.free + e.to.held = e.from.free + e.from.held;
```

二つの記述は、同じ宣言名・role・parameter と、body の各出現を対応させられる。
短名を同じ完全名へ解決し、省略 guard を `true` と読むため、同じ ArchMap と問いに対して
適用範囲、型付きの両辺の評価、成立・反証・未決は一致する。欠測に対する意味も同じである。
body の inline や出現の統合は行わず、parameter `e` とその CLI 束縛を保つ。
原始宣言は同じなので語彙 manifest と binding digest も一致する。
元の byte 列、source span、Law の token 列による model_digest は別であり、
出力 node ID の一致を要求しない。各結果はそれぞれの入力位置へ戻れることを要求する。

```sh
archsig check --atom-definition examples/reservations.atoms.json \
  --law examples/reservations.law --out result-reservations-check
```

この `check` では、[宣言の解決と標準の意味](law.md#宣言の解決と標準の意味)に従って、
完全名、明記した型・role、guard の扱いと、宣言した local を使う選択を確認できる。
出力は[型付き結果](results.md)に従う。原始値を評価した残差や局所状態は `run` の結果で確認する。
元の短い宣言に対する `declarations` の確認箇所は次のとおり。

| 項目 | 要求する解決結果 |
| --- | --- |
| conserved の parameter / role | `{"name":"e","type":["Ref","Reservations.Reserve"]}` / `required` |
| conserved の resolution | `Reserve` の元位置と完全名、body の元位置と Bool 型、`guard_true` と元宣言の位置 |
| Reservations の supplied | `local_declared`。Stock・Held・Transfer の実 context はこの段階で生成しない |
| 明示形の conserved | guard は型付きの明記式 `true`。`guard_true` を重ねて補わない |

Law を上の明示形へ置き換えた場合も、§1 の同じ ArchMap・問いと変種表で評価・適用の一致を確かめる。
さらに `operation=check(Reservations.conserved,e=@v/e)` に次の原始値の変種を用い、
記述の明示化が反証や欠測の扱いも変えないことを確認する。他の原始値と参照は固定する。

| 変種 | 両方の Law 記述に要求する結果 |
| --- | --- |
| `q-free` の値を `"2"` へ変更 | 左辺3、右辺2、残差1を伴う反証 |
| 基本例から `q-free` Atom だけを除く | 未決。missing は `(v,q,Reservations.State.free)` |

## 2. 局所読取りと許す修復

Reservations の Stock と Held は同じ状態参照を共有し、それぞれ一つの値を読む。
Transfer は操作の二端点の数量対を読む。核は宣言から読取りの射影、必要な Law 座標、
局所可視性を求める。全値が観測済みでも、選択した局所読取りで読めるとは限らない。

`rebalance(s,d)` の作用は `(-d,d)`。核は宣言を代入してこの作用と合成則を生成する。
修復では元の観測を保持し、Bの各状態へ許す変更を適用した候補を求める。

| 原始値または宣言の変種 | 期待する構成・判定 |
| --- | --- |
| 基本例のr=(4,0), s=(3,1) | 必要な変更は各状態で `(-2,0)`。合計が変わるためrebalanceによる修復なし |
| r=(1,1), s=(0,2) | 各状態でd=−1を導出し、候補r=(2,0), s=(1,1)を元のretainedへ代入して成立確認 |
| Transfer宣言を除く | StockとHeldではconservedが要求する二端点の数量の可視性が不足。暗黙にTransferを追加しない |
| dをZ、作用を `(−2d,2d)` とする別readingで、必要変更 `(−1,1)` を問う | 整数では修復なし。有理数のd=1/2を整数修復として返さない |

StockとHeldの個別の変更が求まっても、一つのrebalanceから来るためには
`Δfree+Δheld=0` が必要である。局所状態の貼り合わせと許す作用の条件は、
[核の構成](computations.md)に従って別々に確認する。

### 修復の存在と一意性

Atom 定義 Pair は root entity `Pair.State` に `x:Z`（第1座標）、`y:Z`（第2座標）を持つ。
以下の Law 片では対応する `use vocabulary` を省略する。実ファイルにはその定義の版・digest を明記する。
次の Law 片に対し、snapshot `pair` の唯一の subject `s: Pair.State` に
原始値 `x=0, y=0` を与える。State はこの例の root である。

```text
reading Pair {
  law required total(s: State): s.x + s.y = 1;
  law optional pinned(s: State): s.x + s.y = 1 and s.x = 0;
  change setpair(s: State, a: Z, b: Z) = s with { x = a, y = b };
  view first(s: State): Z = s.x;
  law optional zero(v: Z): v = 0;
}
```

この Atom 定義・Law・ArchMapに次の問いを指定する。

```text
r=repair(Pair.total,using=Pair.setpair,on=@pair/s,s=@pair/s)
x=evaluate(Pair.first,on=$r.object,s=@pair/s)
```

元 parameter の全解は `(a,b)=(t,1−t)`（t∈Z）であり、`(0,1)` と `(1,0)` は異なる
二つの Assignment となる。核はそれぞれの解所属と不等を確認する。
`r.existence` は established、`unique_solution` と修復の構成条件は refuted、
理由は `condition_failed` とし、SolutionSet を保持して Repair/object は返さない。
`r` だけなら complete/exit1。上の後続 `x` は object が未生成のため
undetermined/`dependency_blocked` となり、二問の run は partial/exit2 となる。
算法が最初に得た特解や整数の符号化を、修復後の値として採用しない。

一つへ絞る要求を明記した `Pair.pinned` を指定すると、元 Assignment は `a=0,b=1` の一つとなる。

```text
u=repair(Pair.pinned,using=Pair.setpair,on=@pair/s,s=@pair/s)
y=evaluate(Pair.first,on=$u.object,s=@pair/s)
```

核は全解の一意性と元の更新・Law への再代入を確認し、`u.object` は `x=0,y=1`、
後続 `y` の値は整数0となる。この二問の run は complete/exit0。
前述の `rebalance` の `d=-1` も各対象への元 Assignment が一意なので修復を返す。
一意性または再検査の途中で中断した場合は、確認済みの存在命題を保持し、
Repair/object を返さず、修復の構成条件は undetermined、run は interrupted とする。

同じ解集合を表示する特解 `(0,1)` と `(1,0)` は計算用の具体例（witness）である。
次の射影は、[意味上の射影](results.md#2-回答条件導出)の表にない `representation` の
段階で `usage`、exit64 となり、Law の評価へ進まない。

```text
s=solve(Pair.total,using=Pair.setpair,on=@pair/s,s=@pair/s)
v=check(Pair.zero,v=$s.solutions.representation.particular.coordinates[0])
```

特解を Vector 全体として取り出す迂回も同じ理由で拒否する。結果 JSON に保持する正しい表示の
選び方で、後続の命題を `0=0` または `1=0` へ変更しない。
SolutionSet 自体を `quotient` へ渡す接続と、一意修復の `$u.object` を読む接続は有効である。

### 識別子と一意性

Atom 定義 Rename は root entity `System` の `first:Ref(State)`（第1状態）、
`second:Ref(State)`（第2状態）と、entity `State` の parameter `owner:Ref(System)`（所属）、
field `x:Z`（座標）を持つ。Law 片の定義参照は省略する。
次の Law 片で、唯一の root の `first` は owned State `a`、`second` は `b` を指し、
両方の `x=0` を観測した場合を考える。

```text
reading Rename {
  law required total(r: System): r.first.x + r.second.x = 1;
  law optional pinned(r: System): r.first.x + r.second.x = 1 and r.first.x = 0;
  change setx(s: State, v: Z) = s with { x = v };
  view firstx(r: System): Z = r.first.x;
}
```

`repair(Rename.total,using=Rename.setx,on=@rename/root,r=@rename/root)` の全解は
`a↦t,b↦1−t`（t∈Z）。`a↦0,b↦1` と `a↦1,b↦0` は異なる二つの元 Assignment である。
核は両者の所属と不等から一意性と構成条件を反証し、全解と成立済みの存在命題を保持する。
Repair/object は返さない。二つの subject ID と全参照を入れ替え、問いの参照も輸送した場合も同じ判断となる。

同じ問いの Law を `Rename.pinned` にすると、`first.x=0,second.x=1` の割当てが一意に決まる。
修復後に `firstx` を評価すると0となり、ID の改名後も0である。
この差は作者が明記した要求から生じ、ID の順序や solver の発見順から生じない。

## 3. 三辺の修復と局所・大域

Atom 定義 Coordinates は root `System`、entity `Point`（parameter owner:Ref(System)、
field coordinate:Z）、arrow `Shift`（parameters owner:Ref(System)、from/to:Owned(Point,owner)、
field shift:Z）を持つ。意味は所属する点の座標と、二端点間の指定変位である。
Law 片の定義参照は省略する。次のreadingに、所属する三点p,q,rの観測座標0と、
名前付きの辺a:p→q、b:q→r、c:p→r、shift値1,1,γを与える。
座標は観測済みであり、未知の観測値を解変数に置き換えない。

```text
reading Coordinates {
  law required aligned(e: Shift):
    e.to.coordinate - e.from.coordinate = e.shift;
  local Edge(e: Shift) reads e.shift, e.from.coordinate, e.to.coordinate;
  change move(p: Point, d: Z) = p with { coordinate = p.coordinate + d };
}
```

修復の問いはalignedの全instanceと、同じSystem配下の全Pointへのmoveを選ぶ。
局所診断も `localize($a.object,law=Coordinates.aligned,using=Coordinates.move)` とする。
`$a.object` は対象Systemのbuild結果。方程式側の自由座標はmoveの更新位置coordinateだけで、
shiftは固定値である。using省略時の固定観測系と、この変更族の診断を区別する。
核は各点の変更量を独立に持つ候補から `Dz=b` を生成する。
列をp,q,r、行をa,b,cとする表示では
`D=[[-1,1,0],[0,-1,1],[-1,0,1]]`、`b=(1,1,γ)` となる。
行列、局所解、係数、微分、障害類はすべて生成結果である。

| γ | 期待する修復結果 |
| --- | --- |
| 3 | λ=(1,1,−1)、λD=0、λb=−1という不成立証拠 |
| 2 | 全解z=(k,k+1,k+2), k∈Z。存在成立、一意性反証。SolutionSetを保持しRepair/objectなし |
| 未観測 | cの存在と端点を保持し、shiftの追加観測を要求。補完2と3で答えが異なる |

γ=2では `(0,1,2)` と `(1,2,3)` の変更量が異なる二つの元 Assignment となり、両方が元のalignedを満たす。
`(0,1,2)` は表示用特解・存在の具体例（witness）として保持できるが、そのまま一意な修復対象として扱わない。
`ker D=Z·(1,1,1)` の平行移動自由度は残り、後続evaluateに渡すobjectは生成しない。

Edgeの読取りから生成した局所解の差と制限を用い、整数係数のČech H¹はZ、
対象の類は表示 `1+1−γ` となる。γ=2でもH¹そのものは零にならず、対象の類が零になる。
欠測時にはshiftに依存しない構造までを保持し、当該対象の障害値は未決とする。
局所解の貼り合わせ、係数の制限、許す変更との対応は核が確認する。

## 4. エンジンの有限仕様モデル

[Engine の Atom 定義](examples/engine.atoms.json) はExprのLit/Var/Add、IRのConst/Load/Plus/Minusを
有限木dataで定義する。[Law](examples/engine.law) はその語彙を参照する。`translate`、`evalSource`、`evalIR` はそれぞれ構造再帰のviewであり、
各constructorで行う計算をすべて宣言している。
[ArchMap](examples/engine.archmap.json) は原始source treeと候補演算のenumだけを持つ。

この三つの view は data と整数の parameter を取る helper であり、呼出し先の式として使う。
簡単な条件を直接書く Reservations と同じ言語で、ここでは変換と参照評価の意味を詳細に定義する。
有限木の評価、全整数代入の比較、反例の生成は核が行う。
作者が宣言する再帰式と、核が選ぶ計算手順を区別する。

sourceは `x+(1+2)`。二つのCompiler subjectは同じsourceを持ち、operatorだけが異なる。
生成IRはそれぞれ `Plus(Load,Plus(Const(1),Const(2)))` と
`Minus(Load,Minus(Const(1),Const(2)))`。次の表はそれを評価した式と保存判定を示す。

| 原始operator | 生成IRの評価（全x） | `preserves` の期待結果 |
| --- | --- | --- |
| AddOp | x+3 | 全Z代入について成立 |
| SubtractOp | x−(1−2)=x+1 | x=−1でsource=2、IR=0という反例 |
| 未観測 | 未確定 | Compilerを残しoperator不足を返す。上の二補完で答えが異なる |

```sh
archsig run --atom-definition examples/engine.atoms.json \
  --law examples/engine.law --archmap examples/engine.archmap.json \
  --ask 'add=check(Engine.preserves,c=@engine/add)' \
  --ask 'subtract=check(Engine.preserves,c=@engine/subtract)' --out result-engine
```

生成IR、正規化した係数、比較値、保存判定には、sourceとoperatorのAtom、各view、
固定演算までの導出根を付ける。参照評価はsourceの構造再帰だけで定義し、候補変換に依存しない。
生成IRは導出値として保持する。原始Atomのfamilyへ追加しない。
結果のscopeは提示されたCompilerとsourceについての仕様モデルで、内側のxは全Z代入である。
各演算の一般的な保存と、実装全体の正しさは、この有限例の成功からは導かない。

## 5. 入力・評価・空域の適合条件

| 試み | 期待する判定と保持する情報 |
| --- | --- |
| 存在するsubjectを必須field不足で除く | subjectとLaw instanceを保持し、不足を伝播する |
| 同じslot hを二度読む | h−h=0は成立可能。2−hは補完2と3で答えが異なり未決 |
| none、空List/Set、未観測を同じ値にする | 明示的不在、観測した空の族、Holeを区別する |
| 同じsubject/fieldへ二つのAtomを置く | 同じ値でも不正入力。相反する値から空の補完集合を作らない |
| 型の異なるMapの参照、重複key、未登録参照 | 提示規則で拒否し、保存Lawの反証とは分ける |
| Termを直接または複合型経由でSet要素型に置く | 型検査で拒否。項の有限族はListとして保持できる |
| viewが`Option<Path<State,State>>`を返す | `some(path(e))`をOptionの型とPathへの参照で出力し、原始Atomへ混ぜない |
| 一意性と再検査を確認した修復結果を次のsolve/repairのonへ渡す | 前のArchitectureのoverridesを変更前状態として使い、原始観測と導出元を保持する |
| 存在する一subjectで `change reset(s:State,tag:Bool)=s with{x=0}`、選択Lawは `s.x=0` | false/trueの異なる二Assignmentが同じ状態を生む。存在成立、一意性反証、Repair/objectなし |
| 上のchangeのguardに `tag=false` を明記 | 適格Assignmentは一つ。元Lawへの再検査後にRepair/objectを返す |
| owned entityの族が空で選択Lawはその空族への全称 | 空積のAssignmentはentries=[]の一つ。存在・一意性成立、変更なしのobjectを返す |
| 同じ空族でも選択したrootのLawはfalse | 候補は一つ、解集合は空。存在・一意性を反証、Repair/objectなし |
| 一subjectで値parameterを持たないchange | entriesは一行でparameters=[]。唯一の候補が解かを別に検査 |
| Law instanceが空で、change対象subjectが1件以上あり、そのBool parameterの両値をguardが許す | 全候補がLawを満たす。parameterの二値を消さず、一意とはしない |
| 更新しない未知整数hに対し、`change setx(s:State,v:Z)=s with{x=v}`、選択Lawは `s.x=s.h` | 全補完で存在・一意性は成立するがv=hは未確定。Repair/objectなし、構成条件はundetermined、missingにh |
| 未観測h:Z、更新 `(x,y)=(a,b)`、選択Lawは `x+y=h` | 存在成立、unique_solution反証。同次核 `(1,−1)` の非零復元像を証拠とし、共通の具体Assignmentを作らない。Repair/objectなし |
| 未観測h:Bool、更新 `(x,y)=(a,b)` のa,bもBool、選択Lawは `x=h` | 補完falseでは(false,false)/(false,true)、trueでは(true,false)/(true,true)。completion_fibersで両補完の全解を検査し、存在成立・一意性反証 |
| SystemはA/B、s0.owner=A、s1.owner未観測、両Stateのx=0。root Lawはtrue、A上で `change reset(s:State,tag:Bool)=s with{x=0}` | owner=Aでは2subjectの4解、Bでは1subjectの2解。completion_fibersでcaseごとのinstance族を検査し、存在成立・一意性反証。未確定のCandidateSpaceやRepair/objectを生成しない |
| 上の例でs0が存在せず、resetのtagもない | owner=Aではs1の空parameter行を持つ一解、Bでは空表の一解。存在・一意性は全補完で成立するが元Assignmentは共通でなく、Repair/objectなし |
| 前問の未生成objectをonに要求したrepair | completion_fibersのrequest参照でobjectを復活させず、dependency_blockedと元理由を保持 |
| 内部parameterの異なる二表示が同じ元Assignmentへ復元される | 表示の重複を別解と数えず、元Assignment上で一意性を検査 |
| `a=needed($b)`と`b=needed($a)`を同じrunへ指定する | exit64。各問いIDを指すcycleを返し、無関係なLaw/ArchMap位置へ帰属させない。依存グラフを保持し、意味計算は開始しない |
| ObjectAlgebraの二対象が同じquery patternを持ち、適用条件や値が異なる | 固定全域延長の条件を反証し、condition_failedと構成済みの対象を保持する |
| ZとFpの方程式を一つのreadingに置く | 型別の共有環を保持し、AAT接続用Observableはその有限積。係数を暗黙に変換しない |
| 値を保って原始ID・入力順・source refを変える | 同型に沿う判断・対象・解集合。出力の由来は対応する参照へ変わる |
| 空の観測済み有限族を全称／存在量化 | 全称成立／存在反証、評価件数0、有限域scopeを保持する |
| 空の族のbodyに型不整合がある | 空虚な成立の前に型検査で拒否する |
| Compiler族が空 | preservesの全称は件数0の成立。実在する候補の保存を確認したとは出力しない |
| 結果参照や導出専用型を原始値に書く | 入力の型・参照規則で拒否する |
| 成功ラベルを見かけ上普通の原始値として記述する | 語彙・観測の点検対象。核による意味的な不適合記述の自動検出は保証しない |
| 未観測候補まで探索済みとする | 記録した有限候補と宣言した変更族のscopeを保持する |
| Law評価が等しい二つのreadingを比較する | 診断保存は実際の局所・係数・複体の比較から別に検査する |

## 6. CLI と結果の適合条件

上の例をpublic CLIで計算する実装は、[型付き結果](results.md)に従い、
原式、型、束縛、値、成立判定、証拠、scope、原始入力への参照を再読できる形で出力する。
未観測、局所可視性不足、未対応算法、中断を理由ごとに保持する。
空虚な成立と通常の成立を、評価件数と量化域から区別できることを確かめる。

再利用候補を改変しても、現在の Atom 定義・Law・ArchMapから得る結論は変わらない。
結果の型・参照・導出DAGを検査し、Atom、Law宣言、固定演算まで到達することを確認する。
Pair.totalの一解だけを持つ再利用候補からRepair/objectを採用しない。全解の一意性を再検査し、
複数解の存在と非一意性を保持する。Pair.pinnedへLawを変更した場合も現在の要求で再検査する。
終了コード、signal、I/O失敗、依存する問いへの未決の伝播も実行仕様に従う。

## 7. SHIGURE の適合条件

SHIGURE 計算（`shigure_preservation`・`shigure_solve`・`shigure_interaction`・
`shigure_diagram`・`shigure_path`・`shigure_transfer`・
`shigure_robustness`・`shigure_chevalley`・`shigure_observations`・
`shigure_lift`・`shigure_artin`・`shigure_diagnostics`・`shigure_atlas`・
`shigure_occurrence`・`shigure_partial`・`shigure_revision`・`shigure_multisource`・`shigure_visibility`・`shigure_repair_obs`・`shigure_migration_plan`・`shigure_safe_scheme`・`shigure_multi_lift`・`shigure_open_repair`・`shigure_hankel_realization`・`shigure_integer_obstruction`）の実装は、
題材固有の特例分岐やハードコードではなく、一般の原始表示 IR と多項式／ideal／構成可能集合／有限列挙／syzygy・Artin 商・有限加群コホモロジー・層別・出現商・三値評価・SNF・多源支持計算核から次を満たすことを検証する。

| 検証項目 | 期待する結果・証拠 |
| --- | --- |
| 原子操作の保存方程式と marked fiber 復元 | 単一台帳 → base+delta 移行（`apply` / `compact`）で保存残差 $ac+bd-1,\, ar+bs$ を導出し、$a=1,b=1$ の評価条件で $c=1-d,\, r=-s$・$h(x,y)=x+y$ を復元し `reevaluation.matched = true` を得る |
| snapshot 方式の非線形保存族と可逆評価条件 | 非線形残差 $V(\mu\delta)$ に対し、$D(\mu)$ で $\delta=0$、$D(\delta)$ で $\mu=0$ を導出し、$D(\mu\delta)$ で `refuted` と検算一致済み（`verified = true`）の空性 witness $1 = \sum h_i f_i$ を返す |
| 許容変換 $H$ の拡張と旧表示 Law 固定の対照 | $\mathrm{finish}_\rho$ と Busy 表示 Law 編集可の $V(\mu\delta(1-\rho)) \cap D(\mu\delta)$ から $\rho=1$ を導出して `finish_snap` と全状態 Busy を復元・再評価一致させ、旧 Busy 表示 Law 固定の対照条件では依然 `refuted`（空性 witness 検算一致）を返す |
| 座標面支持による相互作用解析 | 閉条件の $\mu\delta$ で `min_interacting_variables = 2`・極小不成立部分族 `[["delta","mu"]]`、単変数 $t^3$ で `1`・`[["t"]]`、$\mu\delta(1-\rho)$ の $\rho=0$ 面で不成立・$\rho=1$ 面で解消を区別し、開条件 $D(\mu\delta)$ を伴う場合は `open_condition_in_interaction` として未決（`undetermined`）を返す |
| 商環上の ideal 所属判定 | 商環 $R[y]/(ay)$ で $y=0$ の条件を ambient 多項式零へ強めず商環上の ideal 所属として扱う（図式上の商環辺保存でも同様） |
| 係数域・点集合域の区別と判断不能の原則 | $p^2+1=0$ を `algebraic_closure` では `established`、`Q_points` / `Z_points` では `nonlinear_point_existence_out_of_scope`、`universal_ring` 対象や非適合構成では `applicability_condition_not_met`、`length`/`max_length` 未指定無界探索では `unbounded_search_out_of_scope` で `undetermined`（exit 2 / `partial`）とする。ArchMap の欠測座標は零補完せず `unobserved_dependency` として未決（`undetermined`）を返す |
| 固定図式の全補完（四角形・鎖・対照例） | `state_map` / `time_order` 両向きの四角形・鎖補完で全頂点・全辺（$h$/$\tau$）を復元し `reevaluation.matched = true` を返す。両立不能四角形では検算済み空性 witness 付き `refuted`、観測一致のみの見かけ上の可換では `commutativity_residuals` 非空で `refuted` を返す |
| 一段変更経路・細分化と台帳 4 順序 | 台帳 $V(\mu\delta(1-\rho))$ の $(0,0,0) \to (1,1,1)$ で合法 4 順序を復元・再評価一致させ、誤順 2 例を 2 段目残差 1 で拒否する。係数を状態に含む Idle 切替では全許可語保存検証付き 4 実行経路（`enlarged_protocol_execution_path`）を導出し、`fixed_protocol_change_path` と区別する。`n=0` 恒等一致/不一致、経路連結（`composite_is_one_step` 識別含む）、自由パラメータ細分化 fiber の成立と不成立、恒等一段規則の 2 点間 `refuted` を得る |
| 有効状態移送・共通操作語・合成・Busy 対照 | 意味保存 $h_{01}$ 下での $h_{01} m_{01} = \iota_0$ 復元・再評価一致と、観測一致のみの見かけ上の lift（`ObsPair` 等、保存残差 0 で `lift_residuals` のみ失敗）の拒否を得る。共通定義域 $D_w$ の `word_checks` と独立な `old_word_lifts`（成立/不成立）を検証し、多段合成 $D_{0k}$ で `full_isomorphic` / `proper_subdomain`（`require_full_domain` で `refuted`）/ `empty` を区別する。台帳の Busy 状態 $(0,1,0)$ 移送では最終段 Busy Law 残差で `refuted`（空性 witness 検算一致）となる |
| 複数解釈族・3 量化分離・存在型補完・$\mathcal{R}(R)$・粗細 reading | W4 で fiber 非空性・指定候補（`false`）・$\forall u\,\exists c$（`true`）・$\exists c\,\forall u$（`false`）を分離し、空 fiber を `vacuously_true_empty_fiber = true` / `refuted` として区別する。存在型 $E_{\mathrm{exists}}$ では補完 witness と `reevaluation.matched = true` を復元し、$\mathbb{F}_p$ 上 $u^p = u$ や $\mathbb{Q}[\rho]/((\rho-1)^2)$（双対数反例 $\rho = 1 + \varepsilon$）で有理点/幾何点成立と全係数移送 $\mathcal{R}(R)$ 反証を分離する。粗/細 reading 比較（可換性検算付き）と raw 候補（`OldFin` vs `SnapFin`）の残差差 `-1` vs `0` を得る |
| 構成可能幾何像・Chevalley 四分類・有理 probe・大域切断 | D6 $xy = 1$ の射影で閉包 $\mathbb{A}^1$ ではなく構成可能像 $D(x)$（`equations = ["c"], invertibles = ["x"]`）を得る。`robust_all_pass` / `all_fail` / `mixed`（成立・不成立対 `mixed_witness_pair` 付き）/ `empty_realizations` の 4 領域を計算し、W5 $z^2 = t$ で幾何点成立と $t = 2$ 有理点 fiber 空・Laurent 環上大域正則切断非存在を分離する。$\mathbb{Q}[\rho]/((\rho-1)^2)$ の幾何点分類 `robust_all_pass` と `universal_ring_contrast` 反証を混同しない |
| 包含極小十分観測・費用比較・`law_readout` 対比 | W4（$U = \mathbb{F}_2^2$, $e_1 = u_1$, $e_2 = u_2$, $e_3 = u_1 + u_2$）で 1 解へ潰さず `{e1}` と `{e2, e3}` の両包含極小集合と全 1 要素削除反例対を返し、費用指定時は `cost_ranked_sets` で費用順に比較する。$D_d = \varnothing$ では `insufficiency_witness` 付き `refuted`、$\mathcal{D}_R = \varnothing$ では空集合 `[]` 唯一解、W6 定数 `law_readout` 例では `coarse_adequate_for_law_readout = true` と `coarse_adequate_for_decision = false` を分離する |
| 全 syzygy 平方零 lift・相対 cone・宣言被覆・有限 étale descent | $c+d=1$ の全域・$\Delta d=0$・全固定での affine 修復全解と `reevaluation.matched = true` を得る。$t^2=0$ と $t=0$ の一次自由差（`h0_dim`: 1 vs 0）、$\mathbb{Q}$ $(t^2, t^3)$ および $\mathbb{Z}/\mathbb{F}_2$ $(z^2, 2z^2)$ の冗長生成族での $H^0/H^1$/障害一致、同一基点値 2 系での $H^1(T_{\mathrm{raw}})=1$ vs $H^1(D)=0$ と $-t$ 変形の非零障害、相対 cone $F_u$ と二文脈 Čech 一致・raw read 差 `"-eps^2"` 符号照合・`finish_snap` での復元再評価一致、宣言被覆の非閉鎖 $\{X\}/\{Y\}$ vs 合併 $\{X,Y,T\}$、および $z^2=t$ の有限 étale $\mu_2$-cocycle と大域正則切断不存在を得る |
| 原始消去・全 Artin 試験・検出次数 $\nu$・一般係数冪零商 | $Y=T^2, Y=0$ で $\nu=2$・普遍初回拡大と非零 $\kappa_u$、$N$ 段自乗連鎖で消去 ideal $(t^{2^N})$・$\nu=2^N$・鋭い構文次数上界 $D=2^N$、既存関係 $Y-T^3=0$ 付きでは $\nu=3$・自由上界非適用を区別する。$E=\mu\delta, E=0$ では全体 $\nu=2$ と軸制限 $\mu=0$ の `"infinity"`（`established`）を分離し、$\nu=1$ と $\nu\ge 2$ の失敗区分・合成則 $\nu(v \circ u)=\min\{\nu(u),\nu(v)\}$・$\mathbb{Z}[t], (2t^2+t^3)$ の $\mathbb{Z}/\mathbb{Q}$ ($\nu=2$) vs $\mathbb{F}_2$ ($\nu=3$, $D_2$ 像零)・非 Noetherian 無限表示の `non_noetherian_infinite_presentation`（exit 2）を得る |
| 整数診断複体・係数変更・診断層 $B_\pi$・合流・次元実現 | $\mathbb{Z}\xrightarrow{2}\mathbb{Z}$ の $\mathbb{Z}\to\mathbb{F}_2$ 非 flat 差（固定 label 2 次元 vs 値域再生成 1 次元 `a -> (a, a)`）と $\mathbb{Z}\to\mathbb{Q}$ torsion 消失、3 辺 cycle の $H^1(C_\mathbb{Z})\cong\mathbb{Z}$ を得る。$B=\mathbb{A}^2_{\lambda,\mu}$ の 5 非空 stratum で $\dim H^1=1$ が厳密に 1 件、生成 $\ker H^1(r)=1$・消失 $\operatorname{coker} H^1(r)=1$ の Mayer–Vietoris 恒等式と多段合流順序独立性、双対数 $R$-点値相違かつ幾何点 stalk 一致、上半連続性反証（$1 \to 0$）、および $V(x,y,z)\cap D(w)$ の 4 probe 全一致を得る |
| 有限グラフ実 adapter・制約付き修復・Atlas 細分化・忘却/拡張言語反例 | 三角形 $b=(1,2,-3)$ で $o_b=\kappa_b=0$・全解 $(s,s+1,s+3)$・再評価一致、$H_V$（無固定 1 自由度／1 固定一意／2 固定不能／全固定不能）、$b=(1,0,0)$ で $H^1$ 階数 1 不変かつ非零類・$H_E$（空／1 辺単点／全辺 2 次元平面）と $\mathbb{Z}\to\mathbb{Q}$ 零性反映を得る。8 点細分化で Condition C0–C6 全 7 条件合格・$H^0/H^1$ 同型・指定類保存・全修復 fiber 同型・逆復元・評価条件保存を得て、忘却係数 $t$ による降下失敗および $g_1(B,C)=(2B+C,-B)$ の `apply`/`compact` 可換と `snapshot_protocol`（`before=1` vs `after=2`・`busy_law` 残差）/`compact_all` 非移送を分離する |
| 出現同定と観測語彙（`shigure_occurrence`） | 固定値および関係記録衝突での最小機能閉包・`derivation_verified = true`、Setting 17.5 反復細分での最粗健全商と `separating_contexts`、例 17.7 部分記録での `sound_identifications_count = 3`・`coarsest_sound_exists = false`、例 17.12 の評価分離 $\kappa = 2$ vs 操作保存 $\kappa = 3$ と要求追加衝突、および例 17.13 の別名＋多解釈タグ $\kappa = 2$ と `reevaluation.matched = true` を得る |
| 部分提示・欠測と開領域（`shigure_partial`） | 例 18.2 有限表 MUS `["r1", "r2"]`・必須 Law の補完非混入（`completion_count = 1`）・整数アフィン MUS `["even_two"]`、正格 `let` (`f(0)` 明示不在) での `false`・排中律の強 Kleene `unknown` vs 超評価 `true`、例 18.7 の 3 種相関（$\xi - \xi = 0$・$\exists x\,(x = \xi)$・全域操作 $G_f(*, 0) \vee G_f(*, 1)$ の強 Kleene `unknown` 対 超評価 `true`）と条件付き Law 3 区分、4 階層 $E/U/G/Q$（$G \iff U \wedge Q$）と極小横断集合、開領域の局所網羅／非網羅（`uncovered_fibers = ["rho(a1)"]`）・正の存在式保存・例 18.15／定理 18.18 アフィン制限一意修復判定を得る |
| 改訂・無効化錐・SNF 再利用（`shigure_revision`） | 非空追記の単調保存（命題 19.2）と不整合追記時の `monotonicity_applicable = false`、例 19.5 の構造制約支持から算出した `invalidation_cone`（`["eta", "xi"]`）・`outside_cone_coords = ["zeta"]`・`outside_projection_equal = true`、および定理 19.7 の $\mathbb{Q}/\mathbb{Z}$ SNF $UMV=D$ 検算（`2p = b` の `b=2,4` 復元と `b=3` の `inconsistency_cert_row = 0`）と作用素改訂時の再利用拒否を得る |
| 多源衝突と最小由来支持（`shigure_multisource`） | ペアワイズ整合かつ 3 源以上で破綻する高次構造衝突の `minimal_conflict_sets = [["s_ab", "s_ac", "s_bc"]]`（定理 19.9）、例 19.13 の 2 通りの包含極小由来支持・費用最小 `["h_e", "h_x"]`・残余撤回/反転安定性検算（命題 19.12）、および `verified_actual` 不一致時の再評価要求（`post_verification_reeval_needed = true`）と不足時の `insufficiency_witness` を得る |
| 適応的観測・凍結保存則・整数十分性・上書きパレート最適化（`shigure_repair_obs`） | 命題 21.16（$m=2,3,4$・有理費用）の適応的費用 $c_s + \max_i c_i$ 対 静的費用 $c_s + \sum_i c_i$ と全候補決定木シミュレーション検算（`tree_verified = true`）、$\mathbb{F}_3$ 上の例 11.14 / 11.15 / 11.16 / 21.18 および $\mathbb{Q}$・有限アーベル群 $(\mathbb{Z}/m\mathbb{Z})^n$ の三項保存則恒等式（`field_identity_verified = true`・`group_identity_verified = true`）、例 21.26(1)/(2) における可解性十分性・具体解出力十分性・剰余/自由障害分離と検証済み 2 点反証対、例 21.29/21.33 の上書き比較と単調性検算、定理 21.34 の非凸パレート前線 `(0,3), (2,2), (3,0)` における `supported_by_positive_weights = false` 検出を得る |
| 段階移行同時変更幅・状態遷移・比較 groupoid（`shigure_migration_plan`） | `named_bridges`（最小橋集合 $\partial_G M_i$ と最適段階配置、小規模全探索との完全一致および連結グラフ $b=0$ 不可/予算超過の反証）、`state_graph`（零費用閉路を含む有向多重グラフの最短距離と最適遷移部分グラフ・再評価一致）、`tree_groupoid`（木分解 min-plus DP と対象・比較射 groupoid 復元、評価条件・接続資源の不変性と総費用非不変性の区別）、および非有界指定（exit 2）・running intersection 違反（exit 65）・3 種移行上限超過（exit 2）を得る |
| 許容変更下の局所可視性・共有照合忠実性・最小公開補完（`shigure_visibility`） | 例 20.20 の軌道依存性と $\mathbb{Z}$ 実像 $2\mathbb{Z}$ 上の因子化対周囲格子延長不可（`ambient_z_extension_exists = false`）、例 20.23 の 2 パッチ偽一致反例と $\mathbb{Q}/\mathbb{F}_p/\mathbb{Z}$ 上の包含極小・費用最小補完と独立再評価、例 20.27 の補完不存在反証（`completion_exists = false`）・解消不能反例、命題 20.26 の $F_i = \varnothing$ 無エラー処理、有限表 3 重衝突補完、およびパッチ支持逸脱・負/部分費用・片側欠落・非一致・結論注入の exit 65 拒否と上限超過/非線形指定の exit 2 を得る |
| 全域多項式操作の最大安全状態スキームと安定語長（`shigure_safe_scheme`） | 例 24.5 の線形更新での安定語長 `1` と反例語算出、非可換多変数の多操作・多法則（$\mathbb{Q}$ / $\mathbb{F}_p$）でのイデアル昇鎖収束と全語閉包恒等式・空性証明 witness、例 24.6 の $\mathbb{Z}[x]$ 非被約スキーム $(x^2)$ 保存と $R[\varepsilon]/(\varepsilon^2)$ 双対数 $(a, b)$ 評価分離（$(0,1)$ 許容対 $(1,0)$ 反証）、命題 24.7 ガード付き操作の `applicability_condition_not_met`（exit 2）、語長・生成元上限超過の `resource_limit_exceeded`（exit 2）、非単項 $\mathbb{Z}$ 有理分母補因子の `unsupported_coeff_ring`（exit 2）、および結論注入・重複宣言・欠測座標・未定義参照の exit 65/2 拒否を得る |
| 3本以上の並行変更の混合・三重持ち上げ障害・非可換重なり整合・将来要求耐性（`shigure_multi_lift`） | 例 12.17（$x_1 x_2 x_3 - y^2 = 0$ over $\mathbb{Q}/\mathbb{F}_2/\mathbb{F}_3$）の全 2 変更混合零・3 重障害非零と $R_3$ 検算一致、$U_v$ 調整（$x_1 x_2 x_3 - x_3 x_4 = 0$）による固定ペア不可対 $R_3$ 持ち上げ可能、$\mathbb{F}_2$ 上 $x^2 = 0$ の 2 による除算なし単一 2 次と 2 変更混合分離、命題 12.18 $S_3$ 非可換重なり解・$\{e\}$ 制限反証・$\mathbb{Z}/3\mathbb{Z}$ 可換 Čech 一致・例 12.19 `effective_descent = false`（exit 2）、例 12.22/命題 12.23 将来要求持ち上げ・Fitting 小行列式滑らかチャート・`theory_comparison` 失われる接方向検出、`max_fitting_minors` / `max_nonabelian_group_search` 上限超過（exit 2）、および不正群表・結論注入（exit 65）を得る |
| 閉部分観測からの外部非依存不能証拠と境界固定の内部置換検証（`shigure_open_repair`） | 定理 11.24 閉部分表示 $K_C$ 上で $\mathbb{Q}/\mathbb{F}_3$ 双対不能汎関数 $\lambda$（`dual_pairing = "1"`）・適合全体表示引き戻し `ambient_pullback_verified = true`・再評価一致、許可包含違反 $0\cdot h=1$ vs $y=1$ での前提不成立拒否（exit 2）、系 11.25 / 命題 11.10 $\mathbb{F}_3$ 全範囲共有関係一致と不一致時一点環境反例 `pinning_counterexample`、定理 11.12 内部辺分割同値（`subdivision_verified = true`, `groupoid_equivalent = true`）対 固定新頂点不成立（`subdivision_verified = false`）、定理 11.9 `strict_iso` 両方向逆同型（`strict_iso_verified = true`）、境界漏れ $x=y$ 拒否（`closed_cover_valid = false`, exit 2）、非線形/上限超過（exit 2）、および非閉面・結論注入・次元不整合（exit 65）を得る |
| 有限ハンケル表からの最小線形実現復元・有界長同型比較（`shigure_hankel_realization`） | 定理 23.10 $\mathbb{Q}/\mathbb{F}_3/\mathbb{Z}$＋2 sort gcd（`snf_diagonals = ["1"]`）・`observed` 座標での最小実現復元（`reevaluation.matched = true`）、条件 1・2・3 各単独反証（exit 1）、定理 23.9 座標変換同型（`phi_matrix` / `phi_inv_matrix` 検算一致）と例 23.11 $N=1,2,3$ 最短分離語長 $2N-1$ の鋭さ、補題 23.8 $\mathbb{Z}$ `o = [[2]]` 反例（`observability_injective = true`, `dual_observability_surjective = false`, `observability_cokernel_torsion = ["2"]`）、表欠測＋`needed($u)` / `nonlinear_out_of_scope` / `--shigure-limit max_hankel_words` / `max_hankel_dim`（exit 2）、および結論注入・合成端点順不整合・次元不整合・重複エントリ（exit 65）を得る |
| 整数障害の有限素数冪判定・比較写像の零性反映・調和レギュレータ（`shigure_integer_obstruction`） | 例 16.30（$g_2 = 4$・$h = -1/2$・$2^2$ 不整合と写像錐 $(1,-1)$ 非零性反映 witness：exit 1）、CRT 多素数冪可解例（$g_1 = 36$・`observed` 値＋零性反映比較写像：exit 0）およびねじれなし例 $A = (1,1)^\top$（$g_1 = 2$・CRT と SNF 一致：exit 0）、例 C.8（2 項複体 $m=5$ と向き付き三角形 $\eta_0 = 9, R_0^2 = 3, R_1^2 = 1/3$・交互積 $9=9$・命題 C.9 周期下界 $\|h_1\|^2 \ge 1/3$：exit 0）、非 $\mathbb{Z}$ 係数域・未観測＋`needed`・`max_int_obs_dim` 上限超過（exit 2）、および結論注入・$d^{k+1} d^k \ne 0$ 非複体拒否（exit 65）を得る |
| 入力保護・由来分離 | 結論注入（`residual_ideal` / `completed_diagram` / `restored_path` / `restored_transfer` / `robust_all_pass` / `minimal_sufficient_sets` / `distinguishing_pairs` / `syzygy_generators` / `detection_order` / `h1_free_rank` / `condition_c` / `minimal_functional_classes` / `minimal_inconsistent_subsets` / `umv_verified` / `minimal_conflict_sets` / `decision_tree` / `adaptive_optimal_cost` / `residue_obstruction` / `free_obstruction` / `refutation_pair` / `pareto_front` / `min_peak_bridges` / `optimal_stages` / `optimal_groupoid` 等）、`editable semantic_law`、非素数 `Fp(4)`、図式固定頂点編集、移送初段基準表示 $X_0$ 編集、トップレベル `point_domain universal_ring`、`chevalley` の非 `algebraic_closure`、負 `cost`、空 `witness_vars`、名前空間衝突、`origin` 欠落、`observed` 座標の `Origin.kind` 欠落、SNF `origin_label_only` 不一致は入力／変換検査で拒否（exit 65）し、未知宣言・宣言種別不一致・同一パラメータへの重複束縛・問い間循環依存は `usage`（exit 64）で拒否し、通常問いと SHIGURE 問いの同一 `run` 内混在および `$id` / `needed($id)` 相互参照は DAG 順に統合実行する。4 種 `OriginKind`（`static_analysis` / `runtime_observation` / `llm_candidate` / `human_adopted`）および全 `SourceLocation` を `provenance.origins` へ区別保持し、`--out` 保存時は由来モード（`OriginMode`: `observed` / `proposed` / `specification`）を `scope.modes` へ記録する。適用条件外（`unobserved_dependency`・`square_zero_condition_violated`・`syzygy_out_of_scope`・`artin_order_out_of_scope`・`non_noetherian_infinite_presentation`・`diagnostics_stratification_out_of_scope`・`disconnected_graph_out_of_scope`・`unsupported_completion_class`・`operator_not_uniquely_determined`・`operator_revision_reuse_rejected`・`resource_limit_exceeded`・`applicability_condition_not_met` 等）は `partial` / exit 2 で返す |
