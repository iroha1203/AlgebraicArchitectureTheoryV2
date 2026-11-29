# ArchMap、語彙、原始値

ArchMap は、[Atom 定義](definitions.md)の語彙で観測した原始事実と由来を持つ。
Law は [宣言言語](law.md) のテキスト、Atom 定義・ArchMap・結果は JSON である。
原始入力は対象の値・参照・式・候補対応までとし、計算済みの cover、行列、判定、保存証拠を
受け取る型を設けない。核は言語固有の source parser を持たない。

## 1. ファイルと版

JSON は UTF-8、BOM なし。重複 key、未知 field、不正 UTF-8、非有限 number、
unpaired surrogate を拒否する。`null` は使わない。省略可能 field を本仕様の表記では `?` と書く。
空配列は宣言型で読み、欠測と区別する。object key 順は意味を持たない。
文字列を正規化したり case folding したりしない。

format は Atom 定義=`archsig.atom-definition/1`、ArchMap=`archsig.archmap/2`、Law=`archsig.law/2`、保存結果=`archsig.result/4`。
schema の版は各 format、共通の原始型・評価・核の構成規則の意味の版は `archsig/0.6.0`。全入力の semantics を一致させる。
未知版は `unsupported_version`、対応版の未知 field や宣言は不正入力。
同じ semantics の意味を実装版によって変更しない。変更には別の semantics を用いる。

Id は `[A-Za-z][A-Za-z0-9_.-]*`。QName は Atom 定義または Law の完全名であり `.` 区切り。
Digest は `sha256:` と小文字16進64桁。Nat は metadata 用の JSON number で
0..9007199254740991 の整数。数学的な整数の表現とは異なる。整数かどうかは綴りが表す値を
丸めずに判定する。

未知・欠けた欄、`null`、JSON の型の違い、値の encoding の誤り、Set の重複は `syntax`、
Map の key の重複は `duplicate_key` とする。ただし format が文字列で semantics が欠ける場合は、
対応しない版として `unsupported_version` とする。未定義の origin・source、snapshot と異なる
origin.mode、entity・arrow・correspondence の宣言でない subject の type、subject の型にない
Atom の field は `reference` とする。各表の ID、vocabularies の namespace、Term の params の重複は
`duplicate_id` とする。

## 2. ArchMap の schema

```text
ArchMap = {
  format: "archsig.archmap/2", semantics: "archsig/0.6.0",
  vocabularies: VocabularyBinding[], sources: Source[], origins: Origin[],
  snapshots: Snapshot[]
}
VocabularyBinding = {namespace: Name, version: String, digest: Digest}
Source = {id: Id, uri: String, revision: String, digest: Digest}
Origin = {id: Id, mode: "observed"|"proposed"|"specification",
          method: String,
          kind?: "static_analysis"|"runtime_observation"|"llm_candidate"|"human_adopted",
          locations: Location[], note?: String}
Location = {source: Id, path: String, span?: [Nat,Nat]}
Snapshot = {id: Id, origin: Id, subjects: Subject[], atoms: Atom[], candidates?: CandidateAtom[]}
         | {id: Id, origin: Id, base: Id,
            subjects?: {put?: Subject[], remove?: Id[]},
            atoms?: {put?: Atom[], remove?: Id[]},
            candidates?: {put?: CandidateAtom[], remove?: Id[]}}
Subject = {id: Id, type: QName, origin: Id}
Atom = {id: Id, subject: Id, field: QName, value: Value, origin: Id}
CandidateAtom = {id: Id, subject: Id, field: QName, value: Value, origin: Id, cost?: String}
```

各表は ID を key とする有限集合。vocabularies は namespace を key とし、重複を拒否する。
subject/atom ID は snapshot 内で一意。Subject.type は entity/arrow/correspondence の宣言。
Subject は、その型の個体の存在という原始事実である。ID を Law の値として公開せず、
文字列分解・件数の水増し・未登録 subject の補完を行わない。

Atom.field はその subject の型に宣言した field の完全名。
同じ subject/field の二重記録は同値でも `duplicate_fact`。
`Snapshot.candidates` は省略可能であり、省略時および空配列 `[]` のときの canonical JSON と `model_digest` は従来記述と完全に一致する（後方互換）。
各 `CandidateAtom` は snapshot 内で `atoms[].id` とも重複しない一意な `id` を持ち、`cost` には非負整数または既約正分母有理数 `"p/q"` を任意指定できる。
`candidates` では同一 `(subject, field)` に対し異なる `origin` からの競合候補を併存させることができ、同一 `(subject, field, origin)` の重複記録だけを `duplicate_fact` として拒否する。
`atoms[]` が snapshot と同じ `origin.mode` を要求するのに対し、`candidates[]` は任意の登録済み `origin`（例: `observed` スナップショット上の `proposed` / `llm_candidate` 由来候補）を参照できる。
差分 snapshot では `candidates: {put?, remove?}` により継承・削除された subject に属する候補の除外・rebase と追加置換を行う。
五成分 `(kind, axis, element, attribute, value)` は、kind=宣言種別
`entity|arrow|correspondence`、axis=subject の型完全名、element=subject 参照、
attribute=field 完全名、value=型付き原始値として生成する。
subject の存在にも origin を持つ構成要素を生成し、明示した field Atom と区別する。
kind/axis を ArchMap に重ねて指定しない。

多項関係は Tuple、複数の参照は Set/List、名前付き操作は arrow の別 subject で表す。
同じ端点でも名前を消さず、List の順序・重複を保持する。有限の操作列・式の反復出現を
Set に変換しない。量は構造関係に先取りして同一視せず、保存を Law で検査する。

snapshot とその subjects/atoms の origin.mode は一致させる。
同じ型・同じ ID でも別 snapshot の subject は別物。参照は必ず snapshot を含む。
候補設計や候補対応は proposed、合成した仕様例は specification とする。
これらの成立を observed の実装についての成立へ付け替えない。

`base` を持つ snapshot は同じ ArchMap 内の基準 snapshot の略記である。
読込み時に基準の全表を継承し、`put` は ID ごとの追加またはレコード全体の置換、
`remove` は既存 ID の削除として展開する。省略した差分表・操作は変更なしとする。
基準には差分 snapshot も指定でき、表の順序は問わない。不存在の基準、基準の循環、
同一操作内の ID 重複、同じ ID の put/remove 併記、不存在 ID の削除を拒否する。
subject の削除は、その subject 自身の Atom も除く。他の subject からの参照は削除せず、
展開後の通常の参照検査で確認する。連動して除かれる Atom を remove に重ねて指定しない。

継承した Atom の値に含まれる型付き Ref のうち、基準 snapshot 自身を指すものは
新しい snapshot の同じ subject ID への参照とする。Tuple/List/Set/Option/Map/Data 内も
型に沿って同じ規則を適用し、Text や Term の本文を書き換えない。
put で明示した値の Ref は記述した snapshot を指し、暗黙に移さない。
継承レコードの origin は保持し、新規・置換レコードは明示した origin を使う。
snapshot 自身の origin と各レコードの mode の一致も通常どおり検査する。
これは入力の略記であり、版間の subject の数学的同一性や保存写像を生成しない。

例えば `{"id":"v2","origin":"model","base":"v1","atoms":{"remove":["count"]}}`
は v1 の表を継承し count Atom だけを除く。subject は残り、その field は未知に戻る。
false・零・空集合は補完しない。check/run は共通の読込で展開し、既存の型・参照・補完検査と
評価を使う。model digest は展開後の全量表から計算するため、同じ全量記述と一致する。
byte digest と保存する入力コピーは元の差分記述そのものを保持する。

## 3. 型と値

型の wire 表現を Type と呼ぶ。

```text
Type = "Unit" | "Bool" | "Z" | "Q" | "Text"
     | ["Fp", DecimalPrime] | ["Ref", QName] | ["Data", QName]
     | ["Tuple", Type, Type, ...] | ["List", Type] | ["Set", Type]
     | ["Option", Type] | ["Map", Type, Type] | ["Term", [Type,...], Type]
```

語彙 manifest の依存参照だけは `["Owned", QName, parameterName]` を用いる。
実際の値の型は、その parameter の参照を束縛した Ref と所属条件を持つ。
DecimalPrime は正の10進整数文字列で、核が素数性を確認する。
原始 Value は次の一つの encoding に従う。

| 型 | JSON の Value | 意味・検査 |
| --- | --- | --- |
| Unit | `[]` | 唯一の値 |
| Bool | `true` / `false` | 真偽の原始値 |
| Z | `"-12"` | `0|-?[1-9][0-9]*`。`-0` を拒否 |
| Q | `["-2","3"]` | 分母正、互いに素。零は `["0","1"]` |
| Fp(p) | `"4"` | 0 ≤ 値 < p |
| Text | `"..."` | 原始文字列。等値以外の言語固有解析をしない |
| Ref(E) | `["snapshot","subject"]` | 参照先の存在・宣言型・依存 owner を検査 |
| Tuple | `[v1,v2,...]` | 成分数と型を一致させる |
| List / Set | `[v1,v2,...]` | List は順序・重複を保持。Set は重複拒否、順序は意味なし |
| Option | `{"none":true}` / `{"some":v}` | 観測した不在 / 存在 |
| data D | `{"tag":"Ctor","args":[v,...]}` | tag は D 内の短い constructor 名。引数型と順序を検査 |
| Map<E,F> | `[[key,value],...]` | 両値は参照。key は一意で source の登録族を全て覆う。値は target 族に属する |
| Term | `{"params":["x",...],"body":"x + 1"}` | field の Term 型と同じ parameter 個数・順序。body は Law の式 fragment |

例: `Map<State[from],State[to]>` の値は
`[[["v","p"],["v","r"]],[["v","q"],["v","s"]]]`。
型は field 宣言から決まり、pair ごとの型 wrapper は置かない。
空の Map もその定義域が空なら全域であり、domain/codomain の型を捨てない。
全域性は型検査、端点・構造・Law の保存は候補に対する核の検査である。
Set の要素型は共通の型規則に従い、Term を直接・間接に含まない。
重複は型に沿う構造的等値で検査する。List 内の項の外延等値を入力検査へ移さない。

Term body は閉じた純粋式で、自由変数は params のみ。field、観測族、Path、with、
結果参照を含めない。呼出しは原始値の演算・data constructor のみで、reading の view を
名前で参照しない。型の分かる有限なコード上の作用を観測するために用い、外部 code を実行しない。
型・原始式を記録することと、その関数の外延等値が決定可能なことを区別する。
params は Law の束縛名の規則に従う名前で、body の原始名は field を定義した namespace とその依存 namespace で解決する。
短名は定義元 namespace 内だけで使い、外部名は完全名で明記する。

## 4. 語彙 binding

Law と ArchMap は、同じ Atom 定義を namespace・version・digest で参照する。
ArchMap に現れる subject 型と、field 型から推移的に参照する宣言を持つ namespace ごとに
binding を必須とする。必要な binding がなければ vocabularies の位置に vocabulary_mismatch を返す。
version は非空文字列、値の比較は [Atom 定義](definitions.md#1-ファイルと識別)に従う。過剰な binding も登録済み定義と照合する。
未登録 namespace は reference、版・digest の不一致は vocabulary_mismatch。
形が似た型や別の版を自動で読み替えない。ArchMap だけが使う語彙も CLI で明示指定できる。
未使用語彙の binding も受理し、宣言された参照として登録先・版・digest を照合する。
定義された全型の subject、全 field の Atom、Law の全宣言への観測事実を揃えることは要求しない。

manifest、定義の依存と語彙 digest は [Atom 定義](definitions.md#3-依存参照digest)に従う。
`archsig digest --atom-definition D ...`（または `archsig check --atom-definition D --law L --out DIR`）が返す manifest と digest を観測側が使用する。
定義内の意味を保持し、Law の view・条件を manifest に混ぜない。

各ファイル読込（`--project` マニフェスト含む）は既定上限 `64 MiB`（`--max-file-bytes` で調整可能）、JSON パース／エンコードはネスト深度上限 `256` で保護し、超過時はメモリ展開前または再帰上限で停止する。
3 入力と既定の問い群を明示的に束ねるプロジェクトマニフェスト（`archsig.project/1`）の形式は [型付き結果](results.md#8-shigure-の型付き結果shigureoutcome) および [実行仕様](execution.md#1-コマンド) に従う。暗黙のファイル探索は行わない。

canonical JSON は key を Unicode scalar 順、空白なし、非 ASCII を UTF-8 で出力する。
引用符・backslash を escape し、U+0000..001F は小文字4桁の `\u00xx`、その他は escape しない。
`/` は escape しない。metadata number は先頭零のない10進整数。文字列の正規化はしない。
全入力の bytes digest、モデル digest、再利用は [実行仕様](execution.md)に従う。

## 5. 未観測、不在、矛盾

subject が存在して field の Atom がない場合、その slot は未知。
identity は `(snapshot,subject,field)`、型は field 宣言。owner・Map も省略すれば未知であり、
構造の構成や関係の列挙がそれに依存する場合は、その理由を保持する。
空の Set/List、Option none、零は既知の値。未記録をそれらに置換しない。

補完は既知値・登録 subject・型・参照・由来を固定し、欠測 field だけを型の値で埋める。
Law の成立を補完の条件に使わない。既知の Map の全域性・owner 条件などを満たす補完が
一つもない入力は `inconsistent_observation`。既知の不正型・dangling ref はそれぞれ
`type` / `reference`。補完の存在検査を完了できなければ検査を中断し、計算成功へ進まない。
`inconsistent_observation` の位置は、subject の順と field の宣言順に条件を足していき、
初めて補完が無くなる条件を持つ値または subject の pointer とする。
ref と Map の制約は有限 subject 族、その他の原始型は有限 ground value を持つため、
原始提示の整合性は有限の構造検査で決定する。

Law が破れることは有効な入力への反証である。
型が正しい対応表でも端点保存は失敗し得る。これは原始値を捨てる入力エラーにしない。
未知の評価と確定の規則は [Law §6](law.md#6-未観測の意味)に従う。

## 6. 由来

Source は観測に使った source tree/content の識別。uri/revision は非空文字列で、
digest は観測側が指定する内容 digest。核はネットワークから uri を解決しない。
Location.path は source root 相対の `/` 区切りで、空・絶対 path・`.` / `..` segment を拒否する。
span は UTF-8 byte の半開区間 `[start,end)`、start≤end。省略時はファイル全体。
観測者（agent / SKILL）は、Atom 定義の意味と Law の読み、選択した抽出規則に従い、計算に必要な
実装コードの原始事実を由来付きで記録する。必要情報の確保、実 source の存在・範囲、
観測の正しさ、source と ArchMap の忠実な対応は観測者の責務である。
核は入力モデルの型・参照・整合性と、生成する構造の数学的適用条件を検査する。
この入力検査は source を抽出し直す処理や、実コードについての網羅性の認定を含まない。

Atlas に基づいて観測の十分性を述べる場合、観測者は対象 source の族、選択 Law の
評価族と読みを固定する。同じ観測結果を持つ source で各評価が一致することが、
その族に対する Law 評価の十分性である。対応する数学的条件とコードの読みとの対応も
観測者が確保する。核の `quotient` は提示された候補域・view・Law 評価族について
十分性を検査し、この結論の域を未提示の source へ広げない。
被覆・係数・複体・対象類を含む診断保存は、実比較とその条件について別に検査する。

observed の locations は1件以上で、実装コードの使用箇所を指す。
テストコードや runtime trace は観測の対象に含めない。核がファイル名から適格性を認定することはない。
proposed/specification の locations は空でもよいが、そのとき note は非空必須。
method は作り方を説明する非空文字列。由来の prose を計算の数値へ戻さない。

`Origin.kind` は省略可能な由来種別であり、静的解析（`static_analysis`）、実行観測（`runtime_observation`）、
LLM 読解候補（`llm_candidate`）、人間採用（`human_adopted`）を型で区別する。
省略した場合は canonical JSON にも出力せず、既存の ArchMap の `model_digest` と後方互換を保つ。
ただし SHIGURE 宣言の `observed` 座標から参照する Atom の Origin には `kind` の明示を要求し、
省略されたままの結合は変換検査で拒否する。

原始値・参照を固定して provenance だけを変えた場合、数学的結果は変わらず、artifact digest と
出力の由来は変わる。古い source revision を現在の実装についての結論へ付け替えない。
