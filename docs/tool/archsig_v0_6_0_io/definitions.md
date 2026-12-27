# Schema DSL 仕様（`.atoms`）と共通字句・型システム

本書は、ArchSig v0.6.x（現行 v0.6.1、仕様識別子 `archsig/0.6.0`）の全入力 DSL（`archsig.workspace` / `*.atoms` / `*.law` / `*.archmap`）に共通する字句規則・型システム・正規書式規約、および共通語彙を定める **Schema DSL（`*.atoms`）** の完全な構文・意味・静的検査規則を規定する。

旧版の JSON 形式（`archsig.atom-definition/1`）は完全に廃止する。

---

## 1. 全入力ファイル共通の字句規則

すべての入力ファイルは **UTF-8（BOM なし）** とし、不可視制御文字（`\t`・`\n`・`\r` を除く `U+0000..U+001F`、および双方向制御文字・ゼロ幅文字）を禁止する。

### 1.1 コメントと空白
* 行コメント: `// ...`（行末まで。字句解析で破棄される非保持トリビアであり、`archsig fmt` / `archsig record` の再整形時には保持されない。整形後も残したい補足説明は宣言直前の `///` を用いる）
* ドキュメントコメント: `/// ...`（直後の宣言 — モジュール・`entity`・`arrow`・`data`・コンストラクタ・フィールド・`align`・`origin`・`snapshot`・`subject`・`interpretation`・`trace`・`view`・`expose`・`invariant`・`operation`・`change`・`correspondence`・`migration` — の補足説明として AST で保持し、`archsig fmt` / `archsig record` でも冪等に保持する。宣言に紐付かない位置の `///` は無言消失を防ぐため `misplaced_doc_comment`（exit `65`）で拒否する。必須の `meaning` 文字列リテラルとは区別する）
* ブロックコメントは廃止する（ネスト誤解とフォーマッタ差分を防ぐため）。

### 1.2 識別子・ワイルドカード・修飾参照
字句レベルで大文字始まり・小文字始まり・ワイルドカードを分離し、構文上の曖昧性を排除する。

* **型名・語彙名・モジュール名・コンストラクタ名（`UpperIdent`）**: `[A-Z][A-Za-z0-9_]*`
* **フィールド名・変数名・宣言名・スナップショット/対象 ID（`LowerIdent`）**: `[a-z][A-Za-z0-9_]*`
* **ワイルドカード（`_`）**: 単独のアンダースコア `U+005F`（`match` パターン専用トークン。識別子としては使用不可）
* **スナップショット参照（`SnapRef`）**: `@` + `LowerIdent` + `/` + `LowerIdent`（空白なし。例: `@v1/inv_cancel`）

構文上、修飾名は末尾トークンの大小で次の 5 種に厳密分離する（曖昧な汎用 `QName` は用いない）:

```ebnf
TypeRef     ::= (UpperIdent ".")* UpperIdent ;          (* entity / arrow / data 型参照 *)
CtorRef     ::= (UpperIdent ".")* UpperIdent ;          (* data コンストラクタ参照 *)
DeclRef     ::= (UpperIdent ".")? LowerIdent ;          (* 宣言名参照: Law / invariant / change 等 *)
QualDeclRef ::= UpperIdent "." LowerIdent ;             (* モジュール修飾済み宣言参照: 式内専用 *)
FieldPath   ::= TypeRef "." FieldKey ;                  (* align 用の型付きフィールド指定 *)
FieldKey    ::= LowerIdent | FieldKeyword | "from" | "to" ;  (* フィールド位置では一部キーワードも許可。from/to は arrow 端点専用 *)
```

> **命名の厳格化**: `UpperIdent` と `LowerIdent` が字句レベルで互いに素であるため、`inv.subtotal`（`LowerIdent "." LowerIdent`）、`InvoiceStatus.Cancelled`（`CtorRef`）、`OtherLaw.net_amount`（`QualDeclRef`）、および `.archmap` 内の `subject` 参照（`LowerIdent`）と引数なしコンストラクタ（`CtorRef`）は 1 通りに構文解析される。

### 1.3 厳密リテラル（浮動小数点禁止・符号分離）

負号 `"-"` は字句トークンに含めず（`x-1` が常に二項減算として字句解析されるようにするため）、非負の数値トークンを字句規則とし、符号付きリテラルは構文規則で扱う。

| リテラル種別 | 字句 / 構文規則 | 例 | 規則 |
| --- | --- | --- | --- |
| 真偽値 | `"true"` \| `"false"` | `true` | — |
| 単位値 | `"unit"` | `unit` | — |
| 文字列（`StringLit`） | `"` (通常文字 \| `\"` \| `\\` \| `\n` \| `\t`) `*` `"` | `"請求金額"` | 生改行不可 |
| 非負整数（`NonNegIntLit`） | `"0"` \| `[1-9][0-9]*` | `0`, `42`, `1000000` | 先頭不要ゼロ（`01`）禁止、任意精度 |
| 正整数（`PosIntLit`） | `[1-9][0-9]*` | `1`, `7`, `4096` | `>= 1` の `NonNegIntLit` |
| 非負有理数（`RatLit`） | `NonNegIntLit "/" PosIntLit` | `3/2`, `0/1` | 空白なし単一トークン。分母は正整数必須（`1/0` は字句/静的エラー）。`archsig fmt` が既約表記へ正規化 |
| 非負有理定数（`NonNegRatLit`） | `NonNegIntLit` \| `RatLit` | `0`, `1`, `3/2` | `cost`・`observe_cost` 用の構文規則 |
| 符号付き整数（`SignedIntLit`） | `"-"`? `NonNegIntLit` | `0`, `-42` | `ValueExpr` / `Pattern` 用。`-0` はエラー（exit `65`） |
| 符号付き有理数（`SignedRatLit`） | `"-"`? `RatLit` | `3/2`, `-5/4` | `ValueExpr` / `Pattern` 用。`-0/k` はエラー（exit `65`） |
| 素体元（`FpLit`） | `SignedIntLit "mod" PosIntLit`（式内は `NonNegIntLit "mod" PosIntLit`） | `2 mod 7`, `-1 mod 7` | `p` は素数必須（合成数は exit `65`）。パーサは任意整数を受理して `0..p-1` へ剰余評価し、`archsig fmt` が正規形 `r mod p`（`0 <= r < p`）へ整形する |
| ソース位置アンカー（`SourceAnchor`） | `"@"` `StringLit` | `@ "src/a.rs:10-25"` | `"rel/path"` / `"rel/path:L"` / `"rel/path:L1-L2"`（1-based 閉区間、`1 <= L1 <= L2`）。絶対パス・`..`・末尾スラッシュ禁止 |

* 浮動小数点リテラル（`1.5`, `1e-3` 等）は **字句エラー（exit `65`）** として拒否する。小数が必要な業務値は `3/2`（`Q`）または最小通貨単位の整数（`Z`）で厳密に記述する。
* **整定数リテラルの有理数文脈型付け**: 変数・式どうしの `Z`・`Q`・`Fp(p)` 間の暗黙昇格は禁止する（例: `z_var + q_var` は exit `65`）。一方で、**整数リテラル（`NonNegIntLit` および単項 `-` 付き整数リテラル）** は、期待型が `Q` である文脈（`Q` 型フィールドへの代入、`Q` 型引数、`Q` 型式との二項演算・比較、`observing Q` の出力、または `(0 : Q)`）では厳密有理数 `n/1 : Q` として型付けする。

### 1.4 予約語（全 DSL 共通・文脈キーワード規則）
以下の語は通常の識別子（`LowerIdent` / `UpperIdent`）として使用できない:

* **小文字キーワード**:
  `after`, `alias`, `align`, `allow`, `allow_symmetry`, `and`, `archmap`, `arrow`, `as`, `between`, `branch`, `bridge`, `by`, `candidate`, `change`, `changes`, `check_word`, `correspondence`, `cost`, `count`, `data`, `default_snapshot`, `domain`, `else`, `entity`, `exists`, `expose`, `extends`, `false`, `fix`, `fn`, `forall`, `from`, `goal`, `human_adopted`, `if`, `implies`, `in`, `interpretation`, `invariant`, `invertible`, `law`, `laws`, `let`, `lift`, `lift_word`, `limit`, `llm_candidate`, `lock`, `map`, `maps`, `match`, `max_concurrent_changes`, `max_length`, `max_steps`, `max_temporary_bridges`, `migration`, `missing`, `mod`, `none`, `not`, `note`, `observe_cost`, `observed`, `observing`, `on`, `operation`, `optional`, `optional_reads`, `or`, `origin`, `owned`, `phase`, `preserve`, `proposed`, `reads`, `rem`, `remove`, `required`, `resource`, `root`, `runtime_observation`, `schema`, `schemas`, `self`, `snapshot`, `some`, `specification`, `static_analysis`, `step`, `subject`, `sum`, `symmetry`, `then`, `to`, `trace`, `transition`, `translate`, `true`, `unit`, `update`, `use`, `using`, `version`, `via`, `view`, `when`, `where`, `width`, `workspace`
* **組み込み型名（`UpperIdent` 予約）**:
  `Unit`, `Bool`, `Text`, `Z`, `Q`, `Fp`, `Ref`, `Owned`, `List`, `Set`, `Option`, `Map`, `Fn`
* **フィールド位置の文脈キーワード許可（`FieldDeclName` / `FieldKey`）**:
  Schema の `entity` フィールド宣言（`FieldDeclName`）、およびドット参照・代入位置（`.field`, `allow`, `fix`, `lift`, `migration.changes`, `ArchMap` の `FieldAssign` / `candidate` / `branch` 等）では、`version`, `count`, `cost`, `domain`, `origin`, `phase`, `resource`, `step`, `root`, `update`, `note`, `limit`, `data`, `map`, `view`, `change`, `width`, `goal`, `branch`, `trace`, `alias`, `bridge`, `subject`, `snapshot`, `lock`, `schema` 等の構造/コマンドキーワードをフィールド名として使用できる。
  ただし式リテラル・コア演算子語（`true`, `false`, `unit`, `none`, `some`, `missing`, `self`, `and`, `or`, `not`, `implies`, `in`, `mod`, `rem`, `if`, `then`, `else`, `let`, `match`, `fn`, `forall`, `exists`）はフィールド位置でも禁止し、`from` / `to` は §1.2 の `FieldKey` として `arrow` 端点参照・代入に限定する。

### 1.5 結論注入禁止識別子（Schema / Observation・決定論的規則）
三層責務分担に従い、`.atoms` および `.archmap` の **すべての宣言識別子**（`schema`, `entity`, `arrow`, `data`, コンストラクタ名, フィールド名, `archmap`, `origin`, `subject`, `snapshot`, `interpretation`, `branch`, `trace`）について、以下の決定論的規則で結論注入を検査し、該当する場合は `conclusion_injection` エラー（exit `65`）とする（`.law` モジュール内の判定名・パラメータ名は検証目的を記述する層であるため本識別子検査の対象外とする。Law 層の制約違反は `law.md §4` を参照）。

1. **正規化**: 識別子を CamelCase 境界および `_` でトークン分割し、小文字単語トークン列へ分解する（例: `IsViolation` → `["is", "violation"]`, `CheckViolationFlag` → `["check", "violation", "flag"]`）。
2. **完全一致ブラックリスト**: `_` 結合後の名前が次のいずれかに一致する場合は禁止する:
   `residual_ideal`, `empty_witness`, `obstruction`, `syzygy`, `cohomology`, `cech_defect`, `invalidation_cone`, `minimal_conflict_sets`, `minimal_supports`, `law_holds`, `verdict`, `proof_scope`
3. **結論単語トークン規則**: 単語トークン列に次の結論語が 1 つでも含まれる場合は禁止する:
   `verdict`, `established`, `refuted`, `undetermined`, `obstruction`, `cohomology`, `syzygy`, `violation`, `repairable`, `unrepairable`（例: `CheckViolationFlag`, `violation_flag`, `is_violation`）。
4. **結論フラグ接頭辞規則**: 先頭トークンが `is` または `has` であり、後続トークンに `mismatch` または `violated` を含む場合は禁止する（例: `has_mismatch`, `is_violated`）。一方、`is_valid`, `has_valid_license`, `has_valid_token`, `has_validation`, `is_validator`, `type_ok_violated` 等、業務状態名や TLC 観測レコード列名は禁止しない。

---

## 2. 共通型システム（`TypeExpr`）

```ebnf
TypeExpr      ::= PrimitiveType
                | "Ref" "<" TypeRef ">"
                | "Owned" "<" TypeRef "," OwnerVar ">"
                | "(" TypeExpr ("," TypeExpr)+ ")"
                | "List" "<" TypeExpr ">"
                | "Set" "<" TypeExpr ">"
                | "Option" "<" TypeExpr ">"
                | "Map" "<" TypeExpr "," TypeExpr ">"
                | "Fn" "<" "(" TypeList? ")" "->" TypeExpr ">"
                | TypeRef ;                             (* data 型。Law パラメータでは entity/arrow も可 *)

PrimitiveType ::= "Unit" | "Bool" | "Text" | "Z" | "Q" | "Fp" "(" PosIntLit ")" ;
OwnerVar      ::= "self" | LowerIdent ;
TypeList      ::= TypeExpr ("," TypeExpr)* ;
ParamList     ::= Param ("," Param)* ;
Param         ::= LowerIdent ":" TypeExpr ;
```

### 型規則
1. **素体 `Fp(p)`**: `p` は素数（`p >= 2`）でなければならない。合成数は静的検査エラー（exit `65`）。
2. **`Set<T>`**: 要素型 `T` に `Fn<...>` を含めてはならない（等値判定不能な関数型を集合要素にできない）。
3. **`Map<K, V>`**: キー型 `K` は有限型（`Bool`・有限 `data`・`Fp(p)`・それらの直積）または `Ref<E>` / `Owned<E, owner>` でなければならず、始域全体での全域単一値対応を表す。
4. **参照型と所有型（`Ref` / `Owned`）**:
   * `.atoms` のフィールド型で他 `entity` / `arrow` を参照する場合は、必ず `Ref<E>` または `Owned<E, owner>` を明示する。裸の `TypeRef` は `data` 型のみに許す（値型と参照型の混同を構文で防ぐ）。
   * `Owned<E, owner>` の第 1 引数 `E` は `owned by ...: R` を持つ `entity` または `arrow` でなければならず、第 2 引数 `owner` は現在スコープ内で型 `R`（ルート `entity`）に束縛された識別子または `self` でなければならない:
     * ルート `entity R` の内部では `self` が型 `R` に束縛され、`Owned<E, self>` / `Set<Owned<E, self>>` を記述できる。
     * `entity E owned by parent: R` および `arrow A owned by parent: R` の内部では、`parent` が型 `R` に束縛され、同じ `R` に所有される兄弟型への `Owned<E2, parent>` を記述できる。
     * `.law` ではエンティティ引数 `acc: R` が型 `R` に束縛され、`Owned<E, acc>` を記述できる。
   * `.law` の宣言パラメータ `x: E` は対象 `E`（`entity` または `arrow`）の個体束縛を表す。
5. **再帰 `data` 型**: `data` 宣言は正の自己再帰のみ許可し、相互循環による非有基礎（空型）または負位置（`Fn` 引数位置）の再帰を禁止する。

---

## 3. Schema DSL（`.atoms`）の正式文法（EBNF）

```ebnf
SchemaFile   ::= SchemaDecl+ ;

SchemaDecl   ::= "schema" UpperIdent "version" PosIntLit "{"
                   SchemaUse*
                   SchemaItem*
                 "}" ;

SchemaUse    ::= "use" UpperIdent ("as" UpperIdent)? ";" ;

SchemaItem   ::= EntityDecl
               | ArrowDecl
               | DataDecl
               | AlignDecl ;

EntityDecl   ::= "entity" UpperIdent ("owned" "by" LowerIdent ":" TypeRef)? StringLit? "{"
                   FieldDecl*
                 "}" ;

ArrowDecl    ::= "arrow" UpperIdent "owned" "by" LowerIdent ":" TypeRef StringLit? "{"
                   "from" ":" TypeRef ";"
                   "to"   ":" TypeRef ";"
                   FieldDecl*
                 "}" ;

DataDecl     ::= "data" UpperIdent StringLit? "{"
                   CtorDecl+
                 "}" ;

CtorDecl     ::= UpperIdent ("(" TypeList ")")? StringLit ";" ;

FieldDecl    ::= FieldDeclName ":" TypeExpr StringLit ";" ;
FieldDeclName ::= LowerIdent | FieldKeyword ;

AlignDecl    ::= "align" FieldPath "->" FieldPath StringLit ";" ;
```

### 構文の具体例

```archsig
schema Ledger version 1 {
  /// 口座台帳の独立対象
  entity Account "残高と引当を保持する口座" {
    balance: Q "利用可能残高";
    reserve: Q "引当金";
    status:  AccountStatus "口座状態";
    entries: Set<Owned<Entry, self>> "口座に属する仕訳明細集合";
  }

  data AccountStatus "口座のライフサイクル状態" {
    Active "通常稼働";
    Frozen "凍結中";
  }

  entity Entry owned by acc: Account "口座に属する仕訳明細" {
    delta: Q "増減額";
    prev:  Option<Owned<Entry, acc>> "直前明細への参照";
  }

  arrow Transfer owned by acc: Account "明細間の遷移操作" {
    from: Entry;
    to:   Entry;
    fee:  Z "整数手数料";
  }
}
```

---

## 4. 意味論・所有規則・依存解決

1. **語彙の識別と版**:
   * 各 `schema Name version N` は `(Name, N)` で一意に識別される。同一ワークスペース内で同じ `Name` を重複定義してはならない。
   * `use Other;` は同一ワークスペース内（または `--schema` 指定群）の `Other` を参照する。**`digest` を `.atoms` に書かない。** canonical digest は ArchSig が §5 の正規バイト列から SHA-256 を算出し、`archsig.lock` に自動記録する。
   * 語彙間の `use` グラフは非巡回（DAG）でなければならない。
2. **所有階層（単段所有の維持）**:
   * `entity E owned by parent: R` の `R` は、自身は `owned by` を持たないルート `entity` でなければならない（多段所有禁止）。
   * `arrow A owned by parent: R` の `from`・`to` に指定する `TypeRef` は、`R` に所有される `entity`（または `R` 自身）でなければならない。`arrow` 値の端点フィールド `a.from`・`a.to` は、それぞれ `Owned<T, parent>`（`T == R` のときは `Ref<R>`）型を持つ。
   * 原始の `Path` 型は作らない（操作語は `Law` と統一 IR が `arrow` / `operation` から構成する）。
3. **非空 `meaning` の強制**:
   * すべての `FieldDecl`・`CtorDecl`・`AlignDecl` の説明文字列（`StringLit`）は非空でなければならない。これにより AI エージェントが語彙の意味を取り違える事故を防ぐ。
4. **未使用語彙の許容**:
   * Schema は複数 Law・複数サービスで共有する共通語彙である。特定の Law や ArchMap が Schema の一部フィールドを使わなくてもエラーとせず、参照された語彙の推移閉包のみを計算構成に用いる。

---

## 5. Canonical Digest と `archsig fmt`

* **Canonical Digest 算出規則（完全決定論的直列化）**:
  1. 対象 `schema Name version N` からコメント（`//`, `///`）をすべて除去する。
  2. `use` 宣言を解決済み依存名の昇順に並べ、各依存を `(resolved_name, version, canonical_digest)` の正規ヘッダ行へ展開する（ローカル別名 `as Alias` は参照先 `TypeRef` を完全修飾名へ展開して吸収する）。
  3. トップレベル宣言（`entity`, `arrow`, `data`, `align`）を種別順（`entity` → `arrow` → `data` → `align`）かつ宣言名（`align` は `src -> dst` ペア）の UTF-8 辞書順へ並べ替える。**各 `entity`/`arrow` 内のフィールド順および `data` 内のコンストラクタ順・引数順は意味（位置引数や直積構造）を保つため宣言順をそのまま保持する。**
  4. 上記正規化 AST を `archsig fmt` の正規書式（UTF-8、改行 LF `\n`、最終行末 LF）で直列化したバイト列に対する SHA-256 を `schema` の canonical digest とする。
* **`archsig fmt` 規約**:
  * インデントはスペース 2 個、ブロック開き `{` は同行末尾、末尾セミコロン必須、改行は LF（`\n`）、行末空白なし。
  * 有理数リテラルは既約・正分母表記へ正規化し、`Fp(p)` 値は `0..p-1` の最小非負剰余表記 `r mod p` へ正規化する。
  * ファイル書換え時は作者の意図を保つためトップレベル宣言の並び順は勝手に並べ替えない（Canonical Digest 算出時の内部正規化でのみソートする）。
