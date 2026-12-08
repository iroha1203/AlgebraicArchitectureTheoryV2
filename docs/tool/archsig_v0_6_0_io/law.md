# 統一 Law DSL 仕様（`.law`）

本書は、設計ルール・公開境界・操作・許容変更・対応・段階移行を記述する **統一 Law DSL（`*.law`）** の完全な構文・型規則・意味論を規定する。

旧版に存在した **28 種類の `shigure ...` 専用宣言（`presentation`, `comparison`, `change_spec`, `eval_condition`, `task`, `diagram`, `path`, `transfer`, `family`, `robustness`, `chevalley`, `observations`, `lift`, `artin`, `diagnostics`, `atlas`, `occurrence`, `partial`, `revision`, `multisource`, `repair_obs`, `migration_plan`, `visibility`, `safe_scheme`, `multi_lift`, `open_repair`, `hankel_realization`, `integer_obstruction`）はすべて廃止する。**
すべてのアーキテクチャ記述は本仕様の **7 つの直交プリミティブ** に一本化し、数学ソルバへの変換はコンパイラ層（[computations.md](computations.md)）が自動で担う。

---

## 1. ファイル構造と 7 つの直交プリミティブ

```ebnf
LawFile       ::= LawModule+ ;

LawModule     ::= "law" UpperIdent "using" SchemaRefList "{"
                    LawUse*
                    LawDecl*
                  "}" ;

SchemaRefList ::= UpperIdent ("," UpperIdent)* ;
LawUse        ::= "use" UpperIdent ("as" UpperIdent)? ";" ;

LawDecl       ::= ViewDecl
                | ExposeDecl
                | InvariantDecl
                | OperationDecl
                | ChangeDecl
                | CorrespondenceDecl
                | MigrationDecl ;
```

### 7 プリミティブの責務一覧

| # | プリミティブ | 役割 |
| --- | --- | --- |
| 1 | `view` | 観測データから計算する純粋な派生量（不変量・観測軸・剰余観測式・任意観測費用） |
| 2 | `expose` | モジュール／担当境界で外部へ公開する読取り集合・追加公開候補・観測費用（局所可視性・境界固定・Čech 被覆の定義） |
| 3 | `invariant` | 対象が満たすべき設計ルール（`required` / `optional`、任意ガード `when`、将来要求パラメータ） |
| 4 | `operation` | 対象の状態遷移・操作（前状態 `x.f` から後状態 `x.f'` への写像、ガード有無を型で区別） |
| 5 | `change` | 許される変更範囲・変更パラメータ・追加固定（`fix`）・更新式と個別費用（`allow`）・観測費用（`observe_cost`）・目標条件（`goal` / `invertible`） |
| 6 | `correspondence` | 異なるサービス・言語・担当・版・解像度間の対象／操作／ルールの対応・順方向リフト・操作語検証・対称性 |
| 7 | `migration` | 段階移行のパラメータ対象・一時橋結合（`bridge`）・段階状態（`phase`）・遷移ステップ（`step`）・同時変更幅・橋予算・探索上限 |

---

## 2. 各プリミティブの正式文法（EBNF）と意味

### 2.1 `view`（純粋読取り）

```ebnf
ViewDecl      ::= "view" LowerIdent "(" ParamList? ")" ":" TypeExpr
                  ("observe_cost" NonNegRatLit)? "=" Expr ";" ;
```

* 副作用を持たない純粋関数。自己再帰は左端の `data` 型引数に対する `match` 直接部分項（構造再帰）のみ許可し、停止性を保証する。
* `observe_cost` を付与すると、`change` 宣言がない `plan-obs` や `triage` でも当該派生量（`rem(a * x + b * y, m)` のような整数剰余観測を含む）の観測費用として利用できる。

### 2.2 `expose`（局所公開境界・追加公開候補・観測費用）

```ebnf
ExposeDecl    ::= "expose" LowerIdent "(" ParamList? ")" ("when" Expr)? "{"
                    ExposeClause+
                  "}" ;

ExposeClause  ::= "reads" ExprList ";"
                | "optional_reads" Expr ("cost" NonNegRatLit)? ";"
                | "observe_cost" Expr "=" NonNegRatLit ";" ;

ExprList      ::= Expr ("," Expr)* ;
```

* `reads`: 担当・モジュール・パッチ境界で外部から現在観測可能な値を宣言する（1 件以上必須）。合計 `s.a + s.b` だけを公開しているとき、各成分 `s.a`, `s.b` は独立公開とみなさない。
* `optional_reads`: 境界公開が不足している場合に検討できる追加公開候補と公開費用を宣言する（`compose --visibility` が包含極小・費用最小の追加公開セットを算出するための入力）。
* `observe_cost`: 当該境界内のフィールドまたは派生式（整数剰余式 `rem(...)` を含む）の確認費用を宣言する（`triage`・`plan-obs`・`solve --optimize` で共通参照され、未指定項目の既定コストは一律 `1` とする）。
* 同一 Law モジュール内の複数 `expose` 宣言は局所被覆（Čech nerve のパッチ群）を誘導する。`expose` 宣言がないモジュールでは、各 `invariant` の支持フィールド集合から標準局所被覆を自動生成する。

### 2.3 `invariant`（設計ルール・不変条件）

```ebnf
InvariantDecl ::= "invariant" ("required" | "optional") LowerIdent
                  "(" ParamList? ")" ("when" Expr)? "{"
                    Expr
                  "}" ;
```

* `required`: 必ず守るべき仕様・設計規約（`verify` の適合性および `solve` の常時保存制約の対象）。
* `optional`: 仮説・推奨条件・将来要求候補（`verify --target` や `solve --future-req` で明示指定して扱う）。
* `when`: 適用前提（`Bool` 型）。省略時は `true`。前提が偽の対象は `not_applicable` とし、成立件数にも反証件数にも混ぜない。前提が未観測値に依存する場合は本体 `Expr` の値に関わらず（本体が `true` でも）`established` へ短絡せず、必ずガードの未観測スロットを伴う `undetermined` とする。
* **将来要求パラメータ**: `solve --future-req <Law.Inv>` に渡す `invariant` でエンティティ引数に加えてスカラー引数（例: `tax_rate: Q`）を宣言すると、それらスカラー引数が将来要求パラメータ $t$（`req_vars`）として自動認識される。

### 2.4 `operation`（状態遷移・操作）

```ebnf
OperationDecl ::= "operation" LowerIdent "(" ParamList? ")" ("when" Expr)? "{"
                    PostAssign+
                  "}" ;

PostAssign    ::= LowerIdent "." FieldKey "'" "=" Expr ";" ;
```

* エンティティ引数に対し、操作実行後のフィールド値 `target.field'` を定める。記載のないフィールドは不変（`target.f' = target.f`）として扱う。
* **多 sort（複数エンティティ間）線形操作**: 複数のエンティティを引数に取る線形更新、あるいは `arrow` 型の始点・終点に対応する操作は、統一 IR で多 sort 線形操作系として識別され、`plan-obs --from-trace`（Hankel 最小線形実現復元・比較）へ接続される。
* **ガード有無と有限制御の自動分類**:
  * `when` を持たず全更新式がスカラー多項式である `operation` 族は **無ガード全域多項式操作** と分類され、`verify --all-words` で全語不変な最大安全状態集合・安定語長 $m_0$（`safe_scheme`）を厳密計算できる。操作に追加スカラー引数（例: `delta: Q`）がある場合は記号的入力変数として全称扱いする（`--param-val` で定数固定も可）。
  * `when` ガードおよび状態遷移条件・分岐条件が有限離散型（`Unit`、`Bool`、非再帰有限 `data` 型、`Option<有限型>`、それらのタプル）のみで閉じ、数値型（`Z` / `Q` / `Fp(p)`）の更新・不変条件等式が多項式である `operation` 族は **有限制御区分多項式操作系** として自動分類され、専用構文なしに `verify --all-words` 単体で各制御位置上の引き戻し昇鎖・安定語長 $m_0$・閉包恒等式・最短反例語を決定できる。
  * `when` ガードや制御分岐が数値変数・無限型・数値不等式比較（例: `x > 0`, `d >= 1`）に依存する `operation` は **数値ガード条件付き遷移** と分類され、第24章 命題24.7 に基づき `guarded_operation_requires_model_check` と `tla export` を案内する（多項式閉包へ無理に押し込めない）。

### 2.5 `change`（許容変更・修復仕様・観測コスト・目標）

```ebnf
ChangeDecl    ::= "change" LowerIdent "(" ParamList? ")"
                  ("when" Expr)? ("cost" NonNegRatLit)? "{"
                    ChangeClause*
                  "}" ;

ChangeClause  ::= "fix" FixTarget ";"
                | "allow" LowerIdent "." FieldKey "=" Expr ("cost" NonNegRatLit)? ";"
                | "observe_cost" Expr "=" NonNegRatLit ";"
                | "goal" Expr ";"
                | "invertible" Expr ";" ;

FixTarget     ::= DeclRef | LowerIdent "." FieldKey ;
```

* **厳密な意味論**:
  1. **探索パラメータ**: エンティティ引数以外のパラメータが「探索・調整可能な変更パラメータ」になる。
  2. **全 `required invariant` の常時保存と `fix` の役割**: 実行対象モジュール（および `use` 先）の **すべての `required invariant` は、`fix` の記載有無に関わらず常時保存制約として強制される**。`fix` は追加で固定したい `optional invariant`・`view`・特定フィールド（例: `fix inv.subtotal;`）を明示ピン留めするために用いる。`fix` で固定したフィールドを `allow` で書き換える指定は静的エラー（exit `65`）とする。
  3. **ガード付き `required invariant`（`when g`）の扱い**: ガード `g` が非変更（固定）フィールドのみに依存する場合、コンパイラは対象スナップショット上で `g` を定数畳み込みし、`false` なら `not_applicable` として除外、`true` なら本体を無条件保存制約へ組み込み、`missing` 依存なら `undetermined`（`unobserved_dependency`）を返す。`g` が変更可能フィールド（`allow` 対象）に依存する場合は、有限域バックエンドでは場合分け展開し、無ガード多項式を要する代数バックエンドでは `undetermined`（`applicability_condition_not_met`）を返す。
  4. **`allow` の変更範囲と個別コスト**: `allow` で更新できるのは値フィールドのみとし（`owner`・参照トポロジ・`Map` 構造の再配線は `correspondence` / `migration` 側で扱う）、右辺の `x.f` は変更前値を表す。各 `allow` に任意の個別変更コスト `cost NonNegRatLit` を付与でき、変更範囲コストは実際に変更されたフィールド集合の費用和（個別コスト未指定時は `ChangeDecl` の既定 `cost`、それも未指定時は `1`）で計算される。**最小変更範囲（`scopes`）** は、変更前値と変更後値が異なるフィールド集合 `{ x.f | x.f' != x.f }` の包含関係で定義する。
  5. **`goal`（目的評価条件）における前後状態**: `goal Expr;` は `Bool` 型式であり、変更後状態に対する追加達成条件を表す。`goal` 内では `x.f'` が変更後値、`x.f` が変更前値を表す（`operation` と同一のプライム記法）。変更後値のみを書く場合は `inv.discount' == 0` のように明示する。
  6. **`invertible`（環単元条件 $D(g)$）**: `invertible Expr;` は `Bool` 式ではなく **数値環（`Q` / `Z` / `Fp(p)`）の式 $g$**（変更前 `x.f`・変更後 `x.f'`・探索パラメータを含む）を取り、環の可逆元条件 $\exists u,\ u \cdot g = 1$（`Z` 上では $g = \pm 1$、体 `Q`/`Fp(p)` 上では $g \neq 0$）を課す。
  7. **`observe_cost`**: フィールド参照 `inv.discount_cap` だけでなく、線形結合や整数剰余式 `rem(2 * x.a + x.b, 4)`・`view` 呼出しにも観測費用を設定でき、`plan-obs`（最小費用観測・適応的決定木）および `solve --optimize`（変更範囲×観測費用のパレート前線・整数十分性）の入力となる。

### 2.6 `correspondence`（対象・サービス・版・解像度の対応・状態リフト・対称性）

```ebnf
CorrespondenceDecl ::= "correspondence" LowerIdent
                       "(" ParamList "->" ParamList ")" "{"
                         CorrClause*
                       "}" ;

CorrClause    ::= "map" Expr "->" Expr ";"
                | "lift" LowerIdent "." FieldKey "=" Expr ";"
                | "domain" Expr ";"
                | "preserve" DeclRef ";"
                | "translate" LowerIdent "->" "[" LowerIdentList? "]" ";"
                | "check_word" LowerIdent "(" ParamList? ")" "[" WordStepList "]" ";"
                | "lift_word" LowerIdent "(" ParamList? ")" "[" WordStepList "]"
                  ("max_length" PosIntLit)? ";"
                | "symmetry" LowerIdent "{" SymRule+ "}"
                | "transition" LowerIdent ";"
                | "allow_symmetry" "[" LowerIdentList? "]" ";" ;

LowerIdentList ::= LowerIdent ("," LowerIdent)* ;
WordStepList   ::= WordStep ("," WordStep)* ;
WordStep       ::= LowerIdent ("(" ExprList? ")")? ;
SymRule        ::= SymAtom "->" SymAtom ";" ;
SymAtom        ::= LowerIdent | UpperIdent ;
```

* 異なるサービス（多言語マイクロサービス）、異なる版（`v1 -> v2`）、異なる担当モデル（分担統合）、異なる解像度（粗／細読み比較）の間の対応を統一的に宣言する。
* `map`: 両側の共有状態・比較射（意味比較・粗細射影・担当統合の結合キー）。
* `lift`: 旧側対象から新側対象への順方向状態リフト $m: D_{\text{old}} \to X_{\text{new}}$（新側に追加されたフィールドの初期構成式を旧側引数上の式で与える。`transfer` の多段状態移送で `map` と相補的に機能する）。
* `domain`: 状態リフトの開始定義域 $D_j \hookrightarrow X_j$ を定める `Bool` 条件（旧側引数上で記述）。
* `preserve`: 保存すべき `invariant` または `view`。
* `translate`: 操作語の翻訳 $\tau$（空列 `[]` による忘却・圧縮も明示できる）。
* `check_word` / `lift_word`: 移送後の共通定義域上で保存を検算する新側操作語 $w$（`check_word`）および旧側操作語 $v$ を移送先へ持ち上げる探索対象（`lift_word`、探索長上限は `max_length` または CLI `--max-steps`）。
* `symmetry` / `transition` / `allow_symmetry`: 有限の置換生成元（有限 `data` コンストラクタまたは名前付き役割の置換）と、パッチ重なり上の遷移元 $g_{ij}$・許容ゲージ補正部分集合。3 パッチ以上の重なり統合時にコンパイラが生成元の閉包として有限対称群 $G$・乗積表・3 重重なりコサイクルを自動構成する。

### 2.7 `migration`（段階移行仕様）

```ebnf
MigrationDecl   ::= "migration" LowerIdent "(" ParamList? ")" "{"
                      MigrationClause*
                    "}" ;

MigrationClause ::= "max_concurrent_changes" PosIntLit ";"
                  | "max_temporary_bridges" NonNegIntLit ";"
                  | "max_steps" PosIntLit ";"
                  | "bridge" LowerIdent "between" LowerIdent "and" LowerIdent ";"
                  | "phase" LowerIdent ("resource" NonNegIntLit)? ("when" Expr)? ";"
                  | "step" LowerIdent
                    ("from" LowerIdent "to" LowerIdent)?
                    ("via" DeclRef)?
                    "changes" "[" FieldRefList? "]"
                    ("cost" NonNegRatLit)?
                    ("width" PosIntLit)?
                    ("after" LowerIdentList)? ";" ;

FieldRefList    ::= FieldRef ("," FieldRef)* ;
FieldRef        ::= LowerIdent "." FieldKey ;
```

* **対象束縛**: `migration name(ParamList)` のパラメータが `changes [...]` や `phase ... when Expr` 内のエンティティ識別子を型付きで束縛する。
* **`bridge <id> between <a> and <b>;`**: 2 つの移行単位（ステップ名またはフェーズ名）間の無向インターフェース結合を宣言する。片方だけ移行済みの期間に一時接続（アダプタ／橋）を 1 本消費することを表し、先行順序 `after`（有向 DAG）とは厳密に分離される。
* **`phase <id> (resource N)? (when Expr)?;` と `step ... from p1 to p2 ...`**: 段階移行の中間フェーズ（非負整数資源 `resource`・フェーズ条件 `when`）とフェーズ間の有向遷移（可逆遷移・反復・零費用閉路を含む多重グラフを許容、各ステップの同時変更幅 `width`・費用 `cost`）を宣言する。開始・目標フェーズは既定で先頭・末尾の `phase`（CLI `--from-phase` / `--to-phase` で上書き可）。
* `compose --migrate` がこの宣言と（1 段または多段の）`correspondence` から、同時変更幅・最小橋集合（`named_bridges`）、状態グラフ最短遷移・零費用閉路（`state_graph`）、自動木分解 min-plus DP と最適経路 groupoid（`tree_groupoid`）、明示長段階経路（`path`）、有効状態の多段移送（`transfer`）を一貫計算する。

---

## 3. 純粋式（`Expr`）・パターン（`Pattern`）・組み込み演算

```ebnf
Expr          ::= LetExpr | IfExpr | MatchExpr | QuantExpr | ImpliesExpr ;

LetExpr       ::= "let" LowerIdent "=" Expr "in" Expr ;
IfExpr        ::= "if" Expr "then" Expr "else" Expr ;
MatchExpr     ::= "match" Expr "{" MatchArm+ "}" ;
MatchArm      ::= Pattern "=>" Expr ";" ;

Pattern       ::= "_"
                | "unit" | "true" | "false" | StringLit
                | SignedIntLit | SignedRatLit | FpLit
                | "none"
                | "some" "(" Pattern ")"
                | "(" Pattern ("," Pattern)+ ")"
                | CtorRef ("(" PatternList? ")")?
                | LowerIdent ;
PatternList   ::= Pattern ("," Pattern)* ;

QuantExpr     ::= ("forall" | "exists") LowerIdent
                  ( ("in" Expr) | (":" TypeExpr) ) "." Expr ;

(* 二項演算の優先度: 弱 → 強 *)
ImpliesExpr   ::= OrExpr ("implies" ImpliesExpr)? ;              (* 右結合 *)
OrExpr        ::= AndExpr ("or" AndExpr)* ;
AndExpr       ::= CmpExpr ("and" CmpExpr)* ;
CmpExpr       ::= AddExpr (CmpOp AddExpr)? ;                     (* 連鎖禁止 *)
CmpOp         ::= "==" | "!=" | "<" | "<=" | ">" | ">=" | "in" ;
AddExpr       ::= MulExpr (("+" | "-") MulExpr)* ;
MulExpr       ::= PowExpr ("*" PowExpr)* ;
PowExpr       ::= UnaryExpr ("^" NonNegIntLit)? ;                (* 非負整数冪 *)
UnaryExpr     ::= ("not" | "-") UnaryExpr | PostfixExpr ;

PostfixExpr   ::= AtomExpr ( "." FieldKey "'"?
                           | "." NonNegIntLit
                           | "(" ExprList? ")"
                           | "[" Expr "]" )* ;

AtomExpr      ::= "unit" | "true" | "false" | StringLit
                | NonNegIntLit | RatLit | ExprFpLit
                | "none" | "some" "(" Expr ")"
                | LowerIdent
                | CtorRef
                | QualDeclRef
                | "(" Expr ":" TypeExpr ")"                      (* 明示型注釈 *)
                | "(" Expr ("," Expr)* ")"                       (* 括弧またはタプル *)
                | "[" ExprList? "]"
                | "[" Expr "|" LowerIdent "in" Expr ("where" Expr)? "]"
                | "{" ExprList? "}"
                | "{" Expr "|" LowerIdent "in" Expr ("where" Expr)? "}"
                | "owned" "<" TypeRef ">" "(" Expr ")"
                | "count" "(" Expr ")"
                | "sum" "(" Expr ")"
                | "rem" "(" Expr "," PosIntLit ")" ;

ExprFpLit     ::= NonNegIntLit "mod" PosIntLit ;
```

### 3.1 組み込み型ごとの許容演算・型規則

| 型 | 許容される演算・構文 | 返り値型・規則 |
| --- | --- | --- |
| `Z` | `+`, `-`, `*`, `^`, 単項 `-`, `==`, `!=`, `<`, `<=`, `>`, `>=`, `rem(e, m)` | `rem(e, m)` は正整数 `m` に対する最小非負剰余 `0..m-1 : Z` を返す |
| `Q` | `+`, `-`, `*`, `^`, 単項 `-`, `==`, `!=`, `<`, `<=`, `>`, `>=` | 整定数リテラルは `Q` 文脈で `n/1 : Q` として型付け。一般変数除算 `/` は禁止 |
| `Fp(p)` | `+`, `-`, `*`, `^`, 単項 `-`, `==`, `!=` | 同一素数 `p` どうしのみ演算可。順序比較 `<` 等は型エラー |
| `Bool` | `not`, `and`, `or`, `implies`, `==`, `!=`, `if ... then ... else ...` | 欠測時は強 Kleene 三値論理で評価 |
| `Option<T>` | `none`, `some(e)`, `==`, `!=`, `match` | 型推論不能な `none` は `(none : Option<T>)` で注釈する |
| `Set<T>` | `{ ... }`, 内包表記, `x in s`, `count(s) : Z`, `sum(s) : T`, `==`, `!=` | `sum(s)` は `T` が `Z` / `Q` / `Fp(p)` のときのみ可（空集合の `sum` は型 `T` の加法単位元 `0`）。空リテラルは `({} : Set<T>)` で注釈可 |
| `List<T>` | `[ ... ]`, 内包表記, `x in xs`, `xs[i]`, `count(xs) : Z`, `sum(xs) : T`, `==`, `!=` | `xs[i]` の `i` は `Z`（範囲外は静的または実行時 `undetermined`）。空リテラルは `([] : List<T>)` で注釈可 |
| `Map<K, V>` | `m[k] : V`, `k in m : Bool`, `==`, `!=` | 全域単一値対応。`extends` で新規エンティティ追加後に未更新のキー `m[k]` は `missing`（`unobserved_dependency`） |
| `entity` / `arrow` / `Ref` / `Owned` | `x.field`, `a.from`, `a.to`, `owned<E>(r)`, `==`, `!=` | `.from`/`.to` は `arrow` 専用。`owned<E>(r)` はルート `r: R` が所有する `E` 全個体の `Set<Owned<E, r>>` を返す。後状態 `x.f'` は `change` の `goal`・`invertible` 内のみ許可 |
| タプル `(T0, T1, ...)` | `t.0`, `t.1`, `==`, `!=`, `match` | 0-based インデックス射影（範囲外は型エラー） |

### 3.2 構文・パターン検査規則
* **等号の統一**: 比較等号は常に `==`（代入・束縛・定義の `=` と厳密に分離）。
* **`match` 網羅性**: `match` は `data`・`Option`・`Bool` に対して網羅的でなければならず（不足時は exit `65`）、到達不能腕・同一パターン内の変数重複・外側変数の shadowing を禁止する。
* **割り算 `/` の禁止**: 変数除算 `/` を持たず、有理数リテラル `a/b`（`RatLit`）のみを許すことで多項式・アフィン環の閉性を保つ。

---

## 4. 静的検査・純粋性・禁止事項

1. **観測値の直書き禁止**: Law 内に `@snapshot/subject` 参照やファイルパス・SHA-256 を記述してはならない（対象選択は CLI 実行時に `--snapshot` / `--bind` で与える）。
2. **スコープと非巡回性**: `law` モジュール間の `use` グラフは非巡回でなければならず、同一スコープ内での変数 shadowing を禁止する。
3. **係数域の混在禁止と整定数の有理数文脈型付け**: 変数・式どうしの `Z`・`Q`・`Fp(p)` 間の暗黙の型昇格は行わない（型が異なる数値変数の比較・算術は型検査エラー、exit `65`）。ただし整定数リテラル（`0`, `1000`, `-5` 等）は期待型が `Q` の文脈で厳密有理数 `n/1 : Q` として型付けする。
4. **結論注入の禁止**: Law 内で `fix` 済みフィールドや `required invariant` の保存義務を無効化する指定、および計算結果ハンドルを埋め込む構文を禁止する（`.atoms` / `.archmap` の識別子検査は [definitions.md §1.5](definitions.md#15-結論注入禁止識別子schema--observation決定論的規則) を参照）。
5. **非対応式の扱い**: 構文・型が正当だが現行バックエンドの決定可能範囲を超える式（例: `Z` 上の非線形多項式に対する整数点存在、`Z` の不等式修復等）は、静的検査エラー（exit `65`）にはせず、計算時に理由付き `undetermined`（exit `2`）を返す。
