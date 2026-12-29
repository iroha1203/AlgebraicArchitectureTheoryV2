# Observation DSL（`.archmap`）・Workspace・Lock 仕様

本書は、ワークスペース宣言（`archsig.workspace`）、観測データ DSL（`*.archmap`）、および自動生成ロックファイル（`archsig.lock`）の完全な構文・意味・鮮度検証規約を規定する。

旧版の JSON 形式（`archsig.archmap/2`・`archsig.project/1`）および SHA-256 / UTF-8 バイト範囲の手書き要件は完全に廃止する。

---

## 1. ワークスペース宣言（`archsig.workspace`）

ワークスペースのルートに置く単一設定ファイルである。暗黙のファイル探索を避けるため、読み込む入力ファイルは明示列挙する（`archsig init` / `archsig record` が安全に生成・更新する）。

```ebnf
WorkspaceFile ::= "workspace" UpperIdent "{"
                    "root" StringLit ";"
                    ("schemas" "[" PathList? "]" ";")?
                    ("laws"    "[" PathList? "]" ";")?
                    ("maps"    "[" PathList? "]" ";")?
                    ("default_snapshot" LowerIdent ";")?
                    LimitDecl*
                  "}" ;

PathList      ::= StringLit ("," StringLit)* ","? ;
LimitDecl     ::= "limit" LowerIdent "=" PosIntLit ";" ;
```

### 具体例

```archsig
workspace BillingAudit {
  root ".";
  schemas ["schemas/billing.atoms"];
  laws    ["laws/billing.law"];
  maps    ["maps/billing.archmap"];
  default_snapshot v2;
  limit max_buchberger_pairs = 4096;
  limit max_safe_scheme_word_length = 16;
}
```

* `root` はソースコードリポジトリの相対または絶対パス。すべての `.archmap` 内のソースアンカー `@ "rel/path:L1-L2"` は `root` 基準で解決される。
* `default_snapshot`（任意）は、コマンド実行時に `--snapshot` を省略したときの既定スナップショット ID を定める。省略時は `extends` DAG に唯一の極大（子を持たない）スナップショットがあればそれを選択し、極大スナップショットが複数存在する分岐 DAG では曖昧実行を防ぎ `ambiguous_default_snapshot`（exit `64`）を返す。
* `archsig.workspace` を置かずに単発実行する場合も、CLI フラグ `--root` / `--schema` / `--law` / `--map` で同等の入力を渡せる。

---

## 2. Observation DSL（`*.archmap`）の正式文法（EBNF）

`.archmap` は **原始事実（`subject`）・未確認競合候補（`candidate`）・複数解釈分岐（`interpretation`）・操作入出力トレース（`trace`）** の 4 種のみを記述する。判定結論・違反フラグ・cover・行列・障害類・確認費用ポリシーは構文上記述できない。

```ebnf
ArchMapFile   ::= "archmap" UpperIdent "using" SchemaRefList "{"
                    ArchMapItem*
                  "}" ;

SchemaRefList ::= UpperIdent ("," UpperIdent)* ;

ArchMapItem   ::= OriginDecl
                | SnapshotDecl
                | InterpretationDecl
                | TraceDecl ;

(* 由来宣言: 事実の区分 mode × 取得手段 kind × 行範囲アンカー *)
OriginDecl    ::= "origin" LowerIdent OriginMode "via" OriginKind
                  SourceAnchor? ("note" StringLit)? ";" ;

OriginMode    ::= "observed" | "proposed" | "specification" ;
OriginKind    ::= "static_analysis"
                | "runtime_observation"
                | "llm_candidate"
                | "human_adopted" ;

SourceAnchor  ::= "@" StringLit ;           (* "rel/path", "rel/path:L", "rel/path:L1-L2" *)

(* スナップショット: 確定事実と競合候補 *)
SnapshotDecl  ::= "snapshot" LowerIdent ("extends" LowerIdent)? "by" LowerIdent "{"
                    SnapshotItem*
                  "}" ;

SnapshotItem  ::= SubjectDecl
                | UpdateDecl
                | RemoveDecl
                | CompleteDecl
                | CandidateDecl ;

CompleteDecl  ::= "complete" TypeRef ("where" FieldKey "==" LowerIdent)?
                  "by" LowerIdent SourceAnchor? ";" ;

SubjectDecl   ::= "subject" LowerIdent ":" TypeRef
                  ("owned" "by" LowerIdent)?
                  ("by" LowerIdent)? SourceAnchor? "{"
                    FieldAssign*
                  "}" ;

UpdateDecl    ::= "update" LowerIdent ("by" LowerIdent)? SourceAnchor? "{"
                    FieldAssign*
                  "}" ;

RemoveDecl    ::= "remove" "subject" LowerIdent ";"
                | "remove" LowerIdent "." FieldKey ";"
                | "remove" "complete" TypeRef ("where" FieldKey "==" LowerIdent)? ";"
                | "remove" "candidate" LowerIdent "." FieldKey ("by" LowerIdent)? ";"
                | "remove" "candidate" "alias" LowerIdent "==" LowerIdent ("by" LowerIdent)? ";" ;

FieldAssign   ::= FieldKey "=" ValueExpr ("by" LowerIdent)? SourceAnchor? ";" ;

CandidateDecl ::= "candidate" LowerIdent "." FieldKey "=" ValueExpr "by" LowerIdent SourceAnchor? ";"
                | "candidate" "alias" LowerIdent "==" LowerIdent "by" LowerIdent SourceAnchor? ";" ;

(* 複数解釈分岐: 離散分岐および多項式パラメータ制約付き分岐族 *)
InterpretationDecl ::= "interpretation" LowerIdent "on" LowerIdent "{"
                         BranchDecl+
                       "}" ;

BranchDecl    ::= "branch" LowerIdent ("(" ParamList ")")? ("where" ValueFnBody)?
                  "by" LowerIdent SourceAnchor? "{"
                    BranchAssign*
                  "}" ;

BranchAssign  ::= LowerIdent "." FieldKey "=" BranchVal SourceAnchor? ";" ;
BranchVal     ::= ValueExpr | ValueFnBody ; (* パラメータ付き分岐では branch 引数上の多項式・純粋式を許可 *)

(* 操作入出力トレース: ブラックボックス対象の有限入出力観測（最小実現復元用） *)
TraceDecl     ::= "trace" LowerIdent "on" TypeRefList ("subject" LowerIdent)?
                  "observing" TypeExpr "by" LowerIdent SourceAnchor? "{"
                    TraceEntry+
                  "}" ;

TypeRefList   ::= TypeRef ("," TypeRef)* ;
TraceEntry    ::= "[" TraceStepList? "]" "=>" ValueExpr ";" ;
TraceStepList ::= TraceStep ("," TraceStep)* ;
TraceStep     ::= LowerIdent ("(" ValueList? ")")? ;
```

### 2.1 値式（`ValueExpr`）と Schema 閉包純粋式（`ValueFnBody`）

```ebnf
ValueExpr     ::= "missing"
                | "unit"
                | "true" | "false"
                | StringLit
                | SignedIntLit
                | SignedRatLit
                | FpLit
                | SnapRef
                | LowerIdent                        (* 同一 snapshot 内の subject ID または branch パラメータ *)
                | "none"
                | "some" "(" ValueExpr ")"
                | "(" ValueExpr ":" TypeExpr ")"    (* 明示型注釈 *)
                | "(" ValueExpr ("," ValueExpr)+ ")"
                | "[" ValueList? "]"                (* List *)
                | "{" ValueList? "}"                (* Set *)
                | "map" "{" MapEntryList? "}"       (* Map *)
                | CtorRef ("(" ValueList? ")")?     (* Data コンストラクタ *)
                | "fn" "(" ParamList? ")" "=>" ValueFnBody ;

ValueList     ::= ValueExpr ("," ValueExpr)* ","? ;
MapEntryList  ::= ValueExpr "=>" ValueExpr ("," ValueExpr "=>" ValueExpr)* ","? ;
```

* **`ValueFnBody`（Schema 閉包純粋式）**: `fn (...) => ...` の本体および `branch ... where ...` のパラメータ制約に許される純粋式は、[law.md §3](law.md#3-純粋式exprパターンpattern組み込み演算) と同一の式構文（`Expr`）を用いるが、**参照できる識別子はその `fn` / `branch` の引数・Schema の `data` コンストラクタ・組み込み演算のみに限定する**。`.law` の `view` / `invariant` / `operation` 等を参照することは構文・静的検査で禁止する（`.archmap` が `.law` へ逆依存せず三層分離を厳守するため）。
* **`arrow` の端点代入**: `FieldKey` における `from` / `to` は、`arrow` 型 `subject` の始点・終点参照の指定に限り許可する（通常の `entity` では構文・型エラー、exit `65`）。`arrow` 型 `subject` の例:
  ```archsig
  subject tr1: Transfer owned by acc1 {
    from = e1;
    to   = e2;
    fee  = 10;
  }
  ```
* **開領域の全称網羅記録（`complete` 宣言）**: `invariant` で `forall x: E` のような型全体全称を記述した場合、スナップショット側の観測網羅を示す `complete E by <origin> @ "...";` または `complete E where <Field> == <subject> by <origin> @ "...";` を記録できる。この宣言が欠落すると `verify` は過大一般化せず `undetermined`（`unobserved_dependency`）を返し、`complete` に付与されたアンカーも `archsig.lock` の鮮度管理対象に含まれる。なお `complete` はスナップショット項目内の文脈キーワードであり、`FieldKey` や `subject` 名等と衝突しない。

---

## 3. 意味論・由来 3 分離・未観測の厳格区別

### 3.1 事実の区分（`mode`）と取得手段（`kind`）の規則
1. **`observed` のソースコード限定と事実単位アンカー継承**:
   * `origin ... observed via ...` は対象リポジトリ `root` 配下の **実装コード** を指す `@ "rel/path..."` アンカーを必須とする（テストコードや一時実行ログを `observed` へ混ぜない）。
   * アンカー `@ "rel/path..."` は `origin` 側の既定アンカーに加えて、個々の `subject` / `update` / `FieldAssign` / `candidate` / `branch` / `BranchAssign` / `trace` に直接付与でき、`事実側 > コンテナ側 > origin 側` の優先順で解決・逆写像される。同一 `(mode, kind)` を共有する複数の事実を 1 つの `origin` へまとめ、各事実ごとに異なる行範囲を付与できる（すべての参照事実が有効なアンカーを持つ場合、`origin` 側のアンカーは省略可。ただし `origin` が未使用のままアンカーも無い場合は `observed_requires_anchor` で拒否する）。
   * 実行時観測トレース（`via runtime_observation`）や未確認仮説・仕様記述は `proposed` または `specification` 区分で記録する。`proposed` / `specification` では `origin` 側にも事実側にもアンカーが無い場合に非空の `note "..."` を必須とし、固定フィクスチャファイルを参照する場合のみ `@ "rel/path..."` を併記できる。
2. **`snapshot` の `mode` と継承方向（結論・仮説の逆流防止）**:
   * `observed` スナップショットは `observed` スナップショットのみを `extends` でき、内部の確定事実（`subject` / `update` / `FieldAssign`）はすべて `observed` の `origin` を参照しなければならない（`observed` スナップショットへ `proposed` / `specification` の確定事実を混入すると exit `65`）。
   * `proposed` スナップショットは `observed` または `proposed` スナップショットを `extends` できる（例: TLA+ 反例還流 `tla_cand_a extends cand_a` や仮説検証）。継承された元の確定事実は元の `observed` 由来を保持し、新規・更新事実は `proposed` 由来を持つ。スナップショット全体の区分は `proposed` となる。
   * `specification` スナップショットは `specification` スナップショットのみを `extends` できる。
3. **`candidate` の越境許可とコスト分離**:
   * `candidate`（値候補および `candidate alias` 別名候補）は `observed` スナップショット内でも `proposed` / `specification` の `origin` を参照できる。
   * 同一 `(subject, field)` に対して異なる `origin` の候補を複数併存でき、同一 `(subject, field, origin)`（または同一 `(alias pair, origin)`）の重複のみ `duplicate_candidate` エラー（exit `65`）とする。
   * 候補の確認コストは観測事実ではなくトリアージ方針であるため `.archmap` には書かず、Law 側の `observe_cost`（未指定時は全候補一様の既定コスト `1`）で与える。
4. **取得手段 `kind` の必須化**:
   * すべての `origin` で `via <OriginKind>` を必須とする。ツール未実行でコードを読んだ事実は必ず `via llm_candidate` とし、実ツール実行なしに `via static_analysis`、人間承認なしに `via human_adopted` を付与しない（同梱 SKILL 規律）。

### 3.2 未観測・不在・空・零の厳格な 4 分離

| 記述 | 意味 | 扱い |
| --- | --- | --- |
| フィールド省略 または `f = missing;` | **未観測（不明）** | `missing slot` として追跡。評価に必要な場合は `undetermined`（`unobserved_dependency`）を返す |
| `f = none;`（`Option<T>` 型） | **観測済みの不在** | 確定した値 `Option::None` |
| `f = [];` / `{}` / `0` / `false` | **観測済みの空・零・偽** | 確定した値。未観測とは絶対に同一視しない |
| 同一座標に矛盾する 2 つの `candidate` | **複数情報源の競合** | 黙って上書きせず保持し、`archsig triage` の入力とする |

### 3.3 複数 `.archmap` と差分スナップショット（`extends`）の規則
* **スナップショット ID のワークスペース内一意性**: 複数 `.archmap` ファイルを読み込む場合でも、`snapshot` ID はワークスペース全体で一意でなければならない（重複定義は `duplicate_snapshot` エラー、exit `65`）。別ファイルで定義された `snapshot` を `extends` することは許可する。
* **継承と差分適用**: `snapshot v2 extends v1` は `v1` の全 `subject`・フィールド値・未解消 `candidate` を継承し、`subject`（追加）・`update`（上書き）・`remove`（削除／フィールドを未観測へ戻す／候補の明示却下）・`candidate`（追加）を適用する。
* **確定更新による継承 `candidate` の自動解消**: `v2` で `update s { f = val; }` によりフィールド `(s, f)` の確定値が記録された場合、`v1` から継承された `(s, f)` に対する `candidate` 群は **解決済みとして `v2` の未確認候補集合から自動除外** される（`v2` 自身が明示的に新しく追加した `candidate` は保持する）。確定値を置かずに候補だけを却下したい場合は `remove candidate s.f (by origin)?;` を用いる。
* **全域 `Map<Ref<E>, V>` への新規 `subject` 追加**: `v2 extends v1` で型 `E` の新規 `subject` `e_new` が追加された場合、`v1` から継承された `Map<Ref<E>, V>` 型フィールドにおいて `e_new` に対するエントリが `v2` で更新されていなければ、当該キー参照 `m[e_new]` は既定値補完せず **未観測（`missing`）** として扱う。
* **自スナップショット参照の移送と非巡回性**: `v1` から継承された自スナップショット向け参照（`@v1/s`）は `v2` 側へ自動移送される（`update` で明示指定された別スナップショット参照は移送しない）。`extends` グラフは非巡回（DAG）でなければならない。

### 3.4 解釈分岐（`interpretation`）と操作トレース（`trace`）
* **`interpretation`**: 観測と整合する複数解釈を 1 点へ恣意的に潰さず `branch` として保持する。離散分岐（パラメータなし）と多項式制約付きパラメータ分岐族（`branch name(p: Q, ...) where <poly_cond> by ... { ... }`）の双方を表現でき、後者は代数閉包上の 4 領域分類（`chevalley`）の原始入力となる。空分岐は禁止。
* **`trace`**: 対象エンティティ（多 sort 時は `on A, B`）の操作列と、型付き観測出力（`observing TypeExpr`）の有限表を記録する。`TraceEntry` 右辺は `observing` の型（整定数の `Q` 文脈型付けを含む）に対して `.archmap` 単独で即時型検査され、各 `TraceStep` の操作名と引数リストは統一 IR 構築時に `.law` の `operation`（または `.atoms` の `arrow`）シグネチャと厳密照合される。`plan-obs --from-trace` における最小線形実現復元（Hankel）の原始入力であり、行列の直接入力を不要にする。

---

## 4. 自動生成ロックファイル（`archsig.lock`）と鮮度保証

作者は SHA-256 や UTF-8 バイトオフセットを一切記述しない。代わりに ArchSig が `archsig.lock` を自動管理し、暗号学的な再現性と 1 バイト単位の鮮度検知を保証する。

### 4.1 `archsig.lock` の書式と `byte_span` バイト境界の厳密定義

```archsig
// AUTO-GENERATED BY archsig lock (archsig/0.6.0). DO NOT EDIT.
lock version 1 {
  schema Billing version 1 digest "sha256:4a91...";

  source "services/billing/invoice.rs" {
    digest "sha256:9f3c...";
    bytes  2841;
    anchor "18-45" byte_span 512..1390 excerpt_digest "sha256:71de...";
  }

  source "services/billing/wrapper.rs" {
    digest "sha256:c012...";
    bytes  1420;
    anchor "10-28" byte_span 210..884 excerpt_digest "sha256:ab44...";
  }
}
```

* **`byte_span start..end` の厳密定義**:
  * UTF-8 ファイル全体に対する 0-based 半開バイト区間 `[start, end)` とする。
  * 行区切りは `\n`（LF）基準の 1-based 行番号とし、CRLF（`\r\n`）の `\r` を含むファイル内部バイトはそのまま保持する。
  * 行範囲 `L1-L2`（単一行 `L` は `L-L` と同一）の `start` は `L1` 行目の先頭バイト位置、`end` は **`L2` 行目の末尾改行（`\n` または `\r\n`）の直前**（`L2` が末尾改行なしの最終行なら EOF）とする。これにより最終行末改行の有無に左右されず、区間内バイト列は 1 バイト単位で再現可能になる。
  * ファイル全体アンカー `@ "rel/path"` は `byte_span 0..<file_bytes>` とし、`excerpt_digest` はファイル `digest` と一致する。
  * `L1 < 1`・`L1 > L2`・`L2 > 行数` はすべて入力エラー（exit `65`）として拒否する。

### 4.2 ロック更新と鮮度検証の動作モード（陳腐化の無断上書き禁止）

既存アンカーの行移動後に別ファイルや別事実を追記した際、無関係なコード片のハッシュで `archsig.lock` を無言上書きして陳腐化を隠蔽する事故を構造的に防ぐため、以下の 5 モードを厳密分離する。

| モード | コマンド | 振る舞い |
| --- | --- | --- |
| **安全ロック（既定）** | `archsig lock` | 未ロックの新規アンカーのみロック項目を追加し、既存ロック済みアンカーの `excerpt_digest` を実ファイルと照合する。**既存アンカーが 1 件でも不一致（`line_shifted` / `stale_content` / `missing_file`）の場合は上書きせず exit `1`（`refuted`）で停止する** |
| **行移動の安全追従** | `archsig lock --relocate` | `line_shifted`（元の `excerpt_digest` と完全一致する抜粋が同一ファイル内で **ただ 1 箇所** だけ別の行範囲へ移動）に限り、`.archmap` 側の全アンカー（`origin` および事実単位の `@ "path:L1'-L2'"`）と `archsig.lock` を原子的トランザクションで同時に更新する。一致 0 件（`stale_content`）または複数一致（曖昧）は元のロック値を保持してスキップ報告し、1 件以上 `line_shifted` を追従できた場合は exit `0`（スキップ項目は警告と `--rehash --anchor` 案内付き）、0 件追従かつスキップ残存時は exit `1`（`refuted`）を返す |
| **再確認後の明示再ハッシュ** | `archsig lock --rehash [--anchor "path:L1-L2"]` | 変更内容を確認したうえで、`stale_content` となったアンカーの `byte_span` と `excerpt_digest` を現在の実ファイルへ明示的に更新する |
| **鮮度照合（読取専用）** | `archsig lock --check` / `archsig status` / `archsig diff` | `archsig.lock` を書き換えず実ファイルとバイト照合し、各アンカーを `fresh` / `line_shifted` / `stale_content` / `missing_file` に分類する |
| **厳格固定（`--locked`） / オフライン（`--no-root`）** | 全計算コマンドの `--locked` / `--no-root` | `--locked` は `archsig.lock` の更新を一切禁止し、1 バイトでも鮮度ずれ・未ロック項目があれば即 exit `65`（`lock_stale`）で停止する。`--no-root` は実ファイル照合を省略し `proof_scope.source_freshness = "unchecked"` と明記する |

### 4.3 `archsig record` による安全な追記と排他制御
AI エージェントは `.archmap` を手動編集して構文を壊す代わりに、`archsig record` で事実・候補・別名・解釈・トレース・削除を追記できる。`archsig record` は `.archsig/write.lock` に対する排他ファイルロックを取得したうえで、以下を 1 トランザクションで実行する:
1. 指定された `path:L1-L2` が実ファイル上に存在し有効な UTF-8 行範囲であることを検証（`--mode observed` 時は必須、`proposed`/`specification` 時は `--at` または `--note` が必須）。
2. 値が Schema（`.atoms`）のフィールド型に厳密一致し、結論注入・由来 `mode` 違反・異由来上書き違反（`static_analysis`/`human_adopted` 確定事実に対する異なる値の `llm_candidate` 無断上書き）でないことを検証。
3. `.archmap` を正規フォーマット（`archsig fmt` 準拠）で原子的更新。
4. **今回明示的に `--at` で追加・再観測したアンカーのみ** の `byte_span` と `excerpt_digest`（および同一ファイルに他の未再観測ドリフトが無い場合はファイル `digest`/`bytes`）を `archsig.lock` へ原子的に同期更新する。未再観測の他アンカーの `excerpt_digest` は **決して無断上書きしない**（未再観測アンカーにずれを検知した場合は、元のロック値を保持したまま `findings[]` に警告と `archsig lock --relocate` / `archsig status` への次アクションを添える）。
