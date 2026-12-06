# 入力スキーマと DSL リファレンス

## 目次

1. [共通規約とスキーマ digest（`archsig digest`）](#1-共通規約とスキーマ-digestarchsig-digest)
2. [スキーマ / Atom 定義（`archsig.atom-definition/1`）と型・値](#2-スキーマ--atom-定義archsigatom-definition1と型値)
3. [観測データ / ArchMap（`archsig.archmap/2`）・`Origin.kind`・`Snapshot.candidates`](#3-観測データ--archmaparchsigarchmap2originkindsnapshotcandidates)
4. [設計ルール / 通常 Law DSL（`archsig.law/2`）](#4-設計ルール--通常-law-dslarchsiglaw2)
5. [SHIGURE 28 宣言の構文と検査規則](#5-shigure-28-宣言の構文と検査規則)
6. [通常ルールセット（`reading`）からの SHIGURE 向け自動変換](#6-通常ルールセットreadingからの-shigure-向け自動変換)

---

## 1. 共通規約とスキーマ digest（`archsig digest`）

- 共通 `semantics`: `"archsig/0.6.0"`。全 3 入力で一致させる。
- JSON は UTF-8・BOM なし・重複キー禁止・未知欄禁止・`null` 禁止・ネスト深度上限 `256`・読込サイズ上限既定 `64 MiB`（`--max-file-bytes` で調整可能）。
- 識別子: `Id` は `[A-Za-z][A-Za-z0-9_.-]*`、Law の `Name` は `[A-Za-z][A-Za-z0-9_]*`、`QName` は `Name` の `.` 区切り、`Digest` は `sha256:`＋小文字 16 進 64 桁。
- スキーマの binding digest は `archsig digest` で計算し、Law の `use vocabulary` と ArchMap の `vocabularies` へ設定する（一時 Law ファイルは不要）。定義（`meaning` や宣言・依存を含む）を変更したら新しい `version` と再計算した `digest` へ更新する。

```sh
"$cli" digest --atom-definition "$work/definitions.json"
```

## 2. スキーマ / Atom 定義（`archsig.atom-definition/1`）と型・値

```text
AtomDefinition = {format:"archsig.atom-definition/1", semantics:"archsig/0.6.0", vocabularies:[Vocabulary]}
Vocabulary     = {semantics:"archsig/0.6.0", namespace:Name, version:String,
                  dependencies:[{namespace,version,digest}], declarations:[Declaration]}
Declaration    = {kind:"entity"|"arrow"|"correspondence", name:QName, meaning:String,
                  parameters:[Field], fields:[Field], alignments:[{source:QName,target:QName,meaning:String}]}
               | {kind:"data", name:QName, meaning:String,
                  constructors:[{name:Name,arguments:[Type],meaning:String}]}
Field          = {name:Name, type:Type, meaning:String}
```

- `version` と `meaning` は非空文字列。`Declaration.name` は `N.E`、Atom の `field` は `N.E.f`、`Field.name` と `Constructor.name` は短名。
- `entity` の `owner` は省略可能な唯一の所属 field（型は owner を持たない root entity の `["Ref","N.R"]`）。所有は多段化しない。
- `arrow` は `parameters` に `owner: ["Ref","N.R"]`、`fields` に `from`・`to: ["Owned","N.E","owner"]` を持つ。原始の `Path` 型は作らない。
- `correspondence` は `from: R`, `to: S` と owned 型間の全域 `["Map", ...]` を持つ。異なる型間の field 対応は `alignments` で明記する。

| JSON の `Type` | Law DSL の型 | ArchMap の JSON 値 |
| --- | --- | --- |
| `"Unit"`, `"Bool"`, `"Text"` | `Unit`, `Bool`, `Text` | `[]`, `true`/`false`, `"..."` |
| `"Z"`, `"Q"`, `["Fp","p"]` | `Z`, `Q`, `Fp(p)` | `"-12"`（`-0` 禁止）、既約 `["-2","3"]`（正分母）、`"0"`..`"p-1"` |
| `["Ref","N.E"]` | `N.E` | `["snapshot","subject"]` |
| `["Owned","N.E","owner"]` | `N.E[owner]` | 宣言 metadata 専用。値は同じ owner に属する `Ref` |
| `["Tuple",T,U]` / `["List",T]` / `["Set",T]` | `(T,U)` / `List<T>` / `Set<T>` | JSON 配列（`List` は順序・重複保持、`Set` は重複禁止・`Term`/`Path` 不可） |
| `["Option",T]` | `Option<T>` | `{"none":true}` または `{"some":値}` |
| `["Data","N.D"]` | `N.D` | `{"tag":"Ctor","args":[値,...]}`（`data` は正の自己再帰のみ、有限 ground value 必須） |
| `["Map",E,F]` | `Map<E,F>` | `[[keyRef,valRef],...]`（始域族上の全域単一値対応） |
| `["Term",[T,...],U]` | `Term<(T,...)->U>` | `{"params":["x",...],"body":"x + 1"}`（純粋閉式。参照・field・view・Path・`with` 不可） |

## 3. 観測データ / ArchMap（`archsig.archmap/2`）・`Origin.kind`・`Snapshot.candidates`

```text
ArchMap       = {format:"archsig.archmap/2", semantics:"archsig/0.6.0",
                 vocabularies:[VocabularyBinding], sources:[Source], origins:[Origin], snapshots:[Snapshot]}
Source        = {id:Id, uri:String, revision:String, digest:Digest}
Origin        = {id:Id, mode:"observed"|"proposed"|"specification", method:String,
                 kind?:"static_analysis"|"runtime_observation"|"llm_candidate"|"human_adopted",
                 locations:[{source:Id, path:String, span?:[Nat,Nat]}], note?:String}
Snapshot      = {id:Id, origin:Id, subjects:[Subject], atoms:[Atom], candidates?:[CandidateAtom]}
              | {id:Id, origin:Id, base:Id,
                 subjects?:{put?:[Subject], remove?:[Id]},
                 atoms?:{put?:[Atom], remove?:[Id]},
                 candidates?:{put?:[CandidateAtom], remove?:[Id]}}
Subject       = {id:Id, type:QName, origin:Id}
Atom          = {id:Id, subject:Id, field:QName, value:Value, origin:Id}
CandidateAtom = {id:Id, subject:Id, field:QName, value:Value, origin:Id, cost?:String}
```

- **位置と digest**: `Source.digest` は対象ファイルの全 bytes の SHA-256。`Location.path` は source root 相対の `/` 区切り（空・絶対パス・`.`/`..` 禁止）。`span` は UTF-8 **byte** 半開区間 `[start,end)`（行番号ではない）。
- **事実の区分（`Origin.mode`）と取得手段（`Origin.kind`）**:
  - `observed` は実装コードへの `locations` を 1 件以上必須とする。`proposed` / `specification` で `locations` が空なら非空 `note` が必須。
  - `snapshot` と所属する `subjects`/`atoms` の `origin.mode` は一致させる。
  - SHIGURE の `observed` 座標および `origin archmap` が参照する `Origin` には **取得手段 `kind`（4 種のいずれか）が必須**。省略時は変換検査エラー（exit `65`）。
- **複数情報源の競合候補（`Snapshot.candidates`）**:
  - 確定事実 `atoms[]`（同一 `(subject, field)` の重複禁止）とは別に、競合する未確認候補を保持する。
  - `candidates[]` の `id` は snapshot 内で `atoms[].id` とも一意にし、同一 `(subject, field)` に対して異なる `origin` の候補を併存できる（同一 `(subject, field, origin)` 重複のみ `duplicate_fact`）。
  - `atoms[]` と異なり、`candidates[]` は任意の登録済み `origin`（例: `observed` snapshot 上の `proposed`＋`llm_candidate` 由来）を参照できる。
  - `cost` は非負整数または既約正分母有理数文字列 `"p/q"`。通常ルールセットの `shigure_multisource` 自動変換では、候補全員に `cost` を付けるか全員省略する（部分指定は変換エラー）。
- **差分 snapshot（`base`）**: 基準 snapshot の全表を継承し、`put`（追加/置換）と `remove`（削除）を適用する。継承した Atom 内の自 snapshot 向け `Ref` は新 snapshot へ自動移送される（`put` 明示値は移送しない）。`atoms.remove` で除かれた field は未知に戻る。

## 4. 設計ルール / 通常 Law DSL（`archsig.law/2`）

```text
law "archsig.law/2" semantics "archsig/0.6.0";
reading R {
  use Other as O;
  use vocabulary N version "1" digest "sha256:...";
  view v(x: N.E): Z = x.amount;
  law required nonneg(x: N.E) when x.active: x.amount >= 0;
  law optional tight(x: N.E): x.amount = 0;
  local pub(x: N.E) reads x.amount;
  change adjust(x: N.E, d: Z) = x with { amount = x.amount + d };
  relation commute(a: N.A, b: N.B): then(path(a), path(b)) = then(path(b), path(a));
}
```

- 予約語（宣言名・束縛名不可、`owner`/`from`/`to` は field 名可、`shigure` は文脈キーワード）:
  `law semantics reading use vocabulary version digest as entity arrow correspondence align data view required optional local reads change relation when let in if then else match forall exists not implies or and with true false unit list set where none some fn` および組込み型名・固定演算名（`count`/`sum`/`rat`/`path`/`identity`/`then`/`source`/`target`）。
- 二項演算優先度（弱→強）: `implies`（右結合） → `or` → `and` → `= != < <= > >= in`（連鎖禁止） → `+ -` → `*`。単項 `not`/`-` は最優先。
- 主な式: `(a,b)` / `x.0`、`list<T>[...]`、`set<T>{...}`、`list{e | x in xs where p}`、`set{e | x in xs where p}`、`none<T>` / `some(e)`、`D.Ctor(...)`、`match e { P => body; _ => fallback; }`、`forall`/`exists x in xs . p`、`forall`/`exists x: T . p`、`rat(n,d)`、`fn(x: Z) => ...`、`N.E[owner]`（`Set<N.E>` 族）。
- `change` の第 1 引数は変更対象 entity、残りは参照を含まない値型。`with` で `owner`・参照・`Map`・subject roster は変更しない。
- `view` の自己再帰は左端の `data` 引数の `match` 直接 subterm に限定。`reading` 間の循環・束縛の shadowing は禁止。
- `when` 省略は `true`、`local` 省略は支持集合による局所読取り範囲として解決される。

## 5. SHIGURE 28 宣言の構文と検査規則

`reading { ... }` 内に `shigure <種別> Name { ... }` として 28 種類の宣言を通常宣言と共存させられる。

| 群 | 宣言種別（全 28 種） | 主な構成句と用途 |
| --- | --- | --- |
| 基本・タスク | `presentation`, `comparison`, `change_spec`, `eval_condition`, `task` | `presentation`: `domain`（`Z`/`Q`/`Fp(p)`）、`sort`、`phase { coord ... observed (@snap/subj.N.E.f \| N.E.f); law semantic\|required\|representation ... }`、`op`/`operation`、`obs`/`observation`。`comparison`: `before`/`after`/`state_map`/`translate`。`change_spec`: `domain`/`param`/`fixed`/`editable`。`eval_condition`: `point_domain`/`eval`/`equation`/`invertible`。`task`: `comparison`＋`change_spec`＋任意 `eval_condition` |
| 複数変更統合・可視性補完・段階移行・状態移行 | `diagram`, `path`, `transfer`, `visibility`, `migration_plan` | `diagram`: `direction`（`state_map`\|`time_order`）、`vertex [fixed]`、`edge [fixed]`、`relation`、`change_spec`、`eval_condition`、`edge_eval_condition`。`path`: `kind`（`fixed_protocol_change_path`\|`enlarged_protocol_execution_path`）、`direction`、`mode`（`find`\|`concatenate`\|`subdivide`）、`length`、`vertex`/`start`/`end`/`rule`/`protocol`。`transfer`: 1 個以上の `step`（`source_phase`/`target_phase`/`domain_law`/`lift`＋射）、`word_check`、`old_word_lift`、`require_full_domain`。`visibility`: `domain`/`origin`/`coord`/`nonlinear_out_of_scope`＋`finite_table`（`coords`/`patch`/`row`/`primitive_condition`/`law_support`/`shared_readout`/`candidate`）または `affine`（`coords`/`patch` (`base_point`/`direction_matrix`/`eval_matrix`/`eval_offset`/`pub_matrix`)/`primitive_condition`/`law_support`/`shared_readout`/`candidate`）。`migration_plan`: `domain`/`origin`/`coord`/`unbounded_paths`/`infinite_candidates`＋`named_bridges`（`vertices`/`edge between`/`max_width`/`bridge_budget`/`fixed_stages`）・`state_graph`（`state resource`/`edge from..to..cost width`/`start`/`goal`/`max_width`）・`tree_groupoid`（`steps`/`var`/`relation`/`cost_fn`/`bag`/`tree_edge`/`groupoid`） |
| 複数解釈族・観測選択 | `family`, `robustness`, `chevalley`, `observations` | `family`: `domain`、`realizations`（`u_vars`/`b_vars`/`reading_q`/`member` or `scheme`）、`candidates`（`c_vars`/`pi`/`member` or `scheme`）、`goodness`（`direct`\|`existential`＋任意 `preservation`/`raw_sequence`）、任意 `reading_comparison`。`robustness`/`chevalley`/`observations`: `family`、`point_domain`、`base_value`、`designated_candidate`、`probe`/`observe`/`law_readout` |
| 高度な代数・幾何解析 | `lift`, `artin`, `diagnostics`, `atlas` | `lift`: `domain`/`origin`/`vars`/`law`/`extension`（`truncated`\|`explicit_table`）/`base_point`＋任意 `relative_reading`/`declaration_cover`/`affine_allowed`/`redundant_comparison`/`etale_descent`。`artin`: `obs_vars`/`obs_relation`/`aux_def`（依存順）/`extra_law`/`base_point`/`max_order`＋任意 `composite_stage`/`base_change`。`diagnostics`: `diagnostic_coeff`/`nerve`/(`static_readout`\|`poly_readout`)+任意 `coeff_change`/`collision`/`r_point_probe`/`dimension_realization`。`atlas`: `vertices`/`edge`/`mu`/`base_lambdas`＋任意 `allowed_vertices`/`allowed_edges`/`refinement`/`extended_language_check` |
| 同値性・欠測・差分・競合トリアージ | `occurrence`, `partial`, `revision`, `multisource` | `occurrence`: `origin`/`[fixed_value] sort`/`[partial_]operation`/`relation`/`identify`/`op_record`/`domain_record`/`rel_record`/`base_reading`/`explicit_context`/`initial_readout`。`partial`: `origin`/(`finite_table`\|`affine`\|`unsupported`)+`eval_law`（`finite_table`/`background` 内へ入れない）/`quantifier`/`open_domain`。`revision`: `kind`（`extension`\|`span`）/`domain`/`origin`/`coord`/`shared_constraint`/`before`/`after`/`explicit_delta`/`probe`/`snf`。`multisource`: `domain`/`origin`/`coord`/`background_constraint`/`source`（`assign`/`forbidden`/`constraint`）/`support_goal`（`trusted`/`candidate`/`goal`/`expected_truth`） |
| 適応的観測・凍結保存則・整数十分性・上書き最適化・安全スキーム・三重持ち上げと将来要求耐性・閉被覆内部置換・有限入出力線形実現・整数障害判定 | `repair_obs`, `safe_scheme`, `multi_lift`, `open_repair`, `hankel_realization`, `integer_obstruction` | `repair_obs`: `domain`/`origin` と `adaptive`（`query`/`candidate` 決定木）・`conservation`（`finite_exponent`/`dim0`..`dim2`/`d0`/`d1`/`always_allowed`/`edge`/`scope`）・`integer_sufficiency`（`num_repair_vars`/`num_input_vars`/`d_matrix`/`b_matrix`/`b0`/`query`）・`overwrite_pareto`（`mode`/`nucleus_dim`/`input_dim`/`edge`/`face`/`input_point`/`query`/`scope`/`compare_overwrites`/`weight_query`）。`safe_scheme`: `domain`（省略時 `Q`）・`origin`・任意 `coord`・`vars [...]`・`law`・`operation`（任意 `guard` と各状態変数更新式）・`initial_state`・`dual_state`。`multi_lift`: `domain`（省略時 `Q`）・`origin`・任意 `coord`＋`triple_lift`（`vars`/`law`/`base_point`/`direction`）・`nonabelian_overlap`（`elements`/`identity`/`mul_table`/`patches`/`effective_descent`/`transition`/`allowed`/`psi`/`cocycle`）・`future_req`（`req_vars`/`internal_vars`/`law`/`base_ring_contrast`/`candidate`/`requirement`/`theory_comparison`）。`open_repair`: `domain`（省略時 `Q`）・`origin`・任意 `coord`＋`closed_impossibility`（`kernel_dim`/`vertices`/`fixed_vertices`/`permission_inclusion`/`edge`/`face`/`ambient_extension`）・`internal_replace`（`shared_vars`/`shared_candidates`/`external_vars`/`nonlinear_out_of_scope`/`before`/`after`/`scope`/`subdivision`/`strict_iso`）。`hankel_realization`: `domain`（省略時 `Q`）・`origin`・任意 `coord`・任意 `nonlinear_out_of_scope`・`sort`（`state_dim`/`input_dim`/`output_dim`）・`op`・`law`（`state`/`input`/`output`/`io`）＋`hankel_table`（`entry [ops] : S -> T = [[...]]`）・`minimality_check`・`compare_realizations`（`left`/`right` 各 `input`/`output`/`op_matrix`）。`integer_obstruction`: `domain`（`Z` 専用、省略時 `Z`）・`origin`・任意 `coord`・`complex C { dims [...]; diff k = [[...]]; }`・任意 `target_complex`＋`repair_check`（`degree`/`cocycle`）・`zero_reflection`（`degree`/`map k = [[...]]`）・`period_bound`（`degree`/任意 `cocycle`/任意 `cycle_basis`） |

主な静的・変換検査規則:

- **多項式 `PolyExpr`**: 整数・`rat(n,d)`・`fp(v,p)`、変数、`+`/`-`/`*`/単項 `-`/`pow(e, k)`/括弧。
- **取得手段句 `ShigureOriginRef`**: `origin (static_analysis | runtime_observation | llm_candidate | human_adopted | archmap) "説明またはArchMap記録ID";`。`origin archmap "id"` は `Origin.kind` 明示済みの ArchMap 記録を指す。
- **複数 subject 束縛**: 同一 snapshot に同型 entity の subject が複数ある場合、`observed @snapshot/subject.N.E.f` で明示するか、実行時に `bind.<Name>=@Snapshot/Subject` を渡す。`<Name>` には対象 entity 名（`N.E` または短縮名 `E`、明示 SHIGURE 宣言では座標名も可）を指定する（未指定で曖昧なら候補一覧付きで exit `65`）。
- **結論注入の拒否**: `residual_ideal`・`solutions`・`empty_witness`・`obstruction`・`syzygy`・`cohomology`・`condition_c`・`invalidation_cone`・`minimal_conflict_sets`・`minimal_supports` 等の計算結論語を宣言種別・フィールド・識別子・変数位置に置くと構文検査で拒否される。
- **保護規則**: `editable semantic_law`・`shigure diagram` の固定部分圏編集・`shigure transfer` 初段始端編集・`shigure partial` の `finite_table`/`background` 内への `eval_law` 混入はいずれも拒否される。

## 6. 通常ルールセット（`reading`）からの SHIGURE 向け自動変換

明示的な `shigure ...` 宣言を書かなくても、多項式・アフィン領域に収まる通常ルールセット（`reading`）を次の 5 種の SHIGURE 問いへ直接渡せる。

| 問い | 頭語に指定する通常宣言 | 自動構成される対象 |
| --- | --- | --- |
| `shigure_preservation(Target)` | `Reading.Change`（一意な短名、または `change` が 1 件の `Reading` 名） | 同ルールセット内の `required` 等式 `law`・スカラー `view`・`change` から保存タスクを構成 |
| `shigure_solve(Target)` | 同上 | 同上（条件付き解空間を求解しパラメータ復元・モデル上の検算を実行） |
| `shigure_interaction(Target)` | 同上 | 同上（相互作用変数数と極小不成立部分族を解析） |
| `shigure_revision(Reading)` | `Reading` 名 | `Reading` の線形等式と前後 ArchMap（`reobserve` 等）から影響範囲・SNF 再利用を構成 |
| `shigure_multisource(Reading)` | `Reading` 名 | 単一 entity 上の線形等式 `law` と ArchMap の `atoms`＋`Snapshot.candidates` から複数情報源の競合・最小の根拠セット・優先度付けを構成 |

- **領域外構文・係数域の扱い**: ガード付き `change`・`when` ガード付き `required law`・不等式（`<`/`<=`/`>`/`>=`）・`if`/`match`・量化・再帰 `data`・非スカラー域を含む場合は暗黙近似せず `undetermined`（`applicability_condition_not_met`, exit `2`）を返す。また `shigure_revision` / `shigure_multisource` の自動変換が対応する係数域は `Z`/`Q` のみ（`Fp(p)` は `unsupported_coeff_ring`, exit `2`）。
- **観測座標固定と `rat(n,d)` の扱い**: `shigure_preservation` / `shigure_solve` / `shigure_interaction` の自動変換では ArchMap 上の観測済み座標が現在値に固定されるため、座標を記号変数として動かしながら自由パラメータの保存条件を調べる場合は明示 `shigure presentation` / `task` を使う。また `rat(n,d)` 定数（`-rat(n,d)` 含む）は、スカラー域が `Q` で分子・分母とも整数リテラルかつ分母 `d > 0` であれば上記 5 問いすべてと `change` 本体で厳密有理数としてそのまま変換・計算でき、`Q` 以外の域（`Z` / `Fp(p)`）・非リテラル引数・`d <= 0` の場合のみ `applicability_condition_not_met`（exit `2`）となる。
- 参照座標に `atoms` も `candidates` もない場合は `undetermined`（`unobserved_dependency`, exit `2`）を返す。
- 複数 subject が存在する場合は `snapshot=Id` と `bind.<Entity>=@Snapshot/Subject`（entity 完全名 `N.E` または短縮名 `E`。特に `shigure_multisource` では entity 名一致が必須）で対象を固定する。
