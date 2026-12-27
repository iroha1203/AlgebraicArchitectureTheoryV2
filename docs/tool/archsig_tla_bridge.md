# ArchSig ⇔ TLA+（TLC）双方向連携仕様

この文書は、[ArchSig v0.6.0 製品コンセプト §8.3](archsig_v0_6_0_concept.md#83-後段専門検証レイヤ-tla-等の形式手法との双方向連携) および [ArchSig v0.6.0 I/O 仕様](archsig_v0_6_0_io/README.md) に基づき、ArchSig（v0.6.1 統一 DSL）と TLA+（TLC モデル検査器）をプログラミング言語非依存に接続するための双方向対応規約と CLI 仕様を定める。

## 1. 位置づけと不変条件

- **任意・着脱可能な後段レイヤ**: ArchSig 単体利用（ルール検査・修復案探索・影響範囲分析・競合トリアージ）は TLA+ や Java / TLC の有無に一切依存しない。`archsig tla export` と `archsig tla ingest` 自体も純粋 Rust で実装され、実行時に Java / TLC を要求しない。
- **プログラミング言語非依存・統一 DSL 非汚染**: 対象は統一 DSL の 3 つの基本入力（`*.atoms` / `*.law` / `*.archmap` および `archsig.workspace` / `archsig.lock`）と TLA+ 仕様・TLC 実行ログのみであり、特定プログラミング言語のパーサや実行系に依存しない。また、時相論理構文・公平性・状態空間制約などの TLA+ 固有概念は統一 DSL へ混入させず、`archsig tla export` の射影フラグとしてのみ与える。
- **有限モデル範囲と一般証明の厳格分離**: 整数境界（`--bound` / `--param`）を課した TLC 通過結果（`finite_model_bounded`）は、指定した有限状態空間と仮定の下での無反例確認（`proof_scope.bounded = true`）であり、無条件の全称証明へ昇格させない。
- **未対応構文・前提不足の fail-closed**: 未観測フィールド、有限境界の未指定・重複矛盾・未使用キー、対応外の型や式、不完全・不整合な TLC ログは、既定値補完や暗黙近似を行わず、統一出力封筒（`archsig.response/1`）と明示的な終了コード（exit `64` / `65` / `69`）で停止する。

## 2. ArchSig → TLA+ 導出規約（`archsig tla export`）

```sh
archsig tla export \
  [--workspace FILE] [--root DIR] [--schema PATH ...] [--law PATH ...] [--map PATH ...] \
  [--law-module MODULE] \
  { [--snapshot SNAPSHOT_ID] [--subject SUBJECT_ID ...] | --on HANDLE[#INDEX] } \
  [--from-mapping PATH/tla-mapping.json] \
  [--module TLA_MODULE_NAME] \
  [--bound KEY=MIN..MAX ...] [--param OPERATION.PARAM=MIN..MAX ...] \
  [--op OPERATION ...] [--state-constraint VIEW ...] \
  [--eventually VIEW ... [--fairness weak|strong|none]] \
  [--check-deadlock true|false | --no-check-deadlock] \
  --out OUTPUT_DIR [--create-parents] [--overwrite] [--no-fsync]
```

* グローバルフラグ `--law PATH`（`.law` ファイルパス指定）と衝突しないよう、対象 Law モジュール名は `--law-module MODULE` で指定する（`--from-mapping` または最小実現ハンドル `--on` 指定時は省略可能）。
* `--on <handle>#<index>` を指定すると、`archsig solve` の修復候補ハンドルまたは `plan-obs --from-trace` の最小線形実現ハンドルから直接 TLA+ 仕様を導出できる。
* `--from-mapping <tla-mapping.json>` を指定すると、前回エクスポートの `--law-module` / `--snapshot`（または `source_handle` が記録されている場合は `--on <handle>`） / `--subject` / `--bound` / `--param` / `--op` / `--state-constraint` / `--eventually` / `--fairness` / `--check-deadlock` を引き継ぎ、CLI で明示した変更分だけを上書き再生成できる（`--subject` / `--op` を上書きした場合は対象外の旧境界引き継ぎを自動除外し、`--law-module` を上書きした場合は引き継いだ `--state-constraint` / `--eventually` の `view` 参照を新モジュールへ再修飾する。新モジュールに該当 `view` が存在しない場合は exit `65` で fail-closed）。

### 2.1 構造対応表

| ArchSig 要素（統一 DSL） | TLA+ 出力（`.tla` / `.cfg`） | 対応関係と条件 |
| --- | --- | --- |
| 対象 `entity`（単一または複数エンティティ・複数主体）のフィールド（`Z`, `Bool`, 引数なし有限 `data` enum, およびそれら上の 1 段 `Option<T>`） | `VARIABLES` の非衝突変数群、`TypeOK` の型・有限境界制約 | `Z` および `Option<Z>` は明示 `--bound KEY=MIN..MAX` が必須（`KEY` は `subject.field` / `Schema.Entity.field` / `Entity.field` / `field` に対応；初期値が範囲外・競合・未使用・有限型への指定は exit `65`）。不足している `--bound` / `--param` は全件を一括報告し、初期値を含む推奨フラグ例を返す。`Option<T>` は `[tag \|-> "None"]` / `[tag \|-> "Some", val \|-> v]` レコードとして写像し、列挙型コンストラクタと衝突しない。複数主体時は `{subject}_{field}` で非衝突変数を割り当てる。未対応型（`Q`/`Fp`/`Text`/`Option<Q>`/`Option<Option<T>>`/`List`/`Set`/`Map`/`Ref`/`Owned`/`Tuple`/`Fn`/引数付き `data`）は exit `69` で明示拒否 |
| 対象 `snapshot` / `--subject ...`（または `--on <handle>#<idx>`）の既知値 | `Init` 述語の等式連言 | 全選択主体の全対象 field が観測済み（`Known`）であること。未観測（`missing`）field は既定値補完せず exit `65` で拒否 |
| `--law-module` 内の `operation` 宣言（`--op <OP>...` で絞り込み可能） | `Action_<name>`（複数主体組時は `Action_<name>_<s1>...`）と `Next == \/ Action_...` | 単一・複数エンティティ引数および同一エンティティの複数主体インターリービングに対応。`when` ガードは実行前提条件、`x.f' = e;` は次状態等式、未記載変数は `UNCHANGED <<...>>`。スカラーパラメータは `Z`/`Bool`/有限 enum/`Option<T>` に対応し、`Z`/`Option<Z>` は `--param OPERATION.PARAM=MIN..MAX` 必須。`--op` に存在しない操作名を指定した場合は exit `64` |
| `invariant required` 宣言 | `Inv_<name>`（`.cfg` の `INVARIANT` へ登録） | 1 個以上の `entity` 引数のみを取る宣言に対応（複数主体時は全直積組の連言へ展開；スカラー引数付きは exit `69`）。`when g { body }` は `(g => body)` へ写像。`TypeOK` も `.cfg` へ自動登録し、状態遷移が宣言境界を逸脱した場合は設計ルール反証と分離して `bound_exceeded` として検出する |
| `invariant optional` 宣言 | `.cfg` の検査対象外とし、対応表 `excluded_optional_invariants` へ明記 | 検査対象外であることを対応表へ残す |
| 射影フラグ `--state-constraint <VIEW>` / `--eventually <VIEW>`＋`--fairness weak\|strong\|none` | `StateConstraint_<view>`（`.cfg` の `CONSTRAINT`）、`Prop_<view> == <>(...)`（`.cfg` の `SPECIFICATION Spec`＋`PROPERTY`） | 既存 `Bool` 戻り値かつエンティティ引数のみの `view` のみ受理（非 `Bool` やスカラー引数付きは exit `69`、`--eventually` なしの `--fairness` は exit `64`）。`--eventually` 指定時の既定公平性は `weak`（`WF_vars(Next)`）、`strong` は `SF_vars(Next)`、`none` は公平性なし（いずれも `Next` 全体の公平性であり、個別 action ごとの公平性ではない） |

### 2.2 対応する式サブセットと fail-closed 境界

- **対応式**: `Bool` / `Z` / 引数なし `data` コンストラクタリテラル / `none` / `some(e)`、`(expr : Type)` の明示注釈、エンティティ仮引数の直接フィールド参照（`x.field`）、`operation` パラメータ参照、非再帰 `view` 関数呼出し（複数エンティティ引数含む静的展開）、単項 `not`/`-`、二項 `implies`/`or`/`and`/`==`/`!=`/`<`/`<=`/`>`/`>=`/`+`/`-`/`*`、ユークリッド剰余 `rem(e, m)`（→ `(e) % m`）、局所束縛 `let x = e in b`（→ `LET x == e IN b`）、条件式 `if c then t else e`、順序付きパターンマッチ `match e { ... }`（→ 先行アーム否定合接付き `CASE ... [] OTHER -> ...` で先頭優先意味論を保存）。既定のデッドロック検査設定は `--check-deadlock true`（`CHECK_DEADLOCK TRUE`）であり、明示無効化には `--no-check-deadlock` または `--check-deadlock false` を用いる（併用時は exit `64`）。
- **明示拒否（exit `69`）**: `forall`/`exists`、再帰的・非対応引数付きの `view` 呼出し、`in`、`owned`、`sum`/`count`、引数付き `data` コンストラクタ、`Tuple`/`List`/`Set`/`Map`/`Ref`/`Owned`/`Q`/`Fp`/`Text`/`Option<Q>`/`Option<Option<T>>` 等の未対応型・未対応構文。
- **原子的公開と symlink 保護**: `.tla`・`.cfg`・`tla-mapping.json` は一時ディレクトリへ書き出して `fsync`（`--no-fsync` 未指定時）した後に原子的に公開する。既存 `--out` への `--overwrite` なし指定は exit `64`、symlink 上書きは exit `65`（`symlink_rejected`）で拒否する。

### 2.3 対応表フォーマット（`archsig.tla-mapping/1`）

`archsig tla export` は `<Module>.tla`・`<Module>.cfg` と同時に、機械出力 JSON である `tla-mapping.json`（`format: "archsig.tla-mapping/1"`, `semantics: "archsig/0.6.0"`）を出力する。

- 記録項目: `module`, `law_module`, `snapshot`, `subject`, `subjects[]?`（複数主体時）, `source_handle?`, `entity`, `source_origin_mode`, `correspondence_kind`（`"finite_model_bounded"` または `"exact_finite_domain"`）, `bounded_variable_count`, `check_deadlock`, `fairness?`, `digests`（`law_model_digest`, `archmap_model_digest`, `tla_bytes_digest`, `cfg_bytes_digest`）, `variables[]`（`subject?`, `archsig_field`, `short_field`, `tla_var`, `type`, `init_tla`, `bound?`, `variants?`）, `actions[]`（`archsig_operation`, `short_name`, `tla_action`）, `invariants[]`（`archsig_invariant`, `short_name`, `tla_invariant`）, `state_constraints[]?`, `properties[]?`, `selected_ops[]?`, `param_bounds?`, `excluded_optional_invariants[]`, `assumptions[]`。

## 3. TLA+（TLC）→ ArchSig 還流規約（`archsig tla ingest`）

```sh
archsig tla ingest \
  --mapping OUTPUT_DIR/tla-mapping.json \
  --tlc-log OUTPUT_DIR/tlc.log \
  --map TARGET_MAP.archmap \
  [--root ROOT_DIR] --snapshot NEW_SNAP_ID \
  [--record-entity TypeRef [--record-subject SUBJ_ID]] \
  [--create-parents] [--overwrite] [--no-fsync] [-H]
```

### 3.1 根拠・取得手段・対応種別の区別

- **還流先とロック更新**: 統一 DSL の `TARGET_MAP.archmap` に対して、排他ロック（`.archsig/write.lock`）の下で差分スナップショット `snapshot <NEW_SNAP_ID> extends <source_snapshot> by <tlc_origin> { ... }` を `archsig fmt` 正規書式で原子追記する。`--tlc-log` / `--mapping` は `workspace.root` 配下に加えてワークスペース定義ディレクトリ配下も受理する（ワークスペース外および symlink は exit `65`）。
- **事実の区分と取得手段（`Origin.mode` / `Origin.kind`）**:
  - 元 snapshot の `source_origin_mode` が `"specification"` なら `Origin.mode = "specification"`、それ以外（`"proposed"` または `"observed"`）なら `Origin.mode = "proposed"` を付与し、元の `observed` 由来を汚染しない。
  - `Origin.kind = "runtime_observation"` と `tlc.log` の該当行範囲アンカー（または `note` 欄メタデータ）を記録する。
- **対応関係の 6 区分（`correspondence_kind` / `tlc_verdict`）**:
  - `counterexample_refutation`（`tlc_verdict: "counterexample_found"`, exit `1`, `tla_invariant_violated`）: `Inv_<name>` が違反した安全性反例トレース。
  - `deadlock_counterexample`（`tlc_verdict: "deadlock_found"`, exit `1`, `tla_deadlock_reached`）: `Error: Deadlock reached.` を検出。
  - `liveness_counterexample`（`tlc_verdict: "liveness_violated"`, exit `1`, `tla_liveness_violated`）: `Error: Temporal properties were violated.` / `Error: Temporal property <Prop> was violated.` / `Error: Temporal property <Prop> is violated.` / `Error: Property <Prop> is violated.` および lasso トレース（`Back to state <K>` / `Stuttering`）を検出。安全性違反・デッドロック・境界超過と厳密分離し、`properties` 未宣言マッピングとの組み合わせは fail-closed（exit `65`）で拒否する。
  - `bound_exceeded`（`tlc_verdict: "bound_exceeded"`, exit `2`, `tla_bound_exceeded`）: `Error: Invariant TypeOK is violated.` を検出。最終状態と `variables[].bound` を照合して `exceeded_variables[]` を `finding.detail` に記録し（`bounded_variable_count == 0` または超過変数が 0 件の不整合ログは exit `65` で fail-closed）、既存の `--on`（`source_handle` 存在時）/`--bound`/`--param`/射影フラグを保持したまま超過変数の範囲を広げた `archsig tla export` コマンドを `next_actions[]` へ出力する。
  - `finite_model_bounded`（`tlc_verdict: "bounded_pass"`, exit `0`）: `bounded_variable_count > 0` の有限仮定の下でエラーなし完了（`proof_scope.bounded = true`）。
  - `exact_finite_domain`（`tlc_verdict: "exact_finite_pass"`, exit `0`）: `bounded_variable_count == 0` の本来有限域でエラーなし完了（`proof_scope.bounded = false`）。

### 3.2 結論注入を避けた還流データ構成・タイムライン・次手接続

1. **最終状態の原始値還流と全ステップ `trace_steps[]` 構造化保持**:
   - 最終状態の各 TLA+ 変数値（`Option<T>` レコード含む）を `tla-mapping.json` で逆写像し、新規差分スナップショット内へ各選択主体の `<subject>_ce` として原始値記録する（複数主体時は全主体の `<subj>_ce` を記録し、元スナップショットに同名主体が既に存在する場合は `<subject>_ce_2`, `<subject>_ce_3`, ... へ連番退避する）。
   - 反例・デッドロック・活性違反・境界超過の全ステップ（`step`, `action`, `archsig_operation?`, `state`, 前ステップからの変化 `diff`）および lasso 情報（`lasso_loop_start`, `lasso_back_action`, `archsig_lasso_back_operation`, `lasso_stuttering`）を `certificates.tla_ingest`・`finding.detail` へ保持し、`-H` で人間可読な `Timeline` と超過変数一覧を表示する。
   - 反例・デッドロック・活性違反の `next_actions[]` から、元の Law での独立再検証（`archsig verify --snapshot <snap>`）、リグレッションテスト仕様生成（`archsig plan-obs --test-cases --from-tla <handle>`；lasso ループ戻り操作と多エンティティデッドロックを含む）、および修復検討（`archsig solve --snapshot <snap> --change ...`）へ直結する実行可能コマンドを出力する。
2. **設計案絞り込み・過大一般化防止用の原始観測記録（`--record-entity` 指定時）**:
   - 結論ラベルは `.archmap` へ注入せず、TLC ログと対応表から直接読んだ原始観測値 7 項目（`states_generated`, `distinct_states`, `depth`, `counterexample_length`, `deadlock_found`, `type_ok_violated`, `bounded_variable_count`）のみを記録する。
3. **不完全・不整合ログと不正入力・未対応版の fail-closed（exit `65` / `69`）**:
   - `.tla` ヘッダの `archsig_mapping_digest` 照合および隣接 `.tla` / `.cfg`（`CHECK_DEADLOCK` 含む）の必須整合検証、マッピング内の対象 `subject` 実在照合、モジュール名不一致、未登録不変条件／未登録時相性質違反、不正 lasso ループ先、連結ログ・複数エラー・未知 `Error:` 行、通過時の `states left on queue != 0`・統計行欠落・`Finished in ...` 完了行欠落、空 `State` ブロック、改ざんマッピング、不正 ID / 衝突は exit `65`、未対応 `format` / `semantics` は exit `69` で拒否する。

## 4. 関連文書

- [ArchSig v0.6.0 製品コンセプト §8.3](archsig_v0_6_0_concept.md#83-後段専門検証レイヤ-tla-等の形式手法との双方向連携)
- [ArchSig v0.6.0 I/O 仕様（実行と CLI）](archsig_v0_6_0_io/execution.md)
- [ArchSig v0.6.0 I/O 仕様（Observation DSL・Lock）](archsig_v0_6_0_io/inputs.md)
- [ArchSig 公開用語集](archsig_terminology.md)
- [ArchSig 実装 README](../../tools/archsig/README.md)
- [同梱 SKILL: TLA+ 双方向連携手順](../../tools/archsig/skills/_shared/references/tla-bridge.md)
