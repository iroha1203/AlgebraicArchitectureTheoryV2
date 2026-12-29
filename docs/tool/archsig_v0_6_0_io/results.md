# 統一出力封筒（`archsig.response/1`）と監査証跡仕様

本書は、ArchSig v0.6.x（現行 v0.6.1、仕様識別子 `archsig/0.6.0`）の全コマンドが返す **統一出力封筒（`archsig.response/1`）**、型付きハンドル、自動行番号解決付き `findings[]`、AI 自律ループ用の `next_actions[]`、`proof_scope`、監査証跡（`evidence.json`）、および `-H` / `--human` 表示形式を規定する。

旧版の `ShigureOutcome`（22 個の縦割り `Option` 欄）および基本チェックと SHIGURE エンジンで分かれていた旧版の別フォーマット出力は完全に廃止する。

---

## 1. 統一出力封筒（`archsig.response/1`）

すべてのコマンドは、成功・反証・判定不能・中断・エラーを問わず、標準出力へ以下の単一構造の正規 JSON を 1 行で出力する（エラー詳細を伴う場合は exit コードとともに `findings` / `issues` へ構造化して返す。実行失敗時に壊れた結果ファイルは作成しない）。正規 JSON では、オブジェクトキーを UTF-8 バイト順、非 ASCII UTF-8 は生バイトのまま保持し、`"` / `\` に加え制御文字 `< 0x20` は `\u00xx`（小文字 hex）でエスケープする（既定ネスト深度上限 256）。`--format pretty` 選択時は 2 スペース字下げの末尾単一 `\n` として出力する。

```json
{
  "format": "archsig.response/1",
  "semantics": "archsig/0.6.0",
  "command": "solve",
  "verdict": "refuted",
  "exit_code": 1,
  "interrupt_kind": null,
  "handle": "h_sol_9f2a4c",
  "summary": "許容変更 adjust_discount では整数解が存在しません（有理数上では可解、mod 4 で障害）",
  "findings": [
    {
      "id": "f_01",
      "kind": "obstruction",
      "severity": "blocking",
      "code": "integer_prime_power_unsolvable",
      "title": "整数修復障害（2^2 = 4 で局所非可解）",
      "detail": {
        "modulo": "4",
        "rational_solution": "-1/2",
        "snf_agrees": true
      },
      "locations": [
        {
          "path": "services/ledger/balance.rs",
          "line_start": 42,
          "line_end": 58,
          "origin_id": "sa_ledger",
          "origin_mode": "observed",
          "origin_kind": "static_analysis"
        }
      ]
    }
  ],
  "candidates": [],
  "missing_slots": [],
  "next_actions": [
    {
      "action": "ask_human",
      "gate": "review_constraints_or_scope",
      "options": ["review_constraints", "expand_allow_scope"],
      "reason": "整数制約を見直すか、許容変更に手数料調整フィールドを追加する判断が必要です"
    }
  ],
  "proof_scope": {
    "scope_kind": "exact_algebraic_model",
    "backends_used": ["snf", "integer_obstruction"],
    "source_freshness": "fresh",
    "applicability_satisfied": true,
    "bounded": false,
    "vacuously_true_empty_fiber": false,
    "reevaluation_verified": true,
    "caveat": "数学モデル上の厳密検算です。実コードへ反映後は archsig diff とテストで確認してください。"
  },
  "evidence_ref": ".archsig/evidence/h_sol_9f2a4c.json",
  "issues": []
}
```

---

## 2. 各フィールドの必須項目と型規則

### 2.1 `verdict`・`exit_code`・`interrupt_kind`・`null` 許容条件
* `verdict` は次の 8 種とし、[execution.md §4](execution.md#4-終了コード規約全コマンド統一) の `exit_code` と完全に整合する:
  * `"established"` ↔ `0`
  * `"refuted"` ↔ `1`
  * `"undetermined"` ↔ `2`
  * `"usage"` ↔ `64`
  * `"invalid"` ↔ `65`
  * `"unsupported"` ↔ `69`
  * `"error"` ↔ `70`
  * `"interrupted"` ↔ `124`（`interrupt_kind: "timeout"`） / `130`（`interrupt_kind: "SIGINT"`） / `143`（`interrupt_kind: "SIGTERM"`）
* `interrupt_kind`: `verdict == "interrupted"` のときのみ `"timeout"` | `"SIGINT"` | `"SIGTERM"`、それ以外は `null`。
* **`null` 許容欄**: 非計算コマンド（`init` / `fmt` / `lock` / `record` / `status` / `version` / `help`）および計算開始前の失敗（`usage` / `invalid` / `unsupported` / `error`、ならびに IR 構築段階の固定資源上限超過による `undetermined` / `resource_limit_exceeded`）では、`handle`・`evidence_ref`・`proof_scope` は `null` とする。ただし保存済み計算ハンドルの照会コマンドである `archsig show <handle>[#<idx>]` および `archsig explain <handle>` は、参照元ハンドルの `handle`・`evidence_ref`・`proof_scope` を保持して返す（`explain` は `verdict: "established"` で根拠 4 要素を返す）。計算コマンドが正常に実行・中断した場合はこれらを非 `null` で返す。

### 2.2 型付きハンドル（`handle`）と候補参照
* すべての計算コマンド（`verify` / `solve` / `compose` / `triage` / `plan-obs` / `diff` / `tla`）は、入力 IR の canonical digest とコマンド指定から決定論的なハンドル ID（`h_<cmd3>_<short_hex>`）を発行し、`.archsig/store/<handle>.json` に保存する。
* 複数候補・複数変更範囲・複数観測集合を返すコマンド（`solve` / `compose` / `plan-obs`）は `candidates[]` に連番インデックス（`0`, `1`, ...）を付与し、後続コマンドは `<handle>#<index>` で特定候補を直接参照できる。
* 保存されたハンドルには生成元の IR digest が紐づいており、入力ファイルが変更された後に古いハンドルを再利用しようとした場合は黙って流用せず、現在の入力で再検査または `stale_handle` エラーを返す。

### 2.3 `findings[]` と全コマンド共通の行番号逆写像
`findings[]` の各要素は以下の統一型を持つ:

| フィールド | 型 | 説明 |
| --- | --- | --- |
| `id` | `String` | 応答内一意の識別子（`f_01`, ...） |
| `kind` | enum | `"violation"` \| `"counterexample"` \| `"obstruction"` \| `"conflict"` \| `"missing"` \| `"candidate_solution"` \| `"migration_step"` \| `"visibility_gap"` \| `"regression"` \| `"realization"` \| `"undetermined_reason"` |
| `severity` | enum | `"blocking"` \| `"warning"` \| `"info"` |
| `code` | `String` | 機械判定用コード（`FindingCode` 網羅定義: 26 種の `UndeterminedCode` ＋ 105 種のドメイン／保守系コード。例: `invariant_violated`, `unobserved_dependency`, `empty_interpretation_fiber`, `integer_prime_power_unsolvable`, `false_match_counterexample`, `conflict_set` 等。なお `triage` の `high_llm_candidate` は `conflict_set` / `support_candidate` / `insufficient_candidates` の `detail.priority` 値として表現する） |
| `title` | `String` | 平易な 1 行見出し（独自造語禁止・[公開用語集](../archsig_terminology.md)準拠） |
| `detail` | `Object` | 種別固有の厳密値（必ず `WireJson::Obj` とし、全種別共通で機械検証される） |
| `locations[]` | `Location[]` | 関連する全実コード位置。**`--root` が有効なすべてのコマンドで 1-based `line_start`/`line_end`、`origin_id`、`origin_mode`、`origin_kind` を自動付与する** |

#### `findings[].detail` スキーマ仕様（`ResponseEnvelope::validate` で fail-closed 検証）

* すべての `findings[].detail` は `Object`（非 `Null`）を必須とし、未知の `code` や必須キー欠落は `FindingCode` 網羅検査（`ResponseEnvelope::validate`）によりシリアライズ前検証で拒否する。各 `code` は単一形状の厳密スキーマを持つ。

| `findings[].code` 群 | 必須キー（抜粋） | 用途 |
| --- | --- | --- |
| 26 種の `UndeterminedCode` 共通 | `code`（`findings[].code` と一致）、`detail` | 判定不能理由の構造化 |
| `unobserved_dependency` | 上記 ＋ `missing_slots: String[]` | 欠測スロット特定 |
| `guarded_operation_requires_model_check` | 上記 ＋ `guarded_operations: String[]` | TLA+ 要導出 `operation` 特定 |
| `invariant_violated` / `partial_refuted` | `invariant`, `target_kind`, `bindings`（`invariant_violated` のみ）, `detail`（通常 `verify` 列挙時は `violation_index`, `total_violations`, `truncated`、`--include-optional` の `optional` 警告時は `severity: "warning"` かつ `role: "optional"` を併記） | 不変条件反証・複数違反列挙（既定 50 件、`--max-violations` / `--all-violations` 対応）および非ブロッキング `optional` 警告監査 |
| `closed_scope_repair_impossible` / `revision_refuted` / `interpretation_robustness_refuted` | `detail: String`, `certificate: Object \| null` | 閉部分修復不能・改訂反証・解釈頑健性反証（単一形状） |
| `compare_reading_law_incompatibility` | `detail: String`, `witness: Object` | 粗細解像度 Law 非両立反証（単一形状） |
| `protocol_direct_switch_rejected` / `migrate_protocol_refuted` | `rejected: bool`, `detail: String`, `outcome: Object \| null`（`protocol_direct_switch_rejected`）、`verdict`, `coeff_domain`, `point_domain`（`migrate_protocol_refuted`） | 段階移行プロトコル直接切替拒否・手順反証（単一形状） |
| `false_match_counterexample` | `local_selections: Object`, `mismatched_coord: String`, `left_patch`, `left_value`, `right_patch`, `right_value`, `verified: bool` | `compose --visibility` の偽一致反例 |
| `conflict_set` / `support_candidate` / `insufficient_candidates` / `multisource_conflict` | `priority`（`"high_llm_candidate" \| "medium_conflict" \| "low_unverified"`）, `kind`, `source_ids`, `candidate_ids`, `origin_kinds`, `reason`, `locations`（`triage --compare` は `multisource_conflict` を使い `kind: "observer_disagreement"`, `subject`, `field`, `type`, `flips_verdict`, `has_static_anchor`, `sources`, `observations` を記録） | `triage` 競合優先順位・最小根拠候補・複数観測スナップショットの分裂／判定反転検出 |
| `hensel_local_obstruction` / `tower_lim1_obstruction` / `guarded_op_domain_conflict` / `normalization_section_missing` / `normalization_info_loss` / `symmetry_lift_h2_obstruction` / `modular_domain_expansion_leak` / `derived_intersection_tor1_nonzero` / `spectral_mode_mismatch` / `spectral_monodromy_obstruction` / その他診断・合成系 | 種別固有キー（`prime`, `exponent`, `modulus`, `nodes_explored`, `cech_torsion_order`, `residue_class`, `mittag_leffler_holds`, `lhs_state`, `rhs_state`, `reason`, `word`, `lhs_defined`, `rhs_defined`, `class_index`, `candidate_states`, `op_name`, `fiber_class_index`, `fixed_rep`, `kernel_size`, `failing_pair`, `failing_word`, `vertical_group_order`, `vertical_group_abelian`, `target_domain`, `intersection_growth_dim`, `tor1_coker_dim`, `leaked_witness_vectors`, `value_map_descends`, `common_solution_exists`, `intersection_gb_len`, `product_gb_len`, `witness_polys`, `coarse_char_poly`, `fine_char_poly`, `coarse_sqfree`, `fine_sqfree`, `spectra_matched`, `sqfree_matched`, `param_var`, `total_degree_z`, `separable_degree_z`, `discriminant`, `global_section_count`, `global_mode_selectable`, `all_roots_split`, `verified` 等） | 局所／$\lim^1$／商／正規化／$H^2$／モジュラ膨張／$\mathrm{Tor}_1$／スペクトル／モノドロミー障害・候補証明 |
| `explain_observed_facts` / `explain_applicability` / `explain_backend_and_evidence` / `explain_reevaluation` | `handle`/`ir_sync`/`fact_count`/`total_fact_count`/`truncated`/`omitted_count`/`missing_fact_count`/`facts_scope`/`facts`（読込・低下失敗時は `ir_sync_error` 併記）, `applicability_satisfied`/`checks`, `backends_used`/`backend_reasons`（英語統一）/`certificate_summaries`（小配列・小オブジェクト展開）, `reevaluation_verified`/`reevaluation` | `archsig explain <handle>` 根拠 4 節（`ir_sync == "drifted"` 時は警告＋フラグ復元済み再実行コマンドを `next_actions[]` に付与） |
| `why_not_fix_violated` / `why_not_allow_out_of_scope` / `why_not_goal_violated` / `why_not_invariant_violated` | `fix_kind`/`target`/`detail`, `reason`/`subject`/`field`/`assigned`/`detail`（未指定連動スロット競合時は `pinned_unspecified_slots` 併記）, `goal_kind`（`"goal" \| "invertible"`）/`expression`（表面 DSL 表記）/`detail`, `invariant`/`bindings`/`detail` | `solve --why-not` 違反理由 |
| `unmodeled_changed_path` / `tla_liveness_violated` / `tla_bound_exceeded` / `coverage_gap` / `op_graph_separation_deficit` / `op_graph_extension_obstruction` | `path`/`detail`（`unmodeled_changed_path`）, `trace_steps[]`/`lasso_loop_start`/`exceeded_variables[]`（TLA+ 還流系）, `detail`/未分離ファイバー・最小追加観測（`coverage_gap`・`op_graph_separation_deficit`・`op_graph_extension_obstruction`） | `diff --impact` 未モデル化パス検知、`tla ingest` 活性違反・`TypeOK` 超過変数特定、`plan-obs --coverage` テスト漏れ、および `plan-obs --op-graph` 分離不足／延長障害 |
| `goal_references_pre_state_of_allowed_slot` / `out_of_scope_subject_violations` | `change`/`clause_kind`/`clause_index`/`slots`/`suggested_primed_slots`/`detail`（`goal_references_pre_state_of_allowed_slot`）, `change`/`snapshot`/`out_of_scope_subjects`/`violated_invariants`/`detail`（`out_of_scope_subject_violations`） | `solve` の `refuted` 時診断（`goal`/`invertible` プライム漏れ警告、複数・スコープ外個体同時違反時の `--bind` 誘導） |

### 2.4 `next_actions[]`（AI 自律ループの機械可読ガイド）
AI エージェントが次の 1 手を推測で誤らないよう、状態に応じて具体的な次アクションを返す。

| `action` | 主なフィールド | 発行される状況 |
| --- | --- | --- |
| `"run_command"` | `command`, `reason` | 未決ハンドルに対する `archsig plan-obs --from ...`、鮮度ずれに対する `archsig diff --impact` や `archsig lock --relocate`、`diff --impact` 後の `archsig verify --from-diff <h>`、`explain` の `drifted` 時再実行、候補検算の `archsig verify --on ...`、複数個体違反で `solve` が `refuted` となった際の個別 `--bind` 実行、TLA+ 反例還流後の `verify`/`plan-obs --test-cases --from-tla`/`solve` 等 |
| `"record_observation"` | `snapshot`, `subject`, `field`, `suggested_locations`, `reason` | `unobserved_dependency` で不足スロットが特定されたとき |
| `"run_tla"` | `command`, `reason` | ガード付き `operation` に `--all-words` を実行したとき、または並行インターリービング検証が必要なとき（`--workspace` / `--root` および実モジュール名を伝播） |
| `"adjust_limit"` | `limit_name`, `current`, `observed`, `command` | 設定可能な SHIGURE 50 項目上限の `resource_limit_exceeded` 発生時（`max_cech_simplices`・`max_view_depth` 等の固定上限超過時は `"ask_human"` / `review_constraints_or_scope` を発行） |
| `"ask_human"` | `gate`, `options`, `reason` | 人間判断の 4 関門（`adopt_required_law` / `confirm_observation` / `review_constraints_or_scope` / `choose_among_solutions`）に到達したとき |

### 2.5 `proof_scope`（過大一般化の構造的防止）
すべての計算応答は、結論が成立する前提と範囲を `proof_scope` に明記する:

* `scope_kind`:
  * `"exact_algebraic_model"`: 厳密な有限／線形／多項式／代数モデル上の計算結果
  * `"bounded_model_check"`: TLA+（TLC）等の有限境界モデル検査結果および有限標本検査（`plan-obs --check-fibers` / `--test-cases` 等、`bounded: true` 明記）
  * `"partial_evaluation"`: 欠測を含む三値論理・閉部分観測上の確定結果
* `backends_used`: コンパイラが自動選択した内部バックエンド名一覧（監査・デバッグ用）
* `source_freshness`:
  * `"fresh"`: `archsig.lock` が存在し、全スキーマと全 `origin` アンカーが実ファイルと一致している状態
  * `"stale"`: ロック済みスキーマまたはアンカーに実ファイルとの差分（`line_shifted` / `stale_content` / `missing_file`）がある状態
  * `"unchecked"`: `--no-root` 指定時、`archsig.lock` 不在時、または未ロックアンカーが存在する状態
  * 同一 IR に対するキャッシュヒット時は、重い再計算を行わずに今回の実測 `source_freshness` を返却封筒および `.archsig/store/<handle>.json` の双方へ反映する。`.archsig/store/<handle>.json` または `.archsig/evidence/<handle>.json` が欠損・破損している場合は空証跡を返さず再計算して証跡を再保存する。
* `applicability_satisfied`: 適用条件をすべて満たしたか
* `bounded`: 有限境界仮定に依存する結果か（TLC 有限境界通過時および有限標本検査時は `true`）
* `vacuously_true_empty_fiber`: 解釈分岐の候補空間が空（0 件）による形式だけの成立（空ファイバー）の場合のみ `true` を明示する。この場合、`verdict` は必ず `"undetermined"`（exit `2`、理由コード `empty_interpretation_fiber`）とし、全解釈成立（`established`）と混同させない
* `reevaluation_verified`: 復元した解・射・移行計画・テストケースを元式へ独立再代入して一致確認できたか

---

## 3. 監査証跡ファイル（`evidence.json`）

既定の標準出力封筒は AI のコンテキスト消費を抑えるため、長大な証明データ（Gröbner 基底・cofactors・syzygy 生成族・SNF $U, M, V, D$ 行列・全列挙ペア・全 provenance 鎖・適用条件チェック全明細）を `.archsig/evidence/<handle>.json`（または `--out DIR/evidence.json`）へ分離保存する。

* `archsig show <handle> --evidence` または実行時 `--full-evidence` で完全展開できる。
* `evidence.json` は以下を含む:
  1. `inputs`: 実行時点の `archsig.lock` スナップショット（全語彙 digest と全参照ファイルの SHA-256・`byte_span`）
  2. `ir_digest`: 計算対象となった統一 IR 部分グラフの canonical SHA-256
  3. `applicability_checks[]`: コンパイラが検査した全適用条件の合否と根拠
  4. `certificates`: バックエンド別の厳密証明データ（通常 `verify` の `verify_violations` / `verify_outcomes` / 増分検証 `incremental_verify`、一様語長所属恒等式証明 `uniform_word_length_membership`、操作グラフ有限決定 `op_graph_determination`、再同定 groupoid `reidentification_groupoid`、最小実現 `minimal_realization`、Law 駆動 QA `test_cases` / `coverage_diagnosis`、TLA+ 還流 `tla_ingest`［`trace_steps[]` / `exceeded_variables[]`］、Rabinowitsch $1=\sum h_i f_i$、$d^1 d^0 = 0$ 検算、SNF $UMV=D$、双対汎関数 $\lambda$、アリアドネ局所消去・極小範囲・双対ハイパー辺 `ariadne`、反復塔 Mittag–Leffler / $\lim^1$ 解析 `tower_lim1`、ガード付き商閉包 `totalized_quotient`、正規化切断・$K_Y$ 解析 `normalization_section`、対称変換 Holonomy / $H^2$ 判定 `holonomy_h2`、モジュラ定義域輸送・値降下 `modular_domain_transport`、導来交差 `derived_tor1`、スペクトル比較 `spectral_comparison`、モノドロミー大域切断 `spectral_monodromy`、閉包恒等式、MUS 等）
  5. `reevaluation`: 元 Law・元操作への独立再評価検算ログ

---

## 4. 人間向け表示形式（`-H` / `--human`）

`-H` / `--human` 指定時は、全コマンド共通の単一レンダラが `archsig.response/1` を以下の構造で読みやすく出力する（旧版のようにネスト JSON を 1 行ベタ出ししたり、`diff` の専用欄を出力し忘れることを構造的に防ぐ）。

```text
[REFUTED] solve (h_sol_9f2a4c) — exit 1
Summary: 許容変更 adjust_discount では整数解が存在しません（有理数上では可解、mod 4 で障害）

Findings (1):
  1. [obstruction / blocking] 整数修復障害（2^2 = 4 で局所非可解） (integer_prime_power_unsolvable)
     at services/ledger/balance.rs:42-58 [observed / static_analysis]
     detail: modulo=4, rational_solution=-1/2, snf_agrees=true

Next Actions (1):
  - [ask_human: review_constraints_or_scope]
    整数制約を見直すか、許容変更に手数料調整フィールドを追加する判断が必要です

Scope: exact_algebraic_model | backends=[snf, integer_obstruction] | freshness=fresh | verified=true
Evidence: .archsig/evidence/h_sol_9f2a4c.json (inspect via `archsig show h_sol_9f2a4c --evidence`)
```

* **v0.6.1 `-H` 出力品質規約**:
  * 欠測スロット（`missing_slots`）および `record_observation` の `suggested_locations`（`path:L1-L2`）を表示する。
  * `solve --why-not` は生 IR AST ダンプや 3 重出力を行わず、表面 DSL 表記（`a.tier >= 1 implies a.balance == 100` 等）で表示する。
  * 小さな配列・小オブジェクト・分岐名・反例引数・`certificates` 要約を展開表示し、SHIGURE 内部マングル名（`v_Schema_Entity_field`, `ext_...` 等）はファイルパス境界を保護したうえで `Entity.field` へ復元する。
  * `solve` の候補表示（`-H`）では `changed_scope` に含まれる実変更スロットのみを `changes:` に表示し、ベースライン値から変化していない `allow` スロットのノイズを除外する。
  * `help` / `status` / `version` / `init` には誤った `[candidate_solution]` タグを出さず、`diff --impact` の `impacted_law_decl` は `[impact / <severity>]` として表示する（JSON 側の `FindingKind` 11 種は非破壊維持）。
  * `plan-obs --test-cases -H` は Given/When/Then の Markdown テスト仕様表を、`tla ingest -H` は反例トレースのタイムライン（`Timeline`）と超過変数一覧を表示する。
  * `archsig explain <handle> -H` は英語統一された 4 セクション（`1. Observed Facts & Sources`、`2. Applicability Checks`、`3. Backends & Evidence Summary`、`4. Re-evaluation & Verification`）で根拠を展開表示し、`ir_sync == "drifted"` 時は冒頭に `WARNING [DRIFTED]` と再実行案内を出す。
