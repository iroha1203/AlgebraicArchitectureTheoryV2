# ArchSig v0.6.0 CLI ワークフロー

## 目次

1. [全 15 コマンド一覧](#1-全-15-コマンド一覧)
2. [共通グローバルフラグ](#2-共通グローバルフラグ)
3. [出力封筒（`archsig.response/1`）・ハンドル・監査証跡](#3-出力封筒archsigresponse1ハンドル監査証跡)
4. [終了コード規約（全 10 種）](#4-終了コード規約全-10-種)
5. [26 種の判定不能理由コード（`UndeterminedCode`）](#5-26-種の判定不能理由コードundeterminedcode)
6. [50 項目の SHIGURE 計算上限（`--limit` / `workspace.limit`）](#6-50-項目の-shigure-計算上限--limit--workspacelimit)

---

## 1. 全 15 コマンド一覧

すべてのオプションは `--flag value` と `--flag=value` の両形式を受け付ける。不正フラグや必須フラグ欠落は `usage`（exit `64`）を返す。

| 区分 | コマンド | 用途と主要構文 |
| --- | --- | --- |
| 準備・保守 | `init` | ワークスペース初期化: `archsig init [--name NAME] [--root PATH] [--dir PATH]` |
| 準備・保守 | `fmt` | 統一 DSL の正規整形・検査: `archsig fmt [--check] [PATHS...]` |
| 準備・保守 | `lock` | `archsig.lock` 管理（既存ズレ時は無断上書きせず停止）: `archsig lock [--check \| --relocate \| --rehash [--anchor "path:L1-L2"]]` |
| 準備・保守 | `record` | 排他ロック＋型検査付きで `.archmap` と `archsig.lock` を原子更新: `archsig record [--map PATH] --origin ID [--mode M --via K] [--at path:L1-L2] [--note TEXT] (--snapshot ID [--extends ID] (--subject ID:TypeRef --set K=V ... \| --candidate [--alias A==B] \| --remove KIND TARGET) \| --interpretation ID --on SNAP --branch ID ... \| --trace ID --on TypeRef[,...] --observing TypeExpr --entry ...)` |
| 準備・保守 | `status` | 入力静的検査・宣言一覧・欠測一覧・鮮度照合を一括実行: `archsig status [--freshness]` |
| 中核計算 | `verify` | ルール検証・値評価・欠測下部分評価・全語安全・閉部分不能証明: `archsig verify [--snapshot ID] [--target DECL]... [--eval VIEW \| --on HANDLE \| --all-words [--entity E] [--param-val K=V] [--dual-probe] \| --closed-scope --expose E... --change C] [--bind P=@snap/subj]` |
| 中核計算 | `solve` | 修復案・最小変更範囲・パレート・障害診断・将来要求耐性探索: `archsig solve --change DECL [--snapshot ID] [--target DECL]... [--bind ...] [--diagnose] [--optimize scope,cost] [--future-req DECL [--req-dir K=V] [--compare-law LAW]] [--rational-relax] [--max-candidates N]` |
| 中核計算 | `compose` | 分担統合・PR 合流・可視性補完・内部置換・段階移行・解像度比較: `archsig compose (--assemble \| --merge H... \| --visibility \| --internal-replace \| --migrate DECL \| --compare-reading) ...` |
| 中核計算 | `triage` | 複数情報源の競合トリアージ・別名文脈同値性解析: `archsig triage [--snapshot ID] [--target DECL]... [--aliases [--correspondence C] [--expose E] [--context-closed]]` |
| 中核計算 | `plan-obs` | 未決ハンドル欠測追跡・複数解釈・最小線形実現・対応表十分性: `archsig plan-obs (--from H \| --interpretation ID [--change C] [--adaptive] \| --from-trace ID [--max-state-dim N] [--compare ID] [--check-minimality] \| --check-fibers --expose E... --target T) ...` |
| 中核計算 | `diff` | 実ファイル変更の影響算出（`--impact`）とスナップショット／候補間差分比較: `archsig diff (--impact [--changed PATH] \| <SNAP1> [<SNAP2> \| --on HANDLE]) [--target DECL]... [--snf-reuse]` |
| 照会・連携 | `show` | 保存済みハンドル・候補割当て・監査証跡の抽出: `archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]` |
| 照会・連携 | `tla` (`export` / `ingest`) | 統一 IR → TLA+/`.cfg`/`tla-mapping.json` 導出と TLC ログ還流: `archsig tla export --law-module MOD --out DIR [--snapshot S \| --on H] [--bound V=A..B] [--param P=A..B] [--check-deadlock true\|false]` / `archsig tla ingest --mapping PATH --tlc-log PATH --map PATH [--snapshot S] [--record-entity E] [--record-subject ID]` |
| 情報 | `version` | バージョン・出力形式・仕様識別子（`archsig/0.6.0`）を返却: `archsig version` |
| 情報 | `help` | 15 コマンドと共通フラグの要約を返却: `archsig help [COMMAND]` |

---

## 2. 共通グローバルフラグ

すべてのコマンドで位置に関係なく指定でき、`crates/cli/src/args.rs` が先読み解釈する。

| フラグ | 説明 | 既定値 |
| --- | --- | --- |
| `--workspace PATH` | `archsig.workspace` ファイルパス | カレントの `archsig.workspace` |
| `--root PATH` | ソースコードルートの上書き | `workspace.root` |
| `--schema PATH` | `.atoms` ファイル（複数回／カンマ区切り可） | `workspace.schemas` |
| `--law PATH` | `.law` ファイル（複数回／カンマ区切り可） | `workspace.laws` |
| `--map PATH` | `.archmap` ファイル（複数回／カンマ区切り可） | `workspace.maps` |
| `--locked` | `archsig.lock` 更新禁止・鮮度不一致で即 exit `65` | 無効 |
| `--no-root` | 実ファイル鮮度照合を省略（`source_freshness: "unchecked"`） | 無効 |
| `--no-cache` | `.archsig/cache/` を使わず全再計算 | 無効 |
| `-H`, `--human` | 人間向け整形出力（`--format human` と同義） | `--format json` |
| `--format json\|pretty\|human` | 標準出力形式（既定は決定論的 1 行 JSON） | `json` |
| `--full-evidence` | 省略せず監査証跡の全量を stdout へ展開 | 無効 |
| `--limit KEY=N` | 50 項目の SHIGURE 計算上限を正整数で変更（複数可） | `workspace` / 既定値 |
| `--timeout DURATION` | 協調打ち切り時間（`500ms`, `30s`, `2m`, `1h`） | 無制限 |
| `--jobs N` | 決定論的並列ワーカー数（出力は `N=1` とバイト一致） | `1` |
| `--max-file-bytes N` | 読込ファイルの最大バイト数上限 | `67108864`（64 MiB） |
| `--out DIR` | `response.json` + `evidence.json`（または TLA+ ファイル）の出力先 | `.archsig/` のみ |
| `--overwrite` | 既存 `--out DIR` の上書きを許可（symlink 上書きは常に禁止） | 無効 |
| `--create-parents` | `--out DIR` 等の不足親ディレクトリを自動作成 | 無効 |
| `--no-fsync` | 保存時の `fsync` 省略（テスト・一時領域向け） | 無効 |
| `--verbose` / `--progress` | 進捗・選択バックエンド情報を stderr へ出力 | 無効 |

---

## 3. 出力封筒（`archsig.response/1`）・ハンドル・監査証跡

すべてのコマンドは標準出力へ単一構造 `archsig.response/1` を返す（`semantics: "archsig/0.6.0"`）。

- **`verdict`（8 種）**: `"established"`, `"refuted"`, `"undetermined"`, `"usage"`, `"invalid"`, `"unsupported"`, `"error"`, `"interrupted"`。
- **計算結果と `null` 規則**: 非計算コマンド（`init` / `fmt` / `lock` / `record` / `status` / `show` / `version` / `help`）や計算開始前エラー（`usage` / `invalid` / `unsupported` / `error`）では `handle`・`evidence_ref`・`proof_scope` は `null`。計算コマンド（`verify` / `solve` / `compose` / `triage` / `plan-obs` / `diff` / `tla export` / `tla ingest`）は結果を `.archsig/store/<handle>.json` と `.archsig/evidence/<handle>.json` へ保存し、`handle`（例: `h_sol_7f3a`）を返す。
- **候補選択とハンドル連鎖**: `candidates[]` を持つハンドルは `h_sol_7f3a#0` のようにインデックス指定でき、`verify --on h#0` / `compose --merge h1#0 h2#0` / `diff v1 --on h#0` / `tla export --on h#0` / `plan-obs --from h` で直接参照できる。入力ファイル変更後に古いハンドルを使うと `stale_handle` として拒否される。
- **`findings[]` の種別（11 種）**: `violation`, `counterexample`, `obstruction`, `conflict`, `missing`, `candidate_solution`, `migration_step`, `visibility_gap`, `regression`, `realization`, `undetermined_reason`。実コードアンカーがある対象には `--root` 有効時に 1-based の `locations[].{path, line_start, line_end, origin_id, origin_mode, origin_kind}` が自動付与される。
- **`next_actions[]`**: `"run_command"`, `"record_observation"`, `"run_tla"`, `"adjust_limit"`, `"ask_human"`（4 関門: `adopt_required_law` / `confirm_observation` / `review_constraints_or_scope` / `choose_among_solutions`）。
- **`proof_scope`**: `scope_kind`（`exact_algebraic_model` / `bounded_model_check` / `partial_evaluation`）、`backends_used`、`source_freshness`（`fresh` / `stale` / `unchecked`）、`applicability_satisfied`、`bounded`、`vacuously_true_empty_fiber`、`reevaluation_verified`、`caveat`。

---

## 4. 終了コード規約（全 10 種）

| 終了コード | `verdict` | 意味 |
| ---: | --- | --- |
| `0` | `established` | 全確定・反証なし、または保守・情報コマンド成功 |
| `1` | `refuted` | ルール違反・反証・競合・解なし・鮮度ずれ・`fmt --check` 差分を検出 |
| `2` | `undetermined` | 未観測依存・空ファイバー・適用条件外・計算上限超過（正常出力） |
| `64` | `usage` | CLI 引数／フラグ組合せ不正、既定スナップショット曖昧 |
| `65` | `invalid` | DSL 構文／型／参照／結論注入エラー、`--locked` 鮮度不一致 |
| `69` | `unsupported` | 未対応の外部連携形式または要求機能 |
| `70` | `error` | I/O 失敗・書込ロック競合・内部エラー |
| `124` | `interrupted` | `--timeout` 超過（`interrupt_kind: "timeout"`） |
| `130` | `interrupted` | `SIGINT` 協調中断（`interrupt_kind: "SIGINT"`） |
| `143` | `interrupted` | `SIGTERM` 協調中断（`interrupt_kind: "SIGTERM"`） |

（出力パイプ切断時のみ POSIX `141` `BrokenPipe` で終了）

---

## 5. 26 種の判定不能理由コード（`UndeterminedCode`）

`verdict: "undetermined"`（exit `2`）時に `findings[].code` へ返る厳密コード一覧:

1. `unobserved_dependency` — 未観測スロット（`missing`）または語長不足への依存（`missing_slots[]` を添付）
2. `guarded_operation_requires_model_check` — ガード付き `operation` への `--all-words` 要求（`tla export` を案内）
3. `nonlinear_point_existence_out_of_scope` — `Q` / `Z` 上の一般非線形多項式に対する有理点／整数点存在判定
4. `integer_inequality_out_of_scope` — `Z` 上の線形不等式修復
5. `rational_change_quantification` — 有理半空間核で展開不能な無限量化
6. `infinite_presentation_not_finitely_reducible` — 有限還元できない無限表示
7. `unsupported_coeff_ring` — 当該演算が非対応の係数環（例: 非体係数の `open_repair` / 3 本 PR 合流、非単項 `Z` 補因子）
8. `quotient_ideal_out_of_scope` — `Z` 上のパラメトリック状態ルール商環所属判定
9. `open_condition_in_interaction` — 開条件 $D(g)$ が本質的に絡む極小不整合解析
10. `unbounded_search_out_of_scope` — `max_steps` / `max_length` 未指定の無界探索
11. `constructible_stratification_out_of_scope` — 構成可能像・層別の次元／構造適用外
12. `finite_enumeration_out_of_scope` — 構造的に非有限な候補空間
13. `universal_ring_out_of_scope` — 全係数環安定性の適用外
14. `non_noetherian_infinite_presentation` — 非 Noetherian 無限表示による Artin 局所同型判定不能
15. `square_zero_condition_violated` — 平方零拡大条件 $M^2 = 0$ の未充足
16. `syzygy_out_of_scope` — 未検証 `Z` 族等の syzygy 適用外
17. `artin_order_out_of_scope` — Artin 探索次数不足または線形前提未充足
18. `diagnostics_stratification_out_of_scope` — 診断層層別の適用外
19. `disconnected_graph_out_of_scope` — 非連結または非単純グラフ
20. `unsupported_completion_class` — 有限表でもアフィンでもない補完式クラス
21. `operator_not_uniquely_determined` — 変更前後の操作作用素が一意に定まらない
22. `operator_revision_reuse_rejected` — 作用素変化により SNF 再利用条件を満たさない
23. `empty_interpretation_fiber` — 観測と整合する解釈分岐が 0 件（`proof_scope.vacuously_true_empty_fiber: true`）
24. `visibility_insufficient` — `expose` の公開値が Law 判定を因子分解するのに不十分
25. `resource_limit_exceeded` — 下記 50 項目の SHIGURE 計算上限超過
26. `applicability_condition_not_met` — その他の明示適用条件未充足

---

## 6. 50 項目の SHIGURE 計算上限（`--limit` / `workspace.limit`）

すべて正整数で設定する（既定値は `crates/common/src/shigure_limits.rs` の定義値）。

| キー | 既定値 | キー | 既定値 |
| --- | ---: | --- | ---: |
| `max_buchberger_pairs` | `4096` | `max_syzygy_pairs` | `4096` |
| `max_fp_points` | `65536` | `max_artin_dim` | `256` |
| `max_constructible_strata` | `128` | `max_image_branches` | `64` |
| `max_image_y_pairs` | `256` | `max_quotient_branches` | `64` |
| `max_quotient_y_pairs` | `256` | `max_congruence_steps` | `10000` |
| `max_hitting_set_steps` | `50000` | `max_hitting_set_results` | `4096` |
| `max_set_partitions` | `4096` | `max_completions` | `4096` |
| `max_revision_completions` | `4096` | `max_obs_realizations` | `256` |
| `max_obs_candidates` | `256` | `max_obs_indices` | `16` |
| `max_subset_steps` | `65536` | `max_support_completions` | `4096` |
| `max_combined_strata` | `128` | `max_word_lift_skeletons` | `256` |
| `max_lift_basis_terms` | `28` | `max_dim_realization_vertices` | `16` |
| `max_diagnostic_partitions` | `128` | `max_enum_points` | `256` |
| `max_rational_root_coeff` | `1000000000` | `max_rational_root_divisors` | `4096` |
| `max_path_candidates` | `512` | `max_affine_mus_records` | `16` |
| `max_mus_records` | `14` | `max_bigint_bits` | `16384` |
| `max_poly_terms` | `16384` | `max_adaptive_states` | `65536` |
| `max_pareto_scopes` | `256` | `max_migration_vertices` | `16` |
| `max_migration_states` | `1024` | `max_treewidth_bag_tuples` | `65536` |
| `max_visibility_candidates` | `16` | `max_visibility_table_rows` | `1024` |
| `max_safe_scheme_word_length` | `16` | `max_safe_scheme_generators` | `128` |
| `max_fitting_minors` | `1024` | `max_nonabelian_group_search` | `65536` |
| `max_open_repair_cells` | `256` | `max_open_repair_scopes` | `64` |
| `max_hankel_words` | `512` | `max_hankel_dim` | `64` |
| `max_int_obs_dim` | `32` | `max_prime_factor_steps` | `65536` |

例: 300 対象以上の大規模 `verify` で全称展開上限を広げる場合は `--limit max_enum_points=512`（または `archsig.workspace` 内に `limit max_enum_points = 512;`）を指定する。
