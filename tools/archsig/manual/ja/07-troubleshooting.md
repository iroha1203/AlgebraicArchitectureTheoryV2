# 第 7 章: トラブルシューティング・制約・用語集

[← 第 6 章: CLI コマンドリファレンス](06-cli-and-queries.md) | [目次へ戻る](README.md)

## 1. 全 26 種の判定不能理由（`UndeterminedCode`, exit `2`）

`verdict: "undetermined"`（exit `2`）は実行失敗ではなく、「現時点の観測または適用境界のもとで断定できない」という厳密な出力です。

| コード | 原因と代表的な対処 |
| --- | --- |
| `unobserved_dependency` | 未観測スロット（`missing`）または語長不足。`plan-obs --from <h>` や `missing_slots[]` で不足を特定して `archsig record` で補う |
| `guarded_operation_requires_model_check` | 数値変数や無限型に依存する `when` ガード／分岐付き `operation` へ `verify --all-words` を実行。`archsig tla export` → `tla ingest` へ切り替える（`Bool`/有限 `data` enum のみの制御ガードは単体で判定可） |
| `nonlinear_point_existence_out_of_scope` | 素数冪局所反証および Hensel–Newton 単純根持ち上げの対象外となる `Q`/`Z` 上の一般非線形多項式。問題を線形化・有限化するか手動判断へ回す |
| `integer_inequality_out_of_scope` | `Z` 上の線形不等式修復。`Fp(p)`/`Q` モデル化、有限候補化、または範囲見直しを行う |
| `rational_change_quantification` | 有理半空間核で展開できない無限量化。量化対象を有限化する |
| `infinite_presentation_not_finitely_reducible` | 有限還元できない無限表示 |
| `unsupported_coeff_ring` | 指定演算が非対応の係数環（例: 非体係数の `--closed-scope` / 3 本 PR 合流、複数対象型間での混在など） |
| `quotient_ideal_out_of_scope` | `Z` 上のパラメトリック状態ルール商環所属判定（0 パラメータ `Z` 商環は Strong Gröbner 基底で厳密決定可） |
| `open_condition_in_interaction` | 非ゼロ条件（`!= 0` 等）が本質的に絡むため、最小衝突セットの自動解析対象外 |
| `unbounded_search_out_of_scope` | 探索ステップ数上限が未指定。`migration` の `max_steps` または CLI `--max-steps N` を指定する |
| `constructible_stratification_out_of_scope` | 解空間の形状・次元が自動分類の対象外 |
| `finite_enumeration_out_of_scope` | 候補空間が無限のため有限列挙できない |
| `universal_ring_out_of_scope` | 全数値ドメイン共通の安定性判定の対象外 |
| `non_noetherian_infinite_presentation` | 有限個の条件で表せない無限構造のため局所比較の対象外 |
| `square_zero_condition_violated` | 1 次近似の前提条件（2 次項ゼロ `M^2 = 0`）を満たさない |
| `syzygy_out_of_scope` | 未検証の整数族に対する依存関係持ち上げが対象外 |
| `artin_order_out_of_scope` | 局所展開の次数不足または線形前提の未充足 |
| `diagnostics_stratification_out_of_scope` | 診断の自動層別が対象外（整数基底など） |
| `disconnected_graph_out_of_scope` | 対象グラフが非連結または単純グラフでない |
| `unsupported_completion_class` | 未観測補完の形式が有限表でもアフィンでもない |
| `operator_not_uniquely_determined` | 変更前後の操作作用素が一意に定まらない |
| `operator_revision_reuse_rejected` | 作用素変化により SNF 再利用条件を満たさない（`--snf-reuse` を外して再比較する） |
| `empty_interpretation_fiber` | 観測と整合する解釈分岐が 0 件（`proof_scope.vacuously_true_empty_fiber: true`）。前提または観測の矛盾を見直す |
| `visibility_insufficient` | `expose` 公開値が Law 判定に不十分。`archsig compose --visibility` で最小追加公開を求める |
| `resource_limit_exceeded` | 下表 50 項目の計算上限超過（例: 300 対象以上の全称 `verify` で `max_enum_points=256` 超過時は `--limit max_enum_points=512` を指定） |
| `applicability_condition_not_met` | その他の明示適用条件未充足（`findings[].detail` の具体理由を確認） |

## 2. 5 つの混同禁止ルール

1. **未観測（`missing`）≠ `0` / `false` / `[]` / `none`**
2. **モデル上の候補存在 ≠ `Q` 点 / `Z` 点の実在**
3. **複数解あり ≠ 解なし（`refuted`）**
4. **空ファイバー（整合分岐 0 件）≠ 全解釈成立**
5. **モデル上の検算（`exact_algebraic_model` / `bounded_model_check`）≠ 実コード動作証明**

## 3. 全 50 項目の SHIGURE 計算上限（`--limit KEY=N`）

| キー | 既定 | キー | 既定 |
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

## 4. よくあるエラーと対処（`invalid` / `usage`）

- **`missing_inputs`（exit `65`）**: `archsig init` 直後の `archsig.workspace` は `schemas []; laws []; maps [];` が空です。最初の `.atoms` / `.law` / `.archmap` を作成して `archsig.workspace` に登録（または `--schema` / `--law` / `--map` を明示）してから `record` や計算コマンドを実行してください。
- **`conflicting_flags`（exit `64`）**: 選択モードと両立しないフラグが併用されています（例: `--max-violations` と `--all-violations`、`--why-not` と `--diagnose`/`--optimize`、`--closed-scope` や `--aliases` なしの `--expose`）。`archsig <COMMAND> --help` でモード別の利用可能オプションを確認してください。
- **`subject_type_mismatch`（exit `65`）**: 同一スナップショットまたは `extends` 親チェーン上に既存の `subject` に対し、異なるエンティティ型で再記録しようとしました。元の型を維持するか別の `subject` ID を使ってください。
- **`conclusion_injection`（exit `65`）**: `is_violation`, `has_mismatch`, `verdict`, `obstruction`, `residual_ideal` 等の結論・診断識別子が `.atoms` / `.archmap` に含まれています（`.law` は対象外、`is_valid` 等の業務状態名は許容）。生の観測状態・パラメータ名へ変更し、`fix` 指定フィールドを `allow` で変更しないようにしてください。
- **`lock_stale`（exit `65`） / `archsig lock` の exit `1`**: 参照ファイルが編集・行移動されています。`archsig status --freshness` と `archsig diff --impact` で変更内容を確認し、行移動だけなら `archsig lock --relocate`、内容変更（`stale_content`）は対象行を確認したうえで意味変化があれば `v2 extends v1` を記録し、意味不変を確認できたアンカーだけ `archsig lock --rehash --anchor "rel/path:L1-L2"` で個別更新してください。
- **`ambiguous_default_snapshot`（exit `64`）**: 枝分かれしたスナップショット DAG があります。`--snapshot <ID>` を明示するか、`archsig.workspace` に `default_snapshot <ID>;` を設定してください。
- **`stale_handle`（exit `65`）**: 入力ファイル変更後に古いハンドル `h_...` を参照しています。現在の入力で再計算してください。
- **`why_not_*`（`solve --why-not` の exit `1`）**: 特定の割当案に対する却下理由を短絡せず一括報告します。`why_not_fix_violated`（`fix` 対象の変更）、`why_not_allow_out_of_scope`（`allow` の像で到達不能。未指定の連動スロット固定が原因なら `detail.pinned_unspecified_slots` に表示）、`why_not_goal_violated`（`goal` / `invertible` 違反）、`why_not_invariant_violated`（保存ルール違反）を確認してください。
- **`tower_lim1_obstruction`（`compose --migrate` の exit `1` / `solve --diagnose` 診断）**: 有限ステップ単体ではそれぞれ解けても、連鎖全体を一貫してつなぐ大域解が存在しない状態です。対応する遷移係数や補償則を見直してください。
- **`guarded_op_domain_conflict` / `normalization_section_missing` / `normalization_info_loss`（`triage --aliases`）**: 条件付き操作の適用可否（`when` 成立有無）や後続状態の観測値が統合候補ペアで食い違う場合は反証（`refuted`）、統合自体は可能でも一意な代表値を選べない場合や背後に隠れた自由度（`|K_Y| > 1`）が残る場合は補助診断が記録されます。前提条件や正規化規則を見直してください。
- **`symmetry_lift_h2_obstruction`（`compose --merge` / `--assemble` / `--migrate` の exit `1`）**: 個別の切替・フェイルオーバー自体は成立しても、複数ステップを往復合成すると元の状態と整合しなくなる障害です（`evidence.json` の `holonomy_h2` に失敗手順 `failing_word` を記録）。切替辺やノード間の補償写像を見直してください。
- **`modular_domain_expansion_leak`（`compose --compare-reading --coeff-target` の exit `1`）**: 整数・有理仕様を剰余系（`Fp(p)` 等）へ丸めた際、本来排他的な操作ガードが同時成立するすり抜け入力が発生した、または出力値が一意に定まらなくなった状態です。`detail.leaked_witness_vectors` を確認し、ガード条件または値変換を見直してください。
- **`derived_intersection_tor1_nonzero`（`solve --diagnose` の warning 診断）**: 共通解自体は存在しても複数ルールが冗長に重なっており、わずかな仕様変更で解が消滅しやすい状態です（`detail.witness_polys` と `evidence.json` の `derived_tor1` を参照）。ルール間の重複や従属制約を整理してください。
- **`spectral_mode_mismatch` / `spectral_monodromy_obstruction`（`compose --compare-reading` の exit `1` / `plan-obs --interpretation` の warning 診断）**: 線形遷移の固有モードが粗い仕様と細かい実装で一致しない（`spectral_mode_mismatch`）、またはパラメータ変化に伴って固有モードが入れ替わり単一の安定モードを選べない状態です（`spectral_monodromy_obstruction`）。線形遷移規則または分岐パラメータ条件を見直してください。
- **`duplicate_field_assignment` / `cross_origin_overwrite_blocked`（exit `65`）**: 同一の `subject`/`update` ブロック内での重複スロット代入、または同一スナップショット内で `static_analysis` / `human_adopted` の確定値へ異なる値の `llm_candidate` を上書きしようとすると拒否されます。`.archmap` の手編集ではなく `archsig record` 経由で記録し、食い違いは `--candidate` で併存させて `archsig triage`（複数観測者間は `triage --compare` → `record --adopt`）で解決するか、新スナップショット（`--extends`）へ記録してください。
- **`goal_references_pre_state_of_allowed_slot` / `out_of_scope_subject_violations`（`solve` の exit `1`）**: `change` ブロック内の `goal`/`invertible` で `allow` 対象フィールドにプライム（`'`）を付け忘れると事前状態が制約され即座に不成立になるため、事後状態は `x.f'` と明記します。複数個体が同時に違反しているときに単一引数 `change` を実行した場合は、独立修復できるケースでは `solve --each-violating` を利用するか、出力された `next_actions` の個体別 `--bind p=@snap/subj` コマンドに沿って修復してください。
- **部分グラフ DAG キャッシュ（`.archsig/cache/subgraph/`）**: 一部のパッチ編集後も未編集パッチ要約を決定論的に再利用します（`--no-cache` 実行時と stdout / `evidence.json` は 1 バイト単位で同一）。

## 5. 実践モデリング＆パフォーマンス・チューニング指針

ArchSig の精度と高速性を実戦コードベースで最大限引き出すための 7 つの設計習慣です。

1. **ファイル／クラス単位で `subject` を分ける**: 監査証跡の `locations[]` でピンポイントのファイル・1-based 行範囲を得るため、複数ファイルの事実を 1 つの `subject` にまとめず、ファイルまたはコンポーネント単位で `subject` を分離します。
2. **スナップショット起点オリジンには変更頻度の低いファイルを割り当て、PR 差分はハンク行粒度で渡す**: `snapshot v1 by o_base` の起点 `o_base` に頻繁に編集される機能ファイルを置くと、そのファイル変更時に `plan-obs --test-cases --from-diff` が全ルールへ波及します。起点は `package.json`・`Cargo.toml`・`config/manifest.yaml` などの変更頻度の低いファイルにし、各ファイル固有のオリジンは `subject x: T by o_file` で個別に紐づけたうえで、PR 差分では `git diff -U0 | archsig diff --impact --changed-diff -` を使ってアンカー外ハンクの不要な波及を抑えます。
3. **大規模な二重 `forall` は外側量化子を引数へリフトする**: 数百〜数千エンティティ規模で `invariant check(s: System) { forall m in owned<Module>(s). forall d in owned<Dependency>(s). ... }` とネストすると 1 式あたりの評価ステップ上限に当たりやすく並列化も効きにくくなります。外側を引数へ展開した `invariant check(s: System, m: Owned<Module, s>) { forall d in owned<Dependency>(s). ... }` に書くと、各タプルで評価ステップが独立し `--jobs N` 並列実行も最大限に効きます（出力は 1 バイト単位で決定論一致）。
4. **257 対象以上の大規模ワークスペースでは `--limit max_enum_points` と `--jobs` を併用する**: 既定 `max_enum_points = 256` を超えるモデルでは `--limit max_enum_points=4096 --jobs 4` のように明示引き上げします（プロジェクト恒久設定は `archsig.workspace` の `limit max_enum_points = 4096;`）。
5. **本番制約・対照実験・ガード付き操作はモジュール分離し、必須と推奨は `required` / `optional` で分ける**: 異なる目的のルールを別 `law` モジュールへ分け、`--law-module <Mod>`（`compose --merge --law-module` 含む）で明示的にスコープ指定します。本番硬化プロファイルでは必須要件を `invariant required`、フレームワークの開発用デフォルト設定との差分確認や推奨事項を `invariant optional` に分け、`verify --include-optional` で非ブロッキング警告として併記監査することで過剰な誤検知による CI ブロックを避けられます。
6. **機械抽出事実は `static_analysis`、意味読解は `llm_candidate` へ分離し、複数観測者で収束させる**: `static_analysis` を土台にすることで異なる取得手段による上書き防止（`cross_origin_overwrite_blocked`）が働きます。曖昧な意味スロットで複数観測者の判定が割れた場合は `archsig triage --compare` で判定反転箇所を抽出し、運用境界を明文化して人間が確認した選択を `archsig record --adopt` で `observed via human_adopted` へ昇格させます。
7. **増分検証（`verify --from-diff`）の適用特性を踏まえて使い分ける**: 少数の軽量な単一スカラー不変条件だけのワークスペースでは全件 `verify` 自体が非常に高速なため、ベースライン読込等の固定費が支配的になり `verify --from-diff` が全件 `verify` と同水準になることがあります（結果は全件 `verify` と 100% 一致します）。増分ワークフローは、ペアワイズ・多重全称評価などの高負荷モデルでの再検証高速化、`plan-obs --test-cases --from-diff` による QA テスト仕様の圧縮、および影響宣言と未モデル化変更パスの精密な切り分けで最も高い効果を発揮します。

## 6. 日英用語対応表

| 日本語 | 英語 / 識別子 | 説明 |
| --- | --- | --- |
| AAT（代数的アーキテクチャ論） | AAT (Algebraic Architecture Theory) | Atom と Law からアーキテクチャの幾何を構成する理論 |
| SHIGURE | SHIGURE | スキームやスタックを取り入れた最新版 AAT |
| SHIGURE エンジン | SHIGURE engine | SHIGURE の Rust 実装 |
| ArchSig | ArchSig | SHIGURE エンジンを搭載した CLI ツール |
| スキーマ / Atom 定義 | Schema (`*.atoms`) | 共通型・意味・所有・アラインメント |
| 設計ルール / Law | Law (`*.law`) | 7 プリミティブによる設計仕様 |
| 観測データ / ArchMap | ArchMap (`*.archmap`) | 由来・行アンカー付き観測事実と候補・分岐・トレース |
| 成立 / 反証 / 判定不能 | `established` / `refuted` / `undetermined` | 3 値判定コード |
| 事実の区分 | `observed` / `proposed` / `specification` | `Origin.mode` |
| 取得手段 | `static_analysis` / `runtime_observation` / `llm_candidate` / `human_adopted` | `Origin.kind` |
