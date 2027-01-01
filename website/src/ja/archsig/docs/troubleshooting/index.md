---
layout: archsig.njk
lang: ja
navSection: docs
docsLayout: true
title: "トラブルシューティング — ArchSig v0.6.1"
heading: "トラブルシューティング・制約・用語集"
eyebrow: "DOCS // TROUBLESHOOTING"
description: "ArchSig v0.6.1 の診断リファレンス：全 26 種の判定不能理由（UndeterminedCode）、5 つの混同禁止ルール、全 50 項目の SHIGURE 計算上限、よくあるエラー、実践スケーリング 7 箇条、配布アーカイブ検証、日英用語対照表。"
order: 266
llmsLabel: "ArchSig Docs: Troubleshooting & Limits (JA)"
---

> **このページでわかること**: `undetermined`（exit `2`）が出たときの原因と対処法、計算上限の調整方法、よくある CLI / DSL エラーの解決手順、実戦リポジトリ向けのスケーリング 7 箇条、配布アーカイブのチェックサム検証手順を引けます。全 26 種の判定不能コード、全 50 個の `--limit` キー、日英用語対照表をここにまとめています。

## 1. 全 26 種の判定不能理由（`UndeterminedCode`, exit `2`）

`verdict: "undetermined"`（exit `2`）はクラッシュではありません。情報が足りないか、明示的な計算境界に達したため、ArchSig が推測せずに正直に止まった結果です。該当する `code` を下から引いてください。

| コード | 起きていることと対処法 |
| --- | --- |
| `unobserved_dependency` | 未観測スロット（`missing`）・`complete` の未記録・トレース不足がある。`missing_slots[]` や `plan-obs --from <h>` で不足箇所を確認し、`archsig record` で補う。 |
| `guarded_operation_requires_model_check` | 数値変数や無限型に依存する `when` ガード／分岐付きの `operation` に `verify --all-words` を実行した。`archsig tla export` → `tla ingest` へ切り替える（`Bool`/有限 `data` enum だけの制御ガードは単体で判定可）。 |
| `nonlinear_point_existence_out_of_scope` | 素数冪局所反証および Hensel–Newton 単純根持ち上げの範囲外となる `Q`/`Z` 上の非線形多項式。問題を線形化・有限化するか手動判断へ回す。 |
| `integer_inequality_out_of_scope` | `Z` 上の線形不等式修復。`Fp(p)`/`Q` でモデル化する、有限候補に分ける、または制約範囲を見直す。 |
| `rational_change_quantification` | 有理半空間核で展開できない無限量化が含まれる。量化対象を有限化する。 |
| `infinite_presentation_not_finitely_reducible` | 有限個にまとめられない無限表示になっている。 |
| `unsupported_coeff_ring` | 指定した演算が推論された係数環に対応していない（例: 非体係数 `Z` での `--closed-scope` や 3 本 PR 合流）。 |
| `quotient_ideal_out_of_scope` | `Z` 上のパラメトリック状態ルール商環所属判定は対象外（0 パラメータの `Z` 商環は Strong Gröbner 基底で厳密決定可）。 |
| `open_condition_in_interaction` | 非ゼロ条件（`!= 0`、`D(g)`）が本質的に絡むため、最小衝突セット（MUS）の自動解析対象外。 |
| `unbounded_search_out_of_scope` | 探索ステップの上限が未指定。`migration` に `max_steps` を書くか `--max-steps N` を指定する。 |
| `constructible_stratification_out_of_scope` | 解空間の形状や次元が自動分類の対象外。 |
| `finite_enumeration_out_of_scope` | 候補空間が無限のため有限列挙できない。 |
| `universal_ring_out_of_scope` | すべての数値ドメイン共通の安定性判定は対象外。 |
| `non_noetherian_infinite_presentation` | 有限個の条件で表せない無限構造のため局所比較の対象外。 |
| `square_zero_condition_violated` | 1 次近似の前提条件（2 次項ゼロ `M^2 = 0`）を満たさない。 |
| `syzygy_out_of_scope` | 未検証の整数族に対する依存関係持ち上げは対象外。 |
| `artin_order_out_of_scope` | 局所展開の次数が足りないか、線形前提を満たしていない。 |
| `diagnostics_stratification_out_of_scope` | 診断の自動層別が対象外（整数基底など）。 |
| `disconnected_graph_out_of_scope` | 対象グラフが非連結、または単純グラフではない。 |
| `unsupported_completion_class` | 未観測補完の形が有限表でもアフィンでもない。 |
| `operator_not_uniquely_determined` | 変更前後の操作作用素が一意に決まらない。 |
| `operator_revision_reuse_rejected` | 作用素の変化により SNF 再利用条件を満たさない。`--snf-reuse` を外して再実行する。 |
| `empty_interpretation_fiber` | 観測と整合する解釈分岐が 0 件（`proof_scope.vacuously_true_empty_fiber: true`）。前提または観測の矛盾を見直す。 |
| `visibility_insufficient` | `expose` で公開している項目だけでは Law を判定できない。`archsig compose --visibility` で最小の追加公開項目を求める。 |
| `resource_limit_exceeded` | 下表の 50 項目の計算上限に達した（例: 257 対象以上の全称 `verify` で `max_enum_points=256` を超えた場合は `--limit max_enum_points=512` を指定）。 |
| `applicability_condition_not_met` | その他の明示的な適用条件を満たしていない（`findings[].detail` の具体理由を確認）。 |

## 2. 5 つの混同禁止ルール

1. **未観測（`missing`）≠ `0` / `false` / `[]` / `none`**
2. **モデル上の複素・代数候補の存在 ≠ `Q` 点 / `Z` 点の実在**
3. **複数解あり（2 件以上の候補）≠ 解なし（`refuted`）**
4. **空ファイバー（整合分岐 0 件）≠ 全解釈成立**
5. **モデル上の検算（`exact_algebraic_model` / `bounded_model_check`）≠ 実コード動作の無条件証明**

## 3. 全 50 項目の SHIGURE 計算上限（`--limit KEY=N`）

どの項目も `archsig.workspace` の `limit KEY = N;` または複数回指定できる `--limit KEY=N` フラグで上書きできます。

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

## 4. よくあるエラーと対処法（`invalid` / `usage`）

- **`missing_inputs`（exit `65`）**: `archsig init` 直後の `archsig.workspace` は `schemas []; laws []; maps [];` が空です。最初の `.atoms` / `.law` / `.archmap` を作って `archsig.workspace` に登録（または `--schema` / `--law` / `--map` を指定）してから `record` や計算コマンドを実行してください。
- **`conflicting_flags`（exit `64`）**: 両立しないモードのフラグを同時に指定しています（例: `--max-violations` と `--all-violations`、`--why-not` と `--diagnose`/`--optimize`、`--closed-scope` や `--aliases` なしの `--expose`）。`archsig <COMMAND> --help` で組み合わせを確認してください。
- **`subject_type_mismatch`（exit `65`）**: 同じスナップショットまたは親の `extends` チェーンに既にある `subject` へ、別のエンティティ型で再記録しようとしました。元の型を保つか、別の `subject` ID を使ってください。
- **`conclusion_injection`（exit `65`）**: `is_violation`, `has_mismatch`, `verdict`, `obstruction`, `residual_ideal` のような結論・診断名が `.atoms` / `.archmap` に含まれています（`.law` は対象外、`is_valid` などの通常の業務名は可）。生の観測名へ変え、`fix` 指定フィールドを `allow` で書き換えないようにしてください。
- **`lock_stale`（exit `65`） / `archsig lock` の exit `1`**: 参照先のファイルが編集・行移動されています。`archsig status --freshness` と `archsig diff --impact` で中身を見て、単なる行移動なら `archsig lock --relocate`、内容変更（`stale_content`）は対象行を確認して意味変化があれば `v2 extends v1` を記録し、意味不変と確認できた箇所だけ `archsig lock --rehash --anchor "rel/path:L1-L2"` で更新してください。
- **`ambiguous_default_snapshot`（exit `64`）**: スナップショット履歴が枝分かれして最新の先端が複数あります。`--snapshot <ID>` を指定するか、`archsig.workspace` に `default_snapshot <ID>;` を書いてください。
- **`stale_handle`（exit `65`）**: 入力 DSL を編集したあとに古いハンドル `h_...` を使おうとしました。最新の入力で再実行してください。
- **`why_not_*`（`solve --why-not` の exit `1`）**: 手元の変更案が却下された理由を途中で止めずにすべて返します。`why_not_fix_violated`（`fix` 対象の変更）、`why_not_allow_out_of_scope`（`allow` の範囲外。未指定の連動スロット固定が原因なら `detail.pinned_unspecified_slots` に表示）、`why_not_goal_violated`（`goal` / `invertible` 違反）、`why_not_invariant_violated`（保存ルール違反）を確認してください。
- **`tower_lim1_obstruction`（`compose --migrate` の exit `1` / `solve --diagnose` 診断）**: 有限ステップ単体では解けても、連鎖全体を一貫してつなぐ大域解が存在しない状態です。遷移係数や補償ルールを見直してください。
- **`guarded_op_domain_conflict` / `normalization_section_missing` / `normalization_info_loss`（`triage --aliases`）**: `when` ガードの成立有無や後続状態の観測値が統合候補ペアで食い違うと反証（`refuted`）になります。統合自体は可能でも一意な代表値を選べない場合や背後に自由度（`|K_Y| > 1`）が残る場合は補助診断が記録されます。
- **`symmetry_lift_h2_obstruction`（`compose --merge` / `--assemble` / `--migrate` の exit `1`）**: 個別の切替やフェイルオーバーは通っても、複数ステップを往復合成すると元の状態と整合しなくなる障害です（`evidence.json` の `holonomy_h2` に失敗手順 `failing_word` を記録）。
- **`modular_domain_expansion_leak`（`compose --compare-reading --coeff-target` の exit `1`）**: 整数・有理仕様を剰余系（`Fp(p)` 等）へ丸めた結果、排他的な操作ガードが同時成立するすり抜け入力（`detail.leaked_witness_vectors`）が生じた、または出力値が一意に定まらなくなった状態（`value_map_descends: false`）です。
- **`derived_intersection_tor1_nonzero`（`solve --diagnose` の warning 診断）**: 共通解はあっても複数ルールが冗長に重なっており、少しの仕様変更で解が消えやすい状態です（`detail.witness_polys` と `evidence.json` の `derived_tor1` を参照）。
- **`spectral_mode_mismatch` / `spectral_monodromy_obstruction`（`compose --compare-reading` の exit `1` / `plan-obs --interpretation` の warning 診断）**: 線形遷移の固有モードが粗い仕様と細かい実装で一致しない、またはパラメータ変化で固有モードが入れ替わり単一の安定モードを選べない状態です。
- **`duplicate_field_assignment` / `cross_origin_overwrite_blocked`（exit `65`）**: 同一の `subject`/`update` ブロック内での重複スロット代入、または同一スナップショット内で `static_analysis` / `human_adopted` の確定値へ異なる値の `llm_candidate` を上書きしようとすると拒否されます。`.archmap` の手編集ではなく `archsig record` 経由で記録し、食い違いは `--candidate` で併存させて `archsig triage`（複数観測者間は `triage --compare` → `record --adopt`）で解決するか、新スナップショット（`--extends`）へ記録してください。
- **`goal_references_pre_state_of_allowed_slot` / `out_of_scope_subject_violations`（`solve` の exit `1`）**: `change` ブロック内の `goal`/`invertible` で `allow` 対象フィールドにプライム（`'`）を付け忘れると事前状態が制約され即座に不成立になるため、事後状態は `x.f'` と明記します。複数個体が同時に違反しているときに単一引数 `change` を実行した場合は、独立修復できるケースでは `solve --each-violating` を利用するか、出力された `next_actions` の個体別 `--bind p=@snap/subj` コマンドに沿って修復してください。
- **部分グラフ DAG キャッシュ（`.archsig/cache/subgraph/`）**: 一部のパッチ編集後も未編集パッチの要約を決定論的に再利用します（`--no-cache` 実行時と stdout / `evidence.json` は 1 バイト単位で同一）。

## 5. 実践モデリング＆スケーリング早見表

小規模プロトタイプから数百ファイル規模の本番リポジトリへ展開する際の 7 つの実践ポイントです。

| 目的 | 推奨する設計・運用 | 主な指定・構文 |
| --- | --- | --- |
| 違反の行位置をピンポイント化 | 複数ファイルを 1 つにまとめず、ファイル／コンポーネント単位で `subject` を分ける。 | `subject x: T by o_file` |
| PR 差分の不要な波及を防止 | スナップショット起点（`o_base`）は変更頻度の低いマニフェストに置き、PR 差分はハンク行粒度で渡す。 | `git diff -U0 \| archsig diff --impact --changed-diff -` |
| 大規模な二重 `forall` を高速化 | 外側量化子を不変条件の引数へリフト（例: `invariant check(s: System, m: Owned<Module, s>)`）し、タプル単位で決定論並列化する。 | `--jobs N` |
| 257 対象以上の全称検証 | 既定 `max_enum_points = 256` を引き上げて `--jobs` と併用する（恒久設定は `archsig.workspace`）。 | `--limit max_enum_points=4096 --jobs 4` |
| 必須ゲートと推奨監査を分離 | 役割別に `law` モジュールを分け、必須要件（`required`）と推奨・開発既定値確認（`optional`）を分離する。 | `--law-module`, `verify --include-optional` |
| 事実保護と複数観測者の収束 | 機械抽出は `static_analysis`（`cross_origin_overwrite_blocked` 有効化）、AI 読解は `llm_candidate` へ分離し、分裂時は比較・昇格する。 | `triage --compare` → `record --adopt` |
| 全件 `verify` と増分検証の使い分け | 小規模なスカラー規約は全件 `verify` で十分高速。増分経路は高負荷な多重全称モデル、差分 QA テスト圧縮、未モデル化変更（`unmodeled_changed_path`）の切り分けで効果を発揮する。 | `verify --from-diff`, `--test-cases --from-diff` |

## 6. 配布アーカイブとチェックサム検証

ArchSig `v0.6.1` の GitHub Releases では、以下 4 環境のビルド済みアーカイブと `SHA256SUMS.txt` を配布しています。

- `archsig-v0.6.1-linux-x86_64.tar.gz`（Linux x86_64）
- `archsig-v0.6.1-linux-arm64.tar.gz`（Linux arm64）
- `archsig-v0.6.1-macos-arm64.tar.gz`（macOS Apple Silicon。Intel x86_64 macOS の場合は `tools/archsig/` で `cargo build --release` によりソースからビルドしてください）
- `archsig-v0.6.1-windows-x86_64.zip`（Windows x86_64）

展開前に `SHA256SUMS.txt` でハッシュを検証してください。

```sh
# Linux
sha256sum -c SHA256SUMS.txt --ignore-missing

# macOS（Apple Silicon）
shasum -a 256 -c SHA256SUMS.txt --ignore-missing
```

## 7. 日英用語対照表

| 日本語 | 英語 / 識別子 | 説明 |
| --- | --- | --- |
| AAT（代数的アーキテクチャ論） | AAT (Algebraic Architecture Theory) | Atom と Law からアーキテクチャの幾何を構成する理論 |
| SHIGURE | SHIGURE | スキームやスタックを取り入れた最新版 AAT |
| SHIGURE エンジン | SHIGURE engine | SHIGURE の Rust 実装 |
| ArchSig | ArchSig | SHIGURE エンジンを搭載した CLI ツール |
| スキーマ / Atom 定義 | Schema (`*.atoms`) | 共通型・意味・所有・アラインメント |
| 設計ルール / Law | Law (`*.law`) | 7 プリミティブによる設計仕様 |
| 観測データ / ArchMap | ArchMap (`*.archmap`) | 外部の観測者が記録した由来・行アンカー付き観測事実と候補・分岐・トレース |
| 成立 / 反証 / 判定不能 | `established` / `refuted` / `undetermined` | 3 値判定コード |
| 事実の区分 | `observed` / `proposed` / `specification` | `Origin.mode` |
| 取得手段 | `static_analysis` / `runtime_observation` / `llm_candidate` / `human_adopted` | `Origin.kind` |
