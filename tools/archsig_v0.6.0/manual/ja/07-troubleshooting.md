# 第 7 章: トラブルシューティング・制約・用語集

この章では、`undetermined`（判定不能）が出たときの原因別対処、既知の適用境界、50 種の SHIGURE 計算上限、よくある落とし穴、および日英用語対応表をまとめます。

---

## 7.1 `undetermined`（判定不能）の理由と対処

SHIGURE エンジンの問いが `undetermined`（終了コード `2`）を返すとき、`answers[].reasons[]` に具体的な理由コードと対処ヒントが入ります。

### よくある 3 大原因

1. **観測不足（`unobserved_dependency`）**: 必要なフィールドが ArchMap に記録されていません。`needed($id)` または `archsig inspect` で欠測スロットを確認し、実コードを読み足して再実行してください。
2. **計算上限の超過（`resource_limit_exceeded`）**: `--shigure-limit` の全 6 カテゴリ 50 キーのいずれかに達すると、終了コード `2`・トップレベル `status: "partial"`・回答 `status: "undetermined"`として `silence_reason.code = "resource_limit_exceeded"` を返します。`details` / `silence_reason` の `limit_name` を確認し、`--shigure-limit <limit_name>=<新しい上限>` で引き上げるか、対象を小さいモジュールへ分割してください。
3. **適用条件外（`applicability_condition_not_met` 等）**: 現行エンジンの決定可能範囲を外れる構文・条件です。暗黙近似は行われないため、理由コードを確認して表現を整理するか、基本チェックの問いや TLA+ 連携へ切り替えます。

### 全 21 種の判定不能理由コード一覧

| 理由コード | 原因 | 推奨アクション |
| --- | --- | --- |
| `unobserved_dependency` | `observed` 座標が未観測（`missing_slots` に列挙） | `needed($id)` / `inspect` で対象スロットを確認し、ソースを読み足す |
| `resource_limit_exceeded` | `--shigure-limit` 全 50 キーのいずれかの計算上限超過（`limit_name` で超過キーを特定） | `--shigure-limit <limit_name>=<値>` で上限を引き上げるか、問題を分割する |
| `applicability_condition_not_met` | 通常ルールからの自動変換の適用外（ガード・不等式・`if`/`match`・量化・`Q` 域外や非リテラル引数の `rat(n,d)` 等）を含む前提未充足 | `--detail full` や `inspect --result DIR --evidence` で `applicability[]` を確認し、表現を見直すか基本チェックへ切り替える |
| `nonlinear_point_existence_out_of_scope` | `Q_points` / `Z_points` 上の非線形多項式の点存在判定 | 制約を線形化・有限境界化するか、`algebraic_closure` または有限体 `Fp_points(p)` 上で切り分けて評価する |
| `unsupported_coeff_ring` | 問いが対応しない係数環の指定（例: 自動変換での `Fp(p)`） | Law の `domain` を対応する係数域（`Q`・`Z`・素数 `Fp(p)`）へ合わせる |
| `quotient_ideal_out_of_scope` | 商環上の ideal 所属判定の適用範囲外（`domain Z` の状態ルール商など） | `domain Q` で表現できる場合は `Q` を使うか、商関係を簡約・分割する |
| `unbounded_search_out_of_scope` | `shigure path` の `length` 省略や `old_word_lift` の `max_length` 省略などの無界探索 | 探索長 `length` / `max_length` を明示するか、変更候補を有限域へ限定する |
| `finite_enumeration_out_of_scope` | 有限列挙・候補空間が理論的または表現上の有限域外 | 候補集合を絞るか ArchMap で追加スロットを確定する（上限超過時は `resource_limit_exceeded`） |
| `open_condition_in_interaction` | 相互作用解析で開条件（`invertible` / 不等条件）が本質的に関与 | 開条件を閉等式または有限ケース検査へ組み替えて再定式化する |
| `universal_ring_out_of_scope` | 全係数安定性チェックの適用外（存在型・未対応非線形等） | 具体的な係数環（`Q`・`Z`・`Fp(p)`）を明示して評価する |
| `unsupported_completion_class` | `shigure_partial` で有限表でもアフィン表示でもない候補空間クラス | `finite_table` または `affine` へ定式化できる範囲へ絞る |
| `operator_not_uniquely_determined` | `shigure_revision` の共通部分から修復作用素が一意に定まらない | 作用素を決定する原始記録を共通部分へ明示的に確定させる |
| `operator_revision_reuse_rejected` | 作用素自体が変わる改訂に SNF 再利用（`force_reuse = true`）を指定した | `force_reuse` を外し、通常の `run` または `reobserve` で作用素から再計算する |
| `infinite_presentation_not_finitely_reducible` | 無限表示で Gröbner 簡約が有限還元できない | 次数制限・有限商の仮定を加えるか、有限表示へ落ちる部分問題へ分割する |
| `non_noetherian_infinite_presentation` | 非 Noetherian 無限表示により有限次試験から局所同型を導けない | 有限生成仮定で切り出せる範囲に限定し、無限表示側の結論は留保する |
| `constructible_stratification_out_of_scope` | 構成可能集合の層別・射影の次元または分岐が適用範囲外 | 層別次元を下げるか、パラメータ断面を固定して評価する |
| `square_zero_condition_violated` | 1 次リフトに必要な平方零条件（`M^2 = 0`）または拡大準同型条件を満たさない | 高次積項を除くか、`extension` の拡大表・次数を見直す |
| `syzygy_out_of_scope` | syzygy 生成族計算の理論的適用域外（未検証 Z 族・非可換など） | 可換環条件と有限生成条件を確認し、Z 上の未検証関係を切り分ける |
| `artin_order_out_of_scope` | Artin 試験の打ち切り次数 `max_order` 不足または線形性前提の適用域外 | `max_order` を見直すか線形性前提を確認する |
| `diagnostics_stratification_out_of_scope` | 診断層構成の理論的適用域外（例: `base_domain = Z`） | `base_domain` に体（`Q` / `Fp(p)`）を使うか不変パラメータを固定する |
| `disconnected_graph_out_of_scope` | `shigure_atlas` 等のグラフが非連結または単純有向グラフ条件外 | 連結成分ごとに別タスクへ分割して解析する |

---

## 7.2 既知の適用境界

次の領域では、ArchSig は誤った判定や暗黙近似を返さず、`undetermined`（exit `2`）または明示的なエラー（exit `65` / `69`）を返します。ルールを無理に弱めず、理由を保ったまま対象を切り分けてください。

- **整数線形不等式の修復・自動変換**: 整数（`Z`）の `<` / `<=` / `>` / `>=` に対する修復探索や SHIGURE 自動変換。
- **参照・所有・集合構造の再配線**: `change` による `Ref` / `owner` / `Map` / subject 構成の変更（有限候補の `design.*` と `assemble` の組合せを除く）。
- **有理数・整数上の非線形点存在判定**: `Q_points` / `Z_points` 上の非線形多項式の解存在判定。
- **通常ルールからの SHIGURE 自動変換の対象外構文**: ガード付き `change`・`when` ガード付き `required law`・不等式・`if`/`match`・量化・非スカラー域。なお `rat(n, d)` 定数は、スカラー域が `Q` で整数リテラル引数（`d > 0`）のときは全 5 自動変換問い・`change` 本体でそのまま計算でき、`Q` 以外の域・非リテラル引数・`d <= 0` の場合のみ適用外となります。
- **`impact` の安全側分類**: 非線形・複雑式・未展開の SHIGURE 宣言は、見落とし防止のため fail-closed で影響側（`affected`）へ分類されます。
- **`tla export` の対象型・構文**: 非スカラー型（`Ref`/`List`/`Set`/`Map`/`Option`/`Data`/`Term`/`Q`/`Fp`/`Text`）や量化・`match`・`let`・関数呼出しを含む宣言は未対応（exit `69`）。

---

## 7.3 SHIGURE 計算上限一覧（全 50 キー）

`--shigure-limit KEY=N` または `archsig.project/1` の `shigure_limits` で正整数を指定できます（`0` や非数値は終了コード `64` で拒否されます）。以下の全 50 キーのいずれかが超過した場合も、統一して終了コード `2`・トップレベル `status: "partial"`・回答 `status: "undetermined"`・`silence_reason.code = "resource_limit_exceeded"`（`limit_name` に該当キー名）を返します。括弧内は既定値です。

| カテゴリ | キー名（既定値） |
| --- | --- |
| 多項式・係数・Gröbner / Syzygy | `max_bigint_bits` (`16384`), `max_poly_terms` (`16384`), `max_buchberger_pairs` (`4096`), `max_syzygy_pairs` (`4096`), `max_lift_basis_terms` (`28`) |
| 構成可能集合・射影・商 | `max_constructible_strata` (`128`), `max_combined_strata` (`128`), `max_image_branches` (`64`), `max_image_y_pairs` (`256`), `max_quotient_branches` (`64`), `max_quotient_y_pairs` (`256`) |
| 点列挙・有理根・経路・語リフト・段階移行計画 | `max_fp_points` (`65536`), `max_enum_points` (`256`), `max_rational_root_coeff` (`1000000000`), `max_rational_root_divisors` (`4096`), `max_path_candidates` (`512`), `max_word_lift_skeletons` (`256`), `max_migration_vertices` (`16`), `max_migration_states` (`1024`), `max_treewidth_bag_tuples` (`65536`) |
| Artin・診断層・次元実現 | `max_artin_dim` (`256`), `max_diagnostic_partitions` (`128`), `max_dim_realization_vertices` (`16`) |
| 複数解釈族・観測選択・適応的修復観測 | `max_obs_realizations` (`256`), `max_obs_candidates` (`256`), `max_obs_indices` (`16`), `max_subset_steps` (`65536`), `max_adaptive_states` (`65536`), `max_pareto_scopes` (`256`) |
| 同値性・部分評価・差分再利用・競合優先度付け・可視性補完・安全スキーム・三重持ち上げ・閉被覆内部置換・有限ハンケル実現・整数障害判定 | `max_congruence_steps` (`10000`), `max_set_partitions` (`4096`), `max_completions` (`4096`), `max_revision_completions` (`4096`), `max_support_completions` (`4096`), `max_hitting_set_steps` (`50000`), `max_hitting_set_results` (`4096`), `max_mus_records` (`14`), `max_affine_mus_records` (`16`), `max_visibility_candidates` (`16`), `max_visibility_table_rows` (`1024`), `max_safe_scheme_word_length` (`16`), `max_safe_scheme_generators` (`128`), `max_fitting_minors` (`1024`), `max_nonabelian_group_search` (`65536`), `max_open_repair_cells` (`256`), `max_open_repair_scopes` (`64`), `max_hankel_words` (`512`), `max_hankel_dim` (`64`), `max_int_obs_dim` (`32`), `max_prime_factor_steps` (`65536`) |

---

## 7.4 よくある落とし穴と回避策

| 落とし穴 | 何が起きるか | 回避策 |
| --- | --- | --- |
| **`on` と `bind` の混同** | `solve(..., on=@v/target)` で `on` は変更 root を選ぶだけで、未束縛の Law パラメータは全 subject（別 snapshot 含む）で全称検査されます。 | 特定個体だけへの制約なら `bind.p=@v/target` を明示します。全個体へのルールなら他個体の反証は正当な検出です。 |
| **`not_applicable` の誤読** | `when` ガードが偽のとき終了コード `0` でも `applicability: "not_applicable"` になります。 | 終了コードだけで「ルールが成立した」とみなさず、`applicability` を確認します。 |
| **`repair` の非一意を修復不能と誤解** | `repair` が `refuted` でも `existence == established` なら「解が複数ある」状態です。 | 複数候補から選ぶ場合は `prepare` → `solve` → `candidate` → `apply` を使います。 |
| **空の候補空間を成立扱いする** | `shigure_robustness` 等で候補空間が空（`vacuously_true_empty_fiber == true`）のとき、形式上は全称成立に見えます。 | 必ず `fiber_non_empty.non_empty` を確認し、空の場合は前提矛盾として原因を調べます。 |
| **結論注入や `Origin.kind` 欠落** | `residual_ideal` や `minimal_supports` 等の結論語を入力へ書いたり、SHIGURE 参照先の `Origin.kind` を省略すると exit `65` で拒否されます。 | ArchMap には原始事実だけを記録し、`Origin.kind` を明示します。 |
| **`Snapshot.candidates` の部分 `cost`** | 一部の候補だけ `cost` を付けると自動変換エラー（exit `65`）になります。 | 候補全員に `cost` を付けるか、全員省略します。 |
| **シェルでの `$id` 展開** | `--ask "need=needed($sh)"` のように二重引用符で書くと、シェルが `$sh` を空文字に展開して構文エラーになります。 | `--ask 'need=needed($sh)'` と単一引用符で囲むか、`--ask-file` を使います。 |
| **旧 snapshot の直接上書き** | 変更後の値を旧 snapshot に上書きすると、変更前後の比較や鮮度検証が壊れます。 | 新しい revision として別 snapshot（または `base` 差分 snapshot）を作り、`reobserve` で比較します。 |

---

## 7.5 日英用語・識別子対応表

| 日本語表記 | 英語表記 | 現行の CLI / DSL / JSON 識別子 | 説明 |
| --- | --- | --- | --- |
| **ArchSig** | ArchSig | `archsig` | アーキテクチャ検証 CLI 本体 |
| **SHIGURE** | SHIGURE | `shigure`, `shigure_*` | 内蔵の代数・制約ソルバエンジン |
| **Atom 定義**（スキーマ） | Atom definition (schema) | `archsig.atom-definition/1` | 観測項目の語彙・型・意味を定める共通スキーマ |
| **Atom**（観測事実） | Atom (observed fact) | `atoms[]` | ソース位置と取得手段を伴う 1 件の原始事実 |
| **ArchMap**（観測データ） | ArchMap (observation snapshot) | `archsig.archmap/2` | 観測事実と競合候補をまとめた JSON スナップショット |
| **Law**（ルール） | Law (rule) | `archsig.law/2` | 仕様・要件・規約・制約・許容変更を一般化して宣言する DSL |
| ルールセット | Rule set (rule module) | `reading <Name>` | Law 内で宣言をまとめる名前空間単位 |
| 成立 / 反証 / 判定不能 | Established / Refuted / Undetermined | `established` / `refuted` / `undetermined` | ArchSig の 3 値判定結果 |
| 判定不能理由 | Undetermined reason | `answers[].reasons[]` | `undetermined` 時に返される原因コードとヒント |
| 事実の区分 | Fact category | `Origin.mode` | `observed` / `proposed` / `specification` の区別 |
| 取得手段 | Acquisition method | `Origin.kind` | `static_analysis` / `runtime_observation` / `llm_candidate` / `human_adopted` |
| 複数情報源の競合候補 | Multi-source conflict candidates | `Snapshot.candidates` | 情報源ごとに食い違う未確認の候補事実 |
| 競合の確認優先度付け | Conflict prioritization | `shigure_multisource`, `triage_items` | 複数情報源の矛盾検出と確認優先項目の算出 |
| 最小の根拠セット | Minimal support set | `minimal_supports`, `min_cost_supports` | 結論を確定するために必要な最小の事実集合 |
| 影響範囲 | Impact scope | `invalidation_cone`, `archsig impact` | コード変更で結果が変わりうるルール・問いの範囲 |
| 変更後の再検証 | Post-change re-verification | `archsig reobserve`, `shigure_revision` | 変更前後のスナップショット比較と判定変化の追跡 |
| 同値性・別名解析 | Equivalence & alias analysis | `shigure_occurrence` | 使用文脈に基づく同一視と分離の解析 |
| 未観測値を含む部分評価 | Partial evaluation with missing values | `shigure_partial` | 欠測を保持した三値論理評価と MUS 抽出 |
| 解の探索ドメイン | Solution search domain | `point_domain` | 解を探す数の範囲（`Q_points`, `Z_points`, `Fp_points(p)`, `algebraic_closure`, `universal_ring`） |
| 解なしの検算証拠 | Unsatisfiability certificate | `empty_witness` | 条件を満たす解が存在しないことを機械検証した証拠 |
| モデル上の検算 | Mathematical model re-evaluation | `mathematical_model_reevaluation` | 数学モデル上での再計算（実コード動作確認とは区別） |
| SHIGURE 計算上限 | SHIGURE resource limits | `--shigure-limit`, `shigure_limits` | 50 種の計算予算・打ち切り上限 |

---

前章: [第 6 章: CLI コマンド・問いリファレンス](06-cli-and-queries.md) | [目次](README.md) | [English Manual](../en/README.md)
