---
name: archsig-observe
description: Read a repository's implementation and requirement sources to create, reuse, or update ArchSig 0.6.0 unified DSL inputs (archsig.workspace, .atoms, .law, .archmap) with provenance anchors, then drive all 15 ArchSig CLI commands (init, fmt, lock, status, record, verify, solve, compose, triage, plan-obs, diff, show, tla export/ingest, version/help) using the built-in SHIGURE solver engine for architecture verification, repair search, multi-PR composition, source triage, freshness checks, impact analysis, and optional TLA+ (TLC) round-trip verification. Use when asked to model architecture semantics, verify design rules against code, explore repairs or staged migrations, triage conflicting sources, or re-verify changes with ArchSig.
compatibility: Requires a single archsig 0.6.0 binary (semantics archsig/0.6.0) matching the host OS/CPU. No Python or external runtime required.
---

# ArchSig Observe

対象リポジトリと「理解したいこと・実現したい変更」から、使用文脈を読んだ統一 DSL の基本入力——ワークスペース定義（`archsig.workspace`）・スキーマ（`*.atoms`）・設計ルール（`*.law`）・観測データ（`*.archmap`）——を作成・更新し、`archsig` 0.6.0 バイナリ（代数・制約ソルバエンジン **SHIGURE** 内蔵）で設計ルール検証・修復案探索・複数変更統合・競合トリアージ・根拠鮮度照合・影響範囲分析・変更後の差分比較を実行する。

## 1. バンドルと CLI の確認

本ファイルの配置を基準に `skill`、利用者が指定した実行ファイルを `cli`、生成物用の書込み可能な作業領域を `work` として固定する。対象ソースのディレクトリと `work` は分ける。

```sh
bundle='/path/to/extracted-bundle'
work='/path/to/observation-output'
skill="$bundle/skills/archsig-observe"
cli="$bundle/bin/archsig"
"$cli" version
```

- `format: "archsig.response/1"`、`semantics: "archsig/0.6.0"`、`"version": "0.6.0"` を確認する（Windows では `archsig.exe`）。
- 開発ビルドを使う場合は `cli` に指定済みの `archsig` バイナリをそのまま設定する。
- バイナリが不在・非対応の場合は未検証と報告し、別パスの自動探索やビルドで補わない。
- 相対リンクは本ファイル基準、同梱資産は `$skill/assets/` 基準で参照する。Python は使用しない。

## 2. 参照文書の読込条件

作業フェーズに応じて、必要な参照文書を直接読み込む。

| 場面 | 読む文書 |
| --- | --- |
| CLI 全 15 コマンド・共通フラグ・ハンドル連鎖・`archsig.response/1`・終了コード 10 種・判定不能理由 26 種・SHIGURE 計算上限 50 項目を確認するとき | [CLI ワークフロー](references/cli-workflow.md) |
| 統一 DSL 5 種別（`.workspace`/`.atoms`/`.law`/`.archmap`/`archsig.lock`）・7 プリミティブ・`Origin` 区分・`candidate`/`interpretation`/`trace`・`archsig fmt` を確認するとき | [統一入力スキーマと DSL](references/inputs-and-dsl.md) |
| 利用目的ごとに 6 つの計算コマンド（`verify`/`solve`/`compose`/`triage`/`plan-obs`/`diff`）とコンパイラの自動バックエンド選択・適用境界を決めるとき | [目的別ルーティングと SHIGURE 運用](references/shigure-routing.md) |
| コードの使用文脈読解・`archsig lock` 鮮度管理（`--relocate`/`--rehash`/`--locked`）・`diff --impact`・同値性・5 つの混同禁止規律を確認するとき | [観測規律と実践手順](references/observation-discipline.md) |
| 既存静的解析ツールとの分業取り込み（`static_analysis`）・結論注入防止・`candidate` 競合トリアージ手順を確認するとき | [既存静的解析ツールとの連携・競合トリアージ手順](references/static-analysis-intake.md) |
| ガード付き操作の TLA+（TLC）仕様導出（`tla export`）と反例トレース還流（`tla ingest`）を行うとき | [TLA+（TLC）との双方向連携手順](references/tla-bridge.md) |
| `init` → `record` → `lock` → `status` → `verify` → `solve` → `verify --on` → `diff` の反復手順と分担モデル統合を行うとき | [基本反復ループと分担モデル統合](references/common-loop.md) |

## 3. 責務境界と非妥協規律

各層に置くものと禁止事項を厳守する。

| 層 | 置くもの | 絶対に置かないもの |
| --- | --- | --- |
| **スキーマ / Atom 定義** (`*.atoms`) | コード実体から独立した共通語彙・型・`StringLit` 意味説明・所有・アラインメント | 観測値、診断結果、SHA-256 手書き、結論識別子 |
| **設計ルール / Law** (`*.law`) | 7 プリミティブ（`view`, `expose`, `invariant`, `operation`, `change`, `correspondence`, `migration`） | 特定スナップショットの実測値直書き、結果ハンドル、行列などの内部表現 |
| **観測データ / ArchMap** (`*.archmap`) | 行範囲アンカー（`@ "rel/path:L1-L2"`）と区分・取得手段付きの原始事実、`candidate`、`interpretation`、`trace` | 結論識別子（`is_violation` 等）、確認コスト、SHA-256、byte offset、テストコード |
| **再現性ロック** (`archsig.lock`) | `archsig lock` / `archsig record` が自動管理する語彙 digest・実ファイル SHA-256・`byte_span`・抜粋 digest | 人手編集、陳腐化アンカーの無断上書き |
| **計算エンジン** (`archsig` バイナリ) | 統一 IR 構築、最適バックエンド自動選択・検算、型付き `handle` 発行、`archsig.response/1` と `evidence.json` 出力 | コード忠実性の無条件保証、未観測（`missing`）の `0`/`false`/`[]`/`none` 補完 |
| **復元・再検証**（SKILL＋人間） | 解候補の実コードへの適用、変更後の新スナップショット追記（`record` / `diff`）、テスト実行 | モデル検算（`exact_algebraic_model`）の実コード適合証明へのすり替え |

厳守ルール:

- **事実の区分と取得手段の分離**: `Origin` の区分（`observed`/`proposed`/`specification`）と取得手段（`static_analysis`/`runtime_observation`/`llm_candidate`/`human_adopted`）を混同しない。静的解析ツールを実行せずにソースを直接読解した値は、単純な定数であっても必ず `via llm_candidate` を設定し、未実行の `via static_analysis` や人間確認前の `via human_adopted` を付けない。未検証の対立値は `candidate` に保持する。
- **未観測と候補空間の保護**: `missing` や未記載フィールドを `0`/`false`/`[]`/`none` で埋めない。検査対象の `required` ルールを未観測候補へ混ぜない。
- **複数解釈・複数解の保持**: 整合する複数解釈や複数極小集合を 1 点へ潰さない。空ファイバー（整合分岐 0 件）は `established` にせず `undetermined`（`empty_interpretation_fiber`）として扱う。
- **結論注入禁止**: `is_violation`・`residual_ideal`・`obstruction` 等の禁止識別子を `.atoms` / `.archmap` へ入れない（exit `65`）。`fix` 済みフィールドを `allow` へ入れない。
- **テストコード除外**: テストコードや一時実行ログを `observed` 区分へ混ぜない。

## 4. 標準ワークフロー

### ステップ 1: 4 つ組で依頼を整理しワークスペースを準備する

依頼を次の 4 要素に整理する。

1. **現状の実装**: 対象リポジトリの固定リビジョンで観測する操作・共有状態・構造。
2. **保存する設計ルール**: 変更前後で保つべき不変条件（`required` は仕様根拠または人間採用と対応づける）。
3. **許容変更**: 変更してよいフィールド・パラメータ（不変に保つ項目は `fix` で固定する）。
4. **目的条件**: 達成したい目標（`goal`）・段階移行・並行合流・確認したい診断。

新規ワークスペースは `archsig init` で作成し、既存ワークスペースは `archsig status` と `archsig fmt --check` で現状を確認する。

```sh
"$cli" init --name ServiceAudit --root /path/to/repo --dir "$work/ws"
```

### ステップ 2: 使用文脈を読み、統一 DSL 入力を作る

- 利用可能な静的解析ツール（型チェッカ・Linter・コンパイラ等）を実際に実行して得た確定事実は `via static_analysis`、LLM によるコード直接読解は `via llm_candidate`、仕様書の規定は `specification via human_adopted` で記録する（手順は [既存静的解析ツールとの連携・競合トリアージ手順](references/static-analysis-intake.md)）。
- 観測追記には原則として `archsig record` を用い、JSON やバイト位置を手書きしない。`record` は即時型検査・`archsig.workspace` / `archsig.lock` 更新を排他ロック下で安全に実行する。

```sh
"$cli" record --workspace "$work/ws/archsig.workspace" \
  --map maps/service.archmap --snapshot v1 \
  --origin sa_core --mode observed --via static_analysis \
  --at src/service.rs:10-28 \
  --subject svc_main:Service --set enabled=true --set limit_cap=100
```

### ステップ 3: 静的検査・鮮度ロック・計算・ハンドル連鎖を実行する

すべてのコマンドは既定で 1 行の正規 JSON `archsig.response/1` を stdout へ返し、詳細確認時は `-H` / `--human` を付与する。長大な証明データは `.archsig/evidence/<handle>.json`（または `--full-evidence` / `archsig show <handle> --evidence`）で確認する。

```sh
# 1. 書式と構文・型・鮮度の一括確認
"$cli" fmt --workspace "$work/ws/archsig.workspace" --check
"$cli" status --workspace "$work/ws/archsig.workspace" --freshness

# 2. 不変条件の検証（人間確認向け -H 表示）
"$cli" verify --workspace "$work/ws/archsig.workspace" --snapshot v1 -H

# 3. 修復候補の探索と、得られた候補ハンドル上での独立再検証
"$cli" solve --workspace "$work/ws/archsig.workspace" --change Rules.adjust --snapshot v1
"$cli" verify --workspace "$work/ws/archsig.workspace" --on h_sol_XXXXXX#0
```

終了コード規約（10 種）、判定不能理由（26 種）、50 項目の SHIGURE 計算上限（`--limit KEY=N`）、タイムアウト（`--timeout`）、並列実行（`--jobs`）は [CLI ワークフロー](references/cli-workflow.md) に従う。

### ステップ 4: 結果の解釈、復元、影響範囲分析と差分比較

- **`next_actions[]` と `proof_scope` を必ず読む**: `exit_code == 2`（`undetermined`）では `missing_slots[]` や `next_actions[]`（例: `plan-obs --from <h>`、`tla export`）に従って不足観測や限界に対処する。`proof_scope.bounded == true` は有限境界モデル検査の結果であり、無界証明と混同しない。
- **変更後の鮮度確認・差分比較**: 実コード変更後は `archsig status --freshness` と `archsig diff --impact` で影響範囲を確認する。行番号のみ移動した場合は `archsig lock --relocate`、意図したコード変更を再確定する場合は確認後に `archsig lock --rehash` を使う（`archsig lock` 単体は既存不一致を上書きせず停止する）。新仕様のスナップショット `v2 extends v1` を記録したら `archsig diff v1 v2` で改善・退行を比較する。

```sh
"$cli" status --workspace "$work/ws/archsig.workspace" --freshness
"$cli" diff --workspace "$work/ws/archsig.workspace" --impact
"$cli" diff --workspace "$work/ws/archsig.workspace" v1 v2
```

## 5. 既知の適用境界と人間判断の 4 関門

### 適用境界（現行 v0.6.0）

次の領域は近似せず理由付きの `undetermined`（exit `2`）を返す。

- `Z` 上の線形不等式修復（`integer_inequality_out_of_scope`）
- `Q` / `Z` 上の一般非線形点存在判定（`nonlinear_point_existence_out_of_scope`）
- ガード `when` を持つ `operation` に対する `verify --all-words`（`guarded_operation_requires_model_check` → `tla export` を案内）
- `max_steps` / `max_length` 未指定の無界移行探索（`unbounded_search_out_of_scope`）
- 50 項目の SHIGURE 計算上限超過（`resource_limit_exceeded` → `--limit KEY=N` で調整可）

### 人間へ返す 4 つの判断関門（`HumanGate`）

1. **`adopt_required_law`**: 実装上の慣習や仮説を、今後も守るべき `required invariant` に採用するか。
2. **`confirm_observation`**: 複数候補が競合している読解や `via llm_candidate` の値を事実として確定するか。
3. **`review_constraints_or_scope`**: 解なし（`refuted`）や上限到達時にどの制約・許容変更範囲を見直すか。
4. **`choose_among_solutions`**: 複数の有効解（`h#0, h#1, ...`）や最小変更範囲・追加観測計画のどれを選ぶか。

## 6. 同梱の統一 DSL サンプル資産と一括検証

以下はすべて動作・構文を確認するための架空の最小仕様例であり、実プロジェクトの観測結果ではない。隔離した一時ディレクトリへコピーして全資産・全 9 ユースケース・主要負例を一括検証するには [資産検証スクリプト](scripts/verify-assets.sh) を実行する。

```sh
sh "$skill/scripts/verify-assets.sh" "$cli" "$work/verify-assets"
```

- **UC-1 基本ルール検証と `record`/`lock`**: [uc1-basic-rules](assets/uc1-basic-rules/archsig.workspace)（[billing.atoms](assets/uc1-basic-rules/schemas/billing.atoms) / [billing.law](assets/uc1-basic-rules/laws/billing.law) / [billing.archmap](assets/uc1-basic-rules/maps/billing.archmap)）
- **UC-2 欠測・部分評価・全語安全・閉部分不能証明**: [uc2-partial-safety-closed](assets/uc2-partial-safety-closed/archsig.workspace)
- **UC-3 修復探索・`verify --on`・最適化・将来要求耐性**: [uc3-solve-optimize-future](assets/uc3-solve-optimize-future/archsig.workspace)
- **UC-4 鮮度追従・`diff --impact`・差分比較・境界固定内部置換**: [uc4-freshness-diff-replace](assets/uc4-freshness-diff-replace/archsig.workspace)
- **UC-5 競合トリアージ・候補削除・確定前後比較**: [uc5-triage-conflicts](assets/uc5-triage-conflicts/archsig.workspace)
- **UC-6 分担統合・並行変更合流・公開境界補完・段階移行**: [uc6-compose-migrate](assets/uc6-compose-migrate/archsig.workspace)
- **UC-7 多言語アンカー混在不変性・別名解析**: [uc7-multilang-aliases](assets/uc7-multilang-aliases/archsig.workspace)
- **UC-8 ガード付き遷移の TLA+ 仕様導出と反例/通過ログ還流**: [uc8-tla-bridge](assets/uc8-tla-bridge/archsig.workspace)
- **UC-9 複数解釈の適応的観測計画・空ファイバー判定不能・最小線形実現・整数障害**: [uc9-plan-obs-trace-int](assets/uc9-plan-obs-trace-int/archsig.workspace)
- **必須負例（JSON 拒否・旧構文拒否・結論注入拒否）**: [invalid-json-input.atoms](assets/negatives/invalid-json-input.atoms) / [legacy-invalid.law](assets/negatives/legacy-invalid.law) / [conclusion-injection.atoms](assets/negatives/conclusion-injection.atoms)
