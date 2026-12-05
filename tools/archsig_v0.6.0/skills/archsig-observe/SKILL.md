---
name: archsig-observe
description: Read a repository's implementation and requirement sources to create, reuse, or update ArchSig 0.6.0 Atom definitions, Law, and ArchMap with source provenance, then drive all 11 ArchSig CLI commands and all 37 architecture queries (standard check/repair and SHIGURE solver analysis) for architecture comprehension, change feasibility, freshness verification, change impact analysis, post-change reobservation, and optional TLA+ (TLC) round-trip verification. Use when asked to model architecture semantics, verify design laws against code, explore repairs/migrations/multi-PR composition, triage multi-source observations, or reobserve code changes with ArchSig. Do not use for unit test fixes, runtime performance profiling, CI/build debugging, or general coding tasks that do not involve ArchSig modeling or verification.
compatibility: Requires a single archsig 0.6.0 binary (semantics archsig/0.6.0) matching the host OS/CPU. No Python or external runtime required.
---

# ArchSig Observe

対象リポジトリと「理解したいこと・実現したい変更」から、使用文脈を読んだ 3 つの基本入力——スキーマ（Atom 定義）・設計ルール（Law）・観測データ（ArchMap）——を作成・更新し、`archsig` 0.6.0 バイナリ（基本チェック・修復と代数・制約ソルバエンジン **SHIGURE** を内蔵）で検証・根拠鮮度照合・影響範囲分析・変更後の再検証を行う。

## 1. バンドルと CLI の確認

本ファイルの配置を基準に `skill`、利用者が指定した実行ファイルを `cli`、生成物用の書込み可能な作業領域を `work` として絶対パスで固定する。対象ソースのディレクトリと `work` は分ける。

```sh
bundle='/path/to/extracted-bundle'
work='/path/to/observation-output'
skill="$bundle/skills/archsig-observe"
cli="$bundle/bin/archsig"
"$cli" version
```

- `product: "archsig"`、`version: "0.6.0"`、`semantics: ["archsig/0.6.0"]` を確認する（Windows では `archsig.exe`）。
- 開発ビルドを使う場合は `cli` に指定済みの `archsig` バイナリをそのまま設定する。
- バイナリが不在・非対応の場合は接続を未検証と報告し、別パスの自動探索やビルドで補わない。
- 相対リンクは本ファイル基準、同梱資産は `$skill/assets/` 基準で参照する。Python は使用しない。

## 2. 参照文書の読込条件

作業フェーズに応じて、必要な参照文書を直接読み込む。

| 場面 | 読む文書 |
| --- | --- |
| CLI 全 11 コマンド・フラグ・`archsig.project/1`・終了コード・21 種の判定不能理由・35 種の SHIGURE 計算上限を確認するとき | [CLI ワークフロー](references/cli-workflow.md) |
| スキーマ（Atom 定義）・観測データ（ArchMap）・`Origin.kind`・`Snapshot.candidates`・Law DSL・SHIGURE 21 宣言・通常ルールからの自動変換を確認するとき | [入力スキーマと DSL](references/inputs-and-dsl.md) |
| 依頼を 4 つ組へ整理し、全 37 問い（基本チェック・修復 19＋SHIGURE エンジン 18）の選択・混在実行・探索ドメイン・適用境界を決めるとき | [問いの目的別ルーティングと SHIGURE 運用](references/shigure-routing.md) |
| コードの使用文脈読解・根拠鮮度照合・同値性/欠測/差分/競合トリアージ規律・`law-fibers`・精度評価を確認するとき | [観測規律と実践手順](references/observation-discipline.md) |
| 既存静的解析ツールとの分業取り込み（`static_analysis`）・結論注入防止・`Snapshot.candidates` 競合トリアージ手順を確認するとき | [既存静的解析ツールとの連携・競合トリアージ手順](references/static-analysis-intake.md) |
| TLA+（TLC）への仕様導出（`tla export`）とモデル検査結果・反例トレースの ArchMap 還流（`tla ingest`）を行うとき | [TLA+（TLC）との双方向連携手順](references/tla-bridge.md) |
| 基本の修復計画ループ（`prepare`/`observe`/`scopes`/`solve`/`candidate`/`apply`）や分担モデル統合（`assemble`/`assemble_map`）を回すとき | [基本修復ループと分担モデル統合](references/common-loop.md) |

## 3. 責務境界と非妥協規律

各層に置くものと禁止事項を厳守する。

| 層 | 置くもの | 絶対に置かないもの |
| --- | --- | --- |
| **スキーマ / Atom 定義** (`archsig.atom-definition/1`) | コード実体から独立した共通語彙・型・`meaning`・依存 digest | 観測値、診断結果、場当たり的な語彙増殖 |
| **設計ルール / Law** (`archsig.law/2`) | 保存ルール（`required`/`optional`）・`view`・`local`・許容変更 `change`・目的評価条件・SHIGURE 宣言 | 特定 snapshot/subject の観測値直書き、計算結論の注入 |
| **観測データ / ArchMap** (`archsig.archmap/2`) | ソース位置（UTF-8 byte span）と事実の区分・取得手段（`mode`＋`kind`）付きの原始事実、`Snapshot.candidates` 競合候補 | `mismatch`/`violation`/`obstruction` 等の結論、cover・行列・証明書、テストコード、実行時計測値 |
| **問い** (`--ask` / `--ask-file` / `archsig.project/1`) | 宣言・対象・係数域/探索ドメイン・計算上限の選択 | 暗黙ファイル探索、適用条件や上限の無視 |
| **計算エンジン** (`archsig` バイナリ) | 3 つの基本入力＋問いからの決定的計算、モデル上の検算（`mathematical_model_reevaluation`）、型付き反例・`undetermined` | コード忠実性の保証、欠測の `0`/`false`/`[]`/`none` 補完 |
| **復元・再検証**（SKILL＋人間） | 計算解の実コードへの復元（遷移原子性・前提の確認含む）、変更後コードの新 revision 再観測と再検証 | モデル上の検算の実コード適合証明へのすり替え、旧 revision 結論の流用 |

厳守ルール:

- **事実の区分と取得手段の分離**: `Origin.mode`（`observed`/`proposed`/`specification`）と `Origin.kind`（`static_analysis`/`runtime_observation`/`llm_candidate`/`human_adopted`）を混同しない。SHIGURE 参照先では `Origin.kind` を必須とし、ツール未実行でコードを直接読解した値は単純な定数リテラルであっても必ず `Origin.kind = "llm_candidate"` とする。実際に静的解析ツールを実行していない読解へ `"static_analysis"` を付けず、人間の明確な確認・承認なしに `"human_adopted"` を付けない（未検証の競合解釈は `Snapshot.candidates` へ保持し、採用事実へ無断昇格させない）。
- **欠測と候補空間の保護**: 未観測スロットを `0`/`false`/`[]`/`none` で埋めない。検査対象の要求ルールを未観測値の候補空間へ入れない。
- **複数解釈・複数解の保持**: 観測と整合する複数解釈や複数極小集合を 1 点へ恣意的に潰さない。空の候補空間（空ファイバー）を成立扱いしない。
- **結論注入禁止**: `residual_ideal`・`solutions`・`obstruction`・`minimal_supports` 等の計算結論を Law や ArchMap へ入力しない。`editable semantic_law` を指定しない。
- **テストコード除外**: テストコードや実行ログを実装観測（`observed`）へ混ぜない。

## 4. 標準ワークフロー

### ステップ 1: 4 つ組で依頼を定式化し対象範囲を固定する

依頼を次の 4 つ組へ分解し、対象業務範囲と固定 revision を決める。

1. **現状の実装**: 対象リポジトリの固定 revision で観測する操作・共有文脈・状態。
2. **保存する設計ルール**: 変更前後で保つべき仕様・設計規約・実装のふるまい（`required` はルールの根拠または人間採用と対応づける）。
3. **許容変更 $H$**: 変更してよい操作・パラメータ・表現ルール（保存すべき意味ルールは `fixed` に固定する）。
4. **目的条件 $P$**: 達成したい条件・移行先・確認したい診断や頑健性。

既存の Atom 定義・Law がある場合は先に確認し、共有語彙と新規ルールセット（`reading`）を分ける。

### ステップ 2: 使用文脈を読み、3 つの基本入力を作る

- 既存の静的解析ツール（コンパイラ・型チェッカ・Linter・パッケージ検査等）が利用でき**実際に実行した**環境では、公開可視性・型・定数・依存関係・未使用シンボル等のツール出力に基づく機械確定事実を `Origin.kind = "static_analysis"` で取り込み、仕様意図・使用文脈・設計ルール（Law）を LLM 読解で補う（手順は [既存静的解析ツールとの連携・競合トリアージ手順](references/static-analysis-intake.md)）。静的解析ツールが使えない環境（またはツールを実行せずにエージェントがソースを直接読解する場合）では、単純な定数リテラルであっても**必ず `Origin.kind = "llm_candidate"`** を設定して ArchSig 単体＋LLM 読解経路で完結させ、ツール未実行の `"static_analysis"` や人間確認前の `"human_adopted"` は絶対に使わない（`observed` スナップショットで検査を回す場合も、直接読解の根拠 `Origin` には `kind: "llm_candidate"` と正確な `locations`・SHA-256・UTF-8 byte span を記し、未確認の対立候補は `mode: "proposed"` で `Snapshot.candidates` に置く）。
- 操作は「入力・状態の条件／作用と呼出し順／正常・例外・無作用の出口」を一単位として読む。共有文脈は「初期値・束縛／公開値と変更手段／参照元」、ルール根拠は「関係／適用範囲／根拠（仕様・設計規約・実装のふるまい）」を読む。
- 名前一致だけで出現をまとめず、使用文脈の同値性と別名・変換の区別を確認する。複数情報源で競合する候補事実は上書きせず `Snapshot.candidates` へ保持する。
- Atom 定義を作成または改訂したら、`archsig digest` でスキーマ manifest と canonical SHA-256 digest を取得し、Law の `use vocabulary` と ArchMap の `vocabularies` へ設定する。

```sh
"$cli" digest --atom-definition "$work/definitions.json"
```

### ステップ 3: 厳密な検証・計算・鮮度確認ループを実行する

以下の順序で検証・実行する。`--out` 保存時は既存ディレクトリを上書きせず新しい出力先（または明示的な `--overwrite`）を使う。

```sh
# 1. 静的検査（構文・版・型・digest・参照・SHIGURE 宣言）
"$cli" check --atom-definition "$work/definitions.json" --law "$work/laws.law" --archmap "$work/observation.json"

# 2. 宣言・snapshot・subject・未観測スロットの確認
"$cli" inspect --atom-definition "$work/definitions.json" --law "$work/laws.law" --archmap "$work/observation.json"

# 3. 問いの実行（基本チェック・SHIGURE・needed を同一 run で混在実行可能。$id は単一引用符で囲む）
"$cli" run --atom-definition "$work/definitions.json" --law "$work/laws.law" --archmap "$work/observation.json" \
  --ask-file "$work/queries.asks" --root "/path/to/target-repo" --format human --out "$work/run-1"

# 4. 保存結果から個別回答・全量証拠を抽出
"$cli" inspect --result "$work/run-1" --answer q1 --evidence

# 5. リポジトリ実ファイルとの一括鮮度検証（SHA-256・UTF-8 byte span・1-based 行範囲）
"$cli" evidence --archmap "$work/observation.json" --root "/path/to/target-repo" --all
```

複数回実行する場合は `archsig.project/1` マニフェストを作り `--project "$work/project.json"` で入力と上限を一本化する。終了コード・判定不能理由・`--detail full`・`--shigure-limit`・`--timeout`・`--jobs` の扱いは [CLI ワークフロー](references/cli-workflow.md) に従う。

### ステップ 4: 結果の解釈、復元、影響範囲分析と変更後の再検証

- **終了コードだけで判定しない**: `0`（全確定・反証なし）、`1`（全確定・反証あり）、`2`（`undetermined` を含む）の別に加え、各回答の `status`・`applicability`（`not_applicable` は成立証拠に数えない）・`reasons`・`counterexamples` を確認する。
- **`undetermined` の対処**: `unobserved_dependency` / `missing_observation` は `needed($id)` や `inspect` で欠測スロットを特定し、ソースを読み足す。`resource_limit_exceeded` は `--shigure-limit KEY=N` 調整または表現分割を検討する。適用境界外（`nonlinear_point_existence_out_of_scope` 等）は無理に近似せず理由を保って報告する。
- **実コードへの復元と変更後の再検証**: 出力の `reevaluation.scope: "mathematical_model_reevaluation"` はモデル上の検算であり、実コード適合の証明ではない。変更をコードへ適用したら、まず `impact` で変更の影響範囲（`invalidation_cone`）を把握し、新 revision を再観測したうえで `reobserve` を実行する。

```sh
# 変更後ファイルに対する影響範囲分析
"$cli" impact --atom-definition "$work/definitions.json" --law "$work/laws.law" \
  --archmap "$work/observation.json" --root "/path/to/target-repo" --ask-file "$work/queries.asks"

# 変更前後の一括再検証（基本チェック・SHIGURE 混在対応）
"$cli" reobserve \
  --before-archmap "$work/observation-v1.json" --before-ask-file "$work/queries.asks" \
  --atom-definition "$work/definitions.json" --law "$work/laws.law" \
  --archmap "$work/observation-v2.json" --ask-file "$work/queries.asks" --out "$work/reobserve-1"
```

旧値と新値を同一 snapshot へ合併せず、変更前後の別 snapshot（新 revision・新記録）として比較する。

## 5. 既知の適用境界と人間判断の 4 関門

### 適用境界（現行 v0.6.0）

次の領域は `undetermined`（`partial`, exit `2`）または対象外となる。Law を弱めたり暗黙近似したりせず、理由を明示して報告する。

- 整数線形不等式（`Z` の `<`/`<=`/`>`/`>=` の修復・SHIGURE 向け自動変換）
- `change` による `Ref` / `owner` / `Map` / subject roster の再配線（有限候補の `design.*`＋`assemble` を除く）
- `Q_points` / `Z_points` 上の非線形点存在判定
- 通常ルールセット（`reading`）の SHIGURE 向け自動変換におけるガード付き `change`/`law`・`if`/`match`・量化・非スカラー域・`Q` 域外等の `rat(n,d)` 定数
- `impact` における非線形・複雑式・未展開 SHIGURE 宣言（見落とし防止のため fail-closed で影響側へ分類）
- 33 種の SHIGURE 計算上限（`--shigure-limit`）の超過

### 人間へ返す 4 つの判断関門

1. **保存ルールの採否**: 実装の慣習や根拠不明なパターンを、今後も守るべき `required` Law へ採用するか。
2. **重要な読解の確定**: 複数解釈が残り結論を左右するコード読解や `llm_candidate` 候補の採用確認。
3. **解なし（`refuted`）のときの見直し**: どの制約・保存ルール・許容変更範囲を見直すか。
4. **複数解・残余自由度の選択**: 複数の有効解や最小の変更範囲・追加確認項目のうちどれを採用するか。

## 6. 同梱の最小例（架空モデル）と一括検証

以下はすべて動作・入力形式を確認するための架空の最小仕様例であり、実 OSS の観測結果ではない。隔離した出力先で全資産を一括再現検証するには [資産検証スクリプト](scripts/verify-assets.sh) を実行する。

```sh
sh "$skill/scripts/verify-assets.sh" "$cli" "$work/verify-assets"
```

- 最小 3 入力と編集例: [operation 定義](assets/operation.atoms.json) / [Law](assets/operation.law) / [ArchMap](assets/operation.archmap.json)（改訂対照: [v2 定義](assets/operation-edited.atoms.json) / [Law](assets/operation-edited.law) / [ArchMap](assets/operation-edited.archmap.json)）
- 別名と変換の区別: [connection 定義](assets/connection.atoms.json) / [Law](assets/connection.law) / [ArchMap](assets/connection.archmap.json)
- 局所公開（合計 vs 成分）・`solve`/`repair`/`quotient`/`diagnose`: [local 定義](assets/local.atoms.json) / [Law](assets/local.law) / [ArchMap](assets/local.archmap.json)
- 変更 root（`on`）と量化束縛（`bind`）の分離: [plan 定義](assets/plan.atoms.json) / [Law](assets/plan.law) / [ArchMap](assets/plan.archmap.json)
- 読解落とし穴の対照例: [cache 分岐と callback 後の読取り](assets/callback-read.md)、[パスの由来と解釈](assets/path-interpretation.md)、[未決の map と確認済み Operation](assets/partial-operation.md)、[描画条件と表示の検証](assets/rendering-reading.md)
- 統一 CLI・マニフェスト・混在実行・鮮度/影響・変更後再検証: [project マニフェスト](assets/cli-workflow/project.json) / [Law](assets/cli-workflow/workflow.law) / [混在問い](assets/cli-workflow/queries.asks)
- SHIGURE 複数変更統合・段階移行・状態移行: [design-paths Law](assets/shigure-design-paths/design-paths.law) / [ArchMap](assets/shigure-design-paths/design-paths.archmap.json)
- SHIGURE 複数解釈族・高次変形・診断・細分化: [families-diag Law](assets/shigure-families-diag/families-diag.law) / [ArchMap](assets/shigure-families-diag/families-diag.archmap.json)
- 同値性・欠測部分評価・差分再利用・競合トリアージ: [obs-core Law](assets/shigure-observation-core/obs-core.law) / [ArchMap](assets/shigure-observation-core/obs-core.archmap.json)
- 静的解析取り込み・結論注入拒否・`Snapshot.candidates` 競合トリアージと解消再検証: [static-analysis-intake Law](assets/static-analysis-intake/intake.law) / [ArchMap](assets/static-analysis-intake/intake.archmap.json) / [解消後 ArchMap](assets/static-analysis-intake/intake-resolved.archmap.json) / [結論注入拒否例](assets/static-analysis-intake/intake-conclusion-rejected.law)
- TLA+（TLC）双方向連携・反例トレース還流・設計案絞り込み・過大一般化防止: [tla-bridge Law](assets/tla-bridge/claim.law) / [ArchMap](assets/tla-bridge/claim.archmap.json) / [反例 TLC ログ](assets/tla-bridge/tlc-cand-a.log) / [通過 TLC ログ](assets/tla-bridge/tlc-cand-b.log)
