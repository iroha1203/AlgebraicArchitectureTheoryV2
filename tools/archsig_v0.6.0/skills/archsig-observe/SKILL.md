---
name: archsig-observe
description: Read a repository's implementation and requirement sources to create, reuse, or update ArchSig 0.6.0 Atom definitions, Law, and ArchMap with source provenance, then drive all 10 ArchSig CLI commands and 36 Observed/SHIGURE queries for architecture comprehension, change feasibility, freshness verification, invalidation-cone impact analysis, and post-change reobservation. Use when asked to model architecture semantics, verify design laws against code, explore repairs/migrations/multi-PR composition, triage multi-source observations, or reobserve code changes with ArchSig. Do not use for unit test fixes, runtime performance profiling, CI/build debugging, or general coding tasks that do not involve ArchSig modeling or verification.
compatibility: Requires a single archsig 0.6.0 binary (semantics archsig/0.6.0) matching the host OS/CPU. No Python or external runtime required.
---

# ArchSig Observe

対象リポジトリと「理解したいこと・実現したい変更」から、使用文脈を読んだ3つの基本入力（Atom 定義・Law・ArchMap）を作成・更新し、`archsig` 0.6.0 バイナリで計算・根拠照合・差分影響分析・再観測を行う。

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
| CLI コマンド・フラグ・`archsig.project/1`・終了コード・21 種 `SilenceReason` を確認するとき | [CLI ワークフロー](references/cli-workflow.md) |
| Atom 定義・ArchMap・`Origin.kind`・`Snapshot.candidates`・Law DSL・SHIGURE 20 宣言・自動 lowering の文法を確認するとき | [入力スキーマと DSL](references/inputs-and-dsl.md) |
| 依頼を 4 つ組へ整理し、全 36 問い（Observed 19＋SHIGURE 17）の選択・混在実行・係数域/点域・適用境界を決めるとき | [問いルーティングと SHIGURE](references/shigure-routing.md) |
| コードの使用文脈読解・根拠照合・AAT 第17〜19章規律・`law-fibers`・精度測定・人間判断関門を確認するとき | [観測規律と AAT 第VI部手順](references/observation-discipline.md) |
| Observed 系の変更計画（`prepare`/`observe`/`scopes`/`solve`/`candidate`/`apply`）や `assemble`/`assemble_map` を回すとき | [Observed 変更計画・組立てループ](references/common-loop.md) |

## 3. 責務境界と非妥協規律

各層に置くものと禁止事項を厳守する。

| 層 | 置くもの | 絶対に置かないもの |
| --- | --- | --- |
| **Atom 定義** (`archsig.atom-definition/1`) | コード実体から独立した共通語彙・型・`meaning`・依存 digest | 観測値、診断結果、場当たり的な語彙増殖 |
| **Law** (`archsig.law/2`) | 保存 Law（`required`/`optional`）・`view`・`local`・許容変換 `change`・目的評価条件・SHIGURE 宣言 | 特定 snapshot/subject の観測値直書き、計算結論の注入 |
| **ArchMap** (`archsig.archmap/2`) | ソース位置（UTF-8 byte span）と由来（`mode`＋`kind`）付きの原始事実、`Snapshot.candidates` 競合候補 | `mismatch`/`violation`/`obstruction` 等の結論、cover・行列・証明書、テストコード、実行時計測値 |
| **問い** (`--ask` / `--ask-file` / `archsig.project/1`) | 宣言・対象・係数域/点域・有限上限の選択 | 暗黙ファイル探索、適用条件や予算の無視 |
| **計算核** (`archsig` バイナリ) | 3つの基本入力＋問いからの決定的代数/幾何計算、`mathematical_model_reevaluation`、型付き反例・`undetermined` | コード忠実性の保証、欠測の `0`/`false`/`[]`/`none` 補完 |
| **復元・再観測**（SKILL＋人間） | 計算解の実コードへの復元（遷移原子性・位相前提の確認含む）、変更後コードの新 revision 再観測と再検証 | `mathematical_model_reevaluation` のコード適合証明へのすり替え、旧 revision 結論の流用 |

厳守ルール:

- **由来分離**: `Origin.mode`（`observed`/`proposed`/`specification`）と `Origin.kind`（`static_analysis`/`runtime_observation`/`llm_candidate`/`human_adopted`）を混同しない。SHIGURE 参照先では `Origin.kind` を必須とし、`llm_candidate` を検証前に採用事実へ昇格させない。
- **欠測と補完空間の保護**: 未観測スロットを `0`/`false`/`[]`/`none` で埋めない。検査対象の要求 Law を補完空間 $\operatorname{Comp}(P)$ へ入れない。
- **複数解釈・複数解の保持**: 観測整合な実現族や複数極小集合を 1 点へ恣意的に潰さない。空実現ファイバーを成立扱いしない。
- **結論注入禁止**: `residual_ideal`・`solutions`・`obstruction`・`minimal_supports` 等の計算結論を Law や ArchMap へ入力しない。`editable semantic_law` を指定しない。
- **テストコード除外**: テストコードや実行ログを実装観測（`observed`）へ混ぜない。

## 4. 標準ワークフロー

### ステップ 1: 4 つ組で依頼を定式化し対象範囲を固定する

依頼を次の 4 つ組へ分解し、対象業務範囲と固定 revision を決める。

1. **現状実現**: 対象リポジトリの固定 revision で観測する操作・共有文脈・状態。
2. **保存 Law**: 変更前後で保つべき仕様・規約・ふるまい（`required` は要求根拠または人間採用と対応づける）。
3. **許容変換 $H$**: 変更してよい操作・パラメータ・表現 Law（保存すべき意味 Law は `fixed` に固定する）。
4. **目的評価条件 $P$**: 達成したい条件・移行先・確認したい診断や頑健性。

既存の Atom 定義・Law がある場合は先に確認し、共有語彙と新規 reading を分ける。

### ステップ 2: 使用文脈を読み、3つの基本入力を作る

- 操作は「入力・状態の条件／作用と呼出し順／正常・例外・無作用の出口」を一単位として読む。共有文脈は「初期値・束縛／公開値と変更手段／参照元」、要求は「関係／適用範囲／根拠（仕様・規約・ふるまい）」を読む。
- 名前一致だけで出現をまとめず、使用文脈同値と別名・変換の区別を確認する。競合する候補事実は上書きせず `Snapshot.candidates` へ保持する。
- Atom 定義を作成または改訂したら、`archsig digest` で語彙 manifest と canonical SHA-256 digest を取得し、Law の `use vocabulary` と ArchMap の `vocabularies` へ設定する。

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

# 3. 問いの実行（Observed・SHIGURE・needed を同一 run で混在実行可能。$id は単一引用符で囲む）
"$cli" run --atom-definition "$work/definitions.json" --law "$work/laws.law" --archmap "$work/observation.json" \
  --ask-file "$work/queries.asks" --root "/path/to/target-repo" --format human --out "$work/run-1"

# 4. 保存結果から個別回答・全量証拠を抽出
"$cli" inspect --result "$work/run-1" --answer q1 --evidence

# 5. リポジトリ実ファイルとの一括鮮度検証（SHA-256・UTF-8 byte span・1-based 行範囲）
"$cli" evidence --archmap "$work/observation.json" --root "/path/to/target-repo" --all
```

複数回実行する場合は `archsig.project/1` マニフェストを作り `--project "$work/project.json"` で入力と上限を一本化する。終了コード・`SilenceReason`・`--detail full`・`--shigure-limit`・`--timeout`・`--jobs` の扱いは [CLI ワークフロー](references/cli-workflow.md) に従う。

### ステップ 4: 結果の解釈、復元、差分影響分析と再観測

- **終了コードだけで判定しない**: `0`（全確定・反証なし）、`1`（全確定・反証あり）、`2`（`undetermined` を含む）の別に加え、各回答の `status`・`applicability`（`not_applicable` は成立証拠に数えない）・`reasons`・`counterexamples` を確認する。
- **`undetermined` の対処**: `unobserved_dependency` / `missing_observation` は `needed($id)` や `inspect` で欠測スロットを特定し、ソースを読み足す。`resource_limit_exceeded` は `--shigure-limit KEY=N` 調整または表現分割を検討する。適用境界外（`nonlinear_point_existence_out_of_scope` 等）は無理に近似せず理由を保って報告する。
- **実コードへの復元と再観測**: 出力の `reevaluation.scope: "mathematical_model_reevaluation"` は数学モデル上の検算であり、実コード適合の証明ではない。変更をコードへ適用したら、まず `impact` で無効化錐 $\operatorname{Cone}(\Delta)$ の影響範囲を把握し、新 revision を再観測したうえで `reobserve` を実行する。

```sh
# 変更後ファイルに対する無効化錐の差分影響分析
"$cli" impact --atom-definition "$work/definitions.json" --law "$work/laws.law" \
  --archmap "$work/observation.json" --root "/path/to/target-repo" --ask-file "$work/queries.asks"

# 変更前後の一括再観測（Observed・SHIGURE 混在対応）
"$cli" reobserve \
  --before-archmap "$work/observation-v1.json" --before-ask-file "$work/queries.asks" \
  --atom-definition "$work/definitions.json" --law "$work/laws.law" \
  --archmap "$work/observation-v2.json" --ask-file "$work/queries.asks" --out "$work/reobserve-1"
```

旧値と新値を同一 snapshot へ合併せず、改訂スパン（新 revision・新由来）として記録し直す。

## 5. 既知の適用境界と人間判断の 4 関門

### 適用境界（現行 v0.6.0）

次の領域は `undetermined`（`partial`, exit `2`）または対象外となる。Law を弱めたり暗黙近似したりせず、理由を明示して報告する。

- 整数線形不等式（`Z` の `<`/`<=`/`>`/`>=` の修復・SHIGURE lowering）
- `change` による `Ref` / `owner` / `Map` / subject roster の再配線（有限候補の `design.*`＋`assemble` を除く）
- `Q_points` / `Z_points` 上の非線形点存在判定
- 通常 `reading` 自動 lowering におけるガード付き `change`/`law`・`if`/`match`・量化・非スカラー域
- `impact` における非線形・複雑式・未展開 SHIGURE 宣言（見落とし防止のため fail-closed で影響側へ分類）
- 33 種 `ShigureLimits` 上限の超過

### 人間へ返す 4 つの判断関門

1. **保存 Law の採否**: 実装の慣習や根拠不明なパターンを、今後も守るべき `required` Law へ採用するか。
2. **枢要な読解の確定**: 複数解釈が残り結論を左右するコード読解や `llm_candidate` 候補の採用確認。
3. **解空間が空（`refuted`）のときの見直し**: どの制約・保存 Law・許容変更範囲を見直すか。
4. **複数解・残余自由度の選択**: 複数の有効解や包含極小な変更範囲・追加観測集合のうちどれを採用するか。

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
- 統一 CLI・マニフェスト・混在実行・鮮度/影響・再観測: [project マニフェスト](assets/phase6-workflow/project.json) / [Law](assets/phase6-workflow/workflow.law) / [混在問い](assets/phase6-workflow/queries.asks)
- SHIGURE 設計・図式・経路・移送: [design-paths Law](assets/shigure-design-paths/design-paths.law) / [ArchMap](assets/shigure-design-paths/design-paths.archmap.json)
- SHIGURE 複数解釈族・変形・診断・Atlas: [families-diag Law](assets/shigure-families-diag/families-diag.law) / [ArchMap](assets/shigure-families-diag/families-diag.archmap.json)
- AAT 第VI部観測コア・多源候補トリアージ: [obs-core Law](assets/shigure-observation-core/obs-core.law) / [ArchMap](assets/shigure-observation-core/obs-core.archmap.json)
