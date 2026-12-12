---
name: lean-prd-loop
description: Lean形式化PRDを数学的な到達点から逆算した計画と並列証明で完了まで自走して進める。"$lean-prd-loop path/to/prd.md"やLean PRDの実装依頼で使う。非Lean PRDにはprd-loop、完了判定だけならprd-completion-reviewを使う。
---

# Lean PRD Loop

Lean 形式化 PRD を、**1. 依存順の計画 → 2. 証明と統合 → 3. 最終完了レビュー** の 3 段階で完走させる。

- 起動: `$lean-prd-loop docs/prd/<prd-file>.md`（任意: `max-iterations <N>`、対象範囲の指定）
- 数学本文・PRD の主張と受け入れ条件を維持し、設計・分割・性能改善は自走する。PRD は編集しない。
- 査読本数・作業順・運用上の停止と再開について、旧 PRD・Issue の手順と現行 SKILL が競合した場合は現行 SKILL を使う。数学的な失敗条件や検証要件は維持する。

## 参照先

基準や反証観点はリンク先をそのまま適用し、ここで言い換えない。

- 横断規律・PR 共通確認・語彙・PRD 削除: [Workflow guideline](../../../docs/workflow/guideline.md)、[語彙ルール](../../../docs/workflow/vocabulary.md)、[PRD guideline](../../../docs/prd/guideline.md)
- Lean 規律・`lake build` 運用・statement 品質: [AAT guideline](../../../docs/aat/guideline.md)、[Lean 品質基準](../../../docs/aat/lean_quality_standard.md)
- 共有レビュー手順・反証チェック: [review-protocol](../_shared/review-protocol.md)、[refutation-checklist](../_shared/refutation-checklist.md)、[lean-refutation-checklist](../_shared/lean-refutation-checklist.md)
- [ビルド性能と単体記録](references/performance.md)・[共有ファイルの順番と CI 照合](references/integration.md)

## 手順

### 0. 開始確認と再開位置の特定

1. `git status --short --branch` で既存の変更を確認・保全し、最新の `main` とその commit を確認する。未コミットの作業を上書きしない。
2. PRD と `.github/workflows/` を読み、実装先・許可 import・検証コマンド・一次仕様を確認する。
3. tracking Issue（`Lean PRD Loop: <PRD ファイル名>`、旧名 `PRD Loop: <PRD ファイル名>` も可）を探し、無ければ作成する。
4. 本文・最新の認定コメント・関連 PR・保存した作業を現行 `main` の宣言と突き合わせる。古いチェック欄だけから再開位置を決めない。未統合の成果は再利用候補として照合し、AC 達成には含めない。
5. 未計画なら Phase 1、計画済みなら未完の到達点から Phase 2、全条件が統合済みなら Phase 3 に進む。未投稿の査読や未統合 PR があれば先に「中断と再開」を適用する。

### 1. Phase 1: 数学的な到達点から逆算する

1. 各 AC の結論から依存を逆にたどり、既存の定理と不足する証明義務を区別する。mathlib と既存層の型・宇宙・instance・実モデルへの接続を確認する。
2. 一つの到達点に必要な構成、補題、逆方向、具体例、下流への接続をまとめる。対象 AC、終了条件、再利用する宣言、依存順を tracking Issue に残す。進捗は解消した義務と残る依存で示す。
3. ファイルは検証負荷に応じて分け、PR は主張と根拠を一緒に査読できる範囲で切る。30 ファイル超や予定の倍を超えた場合は査読可能性を点検する。ファイル数・行数だけで分割しない。
   途中で切る理由は、独立に再利用できる定理の完成、構成方針を決める障害の特定、一度の査読で追えない依存の広がりなど。元の終了条件を維持し、分割理由・達成部分・残義務・後続の接続先を同じ Issue で追う。

### 2. Phase 2: 証明と統合（全 AC 完了まで反復）

1. **ブランチと Issue**: 最新 `main` から PR ブランチを切り、対応する sub-issue が無ければ `$issue-creater` で作成して tracking Issue に紐付ける。
   - 1 つの AC を複数子 Issue に分ける場合は、AC 原文の引用に加えて次の 3 点を子 Issue に明記する：
     - **対象内**: この子 Issue で閉じる主張・接続・具体例
     - **対象外**: 後続 Issue（`#NNNN`）へ送る義務
     - **後続への接続口**: 後続が使う公開定義・定理
2. **定義と最小例の先行証明（親）**:
   - 既存の上流ファイルに触る前に [参照元の広がり](references/performance.md#上流を編集する前の確認) を見積もる。入口・監査の予定パスを親が照合して [統合順](references/integration.md#共有ファイルの順番) を決める。
   - この PR で導入する共有の型・定義・基本 API を `sorry` ゼロで書く。
   - 大量の一般定理に入る前に、**本文の具体例・反例 1 組（肯定例＋否定例）を既存層の実モデルと繋いで `sorry` ゼロで通し**、定義の弱化・過剰仮定・接続漏れをこの時点で潰す。
   - 下流に渡す API は、同じ実モデル・仮定でその出力を利用先の定理に渡す最小の Lean 証明を先に通す。利用先が未実装なら、その入力型を構成できるところまで確かめ、実際の適用は残義務にする。必要な同定・比較・`witness` が失われたら、並列展開の前に設計を直す。
3. **並列証明**: 接続を確認した土台から独立に進められる定理・具体例を、履歴なし（`fork_turns: "none"`）の worker に重複なく割り当てる。
   - worker は担当ファイルだけ編集する。statement の変更が必要なら親が数学本文・PRD と照合する。`sorry` や禁止構文を導入しない。
   - 編集は並列に進め、ローカルの Lean 検証は親が調整して一度に一つずつ行う。worker は親が明示した単一の非集約ファイルへの `lake env lean` のみ。必要な対象モジュールの `lake build <module>` は親に限る。ローカルで集約・全体ビルドや全ファイルの一括検証をしない。
   - [performance.md](references/performance.md) に沿って単体の elaboration とカーネル確認を計測し、30 秒超や滞留は抽象補題への分解などで解消する。
4. **統合・PR 前チェック（親）**:
   - [共有ファイルの順番](references/integration.md#共有ファイルの順番) を open PR と実際の差分で再確認する。競合が続く箇所はトピック別の分割を検討する。
   - 次を通して PR を出す：
     - 手順 2.3 の範囲で変更箇所を検証し、`sorry` / `native_decide` / `skipKernelTC` 0 件
     - 最終差分から [単体記録を集計](references/performance.md#単体記録の集計) し、上限 30 秒・`maxHeartbeats` 件数・計測結果を PR 本文と照合する。
     - PRD と CI workflow のローカル機械チェック、`Workflow guideline`・`refutation-checklist` §6 の共通確認
     - **PR 前 4 点セルフチェック**
       1. 既存層の実型に直接つながっているか。
       2. 新規述語ごとに実モデルで述語と否定を直接検査したか。可能なら同じモデルを使い、片方を作れない場合は品質基準 §1.4 に従う。
       3. 未使用の仮定・引数がなく、中間表示を選ぶ理由と最終型への接続が説明されているか（§2.5・§3.2）。
       4. 入口・監査ファイルの import と登録が通るか。
   - `Formal/SHIGURE/**` のように専用 CI が全宣言の公理依存を自動検査する領域では、親による全宣言の手動 `#print axioms` は行わず、同一 head の CI 成功結果を一次証拠とする。
5. **PR・査読・マージ**:
   - テンプレートと Lean 品質基準に沿って PR を作成し、CI 完走を待たずに [review-pr](../review-pr/SKILL.md) を実行する。通常の Lean 実装 PR は [math-lean-review](../math-lean-review/SKILL.md) の数学・Lean 統合 1 lane。ループ独自の査読を追加しない。
   - 指摘をまとめて修正し手順 2.4 を再確認する。Major 修正後は正式再査読、条件を満たす Minor 限定修正は直接確認とする。[正式査読と直接確認を別々に記録](../_shared/review-protocol.md#lean-実装-pr-の査読記録) し、1 PR の正式査読は初回込み計 3 回までとする。
   - 2 回目の正式査読後も構造・実モデル接続の Major が残る場合や、上限までに合格できない場合は、手順 2.2 から設計を見直すか Phase 1 の基準で分割する。未解消の指摘を後続に引き継ぐ。
   - 本文・PRD の矛盾を再現したら原文と反例を記録し、該当単位だけを `status:blocked` として独立な作業を続ける。
   - `review-pr` の内容合格、対象 head への監査コメント投稿、最新の統合予定 tree に対応する全 CI 成功を別々に確認する。マージ権限がある場合は [CI とマージ](references/integration.md#ci-とマージ) に従って base・head・tree を照合し、1件ずつ統合する。
6. **同期と性能改善**: 最新 `main` に同期し、解消した義務と残りを tracking Issue に記録する。AC の認定時は根拠と commit を残して本文のチェックも同期する。性能悪化は [performance.md](references/performance.md) に従って調査し、次の機能追加前に改善する。

### 3. Phase 3: 最終完了レビューと完了処理

1. 全 AC が統合された `main` に `sorry` がないことを確認し、commit と PRD の内容 hash を固定する。
2. [prd-completion-review](../prd-completion-review/SKILL.md) を **独立 2 lane（数学 1 本、Lean 1 本）** で実行する。通常 PR の判定、checklist のチェック状態、親の見込みは渡さない。
3. `達成済み` かつ同 SKILL による tracking Issue への投稿を確認したら、PRD guideline に従い PRD 削除と tracking Issue クローズを行う。未達・未確認は Phase 2 に戻し、修正後に新しい固定 commit で両 lane を再実行する。PRD 欠陥は原文と根拠を記録する。

## 中断と再開

- 中断時は現在の到達点、解消済み・残る義務、次の作業、未統合の branch / commit と証拠の場所を保存する。PR ごとの査読記録と [CI・マージの記録](references/integration.md#ci-とマージ) を分ける。投稿できない場合は `.tmp/` に保存し、再開先を報告する。
- 投稿・マージの権限や承認が不足したら、対象操作・理由・必要な承認を伝える。承認待ちの系列に依存する PR を積み増さず、独立に進められる作業を続ける。
- 再開時は査読記録から正式・直接の回数を復元し、共有ファイルの順番と単体記録を再照合する。[review-pr の監査手順](../review-pr/SKILL.md#手順) で未投稿分を照合する。最終判定の投稿だけが残る場合も、対象と証拠が同一なら重複査読せず、未投稿を確認して許可の範囲で同期する。対象が変わったら該当ゲートの規則に従う。

## 停止条件

- **完了** は全 AC 充足、最終判定 `達成済み`、Phase 3 の完了処理をすべて満たしたとき。
- **本文・PRD 欠陥** は残る全作業が再現済みの矛盾に依存するとき。**外部操作待ち** は必要な権限等がなく独立に進められる作業も尽きたとき。
- **budget** は明示された `max-iterations` 到達時。別設計・分割を試しても同じ単位で 5 周連続してマージできず、証明義務も減らない場合は `stall` とする。

## 終了時の報告

終了理由、AC と残る証明義務、性能、最終完了判定、マージ済み PR と最新 `main` commit、未統合の成果と再開位置を報告する。
