---
name: lean-prd-loop
description: Lean形式化PRDを小さいPRの積み上げと並列証明で完了まで自走して進める。"$lean-prd-loop path/to/prd.md"やLean PRDの実装依頼で使う。非Lean PRDにはprd-loop、完了判定だけならprd-completion-reviewを使う。
---

# Lean PRD Loop

Lean 形式化 PRD を、**1. 依存順の計画 → 2. 小さい PR の並列実装 → 3. 最終完了レビュー** の 3 段階で完走させる。

- 起動: `$lean-prd-loop docs/prd/<prd-file>.md`（任意: `max-iterations <N>`、対象範囲の指定）
- **自走原則**: 数学本文という原本がある以上、本文や PRD に誤りがない限り、設計・PR 分割・設計の作り直し・性能改善・レーン間の解釈判断はすべてループ内で自走して解決する。止まって人間へ確認を求めるのは、数学本文・PRD 自体に誤りや矛盾が見つかったときだけにする。
- PRD は編集しない。

## 参照先

基準や反証観点はリンク先をそのまま適用し、ここで言い換えない。

- 横断規律・PR 共通確認・語彙・PRD 削除: [Workflow guideline](../../../docs/workflow/guideline.md)、[語彙ルール](../../../docs/workflow/vocabulary.md)、[PRD guideline](../../../docs/prd/guideline.md)
- Lean 規律・`lake build` 運用・statement 品質: [AAT guideline](../../../docs/aat/guideline.md)、[Lean 品質基準](../../../docs/aat/lean_quality_standard.md)
- 共有レビュー手順・反証チェック: [review-protocol](../_shared/review-protocol.md)、[refutation-checklist](../_shared/refutation-checklist.md)、[lean-refutation-checklist](../_shared/lean-refutation-checklist.md)
- ビルド性能と高速化: [performance.md](references/performance.md)

## 手順

### 0. 開始確認と再開位置の特定

1. `git status --short --branch` が clean なことを確認し、`git switch main && git pull --ff-only` で最新化する（未コミット変更があれば始めずに報告する）。
2. PRD と `.github/workflows/` を読み、実装先・許可 import・検証コマンド・一次仕様を確認する（対象を読み取れなければ `本文・PRD 欠陥` で止まる）。
3. 並列 PR で毎回競合する巨大な単一集約ファイル（例: 5,000 行超の `AxiomAudit.lean`）や、その分割 Issue がないか確認する。分割 Issue があれば先に片付けてから本編に入り、すぐ分割できない場合も共有ファイルの編集は各 PR のマージ直前まで遅らせる。
4. tracking Issue（`Lean PRD Loop: <PRD ファイル名>`、既存の `PRD Loop: <PRD ファイル名>` があれば再利用）を探すか作成し、進捗と性能の記録先にする。
5. tracking Issue と `main` の実体から再開位置を判断する（計画済みなら Phase 2、全 AC が揃っていれば Phase 3 へ進む）。

### 1. Phase 1: 依存順と PR 単位の計画（初回のみ）

全章の巨大な `sorry` スケルトンを別ブランチで抱え込まず、`main` を唯一の土台として小さい PR を積み上げる計画を作る。

1. **接続口の調査**: 使う mathlib API・型クラス・宇宙パラメータと、既存実装（Part I / II 等の実構文・実モデル・Law 型）の接続口を並列 `rg` で調べる。
2. **PR 単位の分割**: 上流を薄く・下流を横に広げる依存 DAG を組み、1 PR あたり **10〜20 ファイル / 3,000〜5,000 行以内** を目安に実装単位（Wave / トラック）を切る。
   - 既存層との接続が重いトラックは、最初から **「① 土台接続＋代表具体例 1 本の PR」** と **「② 上位定理・残り具体例の PR」** の 2 段階に分ける。
   - 1 つの AC を複数単位に分ける場合は、各単位の「対象内」「対象外（後続担当）」「後続への接続口」を決めておく。
3. **計画の記録**: 確定した Wave / PR 計画（依存順と各単位の対象内・対象外）を tracking Issue に書く。

### 2. Phase 2: 小さい PR の並列実装（全 AC 完了まで反復）

依存が満たされた単位から、最新 `main` を土台に 1 PR ずつ高回転で進める。

1. **ブランチと Issue**: 最新 `main` から PR ブランチを切り、対応する sub-issue が無ければ `$issue-creater` で作成して tracking Issue に紐付ける。
   - 1 つの AC を複数子 Issue に分ける場合は、AC 原文の引用に加えて次の 3 点を子 Issue に明記する：
     - **対象内**: この子 Issue で閉じる主張・接続・具体例
     - **対象外**: 後続 Issue（`#NNNN`）へ送る義務
     - **後続への接続口**: 後続が使う公開定義・定理
2. **定義と最小例の先行証明（親）**:
   - この PR で導入する共有の型・定義・基本 API を `sorry` ゼロで書く。
   - 大量の一般定理に入る前に、**本文の具体例・反例 1 組（肯定例＋否定例）を既存層の実モデルと繋いで `sorry` ゼロで通し**、定義の弱化・過剰仮定・接続漏れをこの時点で潰す。
   - 土台モジュールだけ親が `lake build` して `.olean` を作る。
3. **並列証明（複数 worker）**: 土台だけに依存して互いに独立な定理・具体例ファイルを、履歴なし（`fork_turns: "none"`）の複数 worker に重複なく配分し、`sorry` を埋める。
   - worker は担当ファイルだけ編集し、`lake build` 禁止（`lake env lean <file>` のみ）、statement 変更禁止、`sorry` / 禁止構文ゼロ、[performance.md](references/performance.md) に従う。
   - 完了時に `lake env lean -Dprofiler=true -Dprofiler.threshold=500 <file>` を実行し、30 秒超・カーネル確認の滞留が出たら、具体構造上の直接証明をやめて抽象補題へ分解する（自力で直せなければ親へ返す）。
   - statement 変更が必要になったら worker は勝手に変えず親へ返す。親は数学本文・PRD の原文と照合し、設計側を直すか、本文・PRD 自体の誤りなら `本文・PRD 欠陥` として扱う。
   - 依存が多段なら、親が前段を `lake build` してから次段の worker を起動する。
4. **統合・PR 前チェック（親）**:
   - 入口ファイル・公理監査ファイルなど共有ファイルの編集は、PR を出す直前（最新 `main` に追従した直後）に行い、無駄な競合を避ける。
   - 次を通して PR を出す：
     - 編集・新規作成した非集約ファイルと対象モジュールの `lake build`、`sorry` / `native_decide` / `skipKernelTC` 0 件
     - [performance.md](references/performance.md) の性能確認（単一ファイル上限 30 秒・`maxHeartbeats` 件数・計測結果を PR 本文に載せ、30 秒超は PR 前に落とす）
     - PRD と CI workflow のローカル機械チェック、`Workflow guideline`・`refutation-checklist` §6 の共通確認
     - **PR 前 4 点セルフチェック**: (a) 閉じたラッパーではなく既存層の実型に直接つながっているか、(b) 新規 `Prop` に肯定・否定の具体例があるか、(c) 未使用の仮定・引数がないか、(d) 入口・監査ファイルの import と登録が通るか。
   - `Formal/SHIGURE/**` のように専用 CI が全宣言の公理依存を自動検査する領域では、親による全宣言の手動 `#print axioms` は行わず、同一 head の CI 成功結果を一次証拠とする。
5. **PR・2 lane 査読・立て直し・マージ**:
   - **PR 作成と査読**: `.github/pull_request_template.md` と `Lean 品質基準` を満たして PR を作り、CI の完走を待たずに `$review-pr <PR>` を実行する（`$math-lean-review` は通常 PR が独立 2 lane、保護対象更新のみ独立 4 lane）。指摘は `review-protocol` に沿ってまとめて直し、手順 2.4 をやり直す。1 PR の正式査読は **初回 + 本筋修正後 2 回（計 3 回）** を上限とする。
   - **立て直し（自走で解決）**: 次のいずれかに当たったら、同じ PR に継ぎ足さず立て直す。
     - ファイル数が初期計画の 2 倍超、または 30 ファイル超になった
     - 再査読（R2）後も、構造や実モデル接続の中心指摘が残った
     - 1 PR の正式査読上限（計 3 回）に達した
     次の 3 つから選び、人間待ちで止めずに自走する：
     1. **PR を分ける**: 土台接続 PR と上位定理・具体例 PR に分け、子 Issue の対象内・対象外を書き直して小さい PR からマージする。
     2. **設計を作り直す**: 合わない中間層を捨て、手順 2.2（定義＋最小例）から実モデルに直接つながる形へ組み直す（旧 PR は閉じて新 PR で出す）。
     3. **解釈割れは親が決める**: レーン間で一次仕様の読みや担当範囲の解釈が割れたら、親が数学本文・PRD の原文を確認して判断し（必要なら後続 Issue へ移管）、根拠を PR の監査コメントに書いて進む。
   - **本文・PRD 自体の誤り**: 反例や矛盾を再現できたときだけ、その 1 単位を `status:blocked`（該当原文と反例を tracking Issue に 3〜5 行で記録）として隔離し、依存しない別トラックを続ける。
   - **並行実装とマージ**: 独立トラックがあれば、前 PR のレビュー・CI 待ちの裏で次トラックの新規ファイル実装を別ブランチで進めてよい（共有ファイルはマージ順直前に編集）。`$review-pr` の `Mergeable`（または直接対応で全指摘解消）、`gh pr checks <PR>` の全 CI green、PR への監査コメント投稿済みの 3 条件が揃ったら `gh pr merge <PR> --merge --delete-branch` でマージする。
6. **同期と性能改善**: `git switch main && git pull --ff-only` で同期し、tracking Issue を更新する。CI 所要時間が直近 `main` より 2 分以上増えるなど目立って悪化した場合は、次の機能 PR に進む前に [performance.md](references/performance.md) に沿って重いファイル・上流 import・集約ファイルを自走で改善する。`max-iterations` 未達なら次へ進む。

### 3. Phase 3: 最終完了レビュー（独立 4 lane）と完了処理

1. 未着手・未達・`blocked` がすべて無くなったら、`main` に `sorry` が無いことを確認する。
2. `$prd-completion-review <PRD パス>` を独立 4 lane で実行する（checklist のチェック状態や親の見込みは渡さない）。
3. `達成済み` なら結果を tracking Issue にコメントし、`PRD guideline` に従って PRD 削除と tracking Issue クローズを行う。`未達あり` / `未確認あり` なら不足を Issue 化して Phase 2 に戻り自走で解消する（修正後は新 commit で 4 lane 再実行）。`PRD 欠陥あり` なら `本文・PRD 欠陥` で止まる。

## 停止条件

基本の停止条件は次の 3 つだけ。本文や PRD に誤りがない限り、設計変更・分割・性能改善で自走して完走する。

```text
完了:          全 AC 充足かつ `$prd-completion-review`（4 lane）が `達成済み`。
本文・PRD 欠陥: 数学本文または PRD 自体に誤り・矛盾が見つかり、残る未達トラックがすべてそれに依存して進められない。
budget:        明示指定された `max-iterations` に達した。
```

（※ 上記以外で、同じ単位を別設計・分割でやり直しても 5 周連続でマージできず明らかな無限空転に陥った場合のみ、安全弁として `stall` 停止し、原因と残課題を報告する。）

## 終了時の報告

終了理由、AC・Wave スコアボード、性能サマリ（重いファイル・`maxHeartbeats` 件数・直近 CI 時間）、最終完了レビュー結果、周回ログ、マージ済み PR と最新 `main` commit、欠陥箇所（該当する場合のみ）と次回再開点を報告する。
