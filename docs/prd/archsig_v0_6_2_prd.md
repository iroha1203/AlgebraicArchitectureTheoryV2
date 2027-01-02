# ArchSig v0.6.2 PRD — Law 駆動開発ツールチェイン・信頼性強化・立ち位置の鮮明化

> 本 PRD は [PRD guideline](guideline.md) に従う一時的な作業仕様であり、全受け入れ条件の充足・レビュー・恒久文書への反映・リポジトリ内参照ゼロ化をもって削除する。

---

## 1. 問い（Questions to Answer）

1. **立ち位置と差別化**: 「形式手法（正しさの数学証明）」とも「単発チェック止まりの Linter / Policy-as-Code」とも異なる、**AAT / SHIGURE にもとづくエンジンを備えた Law 駆動開発ツール**としての役割・保証境界・代表事例を、対外文書・仕様・Web・同梱ツールチェイン全体で誤解なく伝えられるか。
2. **計算連鎖の信頼性とスケーリング**: 複数コマンドを自動連鎖しても `--limit`・`--snapshot`・`--law-module` の条件落ち・判定不一致・異常終了後の破損・大規模 `diff`/`forall` のメモリ／出力膨張を起こさず、安定して決定論的に完走できるか。
3. **最小限の CLI 拡張**: v0.6.x の 16 コマンド体系・統一 DSL・`archsig.response/1` 後方互換を保ったまま、長期実務運用と CI 接続に本当に必要な最小限の拡張（`archsig lock` の移動・明示廃止・消失 3 分離、`max_eval_steps` の `--limit` 統合、`--format sarif`）だけで要求を満たせるか。
4. **全工程ツールチェインと Law ライフサイクル**: 単一入口（`archsig`）と 4 層構造のツールチェイン（SDLC Playbook 7 本・共通の Law ライフサイクル・Law QA・検証基準改変防止原則）により、初回導入だけでなく **2 本目の PR や別エージェント・別サービスへの変更でも同じ Law を無理なく使い続けられるか**。

---

## 2. 現状診断（Current Diagnosis）

v0.6.1 時点の実証アーカイブ（Google Drive `ArchSig v0.6.1` Rounds 1〜10・Wave 3）、リリース前 QA（`#8618`・修正 PR `#8636`）、および現行 `main` コードベースの監査から、次の一次事実が確認されている。

1. **対外メッセージと実態のズレ**:
   - 実証（Round 10）では、単発の自己完結課題はフロンティア LLM 単体も解ける一方、ArchSig は「1 モデル 45 行の 7 用途償却（記述量 87.9% 削減）」「ミリ秒・\$0 決定論 CI」「改ざん検知付き監査証跡」「30% 誤読下での偽安全宣言 96.2% 削減」「連続 50 コミット 80% 自動保守」で決定的価値を示した。
   - しかし現行の [WHY_ARCHSIG.jp.md](../../tools/archsig/WHY_ARCHSIG.jp.md)・[README.jp.md](../../tools/archsig/README.jp.md)・[website ArchSig ページ](../../website/src/ja/archsig/why/index.html) には、形式手法と横並びの比較表（例: 形式手法に対する「事前に完全なモデルが必要」の記述）やモデル計算に対する過大な「証明」表現が残り、軽量な形式手法と誤認されやすい。
2. **計算連鎖と大規模ワークロードの残存リスク**:
   - `#8618` / `#8636` で `--limit`・`--snapshot` のハンドル／`next_actions` 引き継ぎ漏れが露見しており、Playbook で複数コマンドを連鎖する前に全 16 コマンド横断の引き継ぎ検証が不可欠である。
   - 現行コードに以下のスケーリング・エッジケース残課題がある：
     - `tools/archsig/crates/compiler/src/diff/` における密行列膨張（単一ターゲット比較で最大 RSS 491 MiB・証跡 JSON 22.81 MiB・ウォームキャッシュがコールドの約 2 倍遅延）。
     - `tools/archsig/crates/eval/` の `forall` 違反時 `locations` 全添付による stdout JSON 膨張（8 KiB → 851 KiB）。
     - `tools/archsig/crates/eval/src/expr.rs:21` のハードコード `MAX_EVAL_STEPS = 200_000` および `tools/archsig/crates/eval/src/verify_eval.rs:349` の `PARALLEL_TUPLE_THRESHOLD = 256`（既定 `max_enum_points = 256` との並列化デッドゾーン）。
     - Round 6/7 残存 3 課題（`interpretation` の `proposed` 分岐による `static_analysis` 無警告上書き、`lock --relocate` 拒否時の空 `findings`、`plan-obs --coverage --target` フィルタ漏れ）および非テストコード内の `unwrap()` / `expect()` / `panic!` 箇所。
3. **長期運用・CI 連携・全工程サポートの隙間**:
   - リファクタリングに伴うファイル移動・明示的な廃止・意図しない消失を `archsig lock` で区別して扱う経路がなく、長期運用でのアンカー整理と検査範囲の変化追跡が詰まりやすい。
   - GitHub Code Scanning / IDE インライン注釈へ直接渡せる機械標準出力（SARIF）と、公式 CI レシピが未整備である。
   - 同梱 7 SKILL は機能別に並列配置されており、単一入口からの SDLC オーケストレーション、Law の発見〜妥当性確認〜採用〜改訂〜廃止の一貫フロー、および AI が Law を無断緩和・対象除外して検証を通す行為を防ぐ仕組みが揃っていない。
4. **常設品質基盤とクロスプラットフォーム検証の不足**:
   - リポジトリ内に常設の property-based テスト／ファジング回帰スイートがない。
   - `.github/workflows/archsig-release.yml` は 4 ターゲットのビルドとファイル存在確認のみで、生成バイナリの実機スモーク実行を行っていない。

---

## 3. 基準文書・依存先・参照 Issue

- **企画合意 Issue**: `#8654`（`[設計] ArchSig v0.6.2 企画：実務全工程のツールチェイン化・信頼性強化・非形式手法としての差別化`）
- **恒久ガイドライン・仕様書（Source of Truth）**:
  - [Tooling 編集ガイドライン](../tool/guideline.md)
  - [ArchSig 公開用語集](../tool/archsig_terminology.md)
  - [ArchSig v0.6.x I/O 仕様](../tool/archsig_v0_6_0_io/README.md)（プロトコル仕様 `archsig/0.6.0`）
  - [ArchSig ⇔ TLA+（TLC）双方向連携仕様](../tool/archsig_tla_bridge.md)
  - [ArchSig v0.6.0 製品コンセプト](../tool/archsig_v0_6_0_concept.md)
  - [Workflow guideline](../workflow/guideline.md)・[語彙ルール](../workflow/vocabulary.md)
  - [Website guideline](../website/guideline.md)
- **参照一次データ・過去 QA**:
  - Google Drive `ArchSig v0.6.1` 実証アーカイブ（Rounds 1〜10・Wave 3）
  - v0.6.1 リリース前 QA トラッキング `#8618`（修正 PR `#8636`）

---

## 4. Target Statement（v0.6.2 の到達目標）

> **ArchSig とは、AAT / SHIGURE にもとづくエンジンを備えた、Law 駆動開発ツールである。守りたい性質を Law として一般化し、アーキテクチャを計算可能にすることができる。**

ArchSig v0.6.2 は、v0.6.x のプロトコル互換性（統一 DSL・16 コマンド体系・`archsig.response/1`・`semantics: "archsig/0.6.0"`）を維持したまま、次を達成する。

1. **信頼できる計算連鎖基盤**: 全 16 コマンドの条件引き継ぎ・決定論・異常回復・大規模 `diff`/`forall` 性能を固め、常設の軽量 property-based テストと 4 プラットフォーム配布スモーク検証（承認前提）で退行を防ぐ。
2. **最小限・高実用な CLI 拡張**: 新トップレベルコマンドを追加せず、長期運用と CI 連携に不可欠な 3 点（`archsig lock` の移動・明示廃止・消失 3 分離と検査範囲変化の分離報告、`max_eval_steps` の `--limit` 統合、診断系コマンドの `--format sarif`）だけを実装する。
3. **開発全工程を貫通する単一入口・4 層構造のツールチェイン**: フロントドア `archsig`（既存 7 SKILL 互換維持）＋ 7 本の SDLC Playbook（優先 4 本・拡張 3 本）＋共通の **Law ライフサイクル**・**Law 自体の QA**・**検証基準改変防止原則** により、初回導入から 2 本目の PR・別サービス再利用まで一貫して回ることを実測で確認する。
4. **鮮明な立ち位置と保証 3 層境界の対外同期**: 形式手法の代替ではなく Law 駆動開発ツールである立場（必要な場面で不変条件検査・不能診断・TLA+ 連携といった厳密計算を部分的に活用できること）と、① SHIGURE エンジンがモデル上で厳密計算する範囲、② `archsig.lock`・静的解析・`triage` で同期を担保する範囲、③ 実テスト・型検査・必要時の TLA+ へ委ねる範囲を、代表事例 2 本とともに全文書・Web・同梱資産へ一貫反映する。

---

## 5. 要求（Requirements）

### Group A: 計算連鎖の信頼性・スケーリング基盤（Phase 1・最優先）

- **R-A1（全 16 コマンドの条件引き継ぎ）**: ハンドル（`h_...`）および `next_actions[]` を経由して後続コマンドへ接続しても、`--limit`・`--snapshot`・`--law-module` の適用条件が欠落・変質しないこと。全該当経路を横断する自動テストで固定する。
- **R-A2（決定論・同値性・欠測非隠蔽・異常回復）**:
  - 増分検証（`verify --from-diff`）と全件検証、キャッシュ有無（`--no-cache` vs warm）、並列度（`--jobs 1/2/4`）の間で意味上の判定および出力ダイジェストが一致すること。
  - 必要な観測が欠落・消失した入力を決して `established` にせず、確定反例の非隠蔽と `undetermined` 規律を保つこと。
  - 排他ロックファイル `.archsig/write.lock` の未保持残留・中断経路からの安全な再実行性（OS 間のロック挙動差異を含む）、計算途中中断時のキャッシュ非汚染、破損キャッシュ／ストアの fail-closed 診断を備えること。
- **R-A3（大規模 `diff` / `forall` / 並列評価のボトルネック解消）**:
  - `tools/archsig/crates/compiler/src/diff/` の密行列膨張を解消し、比較対象座標への射影・疎表現化によって最大 RSS・証跡 JSON サイズ・ウォームキャッシュ速度の逆転を是正する。
  - `forall` 違反時の `findings[].locations` を反例タプルに直接起因する最小集合へ絞り込み、決定論的な件数上限と集約メタデータで stdout JSON の膨張を抑止する。
  - `tools/archsig/crates/eval/src/verify_eval.rs:349` の `PARALLEL_TUPLE_THRESHOLD = 256` デッドゾーンを実測に基づき見直す。
- **R-A4（残存エッジケース掃討とゼロパニック監査）**:
  - 残存 3 課題（`interpretation` の `proposed` 分岐による `static_analysis` 無警告上書き、`lock --relocate` 拒否時の空 `findings`、`plan-obs --coverage --target` の絞り込み漏れ）を修正する。
  - `tools/archsig/crates/*/src/`（非テストコード）の `unwrap()` / `expect()` / `panic!` 箇所を監査し、外部入力・破損ファイル・I/O 異常の経路からパニックを排除する。

### Group B: 最小限に厳選した CLI 拡張（Phase 2・v0.6.x 非破壊）

- **R-B1（`archsig lock` の移動・明示廃止・消失 3 分離）**:
  - 新トップレベルコマンドを追加せず、既存 `archsig lock`（および `status --freshness`）の枠内で以下を厳密に区別する。
    1. **移動（Moved）**: 同一ファイル内の行移動およびリネームされたファイルへの一意一致移動を、内容ハッシュ一致の下で安全に追従する。
    2. **明示的な廃止（Explicitly Retired）**: 廃止実行前に影響するスナップショット・宣言・対象件数変化を表示（ドライラン可）し、人間の明示操作で廃止証跡を記録したうえで、対象 Law の必要観測を再評価する（欠測を成立扱いにしない）。
    3. **意図しない消失（Unexpectedly Missing）**: 参照ファイルや対象アンカーが事前申告なく消えた場合は `missing_file` 等で fail-closed 停止し、暗黙削除を禁止する。
  - **判定結果と検査範囲変化の分離報告**: アンカー整理や対象廃止の後続出力では、判定（例: 残り 99 サービスが `established`）と検査範囲の変化（例: `forall` 対象が 100 → 99 に減少、外れた 1 件とその理由）を別フィールド／別項目で明示し、レビューで見落とさない形にする。
- **R-B2（`max_eval_steps` の既存 `--limit` 統合）**:
  - `tools/archsig/crates/eval/src/expr.rs:21` の固定上限 `MAX_EVAL_STEPS = 200_000` を既存の計算上限体系（`--limit max_eval_steps=N` および `archsig.workspace` の `limit max_eval_steps = N;`）へ統合し、既定値互換を保ちつつハンドル・後続コマンドへの引き継ぎを R-A1 とあわせて検証する。
- **R-B3（診断系コマンドへの `--format sarif` 追加と Job Summary 公式テンプレート）**:
  - 既存グローバルフラグ `--format` に `sarif`（SARIF 2.1.0 準拠・決定論出力）を追加する。
    - **対応コマンド（7 コマンド）**: `status`・`verify`・`solve`・`compose`・`triage`・`plan-obs`・`diff`（`findings[]` と `locations[]` を SARIF `results[]` へ写像する）。
    - **非対応コマンド（9 コマンド、`exit 64 (usage)` で明示拒否）**: `init`・`fmt`・`lock`・`record`・`show`・`explain`・`tla`・`version`・`help`。
  - `archsig.response/1` JSON から GitHub Actions Job Summary / PR レビュー要約を生成する公式テンプレート・CI レシピを同梱・検証する。

### Group C: 単一入口・4 層構造の同梱 SKILL ツールチェイン化と Law ライフサイクル（Phase 3）

同梱スキル群は v0.6.1 の並列配置から、必要な要素だけを遅延ロードする **単一入口・4 層構造の Law 駆動開発ツールチェイン** へ再編する。

```text
tools/archsig/skills/
├── archsig/                      # 単一フロントドア（SKILL.md 約 2〜3 KB）
│   ├── SKILL.md                  # 意図ルーティング・局所変更スキップ判断・Playbook 起動・HumanGate 制御
│   ├── worker.md                 # サブエージェント起動時の 1 行目読込規律（約 1〜1.5 KB）
│   ├── playbooks/                # 内部 Playbook 7 本（スラッシュコマンドを乱立させない）
│   │   ├── onboard.md            # [優先] 初期導入・リポジトリ調査・レシピ生成・初回 Law QA
│   │   ├── feature.md            # [優先] Law 確認 → 編集前計算 → 実装 → 差分検証 → QA テスト → gate
│   │   ├── bugfix-postmortem.md  # [優先] 障害再現 → Law 一般化 → Law QA → 修正 → 回帰 QA → gate
│   │   ├── pr-review-merge.md    # [優先] ハンク影響 → 3 枝合流 → 読解収束 → Law/対象縮小審査 → gate
│   │   ├── design-review.md      # [拡張] Pre-Code PRD/RFC → Law 抽出 → 将来耐性/公開境界 → gate
│   │   ├── refactor-migrate.md   # [拡張] 内部置換/段階移行 → lock 移動/廃止 → gate
│   │   └── release-audit.md      # [拡張] required/optional 棚卸し → Law 廃止候補 → SARIF/証跡 → gate
│   └── agents/openai.yaml
├── archsig-law/                  # 新設・単一責務スキル：Law ライフサイクル＆4 点 QA＆例示ペア管理
├── archsig-gate/                 # 新設・単一責務スキル：独立完了判定＆基準改変防止ゲート（全 Playbook 末尾必須）
├── archsig-help/                 # 読み取り専用ガイド・適材適所仕分け・トラブル対応
├── archsig-spec-check/           # v0.6.x 互換・単一責務スキル（仕様適合・triage）
├── archsig-diff-check/           # v0.6.x 互換・単一責務スキル（差分影響・鮮度回復・並列合流）
├── archsig-design-explore/       # v0.6.x 互換・単一責務スキル（修復・最適化・将来耐性・移行）
├── archsig-test-design/          # v0.6.x 互換・単一責務スキル（Law 駆動 QA 仕様・実テスト接続）
├── archsig-visualize/            # v0.6.x 互換・単一責務スキル（Layer 1 + Layer 2+ HTML 可視化）
├── archsig-observe/              # v0.6.x 互換ファサード（`archsig` 誘導＋TLA+/トレース詳細入口のみ保持）
└── _shared/
    ├── principles/               # 短い原則カード 9 枚（各 15〜25 行、名前で途中指示可能）
    ├── harnesses/                # ハーネス読替表（claude-code / codex / cursor / antigravity）
    ├── references/               # CLI / DSL / TLA+ / 静的解析 / Job Summary テンプレート
    ├── assets/                   # ドメイン別スターター 6 種 ＋ 代表事例 2 本 ＋ UC-1〜12
    └── scripts/verify-assets.sh  # バイナリ・アセット・Playbook 必須項目・リンク・CLI 同期の自動検査
```

- **R-C1（単一入口 `archsig`・`worker.md`・既存 7 SKILL 互換・適材適所仕分け）**:
  - フロントドア `archsig/SKILL.md` を新設し、利用者がゴール・完了条件・制約を伝えるだけで 1 本の内部 Playbook を選択し、チェックリスト展開と工程スキル連鎖を行う構造にする（長い会話でのタスク切替用に `"new task"` による Playbook 再選択を明記する）。
  - サブエージェント起動時のキックオフ 1 行目に `Read <path>/worker.md before anything else.` を必須化し、マルチ観測者（`triage --compare`）・並列実装・独立ゲート検証のサブエージェントへ 3 段階バイナリ解決・由来分離・欠測非補完・Law 無断緩和禁止を確実に引き継ぐ。
  - v0.6.x 互換として既存 7 SKILL 名の直接呼び出し経路を維持しつつ、従来の肥大な `archsig-observe` は薄い互換ファサードへ簡素化し、重複記述を共通部品へ集約する。
  - フロントドア入口に**適材適所仕分け**を設け、単一ファイルの局所変更など既存の型検査・Linter・単体テストで十分なケースでは ArchSig を使わない判断を明示提案する。
- **R-C2（`archsig-law` による Law ライフサイクルと Law 自体の QA 4 点確認）**:
  - 全 Playbook 共通の Law 操作スキルとして **`archsig-law`** を新設し、`発見 → 一般化 → 記述 → 妥当性確認 → 採用 → 適用 → 改訂・統合・廃止` のライフサイクルを一貫して担わせる。
  - 新規または改訂 Law を採用する前の共通確認（Law QA 4 点）を必須化し、採用 Law ごとに正常例・反例ペアを残して将来の緩みすぎ・厳しすぎを双方検知できるようにする：
    1. 障害・違反構成で `refuted` を検出し、修正後の正常構成で `established` になること。
    2. 許容すべき正常例（例: 開発環境向けデバッグ設定）を誤って禁止しないこと。
    3. 判定に必要な観測値が欠測し他の根拠もない場合に `undetermined` になること。
    4. 既存の採用済み Law 群と併せて同時成立する構成を少なくとも 1 つ示せること。
- **R-C3（SDLC 7 Playbook の段階整備・必須項目定義・`onboard` レシピ自動生成）**:
  - 各 Playbook（`archsig/playbooks/<name>.md`、約 2〜3 KB）には **① 必須入力、② 必須工程と省略可能工程、③ 引き渡すハンドル、④ `undetermined` 時の分岐、⑤ 人間判断関門（`HumanGate`）、⑥ 完了に必要な一次証拠（`archsig-gate` 入力）** を必ず定義する。
  - **優先 4 本（最優先・厳格通し実証）**:
    1. `onboard`: 対象リポジトリを事前調査し、既存静的解析の抽出コマンド・実テスト実行コマンド・変更頻度の低い起点ファイル・ワークスペース構成をワークスペース内のリポジトリ固有レシピ（例: `archsig.repo-recipe.md`）として書き出して実動作検証まで完了する（PR #2 以降の別エージェントが再調査ゼロで再利用できるようにする）。あわせて規則候補発見・スターター適用・初回 Law QA を行う。
    2. `feature`: 採用済み Law の適用・編集前計算（`--why-not` / `solve`）・新要件衝突時の改訂案提示・無回帰修復・回帰 QA テスト導出。
    3. `bugfix-postmortem`: 障害原因の一般化・`archsig-law` による 4 点 QA（修正前 `refuted` と修正後 `established` の再現）・回帰テスト化・CI 編入。
    4. `pr-review-merge`: ハンク粒度影響抽出・3 枝以上並列 PR 合流・マルチ観測者収束・Law 変更や検査対象縮小の審査。
  - **拡張 3 本（同一 v0.6.2 内で全工程網羅を完了）**:
    5. `design-review`: コードを書く前の PRD / RFC / OpenAPI / ADR からの Law 抽出・具体例と反例による意図確認・将来要求耐性・API 境界設計。
    6. `refactor-migrate`: 公開境界固定の内部置換・段階移行（`--migrate`）・旧 Law の廃止条件確認と `archsig lock`（R-B1）によるアンカー追従。
    7. `release-audit`: 採用済み Law（`required`/`optional`）と観測範囲の棚卸し・重複/陳腐化/廃止候補抽出・SARIF/証跡一覧。
- **R-C4（`archsig-gate` による独立完了判定・基準改変防止・リスク比例サブエージェント実行）**:
  - すべての Playbook 末尾で必須実行する独立監査スキル **`archsig-gate`** を新設し、自己申告ではなく実アーティファクトのみから `VERIFIED` / `NOT VERIFIED` を判定する：
    1. 該当 Playbook の必須工程ごとに、実ハンドル（`h_...`）・`evidence.json`・`archsig.lock` の鮮度（`proof_scope.source_freshness == "fresh"` または `archsig lock --check` 通過）・保存済みハンドルと現行ワークスペース IR の同期（`ir_sync == "matched"`）が揃っているか検査する（必須検証飛ばしの機械的拒否）。
    2. `git diff` による `*.law` / `*.atoms` 変更および R-B1 による検査範囲縮小（例: `forall` 100 → 99）を検査し、理由・影響範囲・失われる保証・代替 Law の有無・Law QA 4 点結果・人間承認記録が欠けている場合は **`NOT VERIFIED` で完了を拒否**する（Law の無断緩和・対象除外の遮断）。
    3. コード編集を伴う場合は、モデル検算だけでなく実コード反映 → `v2 extends v1` 再観測 → `diff` → 実テスト通過の一次出力を確認する。
  - **実行ポリシー（高信頼と 2 本目 PR コストの両立）**: 通常タスクでは、同一セッション内の独立再検査パスとして `archsig-gate` を実行する。一方、高リスク局面（`*.law` / `*.atoms` 変更、検査範囲縮小、`pr-review-merge` の複数 PR 合流、`release-audit`、または利用者明示指定時）では、サブエージェント対応ハーネスにおいて必ず別コンテキストの読み取り専用サブエージェント（`worker.md` 注入）として起動する。サブエージェント非対応環境では同一セッション内の独立再実行パスへフォールバックし、ゲート省略は一切禁止する。
- **R-C5（名前で指示できる原則カード 9 枚とハーネス読替表）**:
  - `_shared/principles/` に 1 枚 15〜25 行の短い原則カード 9 枚を整備し、Playbook から参照するとともに人間が途中から名前で軌道修正できるようにする：
    `law-driven-not-formal-proof` / `smallest-tool-first` / `source-ssot-and-freshness` / `provenance-not-guesses` / `law-lifecycle-and-qa` / `no-gate-gaming` / `compute-before-edit` / `verify-on-real-code` / `converge-ambiguous-readings`。
  - スキル・Playbook 本文はハーネス非依存の概念操作（`read` / `edit` / `run_shell` / `spawn_readonly_subagent` / `ask_human` / `todo_list`）で記述し、`_shared/harnesses/` に Claude Code / Codex / Cursor / Antigravity 向けの 1 ページ読替表を配置する。
- **R-C6（ドメイン別スターターパックと代表事例アセット）**:
  - スターター資産を CLI から独立した同梱ツールチェイン側へ集約し、現行 `profile-production-hardening` に加えて現場頻出 5 領域（レイヤー境界・API 互換性・認可/マルチテナント境界・タイムアウト/プール予算・IaC×アプリ設定）を整備する。
  - 代表事例 2 本を再現可能アセットとして同梱する：
    1. **代表事例 1（並列 AI PR 合流）**: 接続プール残り予算 10 枠に 3 本の AI PR が各 +4 枠を追加（2 本組合せは全通過、3 本で 2 枠超過）→ 同一 Law で `compose --merge` → `solve` → `plan-obs --test-cases --from-diff` を貫通。
    2. **代表事例 2（障害知識の別サービス再利用）**: PR #1 で本番障害を一般化 Law 化（正常例・反例付き）→ PR #2 で別エージェントが別サービスへ同種設定を追加 → PR #1 の Law を書き換えずに再発を検出。

### Group D: 立ち位置の鮮明化・恒久文書・Web・仕様の 3 点同期（Phase 3 後半）

- **R-D1（Law 駆動開発ツールとしての全面リポジショニング）**:
  - コア定義（「AAT / SHIGURE にもとづくエンジンを備えた Law 駆動開発ツール。守りたい性質を Law として一般化し、アーキテクチャを計算可能にすることができる」）と保証の 3 層境界を対外説明の軸として統一する。
  - 形式手法の代替ではなく、必要な場面で不変条件検査・不能診断・TLA+ 連携といった厳密計算を部分的に活用できる立場を明記する。あわせて TDD（テスト駆動開発）・SDD（仕様駆動開発）・Linter/ArchUnit/OPA・形式手法との対比、使わない場面（Non-Use Cases）、代表事例 2 本（接続プール 3 並列 PR・障害知識再利用）を次の恒久文書と公開面へ一貫反映する：
    - `tools/archsig/WHY_ARCHSIG.{md,jp.md}`・`tools/archsig/README.{md,jp.md}`
    - `docs/tool/archsig_v0_6_0_concept.md`・`docs/tool/archsig_terminology.md`・`docs/tool/guideline.md`（必要に応じて更新）
    - `docs/tool/archsig_v0_6_0_io/`（R-B1〜R-B3 の仕様・EBNF・結果スキーマ同期）
    - `tools/archsig/manual/{en,ja}/`
    - `website/src/{,ja/}archsig/`
  - 形式手法に関する不正確な記述（`website/src/ja/archsig/why/index.html` の「事前に完全なモデルが必要」等）およびモデル計算を実コード動作の数学的証明と誤認させる過大な「証明」表現を、全対象文書・CLI `-H`/`explain` テキストから除去する。
- **R-D2（3 点同期・セルフモデル・版数更新）**:
  - 仕様・CLI 実装・同梱ツールチェイン・`verify-assets.sh`・`tools/archsig/self_model/` の整合を機械検証で固定し、バイナリ版数を `0.6.2`（`semantics: "archsig/0.6.0"` 維持）へ更新する。

### Group E: 常設品質保証・4 プラットフォーム検証・マルチハーネス継続実証（Phase 4）

- **R-E1（常設軽量 property-based テストとアセット検証）**:
  - リポジトリ内に常設の軽量 property-based テスト（`fmt` 冪等性、`--jobs`/キャッシュ SHA-256 決定論、増分/全件 `verify` 同値性、欠測追加時の三値単調性、任意不正入力ゼロパニック）と、仕様・CLI・Playbook/SKILL 同期チェックを含む拡張 `verify-assets.sh` を整備する。
  - `.github/workflows/tool.yml` への組み込みは [Workflow guideline](../workflow/guideline.md#ci-への恒久追加の禁止) に従い人間の事前承認を得て行い、CI 合計 3 分以内の実測を条件とする。重いファジングと大規模性能ベンチマークは恒久 CI 外の別枠スクリプト／手順として管理する。
- **R-E2（4 プラットフォーム配布バイナリのスモーク検証）**:
  - 人間の事前承認を得たうえで、`.github/workflows/archsig-release.yml` の 4 ターゲット（`linux-x86_64`・`linux-arm64`・`macos-arm64`・`windows-x86_64`）の各 runner 上に、展開アーカイブの実バイナリを用いたスモークテスト（`version`・基本 `init/record/lock/verify/solve`・SARIF 出力・Windows パス区切り/CRLF・同梱アセット確認）を追加する。
- **R-E3（マルチハーネス実証と段階的一次対応）**:
  - **Claude Code** と **Codex** でツールチェインの受け入れテスト（優先 4 Playbook＋敵対テスト 2 本＋継続性テスト）を通し実証する。
  - **Cursor** と **Antigravity** 向けには配置・ハーネス読替手順を同梱し、同一の受け入れ条件を通過した段階で一次対応へ加える（未通過環境を一次対応済みと書かない）。
- **R-E4（実プロジェクト継続性実証 — 2 本目の PR 検証）**:
  - 実コード題材上で次を計測・記録する：① 初回導入から最初の有益な指摘までの時間、② 2 本目の PR における観測更新時間・トークン数・人間介入回数・手戻りの変化、③ PR #1 で本番障害から採用した Law を**書き換えずに** PR #2（別エージェント・別サービス）で同種設定の再発を検出できること。

---

## 6. 受け入れ条件（Acceptance Criteria）

- **AC1（計算連鎖の条件引き継ぎ）**: 全 16 コマンドのうちハンドルまたは `next_actions` を経由する全該当経路で、`--limit`（`max_eval_steps` 含む）・`--snapshot`・`--law-module` の条件が欠落せず維持されることが自動テストで確認されている。
- **AC2（決定論・欠測非隠蔽・異常回復）**: 増分 vs 全件、キャッシュ有無、`--jobs 1/2/4` で判定および出力ダイジェストが完全一致し、欠測による確定反例隠蔽がなく、`.archsig/write.lock` 残留・計算途中中断・破損キャッシュから安全に再実行できることが自動テストで確認されている。
- **AC3（大規模 `diff`/`forall` 回帰解消と実測ベンチマーク）**: `diff v1 v2` の密行列膨張（最大 RSS・証跡 JSON サイズ・ウォームキャッシュ逆転）、`forall` 違反 `locations` 膨張、および `PARALLEL_TUPLE_THRESHOLD` が解消され、数百〜数千対象級の固定代表入力で実行時間・最大 RSS・出力サイズの変化が実測比較されている。
- **AC4（残存バグ掃討とゼロパニック監査）**: R-A4 の残存 3 課題が修正・回帰テスト化され、非テストコードの `unwrap()`/`expect()`/`panic!` 監査が完了して外部入力・破損ファイル・I/O 異常経路のパニックが 0 件である。
- **AC5（`archsig lock` 3 分離と検査範囲変化の分離報告）**: `archsig lock` が移動・明示的な廃止（影響事前表示＋廃止証跡＋必要観測再評価）・意図しない消失（fail-closed 停止）を区別し、対象縮小時に判定結果と検査範囲変化（減少数・外れた対象・理由）を分離出力することが CLI E2E テストおよび仕様書（`inputs.md` / `execution.md` / `results.md`）で固定されている。
- **AC6（`max_eval_steps` 統合と `--format sarif`）**: `--limit max_eval_steps=N` および `archsig.workspace` 設定が機能し、`--format sarif` が対応 7 コマンドで SARIF 2.1.0 準拠の決定論出力を返し非対応 9 コマンドで `exit 64` を返すこと、および公式 GitHub Actions Job Summary テンプレートが実動作することがテストで確認されている。
- **AC7（単一入口・4 層ツールチェインと 7 Playbook）**: 以下の同梱資産が揃い、`verify-assets.sh` が全通過していること。
  - 単一入口 `archsig`（`worker.md`・局所変更スキップ判断・`"new task"` リセット含む）、新設中核スキル 2 本（`archsig-law`・`archsig-gate`）、既存 7 SKILL 名の直接呼び出し互換（`archsig-observe` 互換ファサード化）。
  - 原則カード 9 枚、4 ハーネス読替表、ドメイン別スターター 6 種・代表事例 2 本。
  - 必須項目定義を備えた 7 Playbook（優先 4 本［`onboard` のリポジトリ固有レシピ生成含む］・拡張 3 本）。
- **AC8（`archsig-gate` による敵対的 Playbook 受け入れテスト 2 本）**:
  1. 必須検証工程を意図的に 1 つ飛ばした状態で、`archsig-gate` が証拠不足を検出して `NOT VERIFIED` とし、Playbook が完了を拒否できること。
  2. 実装の違反を残したまま、Law の緩和または対象の除外だけで `verify` を通過させた状態で、高リスク局面として別コンテキストの読み取り専用サブエージェント（非対応環境では独立再実行パス）で起動した `archsig-gate` が変更理由と承認証跡の欠如を検出し、`NOT VERIFIED` で修正完了を拒否できること。
- **AC9（立ち位置の対外同期・語彙統制・セルフモデル同期）**: `tools/archsig/WHY_ARCHSIG*`・`tools/archsig/README*`・`docs/tool/`・`tools/archsig/manual/`・`website/src/{,ja/}archsig/` が「AAT / SHIGURE にもとづくエンジンを備えた Law 駆動開発ツール」と保証 3 層・代表事例で一貫同期され、不正確な形式手法比較や過大な証明表現がなく、`tools/archsig/self_model/` の自己検証（`fmt --check` / `lock --check` / `verify --no-cache`）と `0.6.2` 版数更新が通過している。
- **AC10（常設品質基盤と 4 プラットフォーム検証）**: 軽量 property-based テストが `cargo test` で常時通過し、人間承認を経たうえで `tool.yml`（軽量 property-based テストおよび拡張 `verify-assets.sh`、合計 3 分以内実測）と `archsig-release.yml` 4 ターゲット実バイナリスモークが整備・確認されている（未承認時は承認待ち停止として記録）。
- **AC11（マルチハーネス通し実証と 2 本目 PR 継続性実測）**:
  - Claude Code および Codex の双方で、優先 4 Playbook（`onboard` のリポジトリ固有レシピ生成と PR #2 での再利用含む）・AC8 敵対テスト 2 本・代表事例 2 本（接続プール 3 並列 PR 合流、および PR #1 障害 Law を書き換えずに PR #2 の別エージェント・別サービスで再発検出）を通し実測していること。
  - 初回導入時間、および 2 本目 PR での観測更新時間・トークン数・人間介入回数・手戻り変化の一次記録が残っていること。
  - Cursor・Antigravity の配置・読替手順が同梱され、実測状況と対応段階が誠実に区別されていること。
- **AC12（独立完了レビューと恒久化）**: ツール専用 PRD の最終完了レビュー（`prd-completion-review` の独立 2 lane）を通過し、恒久ルール・仕様・状態がすべて恒久文書へ反映されている。

---

## 7. Failure Contract（本作業での失敗判定条件）

次のいずれかに該当した場合、該当タスクまたは PRD 全体を**未達（失敗）**と判定する。

1. **v0.6.x 互換性の無断破壊**: トップレベル CLI サブコマンドの追加、既存統一 DSL の非後方互換変更、`archsig.response/1` / `semantics: "archsig/0.6.0"` の破壊、または既存 7 SKILL 直接呼び出しの無断廃止。
2. **形だけの完了・検証を迂回した通過**:
   - Playbook の必須検証を 1 つ飛ばしても完了扱いになる。
   - 実装違反を残したまま Law の緩和や対象除外だけで成立させても、承認・理由なしで完了扱いになる。
   - 欠測やアンカー消失を `established` や暗黙削除で握り潰す。
3. **非機能・性能の無実測または退行**: 代表規模ベンチマーク（実行時間・最大 RSS・出力サイズ）の実測比較なしに AC3 達成とみなすこと、または改ざん検知・SHA-256 決定論を緩めて性能改善すること。
4. **未実証ハーネスの過大表記**: 通し実測を通過していないハーネス（Cursor / Antigravity 等）を一次対応済みとして文書化する、または開発用ビルドの結果で配布アーカイブ検証を代用すること。
5. **無承認の CI 恒久追加・3 分超過**: 人間の明示承認なしに `.github/workflows/` へ恒久処理を追加する、または `tool.yml` の実行時間が 3 分を超過すること。
6. **対外メッセージの不整合・語彙違反**: 「Law 駆動開発ツール」「形式手法との役割分離」「保証の 3 層」の方針と矛盾する表現や、[語彙ルール](../workflow/vocabulary.md)・[ArchSig 公開用語集](../tool/archsig_terminology.md) の禁止語を新規文書へ持ち込むこと。
7. **PRD 参照汚染**: 恒久文書・ソースコード・テスト・フィクスチャ・同梱 SKILL から本 PRD への参照を残すこと。

---

## 8. 実装計画（依存順・進行ステップ）

実際の Issue / PR の分割・統合単位は `$prd-loop` 側で到達点とレビュー可能性から判断し、AC と PR 番号の 1 対 1 固定は行わない。

1. **Step 1（Phase 1: 計算連鎖の信頼性・スケーリング基盤 — AC1〜AC4）**
   - 先に `diff` 射影/疎表現・`forall` 反例最小化・条件引き継ぎ検査の中心データ構造とテスト境界を固定する。
   - 残存バグ修正・ゼロパニック監査・異常回復・軽量 property-based テスト基盤を導入し、代表規模ベンチマークで Before/After を実測する。
   - *構造チェックポイント 1*: Phase 1 完了時点でモジュール境界・テスト規模・代表規模ベンチマークを点検する。
2. **Step 2（Phase 2: 最小 CLI 拡張 — AC5・AC6）**
   - `max_eval_steps` の `--limit` 統合（R-B2）、`archsig lock` の移動・明示廃止・消失 3 分離＋判定/検査範囲変化の分離出力（R-B1）、対応 7 コマンドの `--format sarif`（R-B3）を仕様書（`docs/tool/archsig_v0_6_0_io/`）と垂直スライスで同時実装する。
   - GitHub Actions Job Summary 公式テンプレートを作成・実測する。
3. **Step 3（Phase 3a: 単一入口・4 層ツールチェイン骨格＋優先 4 Playbook — AC7 前半・AC8）**
   - フロントドア `archsig`（`SKILL.md` / `worker.md`）・新設スキル 2 本（`archsig-law`・`archsig-gate`）・原則カード 9 枚・4 ハーネス読替表・既存 7 SKILL 互換構造（`archsig-observe` ファサード化）を設計する。
   - 優先 4 Playbook（`onboard`［リポジトリ固有レシピ自動生成含む］ / `feature` / `bugfix-postmortem` / `pr-review-merge`）と代表事例 2 本・スターターパック 6 種を構築し、`archsig-gate` 敵対テスト 2 本を実測通過させる。
   - *構造チェックポイント 2*: 優先 4 Playbook の運用性・コンテキスト消費量・冗長性を点検し、必要なら簡素化してから拡張 3 Playbook へ進む。
4. **Step 4（Phase 3b: 拡張 3 Playbook＋立ち位置の全面同期 — AC7 後半・AC9）**
   - 拡張 3 Playbook（`design-review` / `refactor-migrate` / `release-audit`）を追加して開発全工程を網羅する。
   - `tools/archsig/WHY_ARCHSIG*`・`tools/archsig/README*`・`docs/tool/`・`tools/archsig/manual/`・`website/src/{,ja/}archsig/` を「Law 駆動開発ツール」と保証 3 層で一貫同期し、`tools/archsig/self_model/` 検証と `0.6.2` 版数更新を完了する。
5. **Step 5（Phase 4: CI/配布ゲート・マルチハーネス・2 本目 PR 継続実証・完了レビュー — AC10〜AC12）**
   - 人間の事前承認を得たうえで `tool.yml`（軽量 property-based テスト / 拡張 `verify-assets.sh`、3 分以内実測）と `archsig-release.yml`（4 ターゲット実バイナリスモーク）を更新する。
   - Claude Code / Codex で通し実証と 2 本目 PR 継続性・障害知識再利用を計測し、Cursor / Antigravity の配置・読替手順を整備する。
   - 独立 2 lane の `prd-completion-review` を通過し、恒久文書反映と本 PRD 参照ゼロを確認して本 PRD を削除する。

---

## 9. 対象外（Non-Goals）

- **CLI の過剰拡張（意図的保留・委譲）**:
  - `--format markdown` の CLI 内蔵：v0.6.2 では公式 Job Summary テンプレートで表示項目を実戦検証するにとどめる。
  - `.archsig/` ストア GC コマンド：再生成可能キャッシュと監査証跡の保持方針確定を優先し、実装は次期以降へ送る。
  - `init --template`：CLI に持たせず同梱ツールチェイン側で管理する。
- **統一 DSL の新規文法拡張・トップレベル新規サブコマンドの追加**（v0.6.x 非破壊互換を優先）。
- **特定言語 AST パーサ・Java/TLC ランタイム・言語別テストコード生成器の Rust 本体への内蔵**。
- **重い長時間ファジング・大規模性能ベンチマークの恒久 CI への組み込み**（3 分制限を守るため別枠実施）。
- **IDE 専用拡張（VS Code プラグイン等）の独自開発**（SARIF 出力と既存 AI エージェントハーネス経由で対応）。
- **SFT / FieldSig 連携**（現行フェーズの対象外）。
- **過去公開済みアーカイブ（`outreach/paper/**`・公開済みブログ記事・`docs/note/**`）の書き換え**。

---

## 10. 停止条件（Stop Conditions）

次のいずれかに該当した場合は作業を止め、一次事実と選択肢を添えて人間へ報告する。

1. **CI / リリースワークフロー変更の承認待ち**: `.github/workflows/tool.yml` または `.github/workflows/archsig-release.yml` へ変更を加える前（人間の明示承認が必要）。
2. **設計判断・互換性境界の衝突**: R-B3（SARIF 出力細部）や R-B1（廃止証跡スキーマ・`.archmap` 表現）で、現行仕様書 `docs/tool/archsig_v0_6_0_io/` に未定義の互換性判断が生じたとき。
3. **構造チェックポイント到達**: Step 1 / Step 3 の節目、または複数 PR にわたり修正往復・手戻りが連続したとき。
4. **進捗停止（Stall）**: 同一 AC で 5 周連続して PR がマージに至らないとき。
5. **PRD 欠陥の発見**: 実装・実証の過程で本 PRD 内の矛盾、実装不能要件、または誤った前提が判明したとき（PRD を無断編集せず停止して報告する）。
6. **実測による性能・継続性の悪化**: 代表規模ベンチマークで重大な退行が生じた場合、または 2 本目 PR の継続実証でツールチェインの摩擦・トークン消費が実務上許容できない水準と判明したとき。
