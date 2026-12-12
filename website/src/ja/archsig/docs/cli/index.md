---
layout: archsig.njk
lang: ja
navSection: docs
docsLayout: true
title: "CLI 16コマンドリファレンス — ArchSig v0.6.0"
heading: "CLI コマンドリファレンス（全 16 コマンド）"
eyebrow: "DOCS // CLI REFERENCE"
description: "ArchSig v0.6.0 の完全 CLI リファレンス：全 16 コマンド一覧、20 の共通グローバルフラグ、自動バックエンド選択、ハンドル連鎖（h_...#0）、代表的な実用パターン。"
order: 265
llmsLabel: "ArchSig Docs: CLI Reference (JA)"
---

> **このページでわかること**: ArchSig v0.6.0 の全 16 コマンド、全 20 個の共通グローバルフラグ、そして結果ハンドル（`h_...#0`）を使ったコマンド連携の仕組みを一覧で引けます。よく使うコマンド例もそのままコピーして使えます。

すべてのフラグは `--flag value` と `--flag=value` の両方で書けます。各コマンドの詳しいオプションは `archsig help <COMMAND>` または `archsig <COMMAND> --help`（`-h`、`archsig tla export --help` / `archsig tla ingest --help` を含む）で確認できます。選んだモードと両立しないフラグは黙って無視されず、終了コード `64`（`conflicting_flags`）で明示的に止まります。

## 1. 全 16 コマンド一覧

| カテゴリ | コマンド | できること・構文 |
| --- | --- | --- |
| 準備・保守 | `init` | ワークスペースとディレクトリ雛形を作成: `archsig init [--name NAME] [--root PATH] [--dir PATH]` |
| 準備・保守 | `fmt` | 統一 DSL ファイルを整形・書式チェック: `archsig fmt [--check] [PATHS...]` |
| 準備・保守 | `lock` | `archsig.lock` の検査・行移動追従・明示的な再ハッシュ（ズレたダイジェストは無断上書きしない）: `archsig lock [--check \| --relocate \| --rehash [--anchor "path:L1-L2"]]` |
| 準備・保守 | `record` | `.archmap` と `archsig.lock` を排他ロック（`.archsig/write.lock`）のもとで安全に更新: `archsig record --map PATH (--snapshot ID ... \| --batch <FILE\|->)` |
| 準備・保守 | `status` | 入力の一括チェック・宣言一覧・未観測一覧・ロック鮮度の確認: `archsig status [--freshness]` |
| 中核計算 | `verify` | 設計ルールの検証（既定では 1 invariant あたり最大 50 件まで違反を列挙）、`view` 評価、段階検証、連続操作チェック、局所修正可否判定: `archsig verify [--snapshot S] [--target DECL]... [--max-violations N \| --all-violations] [--eval V \| --on H \| --all-words \| --closed-scope]` |
| 中核計算 | `solve` | 修正案の探索、最小変更範囲・コスト最適化、解なし診断、将来要求の比較、手元案の却下理由確認: `archsig solve --change DECL [--snapshot S] [--diagnose] [--optimize ...] [--future-req DECL] [--rational-relax] [--why-not ASSIGN]` |
| 中核計算 | `compose` | チーム別モデル結合、並行 PR 合流、公開 API 不足検出、内部差し替え検証、段階移行計画、粗い仕様と細かい実装の比較: `archsig compose (--assemble \| --merge ... \| --visibility \| --internal-replace \| --migrate DECL \| --compare-reading)` |
| 中核計算 | `triage` | 複数情報源の食い違い優先順位付け（MUS）とサービス間 ID 別名の同一性判定: `archsig triage [--snapshot S] [--target DECL]... [--aliases ...]` |
| 中核計算 | `plan-obs` | 次に観測すべき最小箇所の算出、複数解釈の確認計画、入出力トレースからの最小モデル復元、公開境界の十分性チェック: `archsig plan-obs (--from H \| --interpretation ID \| --from-trace ID \| --check-fibers)` |
| 中核計算 | `diff` | 記録済みアンカーをもとに変更ファイルから影響ルールを抽出、またはスナップショット／修正候補どうしの差分比較: `archsig diff (--impact [--changed PATH] \| <SNAP1> [<SNAP2> \| --on H]) [--target DECL]... [--snf-reuse]` |
| 照会・連携 | `show` | 保存済みハンドルの詳細・候補の割当値・`evidence.json` を表示: `archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]` |
| 照会・連携 | `explain` | 判定根拠（観測事実・適用範囲・バックエンド／証跡・`ir_sync`）をオフライン表示: `archsig explain <HANDLE>[#<IDX>] [--candidate IDX]`（`-H` で 4 セクション表示） |
| 照会・連携 | `tla` (`export` / `ingest`) | TLA+ / `.cfg` / `tla-mapping.json` の出力と TLC ログの取り込み: `archsig tla export ...` / `archsig tla ingest ...` |
| 情報 | `version` | バージョン・出力形式（`archsig.response/1`）・仕様バージョン（`archsig/0.6.0`）を表示: `archsig version` |
| 情報 | `help` | コマンド一覧と共通グローバルフラグを表示: `archsig help [COMMAND]` |

## 2. 全 20 の共通グローバルフラグ

| フラグ | 役割 | 既定値 |
| --- | --- | --- |
| `--workspace PATH` | `archsig.workspace` のパスを明示 | カレントの `archsig.workspace` |
| `--root PATH` | ソースコードのルートディレクトリを上書き | `workspace.root` |
| `--schema PATH` | `.atoms` ファイルを指定（複数回・CSV 可） | `workspace.schemas` |
| `--law PATH` | `.law` ファイルを指定（複数回・CSV 可） | `workspace.laws` |
| `--map PATH` | `.archmap` ファイルを指定（複数回・CSV 可） | `workspace.maps` |
| `--locked` | `archsig.lock` の更新を禁止し、鮮度不一致で即 exit `65` | 無効 |
| `--no-root` | 実ファイルの鮮度チェックを省略（`source_freshness: "unchecked"`） | 無効 |
| `--no-cache` | コマンドキャッシュを使わず毎回すべて再計算 | 無効 |
| `-H`, `--human` | 人間向けの読みやすい表示（`--format human` の省略形） | `json` |
| `--format json\|pretty\|human` | 標準出力の形式（既定は決定論的な 1 行 JSON） | `json` |
| `--full-evidence` | `evidence.json` の全文を標準出力に展開 | 無効 |
| `--limit KEY=N` | 50 項目の SHIGURE 計算上限を上書き（複数回可） | `workspace` / 既定値 |
| `--timeout DURATION` | タイムアウト時間（`500ms`, `30s`, `2m`, `1h`）→ exit `124` | 無制限 |
| `--jobs N` | 決定論的な並列ワーカー数（`--jobs 1` とバイト単位で完全一致） | `1` |
| `--max-file-bytes N` | 読み込むファイルの最大サイズ（バイト） | `67108864`（64 MiB） |
| `--out DIR` | 出力先ディレクトリ（`response.json`, `evidence.json`, TLA+ ファイル） | `.archsig/` のみ |
| `--overwrite` | 既存の `--out DIR` への上書きを許可（symlink は常に拒否） | 無効 |
| `--create-parents` | `--out DIR` などの足りない親ディレクトリを作成 | 無効 |
| `--no-fsync` | 保存時の `fsync` を省略（使い捨てテスト向け） | 無効 |
| `--verbose` / `--progress` | 進捗状況と選ばれたバックエンドを stderr に出力 | 無効 |

## 3. ソルバ自動選択とハンドル連携

内部ソルバ名を自分で選ぶ必要はありません。ArchSig がコマンド・フラグ・統一 IR の形を見て、代数・有限域・整数 Smith Normal Form（SNF）・有界モデル検査の最適なバックエンドを自動選択し、決定論的なハンドル（`h_<cmd3>_<hex>` / `h_...#0`）を返します。ハンドルをそのまま次のコマンドに渡して作業をつなげられます。

- **段階観測ループ**: `verify`（`undetermined`）→ `plan-obs --from <handle>` → `record` → `verify`
- **修正案の確認と再検証**: `solve` → `show <handle>#0 --evidence` → `explain <handle> -H` → `verify --on <handle>#0`
- **並行 PR の合流チェック**: 複数の `solve` ハンドル → `compose --merge <h1#0> <h2#0>`
- **差分確認と TLA+ 出力**: `solve` → `diff v0 --on <handle>#0` または `tla export --on <handle>#0`

押さえておきたい実行ルール:
- **対象の束縛と `forall` の網羅記録**: `--bind param=@snapshot/subject` で特定の対象に絞れます。未指定のエンティティ引数はスナップショット内の全対象へ展開されます。型全体に対する `forall x: E` を確定するには `archsig record --complete ...`（`complete E [where field == subj]`）が必要で、未記録のときは `undetermined`（`unobserved_dependency`）を返しつつ、見つかった具体反例（`refuted`）はそのまま報告します。
- **未観測があるときの修復判定と移行経路**: `solve` / `plan-obs` は有限な未観測組み合わせ全体で解の有無・一意性・共通修復案と最小の追加確認セットを算出します。`compose --migrate` は同コストの最適ルートを列挙し、フェーズ条件つきの危険な直接切替を弾きます。
- **並列実行でも結果が完全一致**: `--jobs 1` と `--jobs 4` では出力順序・JSON・`evidence.json` の SHA-256 まで 1 バイト単位で一致します。

## 4. すぐ使えるコマンド例

```sh
# 1. 複数の観測を 1 回の排他トランザクションで一括記録（stdin の JSONL から）
archsig record --map maps/billing.archmap --snapshot v1 --batch - <<'EOF'
{"origin":"sa_core","via":"static_analysis","mode":"observed","at":"src/billing.rs:1-4","subject":"inv1:Invoice","set":{"subtotal":"1000","discount":"300","total":"800"}}
EOF

# 2. `forall x: Invoice` を確定させるための網羅記録（--complete）
archsig record --map maps/billing.archmap --snapshot v1 \
  --origin sa_core --mode observed --via static_analysis --at src/billing.rs:1-4 \
  --complete Billing.Invoice

# 3. 1 invariant あたりの違反表示件数を変える（既定 50 件、または max_enum_points 内の全件）
archsig verify --snapshot v1 --max-violations 10 -H
archsig verify --snapshot v1 --all-violations -H

# 4. 特定の修正案が却下される理由を漏れなく確認（未指定欄は現状固定、=missing も指定可）
archsig solve --change BillingRules.adjust_discount --snapshot v1 \
  --why-not inv1.discount=100 -H

# 5. 保存済みハンドルの根拠をオフライン確認（-H で 4 セクションと ir_sync 状態を表示）
archsig explain h_sol_XXXXXX -H

# 6. TLA+ 仕様を出力（既定でデッドロック検査オン）して TLC ログを取り込む
archsig tla export --law-module SafeRules --snapshot v0 \
  --bound bal=0..12 --param inc.d=1..4 --out .archsig/tla/v0 --create-parents --overwrite
archsig tla ingest --mapping .archsig/tla/v0/tla-mapping.json --tlc-log .archsig/tla/v0/tlc.log \
  --map maps/claim.archmap --snapshot tla_v0 \
  --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_v0
```

レスポンス形式（`archsig.response/1`）と全 10 終了コードの詳細は [Unified DSL と入出力仕様](../dsl/) をご覧ください。
