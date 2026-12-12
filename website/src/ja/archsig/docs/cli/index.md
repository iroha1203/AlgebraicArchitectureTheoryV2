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

ArchSig v0.6.0 は単一の統一 IR 上で **全 16 コマンド** を提供します。すべてのオプションは `--flag value` と `--flag=value` の両形式を受理します。コマンド・モード別の詳細は `archsig help <COMMAND>` または `archsig <COMMAND> --help`（`-h`、`archsig tla export --help` / `archsig tla ingest --help` を含む）で確認できます。選択されたモードと両立しないオプションは黙殺されず、終了コード `64`（`conflicting_flags`）で明示拒否されます。

## 1. 全 16 コマンド一覧

| カテゴリ | コマンド | 用途と構文 |
| --- | --- | --- |
| 準備・保守 | `init` | 新規ワークスペースとディレクトリ生成: `archsig init [--name NAME] [--root PATH] [--dir PATH]` |
| 準備・保守 | `fmt` | 統一 DSL の正規フォーマット・検査: `archsig fmt [--check] [PATHS...]` |
| 準備・保守 | `lock` | `archsig.lock` の検査・安全追従・明示再ハッシュ（陳腐化ダイジェストは無断上書きしない）: `archsig lock [--check \| --relocate \| --rehash [--anchor "path:L1-L2"]]` |
| 準備・保守 | `record` | `.archmap` と `archsig.lock` の排他・型安全な原子更新（`.archsig/write.lock`）: `archsig record --map PATH (--snapshot ID ... \| --batch <FILE\|->)` |
| 準備・保守 | `status` | 入力一括静的検査・宣言一覧・欠測一覧・ロック鮮度照合: `archsig status [--freshness]` |
| 中核計算 | `verify` | 設計ルール検証（既定 1 invariant あたり上限 50 件まで違反列挙）・`view` 評価・段階検証・連続操作安全性・局所修正可否判定: `archsig verify [--snapshot S] [--target DECL]... [--max-violations N \| --all-violations] [--eval V \| --on H \| --all-words \| --closed-scope]` |
| 中核計算 | `solve` | 修正案探索・最小変更範囲・コスト最適化・不成立診断・将来要求比較・却下理由照会: `archsig solve --change DECL [--snapshot S] [--diagnose] [--optimize ...] [--future-req DECL] [--rational-relax] [--why-not ASSIGN]` |
| 中核計算 | `compose` | チームモデル統合・並行 PR 合流・公開 API 不足検出・内部差し替え検証・段階移行・仕様と実装の粒度比較: `archsig compose (--assemble \| --merge ... \| --visibility \| --internal-replace \| --migrate DECL \| --compare-reading)` |
| 中核計算 | `triage` | 複数情報源の食い違い優先順位付け（MUS）・ID 別名の同一性チェック: `archsig triage [--snapshot S] [--target DECL]... [--aliases ...]` |
| 中核計算 | `plan-obs` | 不足観測の特定・複数解釈の確認計画・トレースからの最小モデル復元・公開境界の十分性チェック: `archsig plan-obs (--from H \| --interpretation ID \| --from-trace ID \| --check-fibers)` |
| 中核計算 | `diff` | 変更ファイルからの影響範囲抽出とスナップショット／候補間の差分比較: `archsig diff (--impact [--changed PATH] \| <SNAP1> [<SNAP2> \| --on H]) [--target DECL]... [--snf-reuse]` |
| 照会・連携 | `show` | 保存済みハンドル・候補割当て・`evidence.json` 抽出: `archsig show <HANDLE>[#<IDX>] [--evidence] [--candidate IDX]` |
| 照会・連携 | `explain` | 判定根拠（観測事実・適用範囲・バックエンド／証明証跡・`ir_sync`）のオフライン照会: `archsig explain <HANDLE>[#<IDX>] [--candidate IDX]`（`-H` で 4 セクション表示） |
| 照会・連携 | `tla` (`export` / `ingest`) | TLA+ / `.cfg` / `tla-mapping.json` 導出と TLC ログ還流: `archsig tla export ...` / `archsig tla ingest ...` |
| 情報 | `version` | バージョン・出力形式（`archsig.response/1`）・仕様識別子（`archsig/0.6.0`）返却: `archsig version` |
| 情報 | `help` | コマンド一覧と共通グローバルフラグ返却: `archsig help [COMMAND]` |

## 2. 共通グローバルフラグ

| フラグ | 説明 | 既定値 |
| --- | --- | --- |
| `--workspace PATH` | `archsig.workspace` パス明示 | カレントの `archsig.workspace` |
| `--root PATH` | ソースコードルートの上書き | `workspace.root` |
| `--schema PATH` | `.atoms` ファイル（反復・CSV 可） | `workspace.schemas` |
| `--law PATH` | `.law` ファイル（反復・CSV 可） | `workspace.laws` |
| `--map PATH` | `.archmap` ファイル（反復・CSV 可） | `workspace.maps` |
| `--locked` | `archsig.lock` 書換禁止・鮮度不一致で即 exit `65` | 無効 |
| `--no-root` | 実ファイル鮮度照合省略（`source_freshness: "unchecked"`） | 無効 |
| `--no-cache` | コマンド単位キャッシュを使用せず全再計算 | 無効 |
| `-H`, `--human` | 人間向け整形出力（`--format human` と同義） | `json` |
| `--format json\|pretty\|human` | 標準出力形式（既定 1 行正規 JSON） | `json` |
| `--full-evidence` | `evidence.json` 全量を標準出力へ展開 | 無効 |
| `--limit KEY=N` | 50 項目の SHIGURE 計算上限上書き（反復可） | `workspace` / 既定値 |
| `--timeout DURATION` | 協調タイムアウト（`500ms`, `30s`, `2m`, `1h`）→ exit `124` | 無制限 |
| `--jobs N` | 決定論的並列ワーカー数（`--jobs 1` とバイト完全一致） | `1` |
| `--max-file-bytes N` | 読込ファイル最大サイズ（バイト） | `67108864`（64 MiB） |
| `--out DIR` | 出力ディレクトリ（`response.json`, `evidence.json`, TLA+） | `.archsig/` のみ |
| `--overwrite` | 既存 `--out DIR` 上書き許可（symlink は常に拒否） | 無効 |
| `--create-parents` | `--out DIR` 等の不足親ディレクトリ作成 | 無効 |
| `--no-fsync` | 保存時 `fsync` 省略（高速テスト用） | 無効 |
| `--verbose` / `--progress` | 進捗とバックエンド情報を stderr へ出力 | 無効 |

## 3. 自動バックエンド選択とハンドル連鎖

利用者が内部ソルバ名を指定する必要はありません。問題コンパイラがコマンド・フラグ・統一 IR の構造から代数・有限域・整数 Smith Normal Form（SNF）・有界モデル検査の最適バックエンドを自動選択し、決定論的な型付きハンドル（`h_<cmd3>_<hex>` / `h_...#0`）を返します。

- **段階観測ループ**: `verify`（`undetermined`）→ `plan-obs --from <handle>` → `record` → `verify`
- **修復案の検算と確認**: `solve` → `show <handle>#0 --evidence` → `explain <handle> -H` → `verify --on <handle>#0`
- **並行 PR 合流**: 複数の `solve` ハンドル → `compose --merge <h1#0> <h2#0>`
- **差分比較と TLA+ 導出**: `solve` → `diff v0 --on <handle>#0` または `tla export --on <handle>#0`

主な実行規則:
- **スナップショット束縛と開領域の網羅宣言**: `--bind param=@snapshot/subject` で特定個体に束縛でき、未束縛のエンティティ引数はスナップショット内の全適合個体へ展開されます。型全体への `forall x: E` を確定するには `archsig record --complete ...`（`complete E [where field == subj]`）が必要であり、未記録時は `undetermined`（`unobserved_dependency`）を返しつつ具体反例（`refuted`）は保持します。
- **未観測スロットがある場合の修復判定と移行経路**: `solve` / `plan-obs` は有限な未観測組み合わせ全体で解の存在・一意性・共通修復案の有無と最小の追加確認セットを算出します。`compose --migrate` は等コストの代替最適経路とフェーズ条件付き移行での危険な直接切替を検証します。
- **`--jobs N` の決定論性**: `--jobs 1` と `--jobs 4` は出力順序・JSON・`evidence.json` SHA-256 ともにバイト完全一致します。

## 4. 代表的な実用コマンド例

```sh
# 1. 排他トランザクションでの一括記録（stdin の JSONL から投入）
archsig record --map maps/billing.archmap --snapshot v1 --batch - <<'EOF'
{"origin":"sa_core","via":"static_analysis","mode":"observed","at":"src/billing.rs:1-4","subject":"inv1:Invoice","set":{"subtotal":"1000","discount":"300","total":"800"}}
EOF

# 2. 型全体全称 `forall x: Invoice` を確定するための網羅宣言（--complete）
archsig record --map maps/billing.archmap --snapshot v1 \
  --origin sa_core --mode observed --via static_analysis --at src/billing.rs:1-4 \
  --complete Billing.Invoice

# 3. 1 invariant あたりの違反列挙上限を変更（既定 50 件、または max_enum_points 内の全件）
archsig verify --snapshot v1 --max-violations 10 -H
archsig verify --snapshot v1 --all-violations -H

# 4. 特定の修正案が却下される理由を短絡なしで一括診断（未指定欄は baseline 固定、=missing 可）
archsig solve --change BillingRules.adjust_discount --snapshot v1 \
  --why-not inv1.discount=100 -H

# 5. 保存済みハンドルの判定根拠をオフライン照会（-H で 4 セクション・ir_sync 状態を表示）
archsig explain h_sol_XXXXXX -H

# 6. TLA+ 仕様導出（既定でデッドロック検査有効）と TLC ログ還流
archsig tla export --law-module SafeRules --snapshot v0 \
  --bound bal=0..12 --param inc.d=1..4 --out .archsig/tla/v0 --create-parents --overwrite
archsig tla ingest --mapping .archsig/tla/v0/tla-mapping.json --tlc-log .archsig/tla/v0/tlc.log \
  --map maps/claim.archmap --snapshot tla_v0 \
  --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_v0
```

レスポンス封筒（`archsig.response/1`）と全 10 終了コードの詳細は [Unified DSL と入出力仕様](../dsl/) を参照してください。
