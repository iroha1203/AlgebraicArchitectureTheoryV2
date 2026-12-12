---
layout: archsig.njk
lang: ja
navSection: quickstart
docsLayout: true
title: "クイックスタート — ArchSig v0.6.0"
heading: "クイックスタート（最初の15分）"
eyebrow: "PRODUCT // QUICK START"
description: "ArchSig v0.6.0 のバイナリ確認・31ケースのスモークテストから、billing 不変条件の init・record・verify・solve・explain・diff までを15分で完走する入門ガイド。"
order: 253
llmsLabel: "ArchSig Quick Start (JA)"
---

ArchSig {{ site.archsigVersion }} を 15 分で動かす入門ガイドです。単体 Rust バイナリの確認と 31 ケースのスモークテストに続き、請求金額の不変条件を題材に `init` → `record` → `verify` → `solve` → `verify --on` → `diff` の一周を完走します。

## 0. バイナリの入手

[GitHub Releases（{{ site.archsigVersion }}）]({{ site.archsigReleaseUrl }}) から配布アーカイブを入手するか、Rust 2024 edition 対応のツールチェーンでソースからビルドします。

```sh
cargo build --manifest-path tools/archsig/Cargo.toml --release --locked
export PATH="$PWD/tools/archsig/target/release:$PATH"
archsig version
```

（開発ビルドは `--release` を外すと `tools/archsig/target/debug` へ出力されます。）

## 1. バンドルの確認と動作テスト

リリースアーカイブを展開したディレクトリ（またはビルド済みバイナリ）でバージョンを確認します。

```sh
bundle='/path/to/extracted-bundle'
cli="$bundle/bin/archsig"
"$cli" version
```

正常時は標準出力へ 1 行の決定論的 JSON レスポンス（`archsig.response/1`）が返ります。

```json
{"candidates":[],"command":"version","evidence_ref":null,"exit_code":0,"findings":[{"code":"version_info","detail":{"format":"archsig.response/1","semantics":"archsig/0.6.0","version":"0.6.0"},"id":"version.info","kind":"candidate_solution","locations":[],"severity":"info","title":"ArchSig CLI version"}],"format":"archsig.response/1","handle":null,"interrupt_kind":null,"issues":[],"missing_slots":[],"next_actions":[],"proof_scope":null,"semantics":"archsig/0.6.0","summary":"archsig 0.6.0 (semantics archsig/0.6.0)","verdict":"established"}
```

同梱サンプル（全 10 アセット＋負例ケース＋SKILL リンク検査）を一時作業ディレクトリで一括検証するには次を実行します（POSIX `sh` のみ、Python・`jq` 不要）。

```sh
sh "$bundle/skills/_shared/scripts/verify-assets.sh" "$cli" /tmp/archsig-smoke
```

`ALL CHECKS PASSED (31 cases)` が表示されれば準備完了です。

## 2. 推奨ルート: AI エージェント＋同梱 SKILL 群から始める

実際のソースコードから `.atoms` / `.law` / `.archmap` を組み立てる作業は、同梱 SKILL 群（`skills/_shared/` と各 SKILL フォルダ）を AI エージェントに読み込ませ、目的に合う SKILL を選ぶのが最短です。

- **まず相談したい（読み取り専用）**: `$archsig-help`
- **仕様書・PRD・設計規約・コーディングルールへの適合チェック**: `$archsig-spec-check`
- **PR / ローカル差分の適合・影響チェック（既存ワークスペース前提）**: `$archsig-diff-check`
- **修復案・設計案・段階移行の探索**: `$archsig-design-explore`
- **コード構造（Layer 1）と Law 幾何（Layer 2+）の対話 HTML 可視化**: `$archsig-visualize`
- **複合タスク・大規模構築・TLA+ 連携・全 16 コマンド**: `$archsig-observe`

対象リポジトリのディレクトリ（`--root`）、`cli` バイナリパス、ソースと分離した書込み先作業ディレクトリ（`$work`）を渡すと、エージェントが Unified DSL の記述、来歴つき `archsig record`、ハンドル連鎖を進め、4 つの人間判断関門（`HumanGate`）だけで確認を求めます（詳細は [同梱 SKILL 6本](../skills/)）。

## 3. CLI 単体で最短一周する手順（統一 DSL）

手元の一時ディレクトリでワークスペース初期化から検証・修復・差分確認まで一周します。

```sh
mkdir -p /tmp/demo-archsig/src
cd /tmp/demo-archsig
cat <<'EOF' > src/billing.rs
pub fn calc() -> i64 { 800 }
EOF

# 1. ワークスペース初期化（schemas/ laws/ maps/ archsig.workspace を生成）
"$cli" init --name BillingDemo --root .
```

最小スキーマ（`schemas/billing.atoms`）・最小ルール（`laws/billing.law`）・空の観測マップ（`maps/billing.archmap`）を作成し、`archsig.workspace` へ登録します。

```sh
cat <<'EOF' > schemas/billing.atoms
schema Billing version 1 {
  entity Invoice "invoice" {
    subtotal: Q "gross amount";
    discount: Q "discount";
    total: Q "net total";
  }
}
EOF

cat <<'EOF' > laws/billing.law
law BillingRules using Billing {
  invariant required balanced(i: Invoice) {
    i.subtotal - i.discount == i.total and i.total >= 0
  }

  change adjust_discount(i: Invoice, dd: Q) {
    fix i.subtotal;
    fix i.total;
    allow i.discount = i.discount + dd;
  }
}
EOF

cat <<'EOF' > maps/billing.archmap
archmap BillingObs using Billing {
}
EOF

cat <<'EOF' > archsig.workspace
workspace BillingDemo {
  root ".";
  schemas ["schemas/billing.atoms"];
  laws ["laws/billing.law"];
  maps ["maps/billing.archmap"];
}
EOF
```

書式確認のうえ、初期観測の記録（`archsig.lock` を自動更新）、検証、修復探索、根拠照会、候補上での再検証、修正後の差分確認を実行します。

```sh
# 2. 書式統一と初期観測記録（--set で即座に型検査＋archsig.lock 自動生成）
"$cli" fmt --check
"$cli" record --map maps/billing.archmap --snapshot v1 \
  --origin sa_core --mode observed --via static_analysis --at src/billing.rs:1-1 \
  --subject inv1:Invoice --set subtotal=1000 --set discount=300 --set total=800

# 3. 検証（-H で人間向け要約を表示。1000 - 300 != 800 のため exit 1）
"$cli" verify --snapshot v1 -H

# 4. 修復候補を探索（exit 0 + 型付きハンドル h_sol_... を発行）
"$cli" solve --change BillingRules.adjust_discount --snapshot v1

# 5. 判定根拠の確認と、得られた候補ハンドル #<idx> 上での元ルール再検証
"$cli" explain h_sol_XXXXXX -H
"$cli" verify --on h_sol_XXXXXX#0 -H    # exit 0（修復候補上で成立）

# 6. 実コード修正（discount = 200）後に差分スナップショット v2 を記録して解消を確認
"$cli" record --map maps/billing.archmap --snapshot v2 --extends v1 \
  --origin sa_core_v2 --mode observed --via static_analysis --at src/billing.rs:1-1 \
  --subject inv1:Invoice --set discount=200
"$cli" verify --snapshot v2 -H          # exit 0（established）
"$cli" diff v1 v2 -H                    # invariant_fixed を確認
```

`h_sol_XXXXXX` には `archsig solve` が返した実際のハンドルを指定してください。

## 4. 出力形式と終了コード

すべてのコマンドは既定で 1 行の決定論的 JSON（`archsig.response/1`）を `stdout` へ出力します。

- `--format json`（既定）: スクリプト・AI エージェント向けの 1 行 JSON。
- `--format pretty`: 人間が読みやすい整形 JSON。
- `-H` / `--human`: 1 始まりのソース位置つきターミナル要約。

| 判定・ステータス | 終了コード | 意味 |
| --- | --- | --- |
| `established` | `0` | Law が成立した、または実行可能な修復候補が見つかった。 |
| `refuted` | `1` | Law 違反・競合・不成立条件が具体的に見つかった。 |
| `undetermined` | `2` | 必要な観測が不足している、または計算の適用範囲外。 |
| `usage` / `invalid` / `unsupported` / `error` | `64` / `65` / `69` / `70` | CLI 引数誤り、DSL 構文・型エラー、未対応構成、内部エラー。 |
| `interrupted` | `124` / `130` / `143` | タイムアウト、SIGINT、SIGTERM。 |

## 次に読むページ

- [同梱 SKILL 6本](../skills/) — Codex / Claude Code への導入手順と `archsig-visualize` 可視化ガイド
- [アーキテクチャ：Unified DSL と SHIGURE エンジン](../architecture/) — 三層分離と 7 プリミティブの全体像
- [実践ユースケース](../docs/use-cases/) — 複数 PR マージ判定（`compose --merge`）・競合トリアージ・TLA+ 連携
- [CLI 16コマンドリファレンス](../docs/cli/) — 全 16 コマンドの構文とオプション
