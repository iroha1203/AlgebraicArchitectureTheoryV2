# 第 2 章: クイックスタート

[← 第 1 章: 概要](01-overview.md) | [目次へ戻る](README.md) | [第 3 章: 同梱 SKILL へ進む →](03-bundled-skill.md)

## 1. バンドルの確認と動作テスト

リリースアーカイブを展開したディレクトリ（またはリポジトリ内ビルド結果）でバージョンを確認します。

```sh
bundle='/path/to/extracted-bundle'
cli="$bundle/bin/archsig"
"$cli" version
```

正常時は標準出力へ 1 行の JSON 封筒 `archsig.response/1` が返ります。

```json
{"candidates":[],"command":"version","evidence_ref":null,"exit_code":0,"findings":[{"code":"version_info","detail":{"format":"archsig.response/1","semantics":"archsig/0.6.0","version":"0.6.0"},"id":"version.info","kind":"candidate_solution","locations":[],"severity":"info","title":"ArchSig CLI version"}],"format":"archsig.response/1","handle":null,"interrupt_kind":null,"issues":[],"missing_slots":[],"next_actions":[],"proof_scope":null,"semantics":"archsig/0.6.0","summary":"archsig 0.6.0 (semantics archsig/0.6.0)","verdict":"established"}
```

同梱サンプル（全 9 ユースケース＋負例）を隔離作業ディレクトリで一括検証するには次を実行します（Python 不要）。

```sh
sh "$bundle/skills/archsig-observe/scripts/verify-assets.sh" "$cli" /tmp/archsig-smoke
```

`ALL CHECKS PASSED (25 cases)` が表示されれば準備完了です。

## 2. 推奨ルート: AI エージェント＋同梱 SKILL から始める

実際のソースコードから `.atoms` / `.law` / `.archmap` を組み立てる作業は、同梱 SKILL（`skills/archsig-observe/SKILL.md`）を AI エージェントに読み込ませて進めるのが最短です。

1. `$archsig-observe` に対象リポジトリのディレクトリ、`cli` バイナリパス、書込み先作業ディレクトリ（ソースと分離）を渡す
2. 「何を確認・変更したいか」と保存すべき条件を伝える
3. エージェントが `archsig init` / `record` / `verify` / `solve` 等を回し、重要な解釈確定や候補選択（人間判断の 4 関門）だけを人間へ確認する

## 3. CLI 単体で最短一周する手順（統一 DSL）

手元でワークスペース初期化から検証・修復・差分確認まで一周する手順は次のとおりです。

```sh
mkdir -p /tmp/demo-archsig/src
cd /tmp/demo-archsig
cat <<'EOF' > src/billing.rs
pub fn calc() -> i64 { 800 }
EOF

# 1. ワークスペース初期化（schemas/ laws/ maps/ archsig.workspace を生成）
"$cli" init --name BillingDemo --root .
```

最小スキーマ（`schemas/billing.atoms`）と最小ルール（`laws/billing.law`）、初期スナップショット登録を準備します。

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
    allow i.discount = i.discount + dd;
    allow i.total = i.total - dd;
  }
}
EOF

cat <<'EOF' > maps/billing.archmap
archmap BillingObs using Billing {
}
EOF
```

`archsig.workspace` に入力ファイルを登録し、`archsig record` → `status` → `verify` → `solve` → `verify --on` の順に実行します。

```sh
cat <<'EOF' > archsig.workspace
workspace BillingDemo {
  root ".";
  schemas ["schemas/billing.atoms"];
  laws ["laws/billing.law"];
  maps ["maps/billing.archmap"];
}
EOF

# 2. 書式統一と初期観測記録（--set で即座に型検査＋archsig.lock 自動生成）
"$cli" fmt --check
"$cli" record --map maps/billing.archmap --snapshot v1 \
  --origin sa_core --mode observed --via static_analysis --at src/billing.rs:1-1 \
  --subject inv1:Invoice --set subtotal=1000 --set discount=300 --set total=800

# 3. 検証（-H で読みやすい人間向け要約を表示。違反時は exit 1）
"$cli" verify --snapshot v1 -H

# 4. 修復候補を探索（exit 0 + 型付きハンドル h_sol_... 発行）
"$cli" solve --change BillingRules.adjust_discount --snapshot v1

# 5. 得られた候補ハンドル #<idx> 上で元ルールを再検証（例: h_sol_XXXXXX#0）
"$cli" verify --on h_sol_XXXXXX#0 -H
```

`--format json`（既定）で機械処理、`--format pretty` で整形 JSON、`-H`（`--human`）で人間向けサマリーを切り替えて確認できます。
