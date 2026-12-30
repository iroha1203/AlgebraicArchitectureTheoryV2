# 第 2 章: クイックスタート

[← 第 1 章: 概要](01-overview.md) | [目次へ戻る](README.md) | [第 3 章: 同梱 SKILL へ進む →](03-bundled-skill.md)

## 1. バンドルの確認と動作テスト

リリースアーカイブを展開したディレクトリ（またはリポジトリ内ビルド結果）でバージョンを確認します。

```sh
bundle='/path/to/extracted-bundle'
cli="$bundle/bin/archsig"
"$cli" version
```

正常時は標準出力へ 1 行の JSON レスポンス（`archsig.response/1`）が返ります。

```json
{"candidates":[],"command":"version","evidence_ref":null,"exit_code":0,"findings":[{"code":"version_info","detail":{"format":"archsig.response/1","semantics":"archsig/0.6.0","version":"0.6.1"},"id":"version.info","kind":"candidate_solution","locations":[],"severity":"info","title":"ArchSig CLI version"}],"format":"archsig.response/1","handle":null,"interrupt_kind":null,"issues":[],"missing_slots":[],"next_actions":[],"proof_scope":null,"semantics":"archsig/0.6.0","summary":"archsig 0.6.1 (semantics archsig/0.6.0)","verdict":"established"}
```

同梱サンプル（UC-1〜UC-12＋`profile-production-hardening`＋エラーケース＋SKILL リンク検査）を一時作業ディレクトリで一括検証するには次を実行します（Python 不要）。

```sh
sh "$bundle/skills/_shared/scripts/verify-assets.sh" "$cli" /tmp/archsig-smoke
```

`ALL CHECKS PASSED (37 cases)` が表示されれば準備完了です。UC-1〜UC-10 で基本の仕様検証・依存構造・差分・トリアージ・段階移行・TLA+ 連携までを一通り確認でき、`uc11-coupled-borromean-repair`（結合制約の無回帰修復・3 枝高次 PR 合流・整数性不可能証明）、`uc12-cross-domain-hardening`（Terraform × Kubernetes × TypeScript 越境硬化監査・差分 QA 圧縮）、および `profile-production-hardening`（`verify --include-optional` による必須・任意チェック分離）では高度な実戦パターンをそのまま再現できます。

## 2. 推奨ルート: AI エージェント＋同梱 SKILL 群から始める

実際のソースコードから `.atoms` / `.law` / `.archmap` を組み立てる作業は、同梱 SKILL 群（`skills/_shared/` と各 SKILL フォルダ）を AI エージェントに読み込ませ、目的に合う SKILL を選ぶのが最短です。

- **まず相談したい（読み取り専用）**: `$archsig-help`
- **仕様書・PRD・設計規約・本番硬化プロファイルへの適合チェック**: `$archsig-spec-check`
- **PR / ローカル差分の適合・影響・並行合流チェック（既存ワークスペース前提）**: `$archsig-diff-check`
- **Law 駆動 QA テスト設計・テスト漏れ診断・PR/TLC リグレッション計画**: `$archsig-test-design`
- **無回帰修復・設計比較・将来要求耐性・段階移行の探索**: `$archsig-design-explore`
- **コード構造（Layer 1）と Law 幾何（Layer 2+）の対話 HTML 可視化**: `$archsig-visualize`
- **複合タスク・大規模構築・TLA+ 連携・全 16 コマンド**: `$archsig-observe`

1. 選んだ SKILL に対象リポジトリのディレクトリ（`--root`）、`cli` バイナリパス、書込み先作業ディレクトリ（ソースと分離）を渡す
2. 「何を確認・変更したいか」と保存すべき条件を伝える（基本から高度までの依頼テンプレートは [第 3 章](03-bundled-skill.md) を参照）
3. エージェントが `archsig init` / `record` / `verify` / `solve` 等を回し、重要な解釈確定や候補選択（人間判断の 4 関門）だけを人間へ確認する

## 3. CLI 単体で最短一周する手順（基本検証から結合タイムアウトの無回帰修復まで）

同じワークスペース上で、日常開発の基本操作（`init` / `record` / `verify` / `diff`）から一歩進んだ修復探索（`--why-not` / `solve` / `verify --on`）までを一周します。API ゲートウェイ・認証・DB にまたがる **3 つの結合タイムアウト制約**（`gateway_ms - auth_ms - db_ms == overhead_ms`、`auth_ms <= 200`、`50 <= db_ms <= 60`）を使い、まず違反を検出し、次にナイーブな局所修正のリグレッションを `--why-not` で編集前に阻止してから、全制約を同時に満たす無回帰修復を合成・再検証します。

```sh
mkdir -p /tmp/demo-archsig/src
cd /tmp/demo-archsig
cat <<'EOF' > src/gateway_timeouts.ts
// 3 つの結合制約: gateway_ms - auth_ms - db_ms == overhead_ms, auth_ms <= 200, 50 <= db_ms <= 60
export const TIMEOUTS = { gatewayMs: 1000, authMs: 180, dbMs: 40, overheadMs: 750 };
EOF

# 1. ワークスペース初期化（schemas/ laws/ maps/ archsig.workspace を生成）
"$cli" init --name TimeoutDemo --root .
```

スキーマ（`schemas/topology.atoms`）・Law（`laws/topology.law`）・空の観測データ（`maps/topology.archmap`）を作成し、`archsig.workspace` へ登録します。

```sh
cat <<'EOF' > schemas/topology.atoms
schema ServiceTopology version 1 {
  entity TimeoutChain "cross-service request timeout budget" {
    gateway_ms: Q "API gateway end-to-end deadline in ms";
    auth_ms: Q "auth service call timeout in ms";
    db_ms: Q "database query timeout in ms";
    overhead_ms: Q "gateway serialization and network overhead in ms";
  }
}
EOF

cat <<'EOF' > laws/topology.law
law TimeoutPolicy using ServiceTopology {
  invariant required deadline_budget(t: TimeoutChain) {
    t.gateway_ms - t.auth_ms - t.db_ms == t.overhead_ms
  }

  invariant required auth_sla_cap(t: TimeoutChain) {
    t.auth_ms <= 200
  }

  invariant required db_pool_band(t: TimeoutChain) {
    t.db_ms >= 50 and t.db_ms <= 60
  }

  change retune_timeouts(t: TimeoutChain, da: Q, dd: Q) {
    fix t.gateway_ms;
    fix t.overhead_ms;
    allow t.auth_ms = t.auth_ms + da cost 1;
    allow t.db_ms = t.db_ms + dd cost 2;
  }
}
EOF

cat <<'EOF' > maps/topology.archmap
archmap TopologyObs using ServiceTopology {
}
EOF

cat <<'EOF' > archsig.workspace
workspace TimeoutDemo {
  root ".";
  schemas ["schemas/topology.atoms"];
  laws ["laws/topology.law"];
  maps ["maps/topology.archmap"];
}
EOF
```

書式確認・観測記録・複合違反の検出・ナイーブ修正の事前阻止・無回帰修復の合成と再検証を実行します。

```sh
# 2. 書式統一と初期観測記録（--set で即座に型検査＋archsig.lock 自動生成）
"$cli" fmt --check
"$cli" record --map maps/topology.archmap --snapshot v1 \
  --origin sa_timeouts --mode observed --via static_analysis --at src/gateway_timeouts.ts:1-2 \
  --subject t1:TimeoutChain --set gateway_ms=1000 --set auth_ms=180 --set db_ms=40 --set overhead_ms=750

# 3. 検証（exit 1: deadline_budget と db_pool_band の 2 件が同時に違反）
"$cli" verify --snapshot v1 -H

# 4. ナイーブな局所修正（auth_ms だけ 210ms に伸ばして予算を合わせる案）を編集前に検証
#    -> exit 1: auth_sla_cap 違反と db_pool_band 未解消を短絡せず全件報告して阻止
"$cli" solve --change TimeoutPolicy.retune_timeouts --snapshot v1 \
  --why-not t1.auth_ms=210,t1.db_ms=40 -H

# 5. 全 3 不変条件を同時に満たす無回帰修復候補を探索（exit 0 + 型付きハンドル h_sol_... 発行）
"$cli" solve --change TimeoutPolicy.retune_timeouts --snapshot v1 -H

# 6. 判定根拠の確認と、得られた候補ハンドル #<idx> 上での元ルール再検証（例: h_sol_XXXXXX）
"$cli" explain h_sol_XXXXXX -H
"$cli" verify --on h_sol_XXXXXX#0 -H

# 7. 実コード修正後に差分スナップショット（v2 extends v1）を記録して解消と無回帰を確認
"$cli" record --map maps/topology.archmap --snapshot v2 --extends v1 \
  --origin sa_timeouts_v2 --mode observed --via static_analysis --at src/gateway_timeouts.ts:1-2 \
  --subject t1:TimeoutChain --set auth_ms=200 --set db_ms=50
"$cli" verify --snapshot v2 -H
"$cli" diff v1 v2 -H
```

`--format json`（既定）で機械処理、`--format pretty` で整形 JSON、`-H`（`--human`）で人間向けサマリーを切り替えて確認できます。日常開発の基本（仕様チェック・層構造・PR 差分・QA 設計）から 3 枝並行 PR の高次意味コンフリクト・越境硬化監査・段階移行まで全 13 シナリオは [第 5 章（実践利用ケース集）](05-use-cases.md) へ進んでください。
