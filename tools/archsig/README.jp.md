# ArchSig v0.6.1

[English version](README.md)

**ArchSig** は、ソフトウェアにおいて守りたい性質を **Law** としてコード化し、ソースコードの観測から、現状の整合性と実現可能な変更を計算するツールです。

詳しい手順・実践利用ケース・コマンドリファレンスは [日本語マニュアル](manual/ja/README.md) を参照してください。静的解析・形式手法・Lean 定理証明との違いや立ち位置の解説は [なぜ ArchSig か？](WHY_ARCHSIG.jp.md) にまとめています。

## 主な機能

1. **守りたい性質の検査と Law 駆動 QA テスト設計（アーキテクチャ規約・本番硬化基準・業務仕様）** — `archsig verify` / `archsig plan-obs`
   - サービス横断のタイムアウト連鎖・コネクションプール予算・認可/セキュリティ境界・状態遷移の前提条件・公開 API の互換性境界・IaC とアプリ設定の整合性まで、コードの観測事実（**Atom**）に対して Law が成立するかを検査します。
   - 必須要件（`invariant required`）と推奨チェック・フレームワーク開発用デフォルト設定との差分確認（`invariant optional`）を `verify --include-optional` で分離監査できます（同梱スターター `profile-production-hardening` を利用可能）。
   - 違反時は実コードの 1-based 行範囲と根拠を示します。未観測の項目があれば推測で埋めず、`undetermined`（判定不能）と次に確認すべき最小箇所を提示します。さらに統一 Law から Evaluator 検算済みのテスト仕様（`plan-obs --test-cases`）と仕様識別カバレッジ診断（`plan-obs --coverage`）を導出できます。
2. **複数 PR・並行変更の整合性判定とモデル統合** — `archsig compose`
   - 並行して進む複数の PR や担当者・AI エージェントの変更案が、守りたい性質を壊さずに合流できるかを判定します（`--merge`、`--law-module` による部分合流絞り込みに対応）。
   - チームやサービス単位で分担観測したモデルの統合（`--assemble`）、公開境界を固定した内部実装の置換検証（`--internal-replace`）、段階移行計画の検証（`--migrate`）にも対応します。
3. **守りたい性質を保ったままコードを直す修正案の探索と増分再検証** — `archsig solve` / `archsig diff`
   - 固定したい部分と変更してよい範囲を Law に宣言することで、制約を満たす修正候補を探索します。有界整数差分不等式、`Q` 狭義不等式、複数違反個体の独立修復（`--each-violating`）、構造再利用（`--from`）、最小線形実現ハンドルに対応します。
   - 変更差分が最小の候補を優先した複数解列挙、最小変更範囲・コスト最適化（`--optimize`）、不成立診断や特定案の却下理由照会（`--diagnose` / `--why-not`）、将来要求への耐性確認（`--future-req`）を行えます。
   - Unified Diff ハンク行粒度での影響抽出（`diff --impact --changed-diff -` / `--changed -`）と、単一パスでの増分再検証（`verify --from-diff`）まで一貫して扱えます。
4. **複数観測の収束と TLA+・既存静的解析ツールとの連携** — `archsig triage` / `archsig record` / `archsig tla`
   - **既存静的解析ツール連携と複数観測者の収束**: コンパイラ・型チェッカ・Linter から得た事実を `static_analysis` として記録し、異値 `llm_candidate` による無断上書きを遮断します。有限 enum・有限 `Text` 候補を含む食い違いは `triage` で優先順位付けでき、複数観測者スナップショット間の判定反転は `triage --compare` で抽出し、人間が確定した選択を `record --adopt` で `observed via human_adopted` へ昇格できます。
   - **TLA+（TLC）双方向連携**: ガード付き状態遷移や複数エンティティ・複数主体の並行処理（`--op`・`--state-constraint`・`--eventually`/`--fairness`・`--from-mapping`）を TLA+ 仕様へ導出し（`archsig tla export`）、TLC の通過結果・安全性/デッドロック/活性違反の反例タイムライン・`TypeOK` 超過変数診断を根拠付きで取り込めます（`archsig tla ingest`）。

## 特徴（他のアプローチとの違い）

- **特定のプログラミング言語やフレームワークに依存しない**: あえて言語固有のパーサや解析器を内蔵せず、観測（既存静的解析＋LLM 読解）と計算核を分離することで、言語仕様やフレームワークの枠にとらわれない自由度を実現しています。TypeScript・Python・Go・Rust などが混在するリポジトリやマイクロサービス横断でも、同じスキーマ（**Atom 定義**）と Law で一貫して解析できます。
- **Rust 製単一バイナリ CLI で高速・クロスコンパイル対応**: Python や Node などの外部ランタイム不要で高速に動作し、クロスコンパイルにより Linux・macOS・Windows など多様なローカル環境・CI・AI エージェント環境で動かせます。
- **表現力の高い Law DSL（書ける性質なら何でも扱える）**: 統一 DSL（`*.atoms`・`*.law`・`*.archmap`）は、厳密数値型（`Z`・`Q`・`Fp`）、代数的データ型、集合・マップ、参照・所有関係、全称・条件分岐を備え、`view`・`expose`・`invariant`・`operation`・`change`・`correspondence`・`migration` の 7 プリミティブで記述できます。固定のルール集に縛られず、DSL で表現できる性質なら対象を問わずコード化できます。
- **LLM のコード読解により、静的解析では取れない意味論を扱える**: 同梱 SKILL 群（**全 7 本**: `archsig-spec-check`・`archsig-diff-check`・`archsig-test-design`・`archsig-design-explore`・`archsig-visualize`・`archsig-observe`・`archsig-help`）を通じて LLM がコードの使用文脈・業務意図・暗黙の前提を `llm_candidate` として観測します。機械確定できる事実（`static_analysis`）と意味論の読解を、事実の区分・取得手段を分離したまま突き合わせられます。
- **AAT / SHIGURE にもとづく SHIGURE エンジン**: 判定・修正案探索・再構成・複数変更の統合計算は LLM の推測に委ねず、スキームやスタックを取り入れた最新版 AAT である **SHIGURE** の Rust 実装（**SHIGURE エンジン**）が厳密に計算し、すべての結論に検算可能な監査証跡（`evidence`）を残します。適用範囲外や観測不足では暗黙の近似を返しません。
- **ソースコードを基準（SSOT）にし、実装とモデルのずれを抑える**: 現在の実装の基準（Single Source of Truth）はソースコードです。観測事実に実ファイルの行範囲を紐づけて `archsig.lock` でハッシュと鮮度を自動管理し、実コード変更後は影響抽出と再観測で整合性を確認するため、形式手法にありがちな実装とモデルの乖離が起きにくい構成です。ArchSig 自身のアーキテクチャ規律も `tools/archsig/self_model/` でセルフホスティング検証しています。

| アプローチ | 主な得意領域 | ArchSig との違い |
| --- | --- | --- |
| **Linter / 静的解析ツール** | 特定言語の構文・型・単純な単一ファイル構造検査 | 単一ファイルで済む検査は既存 Linter に任せ、その結果を `static_analysis` として取り込んだうえで、言語横断・結合制約・複数 PR 合流・修復案探索を計算する。 |
| **LLM 単体のコードレビュー** | 柔軟なコード読解と文脈理解 | 読解は LLM に任せ、整合性判定・無回帰修復・高次合流計算を SHIGURE エンジンへ分業し、ミリ秒の決定論 CI・暗号学的監査証跡・観測ゆらぎの収束を担保する。 |
| **コードと独立した形式モデル** | 抽象仕様の厳密検証 | ソースコードを SSOT として `archsig.lock` で鮮度管理し、行ずれ自動追従と再観測でずれを抑える。必要に応じて TLA+ とも双方向連携する。 |

### 開発ライフサイクル全体のカバー範囲（基本から高度応用まで）

ArchSig の強みは、**日々の開発の基本（仕様チェック・設計規約・PR 差分・QA テスト設計・可視化）**から、**Linter・`git merge`・LLM 単体レビューでは届かない高度なアーキテクチャ計算**までを、**たった 1 つの統一モデル（`.atoms` / `.law` / `.archmap`）**で貫通できる点にあります。小さく始めて、同じモデルをそのまま高度な検証・修復・合流へ広げられます。

| 開発フェーズ | 日常の基本（まずはここから） | 高度な応用（統一モデルの真価） |
| --- | --- | --- |
| **1. 設計・仕様策定** | PRD・設計規約・API 境界の言語化と適合チェック（`verify`）、欠測箇所の最小確認計画（`plan-obs --from`） | 実装前の将来要求耐性比較（`solve --future-req --compare-law`）、公開 API 境界の十分性診断（`compose --visibility`） |
| **2. 実装・リファクタ** | レイヤー依存・上限・状態前提の検査、修正案探索（`solve`、複数違反個体の独立修復 `--each-violating`）、変更前後の差分確認（`diff v1 v2`） | 結合制約のナイーブ修正を編集前に阻止（`--why-not`）→ 無回帰最小パッチ合成（`--optimize`）、公開インターフェース固定の内部置換（`--internal-replace`）、整数性/局所障害の不可能証明（`--diagnose`） |
| **3. PR レビュー・並行開発** | Unified Diff ハンク行粒度の影響抽出（`diff --impact --changed-diff -`）、行ずれ自動追従（`lock --relocate`）、増分再検証（`verify --from-diff`）、静的解析 × LLM・複数観測者の競合収束（`triage`・`triage --compare` → `record --adopt`） | テキスト無競合・2 本比較通過なのに 3 本以上で破綻する高次（Borromean）意味コンフリクト検出（`compose --merge --law-module`）、チーム別モデル統合（`--assemble`） |
| **4. QA・品質保証** | 統一 Law からの境界値・同値分割・ガードテスト仕様生成（`plan-obs --test-cases`）、PR 差分に絞った回帰テスト圧縮（`--from-diff`） | 仕様識別カバレッジの盲点特定（`--coverage`）、任意長操作列の厳密安全性証明（`verify --all-words`）、TLA+/TLC 実機双方向往復と反例の自動回帰テスト化（`tla export`/`ingest` → `--from-tla`） |
| **5. 移行・越境運用・理解** | コード構造（Layer 1）＋ Law 幾何（Layer 2+）の HTML 可視化（`$archsig-visualize`）、多言語・IaC（Terraform/K8s）× アプリの本番硬化監査（`uc12`・`profile-production-hardening`＋`verify --include-optional`） | 危険な 1 ステップ直接切替を排除するゼロダウンタイム段階移行（`compose --migrate`）、入出力トレースからのブラックボックス最小モデル復元（`plan-obs --from-trace`）と適応的最小質問木（`--interpretation --adaptive`） |

> 既存 Linter や型チェッカで機械抽出できる単一ファイルの構文・型・依存事実は `static_analysis` として取り込み、ArchSig の Law はアーキテクチャ境界・結合制約・状態遷移・越境整合性へ集中させると最大の効果を発揮します（同梱アセット `UC-1`〜`UC-12` および `profile-production-hardening` で基本から高度応用までそのまま再現できます）。

### 適用境界と運用の勘どころ

- **CVE ファザー代替ではなく、本番硬化の継続監査**: ArchSig は上流 OSS のゼロデイ脆弱性を探すファザーではなく、自プロジェクトの本番セキュリティ基準とフレームワークの開発用デフォルト設定・仕様上の落とし穴（暗黙の型変換など）との差分を継続監査する用途に適しています。必須要件（`required`）と推奨確認（`optional`）を分けることで過剰な CI ブロックを防げます。
- **曖昧な意味読解の収束**: TLS プロキシ前提か直接 HTTP かといった曖昧な意味スロットでは、独立した LLM 読解の間でも判定が割れ得ます。機械確定できる事実は `static_analysis` に固定し、複数観測者間の判定反転箇所を絞り込んで人間判断を明示昇格させます。
- **増分検証の適用特性**: 軽量な単一スカラー不変条件だけの小規模モデルでは全件 `verify` 自体が高速なためベースライン読込固定費が支配的になりやすく、増分ワークフローはペアワイズ等の高負荷評価や差分 QA テスト圧縮で真価を発揮します。変更頻度の低いスナップショット起点の選び方など具体的な運用指針は [日本語マニュアル 第 7 章 §5](manual/ja/07-troubleshooting.md#5-実践モデリングパフォーマンスチューニング指針) を参照してください。

## どう試すか

### ソースからのビルド

リポジトリルートで実行します。Rust 2024 edition 対応のツールチェーンを使用してください。

```bash
cargo build --manifest-path tools/archsig/Cargo.toml --release --locked
export PATH="$PWD/tools/archsig/target/release:$PATH"
archsig version
```

（開発ビルドは `--release` なしで `tools/archsig/target/debug` に出力されます）

### 推奨ルート: 同梱 SKILL 群から始める

実際のコードベースへ適用する場合は、同梱 SKILL 群（`skills/_shared/` と各 SKILL フォルダを同じ親ディレクトリへ配置）を AI エージェントに読み込ませ、目的に合う SKILL を選ぶのが最短です。

- **何から始めるか相談したい（読み取り専用）**: [archsig-help](skills/archsig-help/SKILL.md)（最適な SKILL・DSL・コマンド列を提案）
- **仕様書・PRD・規約・本番硬化プロファイルへの適合チェック**: [archsig-spec-check](skills/archsig-spec-check/SKILL.md)
- **PR / ローカル差分の適合・影響・並行合流チェック（既存ワークスペース前提）**: [archsig-diff-check](skills/archsig-diff-check/SKILL.md)
- **Law 駆動 QA テスト設計・テスト漏れ診断・PR/TLC リグレッション計画**: [archsig-test-design](skills/archsig-test-design/SKILL.md)
- **無回帰修復・パレート最適化・将来要求耐性・段階移行の探索**: [archsig-design-explore](skills/archsig-design-explore/SKILL.md)
- **コード構造（Layer 1）と幾何（Layer 2+）をセットで HTML 可視化**: [archsig-visualize](skills/archsig-visualize/SKILL.md)
- **統合 SKILL（複合タスク・大規模構築・TLA+ 連携・全 16 コマンド）**: [archsig-observe](skills/archsig-observe/SKILL.md)

手順と基本〜高度の依頼テンプレート 5 例は [日本語マニュアル 第 3 章（同梱 SKILL ガイド）](manual/ja/03-bundled-skill.md) を参照してください。

### CLI の最初の一歩（分散タイムアウト連鎖の検証・ナイーブ修正阻止・無回帰修復）

API ゲートウェイ・認証サービス・DB クエリにまたがる **3 つの結合タイムアウト制約**（`gateway_ms - auth_ms - db_ms == overhead_ms`、`auth_ms <= 200`、`50 <= db_ms <= 60`）を例に、**基本の `verify` / `diff` から、ナイーブな局所修正の事前阻止（`--why-not`）と全制約同時成立の無回帰修復（`solve`）まで**を一時ディレクトリで試します。

```bash
mkdir -p /tmp/archsig-timeout-demo/src
cd /tmp/archsig-timeout-demo

cat <<'EOF' > src/gateway_timeouts.ts
// 3 つの結合制約: gateway_ms - auth_ms - db_ms == overhead_ms, auth_ms <= 200, 50 <= db_ms <= 60
export const TIMEOUTS = { gatewayMs: 1000, authMs: 180, dbMs: 40, overheadMs: 750 };
EOF

# ワークスペース初期化
archsig init --name TimeoutDemo --root .
```

スキーマ（`schemas/topology.atoms`）・Law（`laws/topology.law`）・空の観測データ（`maps/topology.archmap`）を作成し、`archsig.workspace` へ登録します。

```bash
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

書式を確認し、観測を記録（`archsig.lock` を自動更新）したうえで、① 複合違反の検出、② ナイーブ修正の編集前阻止（`--why-not`）、③ 全制約同時成立の無回帰修復（`solve`）を実行します。

```bash
archsig fmt --check

archsig record --map maps/topology.archmap --snapshot v1 \
  --origin sa_timeouts --mode observed --via static_analysis --at src/gateway_timeouts.ts:1-2 \
  --subject t1:TimeoutChain --set gateway_ms=1000 --set auth_ms=180 --set db_ms=40 --set overhead_ms=750

# 1. 複合違反を検出（deadline_budget と db_pool_band の 2 件が同時に違反）
archsig verify --snapshot v1 -H

# 2. ナイーブな局所修正（auth_ms だけ 210ms に伸ばして予算を合わせる案）を編集前に検証
#    -> auth_sla_cap 違反と db_pool_band 未解消を短絡せず全件報告して阻止（exit 1）
archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1 \
  --why-not t1.auth_ms=210,t1.db_ms=40 -H

# 3. 3 つの不変条件を同時に満たす無回帰修復解を合成（exit 0 + ハンドル発行）
archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1 -H
```

3 枝の高次意味 PR 合流・整数性ギャップの数学的不可能証明（`uc11`）、Terraform × Kubernetes × TypeScript 越境硬化監査・差分 QA 圧縮・異なる取得手段による上書き防止（`uc12`）、必須／推奨チェック分離の本番硬化プロファイル（`profile-production-hardening` と `verify --include-optional`）、TLA+ 双方向連携、段階移行を含む全 13 シナリオは [実践利用ケース集](manual/ja/05-use-cases.md) と `skills/_shared/scripts/verify-assets.sh` でそのまま手元再現できます。

## 結果をどう使うか

すべてのコマンドは既定で決定論的な 1 行 JSON レスポンス（`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`）を `stdout` へ出力します。`-H` / `--human` で人間向け要約、`--format pretty` で整形 JSON を表示できます。

1. **判定と終了コードを確認する**:
   - `established`（`0`）: Law が成立した、または実行可能な候補が見つかった。
   - `refuted`（`1`）: Law 違反・競合・不成立条件が見つかった。
   - `undetermined`（`2`）: 必要な観測が不足している、または計算の適用範囲外である。
   - その他の終了コード: `usage`（`64`）、`invalid`（`65`）、`unsupported`（`69`）、`error`（`70`）、`interrupted`（`124` タイムアウト / `130` SIGINT / `143` SIGTERM）。
2. **根拠とソース位置を確認する**:
   上の例では `archsig verify --snapshot v1 -H` が終了コード `1`（`[REFUTED]`）を返し、`deadline_budget` と `db_pool_band` の 2 件の違反と 1-based の実ファイル行範囲（`src/gateway_timeouts.ts:1-2`）を示します。詳細な監査証跡は `.archsig/evidence/<handle>.json` へ保存され、改ざん検知付きで次から照会できます。
   ```bash
   archsig show <handle> --evidence
   archsig explain <handle> -H
   ```
3. **無回帰の修正候補を検算し、コード変更後に差分検証する**:
   `archsig solve --change TimeoutPolicy.retune_timeouts --snapshot v1 -H` は終了コード `0`（`[ESTABLISHED]`）とともに型付きハンドル（`h_sol_...`）を発行し、`gateway_ms` と `overhead_ms` を固定したまま 3 つの不変条件を同時に満たす修正候補（例: `auth_ms = 200, db_ms = 50`）を返します。
   - 実コードを編集する前に、候補上で全 Law を再検証する:
     ```bash
     archsig verify --on <handle>#0 -H
     ```
   - 選んだ修正を `src/gateway_timeouts.ts` へ反映し、差分スナップショット（`v2 extends v1`）を記録して解消と無回帰を確認する:
     ```bash
     archsig record --map maps/topology.archmap --snapshot v2 --extends v1 \
       --origin sa_timeouts_v2 --mode observed --via static_analysis --at src/gateway_timeouts.ts:1-2 \
       --subject t1:TimeoutChain --set auth_ms=200 --set db_ms=50

     archsig verify --snapshot v2 -H
     archsig diff v1 v2 -H
     ```
   `archsig diff v1 v2 -H` で `deadline_budget` と `db_pool_band` の双方が `invariant_fixed`（解消済み）になり、退行が 0 件であることを確認できます。

## 詳しく読む

### 立ち位置・背景

- [なぜ ArchSig か？](WHY_ARCHSIG.jp.md)（[Why ArchSig?](WHY_ARCHSIG.md)） — 静的解析・形式手法・Lean 定理証明との違い、Lean との役割分担、既存ツールとの連携構想

### 利用者マニュアル（日本語）

- [日本語マニュアル 目次](manual/ja/README.md)（[English Manual](manual/en/README.md)）
- [第 1 章: 概要と基本概念](manual/ja/01-overview.md)
- [第 2 章: クイックスタート](manual/ja/02-quickstart.md)
- [第 3 章: 同梱 SKILL ガイド（専門 5 本＋統合＋ヘルプ）](manual/ja/03-bundled-skill.md)
- [第 4 章: 入出力の仕組みと読み方](manual/ja/04-inputs-and-outputs.md)
- [第 5 章: 実践利用ケース集（全 13 シナリオ）](manual/ja/05-use-cases.md)
- [第 6 章: CLI コマンドリファレンス（全 16 コマンド）](manual/ja/06-cli-and-queries.md)
- [第 7 章: トラブルシューティング・制約・用語集](manual/ja/07-troubleshooting.md)

### 同梱 SKILL 群

- [archsig-spec-check](skills/archsig-spec-check/SKILL.md) — 仕様書・PRD・設計規約・本番硬化プロファイルの適合チェック
- [archsig-diff-check](skills/archsig-diff-check/SKILL.md) — PR / ローカル差分の適合・影響・並行合流チェック（既存ワークスペース前提）
- [archsig-test-design](skills/archsig-test-design/SKILL.md) — Law 駆動 QA テスト設計・テスト漏れ診断・PR/TLC リグレッション計画
- [archsig-design-explore](skills/archsig-design-explore/SKILL.md) — 無回帰修復・設計案・将来要求耐性・段階移行の探索
- [archsig-visualize](skills/archsig-visualize/SKILL.md) — Layer 1（コード構造）＋ Layer 2+（幾何）を対話的に HTML 可視化
- [archsig-observe](skills/archsig-observe/SKILL.md) — 統合 SKILL（複合タスク・大規模モデリング・TLA+・全 16 コマンド）
- [archsig-help](skills/archsig-help/SKILL.md) — リファレンス・マニュアルに基づく読み取り専用ガイド
- 共有基盤: `skills/_shared/`（共通リファレンス・高度モデリング指針 `advanced-patterns.md`・アセット検証スクリプト `verify-assets.sh`・UC-1〜UC-12・`profile-production-hardening` および負例の統一 DSL アセット。Python・`jq` 不要）

## 互換性について

**v0.6.x** 系列では入出力（I/O）仕様（統一 DSL・CLI コマンド・`archsig.response/1` 出力形式）の互換性を維持します。**v0.7.x** 以降の互換性は保証しません。
