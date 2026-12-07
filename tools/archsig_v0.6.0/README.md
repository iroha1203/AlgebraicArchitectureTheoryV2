# ArchSig v0.6.0

## リリース状況

度重なる実行時の審査の誤判定により、作業の進行が難しいため、ArchSig v0.6.0のリリースは差し止めする。

共通のスキーマ（`*.atoms`）を参照する設計ルール（`*.law`）と観測データ（`*.archmap`）、自動管理ロック（`archsig.lock`）から成る単一の **統一 DSL** と **統一アーキテクチャ IR** に基づき、ルール検証・修復案探索・複数変更統合・競合トリアージ・適応的最小観測計画・鮮度検証・影響範囲分析を実行する AI ネイティブ CLI ツールです。代数・制約ソルバエンジン **SHIGURE** を内蔵し、全 15 コマンドから統一出力封筒（`archsig.response/1`）と 1-based 実コード行範囲付き結果を返します。

## ビルド

リポジトリルートで実行します。Rust 2024 edition 対応のツールチェーンを使用してください。

```bash
cargo build --manifest-path tools/archsig_v0.6.0/Cargo.toml --release --locked
export PATH="$PWD/tools/archsig_v0.6.0/target/release:$PATH"
archsig version
```

（開発ビルドは `--release` なしで `target/debug` に出力されます）

## クレート・モジュール構成（全 8 クレート＋ルートバイナリ）

Cargo workspace は次の階層 DAG に従って依存します。下位から上位への逆依存はありません。

| package | 担当 | entry point |
| --- | --- | --- |
| `archsig-common` | 決定的 JSON（ネスト深度 `256` 上限）・ファイル読込上限（既定 `64 MiB`）・50 項目の SHIGURE 計算上限（`shigure_limits.rs`）・協調中断制御（`Control` / `SharedControl`） | `crates/common/src/lib.rs` |
| `archsig-lang` | 統一 DSL 字句・構文解析・厳密型検査（`Z`/`Q`/`Fp(p)`/`Owned`/`arrow`）・結論注入検査・`archsig fmt`・`archsig.lock`（`byte_span` / `--relocate` / `--rehash`） | `crates/lang/src/lib.rs` |
| `archsig-shigure` | SHIGURE 代数・制約ソルバ核（SNF・Gröbner・syzygy・Artin・Chevalley・保存則・整数素数冪障害・離散 Hodge・Hankel 最小実現・文脈同値細分・競合トリアージ・木分解段階移行・協調中断対応） | `crates/shigure/src/lib.rs` |
| `archsig-ir` | 8 要素 `UnifiedIR`・7 プリミティブ双方向 `DependencyGraph`・型付き結果ストア（`<handle>#<idx>`）・コマンド単位キャッシュ（鮮度キー含む）・`archsig.response/1` と `evidence.json`・全 26 種 `UndeterminedCode` | `crates/ir/src/lib.rs` |
| `archsig-eval` | 統一評価器・三値部分評価（強 Kleene＋MUS）・スナップショット比較と不変作用素差分 | `crates/eval/src/lib.rs` |
| `archsig-tla` | 統一 IR からの TLA+ / `.cfg` / `tla-mapping.json` 導出（`tla export`）と TLC ログ還流（`tla ingest`、`proof_scope.bounded` 管理） | `crates/tla/src/lib.rs` |
| `archsig-compiler` | 問題コンパイラ（コマンド×オプション×IR から最適バックエンドを自動選択）・全コマンド共通 1-based 行番号逆写像・独立再評価検算 | `crates/compiler/src/lib.rs` |
| `archsig-cli` | 全 15 コマンド・共通グローバルフラグ・`.archsig/write.lock` 排他制御・`-H`/`--human` 単一レンダラ・決定論的並列制御 | `crates/cli/src/lib.rs` |
| `archsig` | OS 依存中断シグナル分離（`src/platform/`）・バイナリ入口（`src/main.rs`、終了コード `0/1/2/64/65/69/70/124/130/143`）・全 9 ユースケース／負例／規模 E2E テスト（`tests/`） | `src/lib.rs`、`src/main.rs` |

workspace のテストは `cargo test --manifest-path tools/archsig_v0.6.0/Cargo.toml --workspace --locked`、clippy は `--all-targets -- -D warnings`、doctest は `cargo test --doc --workspace --locked` で検証できます。実バイナリの結合テスト（`tests/integration.rs`）は `CARGO_BIN_EXE_archsig` 経由で全 15 コマンド・全 9 実践ユースケース・負例 N-1〜N-12・表現不変性・自己モデル DAG 適合を自動検証します。

## 主要コマンド構文例（全 15 コマンド）

以下は全 15 コマンドの代表的な呼び出し形式です。単体でゼロから試せる実行可能なチュートリアルは [日本語マニュアル 第 2 章（クイックスタート）](manual/ja/02-quickstart.md) / [English Manual Chapter 2 (Quickstart)](manual/en/02-quickstart.md) を、`archsig help [COMMAND]` でコマンド別構文を確認してください。

```bash
# 1. 新規ワークスペースの初期化・書式確認・観測追記（archsig.lock 自動管理）
archsig init --name BillingDemo --root . --dir /tmp/billing-demo
archsig fmt --workspace /tmp/billing-demo/archsig.workspace --check
archsig record --workspace /tmp/billing-demo/archsig.workspace \
  --map maps/billing.archmap --snapshot v1 \
  --origin sa_billing --mode observed --via static_analysis --at src/invoice.rs:1-4 \
  --subject inv_ok:Invoice --set status=InvoiceStatus.Confirmed \
  --set subtotal=1000 --set discount=200 --set discount_cap=300 --set total=800

# 2. 設計ルール検証・人間向け表示（-H）・修復候補探索・ハンドル連鎖検算
archsig status --freshness
archsig verify --snapshot v1 -H
archsig solve --change BillingRules.adjust_discount --snapshot v1
archsig show h_sol_XXXXXX#0 --evidence
archsig verify --on h_sol_XXXXXX#0

# 3. 高度な解析・統合・競合トリアージ・適応的観測計画・差分・TLA+ 連携
archsig verify --all-words --entity Billing.Invoice --snapshot v1
archsig solve --change BillingRules.adjust_discount --optimize scope,cost --snapshot v1
archsig compose --assemble --correspondence OrgRules.link_map --snapshots v_ord,v_inv --join o1.id==i1.oid
archsig compose --merge h_a#0 h_b#0
archsig compose --migrate OrgRules.rollout --correspondence OrgRules.link_map --max-steps 2 --snapshots v_inv
archsig triage --snapshot v1
archsig plan-obs --interpretation legacy_interp --adaptive
archsig plan-obs --from-trace legacy_fsm --max-state-dim 2 --check-minimality
archsig diff --impact
archsig diff v1 v2 --snf-reuse
archsig tla export --law-module SafeRules --snapshot v0 --bound bal=0..12 --param inc.d=1..4 --out tla_out
archsig tla ingest --mapping tla_out/tla-mapping.json --tlc-log tlc.log --map maps/claim.archmap --snapshot tla_pass --record-entity ClaimSchema.TlcCheckRecord
```

### 出力を読む（`archsig.response/1`）

- 既定は決定論的な 1 行 JSON（`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`）を `stdout` へ返します（`--format pretty` や `-H`/`--human` で人間向け整形表示）。
- `verdict` と終了コードは `established` (`0`)、`refuted` (`1`)、`undetermined` (`2`)、`usage` (`64`)、`invalid` (`65`)、`unsupported` (`69`)、`error` (`70`)、`interrupted` (`124` timeout / `130` SIGINT / `143` SIGTERM) に対応します。
- 長大な証明データ（Gröbner 基底・SNF 行列・MUS・独立再評価ログ）は `.archsig/evidence/<handle>.json`（または `--out DIR/evidence.json`）へ分離保存され、`archsig show <handle> --evidence` または `--full-evidence` で確認できます。

## 仕様

- [ArchSig 公開用語集](../../docs/tool/archsig_terminology.md): 外向け標準語彙・最小核概念 6 語・由来 3 分離規則。
- [統一 I/O 仕様全体](../../docs/tool/archsig_v0_6_0_io/README.md): Schema DSL（`.atoms`）・Observation DSL（`.archmap` / `.workspace` / `archsig.lock`）・統一 Law DSL（`.law`）・統一 IR・CLI・出力封筒・適合基準。
- [実行仕様](../../docs/tool/archsig_v0_6_0_io/execution.md): 全 15 コマンド、共通フラグ、終了コード 10 種。
- [統一出力封筒](../../docs/tool/archsig_v0_6_0_io/results.md): `archsig.response/1`、`findings[]`（1-based `locations`）、`next_actions[]`、`proof_scope`、`evidence.json`。
- [TLA+（TLC）双方向連携仕様](../../docs/tool/archsig_tla_bridge.md): `archsig tla export` / `archsig tla ingest` の導出・還流規約。

## 観測の補助と同梱 SKILL・マニュアル

- 同梱の [archsig-observe SKILL](skills/archsig-observe/SKILL.md)（`agents/openai.yaml`・参照文書 `references/` 7 文書・資産検証スクリプト `scripts/verify-assets.sh`・最小統一 DSL 資産 `assets/uc1-*..uc9-*` / `assets/negatives/`）は、全 15 コマンドと全 9 ユースケースを単一 Rust バイナリのみで駆動します（Python・`jq` 不要）。
- 利用者マニュアルは [日本語マニュアル](manual/ja/README.md) / [English Manual](manual/en/README.md) にあります。

```sh
sh tools/archsig_v0.6.0/skills/archsig-observe/scripts/verify-assets.sh \
  tools/archsig_v0.6.0/target/release/archsig /tmp/archsig-verify
```

## 代表規模ベンチマーク（実測条件と再現手順）

- **測定環境・再現コマンド**: Apple Silicon Mac（`macOS 27.2.1`, build `26B131`, `arm64`, `rustc 1.92.0`）上、`cargo build --manifest-path tools/archsig_v0.6.0/Cargo.toml --release --locked` でビルドした実バイナリを `/usr/bin/time -l`（3 回中央値）および `--release` 結合テストで実測しています。下表の単体資産計測は、対応する `skills/archsig-observe/assets/uc*` を一時作業ディレクトリへコピーしたうえで実行し、リポジトリ単体から再現できます。

| ベンチマーク（リポジトリ内再現可能手順） | 条件 | 実測結果 |
| --- | --- | --- |
| 同梱資産全 25 ケース一括検証（UC-1〜UC-9・負例・並列決定性） | `sh skills/archsig-observe/scripts/verify-assets.sh <release-cli> /tmp/va`（3 回中央値） | **`1.24s real`** / 最大 RSS `9.25 MiB`（25 cases PASS） |
| `--release` 実バイナリ結合テスト一式（240 subjects / 1,200 atoms の `tests/e2e_scale.rs`＋UC-1〜UC-9＋N-1〜N-12＋自己モデル強化 全 8 テスト） | `cargo test --manifest-path tools/archsig_v0.6.0/Cargo.toml --release --test integration --locked` | **`1.24s`**（8 passed / 0 failed / 0 ignored） |
| `uc2-partial-safety-closed`: `verify --all-words` / `verify --closed-scope` | `--no-cache`（3 回中央値） | 各 **`0.01s real`** / 最大 RSS `6.83 MiB` / `6.56 MiB` |
| `uc3-solve-optimize-future`: `solve --optimize` / `solve --future-req` | `--no-cache`（3 回中央値） | 各 **`0.01s real`** / 最大 RSS `7.44 MiB` / `7.05 MiB` |
| `uc6-compose-migrate`: `compose --assemble` / `compose --migrate --max-steps 2` | `--no-cache`（3 回中央値） | 各 **`0.01s real`** / 最大 RSS `5.89 MiB` / `8.12 MiB` |
| `uc8-tla-bridge`: `tla export --law-module SafeRules --bound bal=0..12 --param inc.d=1..4` | `--no-cache`（3 回中央値） | **`0.03s real`** / 最大 RSS `4.78 MiB` |
| `uc9-plan-obs-trace-int`: `plan-obs --interpretation --adaptive` / `plan-obs --from-trace` / `solve`（`Z` 障害） | `--no-cache`（3 回中央値） | 各 **`0.01s real`** / 最大 RSS `9.30 MiB` / `6.77 MiB` / `7.14 MiB` |

> **大規模ストレス計測参考（Milestone QA Loop 1）**: 同環境にて統一 DSL ワークスペースを自動生成したストレス計測では、`verify` 1,500 subjects / 15,000 atoms（`--limit max_enum_points=2048`）が `0.08s real`（`--no-cache --jobs 1` および `--jobs 4`、最大 RSS `90.4 MiB`、cached `0.06s`）、`status --freshness` 200 files × 512 KiB（100 MiB）が `0.16s real`（`--jobs 1` / `4` とも最大 RSS `~13.2 MiB`、stdout SHA-256 完全一致）でした。既定の `max_enum_points` は `256` のため、257 対象以上を一括検証する場合は `--limit max_enum_points=...` を指定します。
