# ArchSig v0.6.0

[English version](README.md)

ArchSigは、ソフトウェアにおいて守りたいことをLawとしてコード化し、ソースコードの観測から、現状の整合性と実現可能な変更を計算するツールである。

詳しい手順・実践利用ケース・コマンドリファレンスは [日本語マニュアル](manual/ja/README.md) を参照してください。

## 何ができるか

「守りたいこと」には、業務仕様（割引上限や残高計算の不変条件など）、コーディングルール、設計規約（レイヤー間の依存方向など）、互換性（公開インターフェース境界の維持など）が含まれます。

たとえば、**「ドメイン層はインフラ層に直接依存しない」**という設計規約を扱う場合、ArchSig では次の流れで検証と変更検討を行います。

- **Law に記述すること**: 守るべき不変条件（`no_domain_to_infra`）と、許される変更操作（`redirect_target`）を統一 DSL（`*.atoms`・`*.law`）で宣言します。
- **ソースコードから観測すること**: 実装ファイル（例: `src/order_service.rs:1-3`）からモジュール間の依存事実を、ソース行範囲と取得手段（静的解析など）付きで `*.archmap` に記録します。
- **結果から検討できる変更**: 現在の違反と該当行を特定し、許容変更の範囲でどの依存先へ変更すれば Law を満たせるか（修復候補）を計算します。

現在の実装の唯一の基準はソースコードです。ArchSig の計算結果は観測モデル上の検証であり、選んだ変更を実コードへ反映したあとは、再観測して整合性を確認します。

また、単体での検証・変更探索に加えて、既存のツールとも連携できます。

- **既存の静的解析ツールとの連携**: コンパイラ・型チェッカ・Linter などの静的解析ツールから得た事実を `static_analysis` として `*.archmap` へ取り込み、仕様書や LLM 読解候補との食い違いを優先順位付け（`archsig triage`）できます。
- **TLA+（TLC）との双方向連携**: ガード付きの状態遷移を TLA+ 仕様へ導出し（`archsig tla export`）、TLC によるモデル検査の通過結果や反例トレースを根拠付きで取り込めます（`archsig tla ingest`）。

## どう試すか

### 提供状況と互換性

- **リリース状況**: 現在進行中の Issue や QA が完了次第、リリース準備へ進む段階です。現在はリポジトリからソースビルドして利用できます。
- **互換性方針**: **v0.6.x** 系列では入出力（I/O）仕様（統一 DSL・CLI コマンド・`archsig.response/1` 出力形式）の互換性を維持します。**v0.7.x** 以降の互換性は保証しません。

### ソースからのビルド

リポジトリルートで実行します。Rust 2024 edition 対応のツールチェーンを使用してください。

```bash
cargo build --manifest-path tools/archsig_v0.6.0/Cargo.toml --release --locked
export PATH="$PWD/tools/archsig_v0.6.0/target/release:$PATH"
archsig version
```

（開発ビルドは `--release` なしで `tools/archsig_v0.6.0/target/debug` に出力されます）

### 推奨ルート: 同梱 SKILL（`archsig-observe`）から始める

実際のコードベースへ適用する場合は、同梱の [archsig-observe SKILL](skills/archsig-observe/SKILL.md) を AI エージェントに読み込ませ、対象リポジトリのパスと守りたいルールを伝えるのが最短です。エージェントがワークスペース作成・根拠付きの観測記録・検証・修復候補探索を進め、判断が必要な場面だけ人間へ確認します。手順は [日本語マニュアル 第 3 章（同梱 SKILL ガイド）](manual/ja/03-bundled-skill.md) を参照してください。

### CLI の最初の一歩

先ほどのレイヤー依存規約を、一時ディレクトリで最初から最後まで試せます。

```bash
mkdir -p /tmp/archsig-layer-demo/src
cd /tmp/archsig-layer-demo

cat <<'EOF' > src/order_service.rs
use crate::infra::db_client::DbClient;

pub fn place_order(db: &DbClient) {}
EOF

# 1. ワークスペース初期化
archsig init --name LayerDemo --root .
```

スキーマ（`schemas/layers.atoms`）・設計ルール（`laws/layers.law`）・空の観測データ（`maps/layers.archmap`）を作成し、`archsig.workspace` へ登録します。

```bash
cat <<'EOF' > schemas/layers.atoms
schema Layering version 1 {
  data Layer "architectural layer" {
    Domain "domain layer";
    Application "application layer";
    Infra "infrastructure layer";
  }

  entity Dependency "module dependency edge" {
    from_layer: Layer "source module layer";
    to_layer: Layer "target module layer";
  }
}
EOF

cat <<'EOF' > laws/layers.law
law LayerRules using Layering {
  invariant required no_domain_to_infra(d: Dependency) when d.from_layer == Layer.Domain {
    d.to_layer != Layer.Infra
  }

  change redirect_target(d: Dependency, next_layer: Layer) {
    fix d.from_layer;
    allow d.to_layer = next_layer;
  }
}
EOF

cat <<'EOF' > maps/layers.archmap
archmap LayerObs using Layering {
}
EOF

cat <<'EOF' > archsig.workspace
workspace LayerDemo {
  root ".";
  schemas ["schemas/layers.atoms"];
  laws ["laws/layers.law"];
  maps ["maps/layers.archmap"];
}
EOF
```

書式を確認し、`src/order_service.rs:1-3` から観測事実を記録（`archsig.lock` を自動更新）したうえで、ルール検証と修復候補の探索を実行します。

```bash
archsig fmt --check

archsig record --map maps/layers.archmap --snapshot v1 \
  --origin sa_deps --mode observed --via static_analysis --at src/order_service.rs:1-3 \
  --subject dep_order_db:Dependency --set from_layer=Layer.Domain --set to_layer=Layer.Infra

archsig verify --snapshot v1 -H
archsig solve --change LayerRules.redirect_target --snapshot v1 -H
```

## 結果をどう使うか

すべてのコマンドは既定で決定論的な 1 行 JSON 封筒（`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`）を `stdout` へ出力します。`-H` / `--human` で人間向け要約、`--format pretty` で整形 JSON を表示できます。

1. **判定と終了コードを確認する**:
   - `established`（`0`）: ルールが成立した、または実行可能な候補が見つかった。
   - `refuted`（`1`）: ルール違反または不成立条件が見つかった。
   - `undetermined`（`2`）: 必要な観測が不足している、または計算の適用範囲外である（暗黙の近似は行わない）。
   - その他の終了コード: `usage`（`64`）、`invalid`（`65`）、`unsupported`（`69`）、`error`（`70`）、`interrupted`（`124` タイムアウト / `130` SIGINT / `143` SIGTERM）。
2. **根拠とソース位置を確認する**:
   上の例では `archsig verify --snapshot v1 -H` が終了コード `1`（`[REFUTED]`）を返し、`LayerRules.no_domain_to_infra` の違反と 1-based の実ファイル行範囲（`src/order_service.rs:1-3`）を示します。詳細な監査証跡は `.archsig/evidence/<handle>.json` へ保存され、次で確認できます。
   ```bash
   archsig show <handle> --evidence
   ```
3. **修復候補を検討し、コード変更後に再観測する**:
   `archsig solve --change LayerRules.redirect_target --snapshot v1 -H` は終了コード `0`（`[ESTABLISHED]`）とともに型付きハンドル（`h_sol_...`）を発行し、2 件の修復候補（`#0: to_layer=Layering.Layer.Domain`、`#1: to_layer=Layering.Layer.Application`）と選択を促す `next_actions` を返します。
   - 実コードを編集する前に、候補上でルールを再検証する:
     ```bash
     archsig verify --on <handle>#0 -H
     ```
   - 選んだ設計変更を `src/order_service.rs` へ適用し、新しいスナップショット（`v2`）として再観測したうえで解消を確認する:
     ```bash
     archsig record --map maps/layers.archmap --snapshot v2 \
       --origin sa_deps_v2 --mode observed --via static_analysis --at src/order_service.rs:1-3 \
       --subject dep_order_db:Dependency --set from_layer=Layer.Domain --set to_layer=Layer.Domain

     archsig verify --snapshot v2 -H
     archsig diff v1 v2 -H
     ```
   `archsig diff v1 v2 -H` で `LayerRules.no_domain_to_infra` が `invariant_fixed`（解消済み）になったことを確認できます。

## 詳しく読む

### 利用者マニュアル（日本語）

- [日本語マニュアル 目次](manual/ja/README.md)（[English Manual](manual/en/README.md)）
- [第 1 章: 概要と基本概念](manual/ja/01-overview.md)
- [第 2 章: クイックスタート](manual/ja/02-quickstart.md)
- [第 3 章: 同梱 SKILL（`archsig-observe`）ガイド](manual/ja/03-bundled-skill.md)
- [第 4 章: 入出力の仕組みと読み方](manual/ja/04-inputs-and-outputs.md)
- [第 5 章: 実践利用ケース集（全 9 シナリオ）](manual/ja/05-use-cases.md)
- [第 6 章: CLI コマンドリファレンス（全 15 コマンド）](manual/ja/06-cli-and-queries.md)
- [第 7 章: トラブルシューティング・制約・用語集](manual/ja/07-troubleshooting.md)

### 同梱 SKILL

- [同梱 `archsig-observe` SKILL](skills/archsig-observe/SKILL.md)（参照文書・資産検証スクリプト `verify-assets.sh`・UC-1〜UC-9 および負例の最小統一 DSL 資産。Python・`jq` 不要）
