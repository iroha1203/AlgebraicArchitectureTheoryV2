# ArchSig v0.6.1

[English version](README.md)

**ArchSig** は、ソフトウェアにおいて守りたい性質を **Law** としてコード化し、ソースコードの観測から、現状の整合性と実現可能な変更を計算するツールです。

詳しい手順・実践利用ケース・コマンドリファレンスは [日本語マニュアル](manual/ja/README.md) を参照してください。静的解析・形式手法・Lean 定理証明との違いや立ち位置の解説は [なぜ ArchSig か？](WHY_ARCHSIG.jp.md) にまとめています。

## 主な機能

1. **守りたい性質の検査と Law 駆動 QA テスト設計（要件・業務仕様・設計規約・コーディング規約）** — `archsig verify` / `archsig plan-obs`
   - 割引上限や請求金額・残高の不変条件、状態遷移の前提条件といった業務仕様、公開 API の互換性境界、複数サービス間のデータ整合性、設計規約・コーディング規約まで、コードの観測事実（**Atom**）に対して Law が成立するかを検査します。
   - 違反時は実コードの 1-based 行範囲と根拠を示します。未観測の項目があれば推測で埋めず、`undetermined`（判定不能）と次に確認すべき最小箇所を提示します。さらに統一 Law から Evaluator 検算済みのテスト仕様（`plan-obs --test-cases`）と仕様識別カバレッジ診断（`plan-obs --coverage`）を導出できます。
2. **複数 PR・並行変更の整合性判定とモデル統合** — `archsig compose`
   - 並行して進む複数の PR や担当者・AI エージェントの変更案が、守りたい性質を壊さずに合流できるかを判定します（`--merge`）。
   - チームやサービス単位で分担観測したモデルの統合（`--assemble`）、公開境界を固定した内部実装の置換検証（`--internal-replace`）、段階移行計画の検証（`--migrate`）にも対応します。
3. **守りたい性質を保ったままコードを直す修正案の探索と増分再検証** — `archsig solve` / `archsig diff`
   - 固定したい部分と変更してよい範囲を Law に宣言することで、制約を満たす修正候補を探索します（有界整数差分不等式、`Q` 狭義不等式、`--from` 構造再利用、最小線形実現・再構成ハンドルに対応）。
   - 複数候補の列挙、最小変更範囲・コストの最適化（`--optimize`）、不成立診断や特定案の却下理由照会（`--diagnose` / `--why-not`）、将来要求への耐性確認（`--future-req`）、変更後の影響抽出（`diff --impact --changed -`）と単一パス増分再検証（`verify --from-diff`）まで一貫して扱えます。
4. **TLA+ や既存静的解析ツールとの連携** — `archsig triage` / `archsig tla`
   - **既存静的解析ツール連携**: コンパイラ・型チェッカ・Linter から得た事実を `static_analysis` として **ArchMap（観測データ）** へ取り込み、仕様書や LLM 読解候補との食い違いを優先順位付けできます（`archsig triage`）。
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
| **Linter / 静的解析ツール** | 特定言語の構文・型・静的構造の検査 | 言語非依存の Law DSL と LLM 読解で業務仕様・複数 PR 合流・修正案探索まで扱い、静的解析結果も入力として取り込める。 |
| **LLM 単体のコードレビュー** | 柔軟なコード読解と文脈理解 | 読解は LLM に任せ、整合性判定・修正案求解・合流計算を SHIGURE エンジンへ分業し、再現性と監査証跡を担保する。 |
| **コードと独立した形式モデル** | 抽象仕様の厳密検証 | ソースコードを SSOT として `archsig.lock` で鮮度管理し、再観測でずれを抑える。必要に応じて TLA+ とも双方向連携する。 |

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
- **仕様書・PRD・規約・コーディングルールへの適合チェック**: [archsig-spec-check](skills/archsig-spec-check/SKILL.md)
- **PR / ローカル差分の適合・影響チェック（既存ワークスペース前提）**: [archsig-diff-check](skills/archsig-diff-check/SKILL.md)
- **Law 駆動 QA テスト設計・テスト漏れ診断・PR/TLC リグレッション計画**: [archsig-test-design](skills/archsig-test-design/SKILL.md)
- **修復案・設計案・将来要求耐性・段階移行の探索**: [archsig-design-explore](skills/archsig-design-explore/SKILL.md)
- **コード構造（Layer 1）と幾何（Layer 2+）をセットで HTML 可視化**: [archsig-visualize](skills/archsig-visualize/SKILL.md)
- **統合 SKILL（複合タスク・大規模構築・TLA+ 連携・全 16 コマンド）**: [archsig-observe](skills/archsig-observe/SKILL.md)

手順は [日本語マニュアル 第 3 章（同梱 SKILL ガイド）](manual/ja/03-bundled-skill.md) を参照してください。

### CLI の最初の一歩（業務仕様の検証と修正案探索）

**請求金額の業務不変条件（`subtotal - discount == total` かつ `total >= 0`）**を例に、TypeScript コードの観測から違反検出・修正案の求解・変更後の再検証までを一時ディレクトリで試します。

```bash
mkdir -p /tmp/archsig-billing-demo/src
cd /tmp/archsig-billing-demo

cat <<'EOF' > src/billing.ts
// 業務仕様: subtotal - discount == total かつ total >= 0
export function buildInvoice() {
  return { subtotal: 1000, discount: 300, total: 800 };
}
EOF

# ワークスペース初期化
archsig init --name BillingDemo --root .
```

スキーマ（`schemas/billing.atoms`）・Law（`laws/billing.law`）・空の観測データ（`maps/billing.archmap`）を作成し、`archsig.workspace` へ登録します。

```bash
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

書式を確認し、`src/billing.ts:1-4` から読み取った事実を記録（`archsig.lock` を自動更新）したうえで、仕様検証と修正案の探索を実行します。

```bash
archsig fmt --check

archsig record --map maps/billing.archmap --snapshot v1 \
  --origin llm_billing --mode observed --via llm_candidate --at src/billing.ts:1-4 \
  --subject inv1:Invoice --set subtotal=1000 --set discount=300 --set total=800

archsig verify --snapshot v1 -H
archsig solve --change BillingRules.adjust_discount --snapshot v1 -H
```

複数 PR の整合性判定（`archsig compose --merge`）、競合トリアージ（`archsig triage`）、TLA+ 連携（`archsig tla`）、レイヤードアーキテクチャの構造モデル（`Ref`・`Owned`・`arrow`・`Set`・`Map`）を含む全 11 シナリオは [実践利用ケース集](manual/ja/05-use-cases.md) と同梱のアセット検証スクリプトで試せます。

## 結果をどう使うか

すべてのコマンドは既定で決定論的な 1 行 JSON レスポンス（`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`）を `stdout` へ出力します。`-H` / `--human` で人間向け要約、`--format pretty` で整形 JSON を表示できます。

1. **判定と終了コードを確認する**:
   - `established`（`0`）: Law が成立した、または実行可能な候補が見つかった。
   - `refuted`（`1`）: Law 違反・競合・不成立条件が見つかった。
   - `undetermined`（`2`）: 必要な観測が不足している、または計算の適用範囲外である。
   - その他の終了コード: `usage`（`64`）、`invalid`（`65`）、`unsupported`（`69`）、`error`（`70`）、`interrupted`（`124` タイムアウト / `130` SIGINT / `143` SIGTERM）。
2. **根拠とソース位置を確認する**:
   上の例では `archsig verify --snapshot v1 -H` が終了コード `1`（`[REFUTED]`）を返し、`BillingRules.balanced` の違反と 1-based の実ファイル行範囲（`src/billing.ts:1-4`）を示します。詳細な監査証跡は `.archsig/evidence/<handle>.json` へ保存され、次で確認できます。
   ```bash
   archsig show <handle> --evidence
   archsig explain <handle> -H
   ```
3. **修正候補を検討し、コード変更後に再観測する**:
   `archsig solve --change BillingRules.adjust_discount --snapshot v1 -H` は終了コード `0`（`[ESTABLISHED]`）とともに型付きハンドル（`h_sol_...`）を発行し、`subtotal` と `total` を固定したまま `BillingRules.balanced` を満たす修正候補（`dd = -100`、すなわち `discount = 200`）を返します。
   - 実コードを編集する前に、候補上で Law を再検証する:
     ```bash
     archsig verify --on <handle>#0 -H
     ```
   - 選んだ修正を `src/billing.ts` へ反映し、新しいスナップショット（`v2`）として再観測したうえで解消を確認する:
     ```bash
     archsig record --map maps/billing.archmap --snapshot v2 \
       --origin llm_billing_v2 --mode observed --via llm_candidate --at src/billing.ts:1-4 \
       --subject inv1:Invoice --set subtotal=1000 --set discount=200 --set total=800

     archsig verify --snapshot v2 -H
     archsig diff v1 v2 -H
     ```
   `archsig diff v1 v2 -H` で `BillingRules.balanced` が `invariant_fixed`（解消済み）になったことを確認できます。

## 詳しく読む

### 立ち位置・背景

- [なぜ ArchSig か？](WHY_ARCHSIG.jp.md)（[Why ArchSig?](WHY_ARCHSIG.md)） — 静的解析・形式手法・Lean 定理証明との違い、Lean との役割分担、既存ツールとの連携構想

### 利用者マニュアル（日本語）

- [日本語マニュアル 目次](manual/ja/README.md)（[English Manual](manual/en/README.md)）
- [第 1 章: 概要と基本概念](manual/ja/01-overview.md)
- [第 2 章: クイックスタート](manual/ja/02-quickstart.md)
- [第 3 章: 同梱 SKILL ガイド（専門 5 本＋統合＋ヘルプ）](manual/ja/03-bundled-skill.md)
- [第 4 章: 入出力の仕組みと読み方](manual/ja/04-inputs-and-outputs.md)
- [第 5 章: 実践利用ケース集（全 11 シナリオ）](manual/ja/05-use-cases.md)
- [第 6 章: CLI コマンドリファレンス（全 16 コマンド）](manual/ja/06-cli-and-queries.md)
- [第 7 章: トラブルシューティング・制約・用語集](manual/ja/07-troubleshooting.md)

### 同梱 SKILL 群

- [archsig-spec-check](skills/archsig-spec-check/SKILL.md) — 仕様書・PRD・設計規約・コーディングルールの適合チェック
- [archsig-diff-check](skills/archsig-diff-check/SKILL.md) — PR / ローカル差分の適合・影響チェック（既存ワークスペース前提）
- [archsig-test-design](skills/archsig-test-design/SKILL.md) — Law 駆動 QA テスト設計・テスト漏れ診断・PR/TLC リグレッション計画
- [archsig-design-explore](skills/archsig-design-explore/SKILL.md) — 修復案・設計案・将来要求耐性・段階移行の探索
- [archsig-visualize](skills/archsig-visualize/SKILL.md) — Layer 1（コード構造）＋ Layer 2+（幾何）を対話的に HTML 可視化
- [archsig-observe](skills/archsig-observe/SKILL.md) — 統合 SKILL（複合タスク・大規模モデリング・TLA+・全 16 コマンド）
- [archsig-help](skills/archsig-help/SKILL.md) — リファレンス・マニュアルに基づく読み取り専用ガイド
- 共有基盤: `skills/_shared/`（共通リファレンス・アセット検証スクリプト `verify-assets.sh`・UC-1〜UC-10 および負例の統一 DSL アセット。Python・`jq` 不要）

## 互換性について

**v0.6.x** 系列では入出力（I/O）仕様（統一 DSL・CLI コマンド・`archsig.response/1` 出力形式）の互換性を維持します。**v0.7.x** 以降の互換性は保証しません。
