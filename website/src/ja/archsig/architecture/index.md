---
layout: archsig.njk
lang: ja
navSection: architecture
docsLayout: true
title: "アーキテクチャ — Unified DSL と SHIGURE エンジン | ArchSig v0.6.0"
heading: "ArchSig アーキテクチャ：Unified DSL と SHIGURE エンジン"
eyebrow: "PRODUCT // ARCHITECTURE"
description: "ArchSig v0.6.0 の内部設計：観測と計算の三層分離、Unified DSL（.atoms / .law 7プリミティブ / .archmap）、Rust 製 SHIGURE エンジン、archsig.lock SSOT、undetermined 規律。"
order: 252
llmsLabel: "ArchSig Architecture: DSL & Engine (JA)"
---

ArchSig v0.6.0 は、**観測（Observation）**・**Unified DSL**・**Rust 製 SHIGURE エンジン** の明確な三層分離の上に設計されています。言語固有のコード読解を計算核から切り離し、すべての入力を単一の数学的表現へコンパイルすることで、言語非依存性・決定論的再現性・実コードとの同期を両立します。

## 1. 三層アーキテクチャ

ArchSig は単体で完結する計算核として動作しつつ、前段の観測ツールと後段の専門検証ツールを結ぶ着脱可能なハブとしても機能します。

```text
┌─────────────────────────────────────────────────────────────────────────┐
│ 第 1 層: 観測・取り込みレイヤ（言語固有・着脱可能）                      │
│  · 静的解析・コンパイラ・LSP・OpenAPI/SQL         ──▶ static_analysis   │
│  · AI エージェントによる意味読解（同梱 SKILL 6 本）──▶ llm_candidate     │
│  · 人間が確定した仕様・設計規約                   ──▶ human_adopted     │
└───────────────────────────────────┬─────────────────────────────────────┘
                                    │ 1 始まり行範囲アンカー (@ "path:L1-L2")
                                    ▼
┌─────────────────────────────────────────────────────────────────────────┐
│ 第 2 層: Unified DSL と SSOT ロック（厳格・言語非依存）                  │
│  · archsig.workspace  : ワークスペース構成・既定スナップショット・上限   │
│  · schemas/*.atoms    : Schema（対象・厳密型・所有関係・アラインメント） │
│  · laws/*.law         : Law（7 つの直交するアーキテクチャプリミティブ）  │
│  · maps/*.archmap     : Observation（事実・候補・別名・トレース・差分）  │
│  · archsig.lock       : [CLI 自動管理] SHA-256・UTF-8 byte span・digest  │
└───────────────────────────────────┬─────────────────────────────────────┘
                                    │ Parser · Type Checker · Lock Resolver
                                    ▼
┌─────────────────────────────────────────────────────────────────────────┐
│ 第 3 層: Rust 製 SHIGURE エンジン & 統一 CLI（archsig.response/1）       │
│  · 統一アーキテクチャ IR ＋ SHIGURE 向け自動問題コンパイラ               │
│  · 厳密計算バックエンド（強 Kleene/MUS・Q/Fp RREF・SNF/CRT・Hodge・      │
│    Gröbner/syzygy/Artin/Chevalley・木分解 DP・Hankel 最小実現）          │
│  · 型付きハンドル連鎖（h_...#0）・監査証跡（.archsig/evidence/）         │
│  · 任意の後段ハブ: TLA+ / TLC 双方向連携（archsig tla）                  │
└─────────────────────────────────────────────────────────────────────────┘
```

### なぜ観測と計算を分離するのか

- **設計上、言語やフレームワークに依存しない**: Rust バイナリ本体は言語固有のパーサを内蔵しません。TypeScript・Python・Go・Rust・SQL・OpenAPI が混在するリポジトリでも、同じ Schema と Law で一貫して計算できます。
- **結論注入を文法・型レベルで禁止**: 観測ファイルには原始事実・値・参照だけを記録し、違反フラグやソルバ用行列などの結論データは入力段階で拒否します。すべての判定は SHIGURE エンジンが Law と Atom から導出します。
- **監査可能な来歴分離**: 機械確定した事実（`static_analysis`）と意味読解の候補（`llm_candidate`）を黙って上書きせず併存させ、`archsig triage` で優先順位付きの競合解消を行えます。

## 2. Unified DSL（`.atoms` / `.law` / `.archmap`）

ArchSig v0.6.0 では、人間と AI エージェントが扱う入力から汎用データ書式（JSON / YAML / TOML）を排し、`archsig fmt` で正規化される単一系統の UTF-8 DSL に統一しています。機械処理用の出力のみ、決定論的な正規 JSON（`archsig.response/1`）を用います。

| ファイル / 拡張子 | 役割 | 記述者 | 含めてよいもの | 含めてはならないもの |
| --- | --- | --- | --- | --- |
| `archsig.workspace` | ワークスペース定義 | 人間 / AI（`init`） | リポジトリ root、入力パス、既定スナップショット、計算上限 | 観測値、SHA-256、計算結果 |
| `*.atoms` | Schema（語彙と型） | 人間 / AI | Entity・Arrow・代数的 `data`・厳密型・所有関係 | 観測値、判定語、digest 手書き |
| `*.law` | Law（設計ルール） | 人間 / AI | 7 つの Law プリミティブ（`view` 〜 `migration`） | 特定スナップショット値、結論フラグ、行列 |
| `*.archmap` | Observation（観測） | AI（`record`）/ 人間 | 来歴つき原始事実、競合候補、別名、トレース、行アンカー | 判定語、cover、SHA-256、byte offset |
| `archsig.lock` | SSOT・鮮度ロック | **CLI 自動生成のみ** | 語彙 canonical digest、ファイル SHA-256、UTF-8 byte span | 手編集 |
| `.archsig/` | 実行ストア | **CLI 自動管理** | 型付きハンドル（`h_...`）、`evidence.json`、キャッシュ、ロック | 一次入力 |

### 厳密な型システム（浮動小数点の排除）

Schema DSL（`*.atoms`）は、暗黙の近似を許さない厳密型を備えます。

- **厳密スカラー型**: 整数 `Z`、厳密有理数 `Q`（`3/2`, `-5/4`）、素数有限体 `Fp(p)`、`Bool`、`Text`、`Unit`。`Z`・`Q`・`Fp(p)` の暗黙混在は型エラーで拒否されます。
- **構造型**: 代数的データ型 `data`、`Ref<E>`、`Owned<E, owner>`、有向関係 `arrow`、タプル、`List<T>`、`Set<T>`、`Option<T>`、有限キー `Map<K, V>`、純粋関数 `Fn<(Args) -> Ret>`。

### 7 つの直交 Law プリミティブ（`*.law`）

請求金額の算術不変条件からレイヤードアーキテクチャ規約、複数 PR 合流、段階移行まで、あらゆる設計性質を **7 つのプリミティブ** で記述します。

| プリミティブ | 役割 | 主な対応コマンド |
| --- | --- | --- |
| `view` | Atom 上の純粋な補助関数・導出量 | 全ルールで再利用 |
| `expose` | 公開 API 境界、公開読み取り項目、観測コスト | `verify`, `plan-obs`, `compose` |
| `invariant` | 状態上で守るべき必須規則（`invariant required`）や推奨規則 | `verify`, `solve`, `diff` |
| `operation` | `when` ガード付きの状態遷移・振る舞い更新 | `verify`, `tla export`, `solve` |
| `change` | 許容変更の宣言（`fix`・`allow ... [cost C]`・`goal`・`invertible`） | `solve`, `compose --merge` |
| `correspondence` | モジュール・サービス間の対応関係と保存条件 | `compose --assemble`, `verify` |
| `migration` | 段階移行計画（`phase`・`step`・`bridge`・`max_steps`） | `compose --migrate` |

```archsig
// schemas/layered.atoms
schema Layered version 1 {
  data Layer "architectural tier" {
    Api "HTTP handler tier";
    App "use-case orchestration tier";
    Domain "core domain rules";
    Infra "persistence and I/O";
  }

  entity System "bounded system" {
    version: Z "schema revision";
  }

  entity Module owned by sys: System "owned module" {
    layer: Layer "assigned architectural layer";
  }

  arrow Dependency owned by sys: System "module dependency edge" {
    from: Module;
    to: Module;
  }
}

// laws/layered.law
law ArchitectureRules using Layered {
  view layer_rank(l: Layer): Z = match l {
    Layer.Api => 0; Layer.App => 1; Layer.Domain => 2; Layer.Infra => 3;
  };

  invariant required no_domain_to_infra(s: System) {
    forall d in owned<Dependency>(s).
      layer_rank(d.from.layer) <= layer_rank(d.to.layer)
      and not (d.from.layer == Layer.Domain and d.to.layer == Layer.Infra)
  }

  change reroute(s: System, d: Owned<Dependency, s>, target: Owned<Module, s>) {
    fix d.from;
    allow d.to = target cost 1;
    goal not (d.from.layer == Layer.Domain and d.to'.layer == Layer.Infra);
  }
}
```

## 3. Rust 製 SHIGURE エンジンと自動コンパイル

ArchSig は `.atoms`・`.law`・`.archmap` から **統一アーキテクチャ IR** を構成します。問題コンパイラが問題の型・係数域・ガード有無・変更本数を検査し、適用条件を確認したうえで単体 Rust バイナリ内部の最適な計算バックエンドを自動選択します。

- **有限関係・3 値論理**: 部分観測上の強 Kleene 評価と、競合トリアージ用の極小不整合集合（MUS）。
- **厳密線形・整数代数**: `Q` / `Fp` RREF、整数スミス標準形（SNF）、素数冪 CRT 障害、離散 Hodge–Laplacian 調和下界。
- **多項式・代数幾何**: 多変数多項式、Gröbner 基底、Rabinowitsch 反証、syzygy 加群、Artin 商、Chevalley 構成可能像、安全状態スキーム。
- **グラフ・系列・外部連携**: 依存経路探索、自動木分解 DP、Hankel 最小線形実現、並行状態遷移向けの TLA+（TLC）双方向連携。

利用者や AI エージェントは内部ソルバ名を選ぶ必要がなく、目的別に整理された **全 16 コマンド** を呼び出すだけです。

| 区分 | コマンド |
| --- | --- |
| **準備・保守（5）** | `init`, `fmt`, `lock`, `record`, `status` |
| **計算・検証（6）** | `verify`, `solve`, `compose`, `triage`, `plan-obs`, `diff` |
| **照会・連携（3）** | `show`, `explain`, `tla`（`export` / `ingest`） |
| **情報表示（2）** | `version`, `help` |

すべてのコマンドは同一の 1 行 JSON 封筒（`format: "archsig.response/1"`, `semantics: "archsig/0.6.0"`）を返し、型付きハンドル（`h_sol_...`, `h_ver_...`）を発行します。これにより `archsig verify --on <handle>#0` や `archsig compose --merge`、`archsig plan-obs --from <handle>` を LLM の文章解釈に頼らず安全に連鎖できます。

## 4. ソースコード SSOT と `archsig.lock`

独立した形式モデルで起きがちな「実装とモデルの乖離」を防ぐため、ArchSig は **実ソースコードを唯一の真実源（SSOT）** として扱います。

- **人間が読める行アンカー**: 入力ファイルには `@ "src/billing.ts:1-4"` のように 1 始まり行範囲だけを記述し、SHA-256 や UTF-8 バイト位置の手計算を不要にしています。
- **CLI 自動管理の `archsig.lock`**: `archsig record` や `archsig lock` が語彙の canonical digest、実ファイルの SHA-256、解決済み UTF-8 バイト範囲と抜粋ハッシュを `archsig.lock` に固定します。
- **テストコードの除外**: 実装コードの観測事実だけを `observed` として記録し、テストコードのノイズ混入を防ぎます。
- **4 段階の鮮度回復規律**:
  1. コード変更後に `archsig status --freshness` と `archsig diff --impact --changed ...` で影響範囲を特定する。
  2. 純粋な行ずれ（`line_shifted`）は `archsig lock --relocate` で自動追従する。
  3. 内容変化（`stale_content`）は対象行を個別に確認し、意味・値が変わっていれば差分スナップショット（`v2 --extends v1`）を記録、意味不変を確認したアンカーだけ `archsig lock --rehash --anchor "rel/path:L1-L2"` で更新する。
  4. 更新後スナップショットを検証し、`archsig diff v1 v2` で変化を確認する。

## 5. 3 値判定と `undetermined` 規律

ArchSig は **「未観測（`missing`）」と「問題なし（`0` / 成立）」を決して混同しない** 3 値判定を徹底します。

| 判定（Verdict） | 終了コード | 意味 | 次のアクション |
| --- | --- | --- | --- |
| **`established`** | `0` | 必要な Atom がすべて観測され、選択した Law の成立または実行可能な修復候補が監査証跡つきで確定。 | `proof_scope` を確認し、ハンドル連鎖（`verify --on`, `diff`）へ進む。 |
| **`refuted`** | `1` | 1 始まりのソース行範囲つきで、Law 違反・競合・不成立条件が具体的に確定。 | `show --evidence` / `explain` で根拠を確認し、`solve` で修復案を探索する。 |
| **`undetermined`** | `2` | 必要な観測が不足している、全称領域が未閉鎖、または計算の適用範囲・上限を超過。 | `plan-obs` で次に読むべき最小スロットを取得するか、`HumanGate` で条件を見直す。 |

入力・実行系のステータスには個別の終了コード（`64` 構文用法、`65` 入力不正、`69` 未対応、`70` 内部エラー、`124`/`130`/`143` 中断）を割り当てます。さらに各レスポンスに `proof_scope`（`exact_algebraic_model` / `bounded_model_check` 等）を明記し、**モデル上の厳密計算**・**実コード観測の忠実性**・**Lean の定理証明** を明確に区別します。

## 次に読むページ

- [クイックスタート（最初の15分）](../quickstart/) — billing デモを端から端まで実行する
- [同梱 SKILL 6本](../skills/) — AI エージェントと `archsig-visualize` で三層ワークフローを回す
- [Unified DSL と入出力仕様](../docs/dsl/) — 厳密な構文と `archsig.response/1` スキーマ
- [CLI 16コマンドリファレンス](../docs/cli/) — フラグ・終了コード・`UndeterminedCode` 回復手順
