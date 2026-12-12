---
layout: archsig.njk
lang: ja
navSection: docs
docsLayout: true
title: "基本概念と判断規律 — ArchSig v0.6.0"
heading: "基本概念と判断規律"
eyebrow: "DOCS // CONCEPTS"
description: "ArchSig v0.6.0 の基本概念：三層分離、最小核概念 6 語、3 値判定（成立・反証・判定不能）の規律、由来の 3 分離、archsig.lock 鮮度管理。"
order: 261
llmsLabel: "ArchSig Docs: Concepts & Discipline (JA)"
---

ArchSig は語彙定義・設計ルール・コード観測事実を厳密に三層へ分離することで、すべての検証・修復・統合結果を再現可能かつソース行アンカー付きで計算します。

## 1. ArchSig が計算すること

単一バイナリと統一 DSL の入力から、次の 6 つのエンジニアリング解析を一貫実行します。

- **設計ルール・業務仕様のチェック（`verify`）**: 実装コードから集めた事実がルールを満たすか判定し、違反があれば 1-based のソースコード行範囲と監査証跡を提示します。
- **コード全体を読まない段階検証と確認計画（`verify` / `plan-obs`）**: 未観測の項目があっても推測や既定値で埋めず、現時点で確定できる判定と「次に確認すべき最小の箇所」を算出します。
- **ルールを壊さない修正案の探索と設計比較（`solve`）**: 固定する項目（`fix`）と変更を許す範囲（`allow`）を宣言すると、制約を満たす修正案・最小変更範囲・具体案の却下理由（`--why-not`）・将来要求への耐性（`--future-req`）を計算します。
- **静的解析・LLM・仕様書の食い違い整理（`triage`）**: 複数情報源の矛盾から極小衝突集合（MUS）を抽出し、人間が確認すべき優先順位と別サービス間 ID の別名統合可否を判定します。
- **複数チーム・並行 PR の合流と段階移行（`compose`）**: チーム別の観測モデル統合、並行 PR の競合チェック、公開 API を固定した内部リファクタリングの安全性、無停止の段階移行計画を検証します。
- **コード変更後の鮮度管理と影響範囲の絞り込み（`lock` / `status` / `diff`）**: 純粋な行移動を自動追従し、変更ファイルが影響するルールだけを抽出して、変更前後の改善・退行を比較します。

## 2. 三層分離と処理フロー

ArchSig v0.6.0 は単一の字句・型規則を共有する **統一 DSL** を、役割の異なる 3 層に厳格分離しています。

1. **スキーマ層（`*.atoms`）**: コード実体から独立した共通語彙。`entity`・フィールド・代数的 `data` 型・所有関係（`Owned`）・参照（`Ref`）・有向辺（`arrow`）・モデル間対応（`align`）を宣言します。
2. **設計ルール層（`*.law`）**: 7 つの直交プリミティブ（`view`・`expose`・`invariant`・`operation`・`change`・`correspondence`・`migration`）のみで設計規約と許容変更を宣言します。
3. **観測データ層（`*.archmap`）**: ソース行アンカー付きの確定事実（`subject` / `update` / `remove` / `complete`）、未確認の競合候補（`candidate`）、複数解釈分岐（`interpretation`）、ブラックボックス入出力ログ（`trace`）を記録します。`.archmap` から `.law` への逆参照や結論フラグの注入は構文・型検査で禁止されます。

```text
ユーザー（設計方針・判断関門の承認）
  │
  ▼
AI エージェント ＋ 同梱 SKILLs  ◄── 対象ソースコード / 既存静的解析
  │
  ▼
統一 DSL (.atoms / .law / .archmap / archsig.workspace / archsig.lock)
  │
  ▼
ArchSig CLI: 統一 IR・型検査 ──► SHIGURE エンジン
  │                                  ▲
  ▼                                  │ (tla export / ingest)
archsig.response/1 + evidence.json   ▼
  + 1-based locations[] + next_actions[]  TLA+ / TLC（必要時連携）
```

## 3. 最小核概念（6 語）

ArchSig 固有の語彙は、一般的な開発用語と対応づけた次の 6 語に絞っています。

| 固有語 | 一般的な開発用語 | 役割 |
| --- | --- | --- |
| **ArchSig** | アーキテクチャ検証 CLI | SHIGURE エンジンを搭載し、統一 IR 上で全 16 コマンドを実行する単一バイナリ CLI |
| **SHIGURE エンジン** | 代数・制約ソルバエンジン | SHIGURE の Rust 実装。線形・多項式・整数・グラフ制約を厳密に解く計算核 |
| **Atom 定義（`*.atoms`）** | スキーマ（語彙定義） | コードから何をどの型で観測するかを定める共通型・所有・対応の宣言 |
| **Atom** | 観測事実（ファクト） | 1-based 行範囲アンカー（`@ "rel/path:L1-L2"`）と事実区分・取得手段を伴う 1 件のデータ |
| **ArchMap（`*.archmap`）** | 観測データ（スナップショット） | 確定事実・競合候補 `candidate`・解釈分岐 `interpretation`・`trace` の集約ファイル |
| **Law（`*.law`）** | 設計ルール（制約・許容変更） | 7 プリミティブで記述されるアーキテクチャ仕様 |

## 4. 3 値判定の規律（成立・反証・判定不能）

すべての計算コマンドは、次の 3 値のいずれか（verified / violated / undetermined 規律）を厳密に返します。

| CLI 判定コード | 終了コード | 状態 | 数学的・検証上の意味 |
| --- | ---: | --- | --- |
| `established` | `0` | 成立（Verified） | 対象ルールが成立、または有効な修復案・統合案・移行計画をモデル上の独立再検算付きで構成。 |
| `refuted` | `1` | 反証（Violated） | ルール違反（1-based `locations[]` 付き）、矛盾する候補集合、解なし障害（検算証拠 `empty_witness` 付き）、または鮮度ずれを検出。 |
| `undetermined` | `2` | 判定不能（Undetermined） | 未観測依存（`missing`）、整合する解釈分岐が 0 件の空ファイバー、数値ガード付き操作、非線形境界、または計算上限超過。 |

`undetermined` はエラーや握りつぶしではありません。ArchSig は未観測値を `0`・`false`・`[]`・`none` へ暗黙補完せず、26 種の厳密な `UndeterminedCode` と `missing_slots[]`・`next_actions[]` を返します。

### 5 つの混同禁止ルール

1. **未観測（`missing`）≠ `0` / `false` / `[]` / `none`**: 未確認の事実は未確認のまま保持し、既定値を捏造しません。
2. **複素・代数的候補の存在 ≠ `Q` 点 / `Z` 点の実在**: 整数フィールドに対して分数解で誤魔化さず、指定ドメイン上の存在を厳密に判定します。
3. **複数解あり（2 件以上の候補）≠ 解なし（`refuted`）**: 解が一意でない場合はインデックス付き候補（`h_...#0, #1, ...`）として返し、選択・最適化に回します。
4. **空ファイバー（整合分岐 0 件）≠ 全解釈成立**: 観測と一致する解釈分岐が 0 件のときは `empty_interpretation_fiber`（`undetermined`、`proof_scope.vacuously_true_empty_fiber: true`）を返します。
5. **モデル上の検算 ≠ 実コード動作の無条件証明**: `exact_algebraic_model` や `bounded_model_check` はモデル化した制約または有限範囲上の厳密検証であり、実コード変更後は `archsig diff` とテストで確認します。

## 5. 「由来」の 3 分離ルール

信頼性の異なる情報源が混線しないよう、観測とルールの根拠を 3 軸に分離しています。

| 分類軸 | 標準表現 | 値（現行識別子）と意味 |
| --- | --- | --- |
| **1. ルールの根拠区分** | ルールの根拠 | その Law が仕様書・API 契約 / 明示された設計規約 / 実装のふるまいのどれに基づくか |
| **2. 事実のステータス** | 事実の区分（`Origin.mode`） | `observed`（実装コードから観測した事実）/ `proposed`（未検証の提案・仮説）/ `specification`（仕様書側の記述） |
| **3. 事実の取得手段** | 取得手段（`Origin.kind` / `--via`） | `static_analysis`（静的解析）/ `runtime_observation`（実行観測・TLC ログ）/ `llm_candidate`（LLM 読解候補）/ `human_adopted`（人間が採用確定） |

主な規約:
- `observed` 区分は `workspace.root` 配下の **実装コード** を指す 1-based 行アンカー `@ "rel/path:L1-L2"` が必須です（テストコードや一時ログを混ぜません）。
- `proposed` / `specification` 区分はアンカーが無い場合に非空の `note "..."` が必須です。
- アンカーは `事実側 > コンテナ側（subject / update / branch） > origin 側` の優先順で解決されるため、同一 `(mode, kind)` の事実を 1 つの `origin` にまとめつつ事実単位で別々の行範囲を付与できます。

## 6. `archsig.lock` によるソース鮮度管理（SSOT）

ソースコードアンカーの鮮度は、**CLI 専用管理ファイルである `archsig.lock`**（`archsig lock` / `archsig record`）で一元管理します。スキーマ正規ダイジェスト・実ファイル SHA-256・0-based `byte_span start..end`・`excerpt_digest` を保持します。

| 鮮度状態 | 意味 | 安全な回復手順 |
| --- | --- | --- |
| `fresh` | ロック済みスキーマと抜粋が実ファイルと完全一致 | 対応不要 |
| `line_shifted` | 同一ファイル内で抜粋内容が一致したまま行位置だけが一意に移動 | `archsig lock --relocate` で `.archmap` と `archsig.lock` を原子追従 |
| `stale_content` | アンカー行の実ファイル内容が変化 | 対象行を確認し、意味変化があれば `v2 extends v1` を記録。意味不変を確認できた箇所のみ `archsig lock --rehash --anchor "rel/path:L1-L2"` |
| `missing_file` | アンカー先のファイルが存在しない | 移動・削除後の構成を新しいスナップショットへ再観測 |

通常の `archsig lock` は陳腐化したダイジェストを無断上書きしません。`--locked` を付けるとロック更新を一切禁止し、鮮度不一致で即座に exit `65` を返します。

## 7. 単体完結と対象範囲

- **単体完結**: `archsig` 単一バイナリとテキストエディタだけで全機能が動作します（Python・Node.js・Java 不要）。
- **既存静的解析との協調**: 型チェッカや Linter の結果を `--via static_analysis` で取り込み、LLM 読解（`--via llm_candidate`）との競合を `archsig triage` で優先順位付けできます。
- **任意・着脱可能な TLA+（TLC）連携**: 数値条件付きの `operation` は `archsig tla export` / `tla ingest` で TLC と双方向連携できます。
- **扱わないこと**: アプリケーションのソースコードや単体テストの自動書き換え、実行時レイテンシのプロファイリング、モデル検算を未モデル化コードの実行証明として流用すること。
