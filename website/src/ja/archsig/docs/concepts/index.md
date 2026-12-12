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

> **このページでわかること**: ArchSig が「語彙・ルール・コード事実」をどう分けて扱うのか、そして 3 つの判定結果（`established` / `refuted` / `undetermined`）の意味がわかります。あわせて、情報源の区別と `archsig.lock` による行番号の鮮度管理の仕組みもつかめます。

ArchSig は「言葉の定義」「守るべきルール」「コードから読んだ事実」を別々のファイルに分けます。役割を混ぜないことで、検証や修正案の計算が何度でも再現でき、実コードの行番号に裏づけられた結果だけを得られます。

## 1. ArchSig が計算すること

単体バイナリとテキスト形式の DSL 入力から、開発現場の 6 つの確認作業を計算できます。

- **設計ルール・業務仕様のチェック（`verify`）**: コードから集めた事実がルールを満たすか判定し、違反があればファイル名・1-based の行範囲・監査用の証拠を返します。
- **全部読まずに段階検証し、次に読む場所を決める（`verify` / `plan-obs`）**: まだ読んでいないコードがあっても推測で埋めません。今わかる範囲を判定したうえで、「次に確認すべき最小の箇所」を示します。
- **ルールを壊さない修正案を探し、設計を比べる（`solve`）**: 変えてはいけない項目（`fix`）と変えてよい範囲（`allow`）を指定すると、条件を満たす修正案・最小の変更範囲・手元の案が通らない理由（`--why-not`）・将来の仕様変更への強さ（`--future-req`）を計算します。
- **静的解析・LLM・仕様書の食い違いを整理する（`triage`）**: 複数の情報源が矛盾するとき、原因になっている最小の組（MUS）を絞り込み、人間が確認すべき優先順位を出します。別サービス間の ID を統合してよいかも判定できます。
- **複数チーム・並行 PR の合流と段階移行を検証する（`compose`）**: チームごとの観測モデルを結合し、並行 PR が衝突せず合流できるか、公開 API を変えない内部リファクタが安全か、無停止の段階移行ルートがあるかを検証します。
- **コード変更後のズレ検知と影響範囲の絞り込み（`lock` / `status` / `diff`）**: 単なる行移動を自動追従し、編集したファイルが影響するルールだけを洗い出して、変更前後の改善や退行を比べます。

## 2. 3 層分離と全体の流れ

ArchSig v0.6.0 では、共通の文法と型システムを持つ **統一 DSL** を、役割の異なる 3 つの層に分けます。

1. **スキーマ層（`*.atoms`）**: 言語に依存しない共通の語彙です。`entity`・フィールド・列挙や代数的 `data` 型・所有関係（`Owned`）・参照（`Ref`）・有向辺（`arrow`）・モデル間の対応（`align`）を定義します。
2. **設計ルール層（`*.law`）**: 7 つの直交プリミティブ（`view`・`expose`・`invariant`・`operation`・`change`・`correspondence`・`migration`）だけを使って、ルールや許容される変更を書きます。
3. **観測データ層（`*.archmap`）**: 実コードから読み取った行番号つきの事実（`subject` / `update` / `remove` / `complete`）、未確認の候補（`candidate`）、複数解釈の分岐（`interpretation`）、入出力ログ（`trace`）を記録します。`.archmap` から `.law` を参照したり、結論フラグを紛れ込ませたりすることは型検査で禁止されます。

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

## 3. 基本用語（6 つだけ）

ArchSig 固有の言葉は、普段の開発用語に置き換えられる次の 6 つだけです。

| 用語 | 普段の言葉でいうと | 役割 |
| --- | --- | --- |
| **ArchSig** | 設計ルール検証 CLI | SHIGURE エンジンを搭載し、統一 IR 上で全 16 コマンドを実行する単体バイナリ CLI |
| **SHIGURE エンジン** | 厳密な制約ソルバ | SHIGURE の Rust 実装。線形・多項式・整数・グラフの制約を厳密に計算する中核 |
| **Atom 定義（`*.atoms`）** | スキーマ（語彙定義） | コードから何をどの型で読み取るかを定める、共通の型・所有関係・対応の定義 |
| **Atom** | 1 件の観測事実 | 1-based の行範囲（`@ "rel/path:L1-L2"`）、事実の区分、取得手段が紐づいた 1 件のデータ |
| **ArchMap（`*.archmap`）** | 観測データのスナップショット | 確定した事実、食い違う候補（`candidate`）、解釈分岐（`interpretation`）、入出力ログ（`trace`）をまとめたファイル |
| **Law（`*.law`）** | 設計ルール | 7 つのプリミティブで書く、守るべき規約・境界・遷移・修正範囲・移行計画 |

## 4. 3 値判定のルール（「読んでいないのに合格」を許さない）

すべての計算コマンドは、次の 3 つのどれかを明確に返します（verified / violated / undetermined 規律）。

| CLI 判定 | 終了コード | ひとことで言うと | 意味 |
| --- | ---: | --- | --- |
| `established` | `0` | 合格・成立（Verified） | 観測モデル上でルールが成立した、または有効な修正案・合流案・移行計画を計算し、モデル上で独立に再検算できた。 |
| `refuted` | `1` | 違反・反証（Violated） | ルール違反（1-based `locations[]` つき）、矛盾する候補の組、解が存在しないこと（検算証拠 `empty_witness` つき）、またはソース鮮度のズレが見つかった。 |
| `undetermined` | `2` | 情報不足・判定不能（Undetermined） | 未観測の項目（`missing`）がある、整合する解釈分岐が 0 件、数値条件つき操作を `--all-words` で検査した、非線形境界や計算上限に達した。 |

`undetermined` はエラーでも手抜きでもありません。ArchSig は読んでいない値を `0`・`false`・`[]`・`none` で勝手に補わず、26 種の厳密な `UndeterminedCode` と `missing_slots[]`・`next_actions[]` を返します。

### 5 つの混同禁止ルール

1. **未観測（`missing`）≠ `0` / `false` / `[]` / `none`**: 確認していない事実は未確認のまま扱い、既定値で穴埋めしません。
2. **複素数や有理数の解がある ≠ `Q` 点・`Z` 点が実在する**: 整数しか取れない項目に分数の修正案をこっそり通さず、宣言された数値型の範囲で厳密に判定します。
3. **候補が複数ある（2 件以上）≠ 解なし（`refuted`）**: 修正案が 1 つに絞れないときは番号つき候補（`h_...#0, #1, ...`）として返し、比較や最適化に使えます。
4. **整合する解釈が 0 件（空ファイバー）≠ すべて成立**: 観測と合う解釈分岐が 1 つもないときは、`empty_interpretation_fiber`（`undetermined`、`proof_scope.vacuously_true_empty_fiber: true`）を返します。
5. **モデル上の検算 ≠ 実コード全体の無条件証明**: `exact_algebraic_model` や `bounded_model_check` はモデル化した制約や有限範囲に対する厳密な検証です。実コードを直したあとは `archsig diff` とテストで確認します。

## 5. 情報源（「由来」）の 3 分離

確度の違う情報が混ざらないように、ArchSig は根拠を 3 つの軸で分けて管理します。

| 軸 | 表し方 | 値と意味 |
| --- | --- | --- |
| **1. ルールの根拠** | なぜその Law があるか | 仕様書・API 契約 / チームの明示的な設計規約 / 実装のふるまい |
| **2. 事実の区分** | `Origin.mode` | `observed`（実装コードから観測した事実）/ `proposed`（未確認の仮説・提案）/ `specification`（仕様書の記述） |
| **3. 取得手段** | `Origin.kind`（`--via`） | `static_analysis`（コンパイラ・Linter・AST）/ `runtime_observation`（実行ログ・TLC ログ）/ `llm_candidate`（AI による読解候補）/ `human_adopted`（人間が確認して採用） |

押さえておくポイント:
- `observed` には、`workspace.root` 配下の **実装コード** を指す 1-based の行アンカー `@ "rel/path:L1-L2"` が必須です（テストデータや一時ログは指定しません）。
- `proposed` と `specification` では、アンカーがない場合に空でない `note "..."` が必須です。
- アンカーは `事実側 > コンテナ側（subject / update / branch） > origin 側` の優先順で決まります。同じ `(mode, kind)` の事実を 1 つの `origin` にまとめつつ、事実ごとに別々の行範囲を付けられます。

## 6. 行番号の鮮度を守る `archsig.lock`

コードを編集すると行番号や中身は変わります。`archsig.lock` は、記録した行アンカーが今の実ファイルと一致しているかを確かめる唯一の基準（SSOT）です。**CLI 専用で管理**（`archsig lock` / `archsig record`）され、スキーマの正規ダイジェスト・実ファイルの SHA-256・0-based の `byte_span start..end`・`excerpt_digest` を保持します。

| 鮮度の状態 | 起きていること | 安全な直し方 |
| --- | --- | --- |
| `fresh` | ロック済みのスキーマと抜粋が実ファイルと完全一致 | 対応不要 |
| `line_shifted` | 中身は同じまま、同じファイル内で行位置だけが一意に移動 | `archsig lock --relocate` で `.archmap` と `archsig.lock` をまとめて追従 |
| `stale_content` | アンカー先の行の中身そのものが変わった | 差分を確認する。意味が変わっていれば `v2 extends v1` を記録し、意味が変わっていないと確認できた箇所だけ `archsig lock --rehash --anchor "rel/path:L1-L2"` を実行 |
| `missing_file` | アンカー先のファイルが移動または削除された | 新しい構成を読み直して別スナップショットに記録 |

通常の `archsig lock` はズレたダイジェストを黙って上書きしません。`--locked` を付けるとロック更新自体を禁止し、鮮度の不一致があれば即座に exit `65` で停止します。

## 7. 単体で動くこと・対象外のこと

- **外部ランタイム不要**: `archsig` 単体バイナリとテキストエディタだけで全機能が使えます（Python・Node.js・Java は不要）。
- **既存の静的解析と組み合わせられる**: 型チェッカや Linter の結果を `--via static_analysis`、AI の読解結果を `--via llm_candidate` として記録し、`archsig triage` で食い違いに優先順位を付けられます。
- **必要なときだけ TLA+（TLC）連携**: 数値条件つきの `operation` は、`archsig tla export` / `tla ingest` で TLC と双方向にやり取りできます。
- **対象外のこと**: アプリケーションのコードや単体テストの自動編集、実行時レイテンシの計測、モデル検算を未モデル化コードの動作証明として扱うこと。
