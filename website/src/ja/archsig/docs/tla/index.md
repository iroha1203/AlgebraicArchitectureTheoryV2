---
layout: archsig.njk
lang: ja
navSection: docs
docsLayout: true
title: "TLA+ 双方向連携 — ArchSig v0.6.0"
heading: "TLA+（TLC）双方向連携"
eyebrow: "DOCS // TLA+ BRIDGE"
description: "ArchSig 統一 DSL と TLA+ / TLC の双方向連携仕様：archsig tla export、archsig.tla-mapping/1、archsig tla ingest、対応関係の 5 区分、有界モデル検査の規律。"
order: 264
llmsLabel: "ArchSig Docs: TLA+ Bridge (JA)"
---

ArchSig は、`archsig tla export` と `archsig tla ingest` を通じて **TLA+（TLC モデル検査器）** とプログラミング言語非依存に双方向連携できます。ArchSig 単体利用（ルール検査・修復案探索・影響分析・競合トリアージ）は Java や TLC を一切要求せず、`tla export` / `tla ingest` 自体も純粋 Rust で実装されています。

## 1. 位置づけと 4 つの不変条件

1. **任意・着脱可能な後段レイヤ**: 基本検証・修復・統合・鮮度管理は TLA+ や Java なしで完結します。
2. **統一 DSL 入力・言語非依存**: 対象は統一 DSL（`*.atoms` / `*.law` / `*.archmap` / `archsig.workspace` / `archsig.lock`）と `.tla` / `.cfg` / `tla-mapping.json` / TLC ログのみであり、実装言語に依存しません。
3. **有限モデル範囲と一般証明の厳格分離**: 整数境界（`--bound` / `--param`）を課した TLC 通過結果（`finite_model_bounded`）は指定した有限空間での無反例確認（`proof_scope.bounded = true`）であり、無条件の全称証明へ昇格させません。
4. **未対応構文・前提不足の fail-closed**: 未観測フィールド、境界未指定・重複矛盾・未使用キー、非対応型・構文、不完全な TLC ログは既定値補完を行わず、`archsig.response/1` と終了コード（`64` / `65` / `69`）で明示停止します。

## 2. 自動ハンドオフの検知

`archsig verify --all-words` を実行すると、統一 IR コンパイラが遷移系を自動分類します。

- **無ガード多項式操作**および**有限制御ガード操作**（`Bool`・引数なし有限 `data` enum・`Option`・タプルのみで閉じたガード）は、TLC を使わず ArchSig 単体で直接決定します。
- **数値変数や無限型に依存する `when` ガード付き `operation`**（例: `d >= 1`, `x > 0`）は、`undetermined`（exit `2`、コード `guarded_operation_requires_model_check`）と `next_actions[]` 内の実行可能な `archsig tla export` コマンドを返します。

## 3. TLA+ 仕様の自動導出（`archsig tla export`）

```sh
archsig tla export \
  [--workspace FILE] [--root DIR] [--schema PATH ...] [--law PATH ...] [--map PATH ...] \
  --law-module MODULE \
  { [--snapshot SNAPSHOT_ID] [--subject SUBJECT_ID] | --on HANDLE#INDEX } \
  [--module TLA_MODULE_NAME] \
  [--bound FIELD=MIN..MAX ...] [--param OPERATION.PARAM=MIN..MAX ...] \
  [--check-deadlock true|false | --no-check-deadlock] \
  --out OUTPUT_DIR [--create-parents] [--overwrite] [--no-fsync]
```

- グローバルフラグ `--law PATH`（`.law` ファイル指定）と区別するため、対象 Law モジュール名は `--law-module MODULE` で指定します。
- `--on <handle>#<index>` を指定すると、`archsig solve` が生成した修復候補の状態を初期述語 `Init` として直接 TLA+ へ導出できます。
- デッドロック検査は既定で有効（`CHECK_DEADLOCK TRUE`）です。無効化するには `--no-check-deadlock` または `--check-deadlock false` を指定します（併用時は exit `64`）。

### 構造対応表（統一 DSL -> TLA+）

| ArchSig 要素（統一 DSL） | TLA+ 出力（`.tla` / `.cfg`） | 対応関係と条件 |
| --- | --- | --- |
| 対象 `entity` のスカラ・有限直和 field（`Z`, `Bool`, 引数なし有限 `data` enum） | `VARIABLES`、`TypeOK` の型・有限境界制約 | `Z` は明示 `--bound FIELD=MIN..MAX` が必須（初期値範囲外・重複矛盾・未使用または `Bool`/`data` への指定は exit `65`）。`Bool` は `BOOLEAN`、引数なし有限 `data` enum は文字列集合 `{"Pending", "Paid"}`（`bounded_variable_count` 非加算）。その他の型は exit `69`。予約語や `vars`/`Spec`/`TypeOK`/`Init`/`Next`/モジュール名との衝突は自動退避。 |
| 対象 `snapshot`/`subject`（または `--on <handle>#<idx>`）の既知値 | `Init` 述語の等式連言 | 全対象 field が観測済み（`Known`）であること。未観測（`missing`）は既定値補完せず exit `65`。 |
| `--law-module` 内の `operation` 宣言 | `Action_<name>` と `Next == \/ Action_...` | `when` ガードは実行前提、`x.f' = e;` は `f' = e`、未記載変数は `UNCHANGED <<...>>`。非エンティティ `Z` 引数は `--param OPERATION.PARAM=MIN..MAX` 必須。対象 `operation` が 0 件なら exit `65`。 |
| `invariant required` 宣言 | `Inv_<name>`（`.cfg` の `INVARIANT` へ登録） | 対象 `entity` を単一引数に取る宣言に対応（`when g { body }` は `(g => body)`）。`TypeOK` も自動登録し、境界逸脱は設計ルール反証ではなく `bound_exceeded` として分離。 |
| `invariant optional` 宣言 | `.cfg` 検査対象外・`excluded_optional_invariants` へ明記 | 検査対象外であることを `tla-mapping.json` に記録。 |

### 対応式サブセットと原子的公開

- **対応式**: `Bool` / `Z` / 引数なし `data` コンストラクタ、`(expr : Z|Bool|DataEnum)`、直接フィールド参照 `x.field`、`operation` パラメータ、非再帰 `view` の静的展開、単項 `not`/`-`、二項 `implies`/`or`/`and`/`==`/`!=`/`<`/`<=`/`>`/`>=`/`+`/`-`/`*`、`if c then t else e`、括弧。
- **明示拒否（exit `69`）**: `forall`/`exists`、`match`、`let`、再帰 `view` 呼出し、`in`、`rem`、`owned`、引数付き `data`、および `Tuple`/`List`/`Set`/`Option`/`Map`/`Ref`/`Owned`/`Q`/`Fp`/`Text`。
- **原子的公開と symlink 保護**: `.tla`・`.cfg`・`tla-mapping.json` は一時ディレクトリへ書き出して `fsync`（`--no-fsync` 未指定時）した後に原子公開します。既存 `--out` への `--overwrite` なし指定や symlink 上書きは exit `64` で拒否します。

### 対応表フォーマット（`archsig.tla-mapping/1`）

`tla-mapping.json`（`format: "archsig.tla-mapping/1"`, `semantics: "archsig/0.6.0"`）は、`module`, `law_module`, `snapshot`, `subject`, `source_handle?`, `entity`, `source_origin_mode`, `correspondence_kind`（`"finite_model_bounded"` または `"exact_finite_domain"`）, `bounded_variable_count`, `check_deadlock`, `digests`（`law_model_digest`, `archmap_model_digest`, `tla_bytes_digest`, `cfg_bytes_digest`）, `variables[]`, `actions[]`, `invariants[]`, `excluded_optional_invariants[]`, `assumptions[]` を記録します。

## 4. TLC 実行ログの還流（`archsig tla ingest`）

```sh
archsig tla ingest \
  --mapping OUTPUT_DIR/tla-mapping.json \
  --tlc-log OUTPUT_DIR/tlc.log \
  --map TARGET_MAP.archmap \
  [--root ROOT_DIR] --snapshot NEW_SNAP_ID \
  [--record-entity TypeRef [--record-subject SUBJ_ID]] \
  [--create-parents] [--overwrite] [--no-fsync]
```

`tla ingest` は排他ロック（`.archsig/write.lock`）の下で、`TARGET_MAP.archmap` へ差分スナップショット `snapshot <NEW_SNAP_ID> extends <source_snapshot> by <tlc_origin> { ... }` を `archsig fmt` 正規書式で原子追記します。

### 還流時の由来規律

- **実装コード観測（`observed`）へ付け替えない**: 元 snapshot の `source_origin_mode` が `"specification"` なら `Origin.mode = "specification"`、それ以外（`"proposed"` または `"observed"`）なら `Origin.mode = "proposed"` を付与します（`proposed` スナップショットが `observed` を `extends` することは仕様上許可されます）。
- **取得手段**: 常に `Origin.kind = "runtime_observation"` を付与します。`workspace.root` 配下のファイルは `@ "path:L1-L2"` アンカーと `archsig.lock` へ登録し、ワークスペース定義ディレクトリ配下の成果物は無効アンカーを書かず `note` へ記録します。

### 対応関係の 5 区分

| `correspondence_kind` | TLC 判定 | 意味 |
| --- | --- | --- |
| `counterexample_refutation` | `counterexample_found` | 対応表に登録された `Inv_<name>` の違反（通常遷移・初期状態）。最終状態の原始値を `<subject>_ce` へ還流し、`archsig verify` で独立再反証できる。 |
| `deadlock_counterexample` | `deadlock_found` | `Error: Deadlock reached.` どの `operation` ガードも成立しない到達状態の反例として、単一状態の不変条件違反と区別。 |
| `bound_exceeded` | `bound_exceeded` | `Error: Invariant TypeOK is violated.` 設計ルールの反証ではなく、`--bound` が状態遷移に対して狭すぎることを示す。 |
| `finite_model_bounded` | `bounded_pass` | `bounded_variable_count > 0` で `0 states left on queue`・エラーなし完了。`proof_scope.bounded = true` を設定（一般証明ではない）。 |
| `exact_finite_domain` | `exact_finite_pass` | `bounded_variable_count == 0`（全変数・引数が `Bool` 等の本来有限域のみ）でエラーなし完了。 |

### 結論注入を避けた還流データ（`--record-entity`）

1. **トレース最終状態の原始値還流**: `counterexample_found` / `deadlock_found` / `bound_exceeded` 時、最終状態の各 TLA+ 変数値を `tla-mapping.json` で元の `entity` フィールドへ逆写像し `<subject>_ce` に記録します。`counterexample_found` では元の Law を `archsig verify --snapshot <NEW_SNAP_ID>` で再評価することで、ArchSig 自身が原始値から `refuted` を独立導出します。
2. **生の TLC 観測値 7 項目（`--record-entity`）**: 結論ラベルや定数フラグは `.archmap` へ注入せず、`states_generated: Z`, `distinct_states: Z`, `depth: Z`, `counterexample_length: Z`, `deadlock_found: Bool`, `type_ok_violated: Bool`, `bounded_variable_count: Z` の 7 項目だけを記録します。Law 側で有界通過と無界網羅（`bounded_variable_count == 0`）を判定することで、有限通過が無界証明へ誤昇格しないことを保証します。
3. **不完全・不整合ログの fail-closed**: モジュール名不一致、未登録不変条件違反、連結ログ、通過時の `states left on queue != 0`、空の `State` ブロック、`bounded_variable_count` 矛盾、`<subject>_ce` 衝突は exit `65`（`invalid`）で拒否します。未対応の `tla-mapping.json` `format`/`semantics` は exit `69`（`unsupported`）で拒否します。

## 5. エンドツーエンド往復例

```sh
# 1. 整数境界を明示して TLA+ 仕様を自動導出
archsig tla export --law-module SafeRules --snapshot v0 \
  --bound bal=0..12 --param inc.d=1..4 \
  --out .archsig/tla/v0 --create-parents --overwrite

# 2. 生成されたモジュールを TLC で実行し、出力を tlc.log へ保存
#    (例: java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC -config SafeRules.cfg SafeRules.tla > tlc.log)

# 3. TLC ログを ArchMap へ還流し、ArchSig で再検証
archsig tla ingest \
  --mapping .archsig/tla/v0/tla-mapping.json \
  --tlc-log .archsig/tla/v0/tlc.log \
  --map maps/claim.archmap --snapshot tla_v0 \
  --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_v0

archsig verify --snapshot tla_v0 -H
```
