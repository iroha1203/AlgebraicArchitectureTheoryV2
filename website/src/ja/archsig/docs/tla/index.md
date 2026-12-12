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

> **このページでわかること**: 数値条件つきの状態遷移を ArchSig から TLA+（TLC）へ自動出力し、実行結果を `.archmap` へ取り戻す手順がわかります。有限範囲での検査結果（`proof_scope.bounded = true`）を、無条件の証明と混同しない仕組みも確認できます。

ArchSig は、`archsig tla export` と `archsig tla ingest` を使って **TLA+（TLC モデル検査器）** と双方向に連携できます。普段の検証・修復案探索・影響分析・競合整理には Java も TLC も不要で、`tla export` / `tla ingest` 自体も純粋な Rust で動きます。

## 1. 連携の 4 つの約束ごと

1. **必要なときだけ使う任意機能**: 通常のルール検証や修復案計算は TLA+・Java なしで完結します。
2. **統一 DSL ベースで言語非依存**: 扱うのは統一 DSL（`*.atoms` / `*.law` / `*.archmap` / `archsig.workspace` / `archsig.lock`）と `.tla` / `.cfg` / `tla-mapping.json` / TLC ログだけです。実コードの言語を問いません。
3. **有限範囲の通過と一般証明を混同しない**: 整数範囲（`--bound` / `--param`）を絞って TLC を通した結果は `finite_model_bounded`（`proof_scope.bounded = true`）として記録され、無条件の全称証明にすり替えません。
4. **不足や不整合は安全停止（fail-closed）**: 未観測フィールド、範囲の未指定・重複矛盾・未使用キー、非対応の構文、不完全な TLC ログは勝手に補完せず、`archsig.response/1` と終了コード（`64` / `65` / `69`）で明示的に止めます。

## 2. モデル検査が必要な箇所の自動検知

`archsig verify --all-words` を実行すると、統一 IR コンパイラが遷移の種類を自動で振り分けます。

- **無ガードの多項式操作**や**有限制御ガード操作**（`Bool`・引数なし有限 `data` enum・`Option`・タプルだけで書かれた条件）は、TLC を使わず ArchSig 単体で判定します。
- **数値変数や無限型に依存する `when` ガード付き `operation`**（例: `d >= 1`, `x > 0`）は、`undetermined`（exit `2`、コード `guarded_operation_requires_model_check`）を返し、`next_actions[]` にそのまま実行できる `archsig tla export` コマンドを提示します。

## 3. TLA+ 仕様の自動生成（`archsig tla export`）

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

- 対象の Law モジュール名は `--law-module MODULE` で指定します（ファイル指定のグローバルフラグ `--law PATH` とは別です）。
- `--on <handle>#<index>` を付けると、`archsig solve` で見つけた修正候補の状態をそのまま初期状態 `Init` として TLA+ に書き出せます。
- デッドロック検査は既定でオン（`CHECK_DEADLOCK TRUE`）です。切る場合は `--no-check-deadlock` または `--check-deadlock false` を指定します（矛盾する組み合わせは exit `64`）。

### 統一 DSL と TLA+ の対応表

| ArchSig の要素（統一 DSL） | TLA+ 出力（`.tla` / `.cfg`） | ルールと条件 |
| --- | --- | --- |
| 対象 `entity` のスカラ・有限直和フィールド（`Z`, `Bool`, 引数なし有限 `data` enum） | `VARIABLES`、`TypeOK` の型・範囲制約 | `Z` には `--bound FIELD=MIN..MAX` が必須（初期値が範囲外・重複矛盾・未使用、または `Bool`/`data` への指定は exit `65`）。`Bool` は `BOOLEAN`、引数なし有限 `data` enum は文字列集合 `{"Pending", "Paid"}`（`bounded_variable_count` には数えない）。その他の型は exit `69`。TLA+ 予約語や `vars`/`Spec`/`TypeOK`/`Init`/`Next`/モジュール名との衝突は自動で退避。 |
| 対象 `snapshot`/`subject`（または `--on <handle>#<idx>`）の既知値 | `Init` の初期条件 | 対象フィールドがすべて観測済み（`Known`）であること。`missing` が 1 つでもあれば補完せず exit `65`。 |
| `--law-module` 内の `operation` 宣言 | `Action_<name>` と `Next == \/ Action_...` | `when` ガードは実行条件、`x.f' = e;` は `f' = e`、触らない変数は `UNCHANGED <<...>>`。非エンティティの `Z` 引数には `--param OPERATION.PARAM=MIN..MAX` が必須。対象 `operation` が 0 件なら exit `65`。 |
| `invariant required` 宣言 | `Inv_<name>`（`.cfg` の `INVARIANT` に登録） | 対象 `entity` を単一引数に取る宣言に対応（`when g { body }` は `(g => body)`）。`TypeOK` も自動登録されるため、範囲外への遷移はルール違反ではなく `bound_exceeded` として区別される。 |
| `invariant optional` 宣言 | `.cfg` からは除外し `excluded_optional_invariants` に明記 | 検査対象外であることを `tla-mapping.json` に記録。 |

### 変換できる式と安全なファイル出力

- **対応している式**: `Bool` / `Z` / 引数なし `data` コンストラクタ、型注釈 `(expr : Z|Bool|DataEnum)`、`x.field`、`operation` パラメータ、非再帰 `view` の展開、単項 `not`/`-`、二項 `implies`/`or`/`and`/`==`/`!=`/`<`/`<=`/`>`/`>=`/`+`/`-`/`*`、`if c then t else e`、括弧。
- **非対応として停止（exit `69`）**: `forall`/`exists`、`match`、`let`、再帰 `view` 呼出し、`in`、`rem`、`owned`、引数付き `data`、および `Tuple`/`List`/`Set`/`Option`/`Map`/`Ref`/`Owned`/`Q`/`Fp`/`Text`。
- **原子的出力と symlink 保護**: `.tla`・`.cfg`・`tla-mapping.json` は一時ディレクトリに書き出して `fsync`（`--no-fsync` 未指定時）してから一気に配置します。既存の `--out` に `--overwrite` なしで上書きしようとした場合や、symlink 越しの書き込みは exit `64` で止めます。

### 対応表ファイル（`archsig.tla-mapping/1`）

`tla-mapping.json`（`format: "archsig.tla-mapping/1"`, `semantics: "archsig/0.6.0"`）には、`module`, `law_module`, `snapshot`, `subject`, `source_handle?`, `entity`, `source_origin_mode`, `correspondence_kind`（`"finite_model_bounded"` または `"exact_finite_domain"`）, `bounded_variable_count`, `check_deadlock`, `digests`（`law_model_digest`, `archmap_model_digest`, `tla_bytes_digest`, `cfg_bytes_digest`）, `variables[]`, `actions[]`, `invariants[]`, `excluded_optional_invariants[]`, `assumptions[]` を記録します。

## 4. TLC ログの取り込み（`archsig tla ingest`）

```sh
archsig tla ingest \
  --mapping OUTPUT_DIR/tla-mapping.json \
  --tlc-log OUTPUT_DIR/tlc.log \
  --map TARGET_MAP.archmap \
  [--root ROOT_DIR] --snapshot NEW_SNAP_ID \
  [--record-entity TypeRef [--record-subject SUBJ_ID]] \
  [--create-parents] [--overwrite] [--no-fsync]
```

`tla ingest` は排他ロック（`.archsig/write.lock`）のもとで、`TARGET_MAP.archmap` に差分スナップショット `snapshot <NEW_SNAP_ID> extends <source_snapshot> by <tlc_origin> { ... }` を `archsig fmt` の正規書式で安全に追記します。

### 取り込み時の由来ルール

- **実装観測（`observed`）には混ぜない**: 元スナップショットの `source_origin_mode` が `"specification"` なら `Origin.mode = "specification"`、それ以外（`"proposed"` または `"observed"`）なら `Origin.mode = "proposed"` になります（`proposed` スナップショットが `observed` を `extends` することは仕様上許可されています）。
- **取得手段**: 常に `Origin.kind = "runtime_observation"` を付けます。`workspace.root` 配下のファイルは `@ "path:L1-L2"` アンカーと `archsig.lock` に登録し、それ以外の場所の成果物は無効なアンカーを書かず `note` に記録します。

### 対応関係の 5 区分

| `correspondence_kind` | TLC 判定 | 意味 |
| --- | --- | --- |
| `counterexample_refutation` | `counterexample_found` | 対応表に登録された `Inv_<name>` の違反（遷移中・初期状態）。最終状態の生の値を `<subject>_ce` に戻すことで、`archsig verify` が自力で `refuted` を再導出できる。 |
| `deadlock_counterexample` | `deadlock_found` | `Error: Deadlock reached.` どの `operation` ガードも満たせない状態に到達した反例。単一状態の不変条件違反とは明確に区別する。 |
| `bound_exceeded` | `bound_exceeded` | `Error: Invariant TypeOK is violated.` 設計ルールの違反ではなく、`--bound` の範囲が狭すぎることを示す。 |
| `finite_model_bounded` | `bounded_pass` | `bounded_variable_count > 0` で `0 states left on queue`・エラーなしで完了。`proof_scope.bounded = true` を設定（一般証明ではない）。 |
| `exact_finite_domain` | `exact_finite_pass` | `bounded_variable_count == 0`（全変数・引数が `Bool` や列挙型など本来有限の型だけ）でエラーなし完了。 |

### 結論フラグを混ぜない取り込み（`--record-entity`）

1. **反例の最終状態を生の値で戻す**: `counterexample_found` / `deadlock_found` / `bound_exceeded` のとき、最終状態の TLA+ 変数値を `tla-mapping.json` で元の `entity` フィールドに戻して `<subject>_ce` に記録します。`counterexample_found` のあとに `archsig verify --snapshot <NEW_SNAP_ID>` を実行すれば、ArchSig 自身が元の Law から `refuted` を独立に導き出します。
2. **生の TLC 計測値 7 項目だけを記録する（`--record-entity`）**: `.archmap` には結論ラベルを書かず、`states_generated: Z`, `distinct_states: Z`, `depth: Z`, `counterexample_length: Z`, `deadlock_found: Bool`, `type_ok_violated: Bool`, `bounded_variable_count: Z` の 7 項目だけを入れます。有界通過か無界網羅（`bounded_variable_count == 0`）かは Law 側で判定するため、有限通過が無条件の証明に化けません。
3. **壊れたログは安全停止**: モジュール名不一致、未登録の不変条件違反、連結ログ、通過時の `states left on queue != 0`、空の `State` ブロック、`bounded_variable_count` 矛盾、`<subject>_ce` の衝突は exit `65`（`invalid`）で止めます。未対応の `tla-mapping.json` `format`/`semantics` は exit `69`（`unsupported`）です。

## 5. 一連の往復コマンド例

```sh
# 1. 整数範囲を指定して TLA+ 仕様を自動生成
archsig tla export --law-module SafeRules --snapshot v0 \
  --bound bal=0..12 --param inc.d=1..4 \
  --out .archsig/tla/v0 --create-parents --overwrite

# 2. 生成されたモジュールを TLC で実行し、出力を tlc.log に保存
#    (例: java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC -config SafeRules.cfg SafeRules.tla > tlc.log)

# 3. TLC ログを ArchMap に取り込み、ArchSig で再検証
archsig tla ingest \
  --mapping .archsig/tla/v0/tla-mapping.json \
  --tlc-log .archsig/tla/v0/tlc.log \
  --map maps/claim.archmap --snapshot tla_v0 \
  --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_v0

archsig verify --snapshot tla_v0 -H
```
