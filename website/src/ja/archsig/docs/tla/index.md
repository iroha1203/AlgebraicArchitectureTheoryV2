---
layout: archsig.njk
lang: ja
navSection: docs
docsLayout: true
title: "TLA+ 双方向連携 — ArchSig v0.6.1"
heading: "TLA+（TLC）双方向連携"
eyebrow: "DOCS // TLA+ BRIDGE"
description: "ArchSig 統一 DSL と TLA+ / TLC の双方向連携仕様：archsig tla export、archsig.tla-mapping/1、archsig tla ingest、対応関係の 6 区分（活性・境界超過診断含む）、有界モデル検査の規律。"
order: 264
llmsLabel: "ArchSig Docs: TLA+ Bridge (JA)"
---

> **このページでわかること**: 数値条件つきの状態遷移（多エンティティ・複数主体インターリービングや活性検証を含む）を ArchSig から TLA+（TLC）へ自動出力し、6 区分の検証結果を `.archmap` へ取り戻して `--from-tla` で回帰テスト仕様まで導出する手順がわかります。

ArchSig は、`archsig tla export` と `archsig tla ingest` を使って **TLA+（TLC モデル検査器）** と双方向に連携できます。普段の検証・修復案探索・影響分析・競合整理には Java も TLC も不要で、`tla export` / `tla ingest` 自体も純粋な Rust で動きます。

## 1. 連携の 4 つの約束ごと

1. **必要なときだけ使う任意機能**: 通常のルール検証や修復案計算は TLA+・Java なしで完結します。
2. **統一 DSL ベースで言語非依存**: 扱うのは統一 DSL（`*.atoms` / `*.law` / `*.archmap` / `archsig.workspace` / `archsig.lock`）と `.tla` / `.cfg` / `tla-mapping.json` / TLC ログだけです。時相論理や公平性・状態空間制約は `tla export` の射影フラグとしてのみ指定し、統一 DSL を汚染しません。
3. **有限範囲の通過と一般証明を混同しない**: 整数範囲（`--bound` / `--param`）を絞って TLC を通した結果は `finite_model_bounded`（`proof_scope.bounded = true`）として記録され、無条件の全称証明にすり替えません。
4. **不足や不整合・改ざんは安全停止（fail-closed）**: 未観測フィールド、範囲の未指定・重複矛盾・未使用キー、非対応の構文、改ざんマッピング、不完全な TLC ログは勝手に補完せず、`archsig.response/1` と終了コード（`64` / `65` / `69`）で明示的に止めます。

## 2. モデル検査が必要な箇所の自動検知

`archsig verify --all-words` を実行すると、統一 IR コンパイラが遷移の種類を自動で振り分けます。

- **無ガードの多項式操作**や**有限制御ガード操作**（`Bool`・引数なし有限 `data` enum・`Option`・タプルだけで書かれた条件）は、TLC を使わず ArchSig 単体で判定します。
- **数値変数や無限型に依存する `when` ガード付き `operation`**（例: `d >= 1`, `x > 0`）は、`undetermined`（exit `2`、コード `guarded_operation_requires_model_check`）を返し、`next_actions[]` にそのまま実行できる `archsig tla export` コマンドを提示します。

## 3. TLA+ 仕様の自動生成（`archsig tla export`）

```sh
archsig tla export \
  [--workspace FILE] [--root DIR] [--schema PATH ...] [--law PATH ...] [--map PATH ...] \
  [--law-module MODULE] \
  { [--snapshot SNAPSHOT_ID] [--subject SUBJECT_ID ...] | --on HANDLE[#INDEX] } \
  [--from-mapping PATH/tla-mapping.json] \
  [--module TLA_MODULE_NAME] \
  [--bound KEY=MIN..MAX ...] [--param OPERATION.PARAM=MIN..MAX ...] \
  [--op OPERATION ...] [--state-constraint VIEW ...] \
  [--eventually VIEW ... [--fairness weak|strong|none]] \
  [--check-deadlock true|false | --no-check-deadlock] \
  --out OUTPUT_DIR [--create-parents] [--overwrite] [--no-fsync]
```

- 対象の Law モジュール名は `--law-module MODULE` で指定します（ファイル指定のグローバルフラグ `--law PATH` とは別です。`--from-mapping` または最小実現ハンドル `--on` 指定時は省略可）。
- `--on <handle>#<index>` を付けると、`archsig solve` の修復候補や `plan-obs --from-trace` の最小線形実現ハンドルから直接初期状態 `Init` を書き出せます。
- `--from-mapping <tla-mapping.json>` を付けると、前回の出力設定（`--law-module`・`--snapshot`/`--on`・`--subject`・`--bound`・`--param`・`--op`・`--state-constraint`・`--eventually`/`--fairness`・`--check-deadlock`）を引き継ぎ、変更分だけを上書き再生成できます。
- デッドロック検査は既定でオン（`CHECK_DEADLOCK TRUE`）です。切る場合は `--no-check-deadlock` または `--check-deadlock false` を指定します（矛盾する組み合わせは exit `64`）。

### 統一 DSL と TLA+ の対応表

| ArchSig の要素（統一 DSL） | TLA+ 出力（`.tla` / `.cfg`） | ルールと条件 |
| --- | --- | --- |
| 対象 `entity`（単一または多エンティティ・複数主体）のスカラ・有限直和・1 段 `Option<T>` フィールド（`Z`, `Bool`, 引数なし有限 `data` enum, `Option<Z\|Bool\|DataEnum>`） | 非衝突 `VARIABLES`、`TypeOK` の型・範囲制約 | `Z` と `Option<Z>` には `--bound KEY=MIN..MAX` が必須（`KEY` は `subject.field` / `Schema.Entity.field` / `Entity.field` / `field` 対応）。不足境界は推奨フラグ例つきで一括報告。`Option<T>` は `[tag \|-> "None"]` / `[tag \|-> "Some", val \|-> v]` へ写像、複数主体は `{subject}_{field}` を使用。非対応型（`Q`, `Fp`, `Text`, 多段 `Option`, `List`, `Set`, `Map`, `Ref`, `Owned`, `Tuple`）は exit `69`。 |
| 対象 `snapshot`/`--subject ...`（または `--on <handle>#<idx>`）の既知値 | `Init` の初期条件 | 全選択主体の対象フィールドが観測済み（`Known`）であること。`missing` が 1 つでもあれば補完せず exit `65`。 |
| `--law-module` 内の `operation` 宣言（`--op <OP>...` で絞り込み可） | `Action_<name>`（複数主体組時は `Action_<name>_<s1>...`）と `Next == \/ Action_...` | 単一・多エンティティ引数および複数主体インターリービングに対応。`when` ガードは実行条件、`x.f' = e;` は次状態等式、触らない変数は `UNCHANGED <<...>>`。非エンティティの `Z`/`Option<Z>` 引数には `--param OPERATION.PARAM=MIN..MAX` が必須。 |
| `invariant required` 宣言 | `Inv_<name>`（`.cfg` の `INVARIANT` に登録） | 単一または複数エンティティ引数の宣言に対応（複数主体時は全直積組の連言へ展開、`when g { body }` は `(g => body)`）。`TypeOK` も自動登録されるため、範囲外への遷移はルール違反ではなく `bound_exceeded` として区別される。 |
| `invariant optional` 宣言 | `.cfg` からは除外し `excluded_optional_invariants` に明記 | 検査対象外であることを `tla-mapping.json` に記録。 |
| 射影フラグ `--state-constraint <VIEW>` / `--eventually <VIEW>` ＋ `--fairness weak\|strong\|none` | `StateConstraint_<view>`（`CONSTRAINT`）、`Prop_<view> == <>(...)`（`SPECIFICATION Spec` ＋ `PROPERTY`） | `Bool` 戻り値かつエンティティ引数のみの `view` を受理。`--eventually` の既定公平性は `weak`（`WF_vars(Next)`）、`strong` は `SF_vars(Next)`、`none` は公平性なし。`--eventually` なしの `--fairness` は exit `64`。 |

### 変換できる式と安全なファイル出力

- **対応している式**: `Bool` / `Z` / 引数なし `data` コンストラクタ / `none` / `some(e)`、型注釈 `(expr : Type)`、`x.field`、`operation` パラメータ、非再帰 `view` の展開（複数エンティティ引数含む）、単項 `not`/`-`、二項 `implies`/`or`/`and`/`==`/`!=`/`<`/`<=`/`>`/`>=`/`+`/`-`/`*`、ユークリッド剰余 `rem(e, m)`（`(e) % m`）、局所束縛 `let x = e in b`（`LET x == e IN b`）、`if c then t else e`、順序付きパターンマッチ `match e { ... }`（先頭優先意味論を保存）。
- **非対応として停止（exit `69`）**: `forall`/`exists`、再帰的・非対応引数付き `view` 呼出し、`in`、`owned`、`sum`/`count`、引数付き `data`、および `Tuple`/`List`/`Set`/`Map`/`Ref`/`Owned`/`Q`/`Fp`/`Text`/`Option<Q>`/`Option<Option<T>>`。
- **原子的出力・改ざん検知・symlink 保護**: `.tla`（`archsig_mapping_digest` 埋め込み）・`.cfg`・`tla-mapping.json` は一時ディレクトリに書き出して `fsync`（`--no-fsync` 未指定時）してから一気に配置します。既存の `--out` に `--overwrite` なしで上書きすると exit `64`、symlink 越しの書き込みは exit `65`（`symlink_rejected`）で止めます。

### 対応表ファイル（`archsig.tla-mapping/1`）

`tla-mapping.json`（`format: "archsig.tla-mapping/1"`, `semantics: "archsig/0.6.0"`）には、`module`, `law_module`, `snapshot`, `subject`, `subjects[]?`, `source_handle?`, `entity`, `source_origin_mode`, `correspondence_kind`（`"finite_model_bounded"` または `"exact_finite_domain"`）, `bounded_variable_count`, `check_deadlock`, `fairness?`, `digests`（`law_model_digest`, `archmap_model_digest`, `tla_bytes_digest`, `cfg_bytes_digest`）, `variables[]`, `actions[]`, `invariants[]`, `state_constraints[]?`, `properties[]?`, `selected_ops[]?`, `param_bounds?`, `excluded_optional_invariants[]`, `assumptions[]` を記録します。

## 4. TLC ログの取り込み（`archsig tla ingest`）

```sh
archsig tla ingest \
  --mapping OUTPUT_DIR/tla-mapping.json \
  --tlc-log OUTPUT_DIR/tlc.log \
  --map TARGET_MAP.archmap \
  [--root ROOT_DIR] --snapshot NEW_SNAP_ID \
  [--record-entity TypeRef [--record-subject SUBJ_ID]] \
  [--create-parents] [--overwrite] [--no-fsync] [-H]
```

`tla ingest` は排他ロック（`.archsig/write.lock`）のもとで、`TARGET_MAP.archmap` に差分スナップショット `snapshot <NEW_SNAP_ID> extends <source_snapshot> by <tlc_origin> { ... }` を `archsig fmt` の正規書式で安全に追記します。

### 取り込み時の由来ルール

- **実装観測（`observed`）には混ぜない**: 元スナップショットの `source_origin_mode` が `"specification"` なら `Origin.mode = "specification"`、それ以外（`"proposed"` または `"observed"`）なら `Origin.mode = "proposed"` になります（`proposed` スナップショットが `observed` を `extends` することは仕様上許可されています）。
- **取得手段**: 常に `Origin.kind = "runtime_observation"` を付けます。`workspace.root` 配下またはワークスペース定義ディレクトリ配下のファイルを受理し（ワークスペース外・symlink は exit `65`）、`workspace.root` 配下なら `@ "path:L1-L2"` アンカーと `archsig.lock` に登録、それ以外は `note` に記録します。

### 対応関係の 6 区分

| `correspondence_kind` | TLC 判定 | Exit | 意味 |
| --- | --- | ---: | --- |
| `counterexample_refutation` | `counterexample_found` | `1` | 対応表に登録された `Inv_<name>` の違反（`tla_invariant_violated`）。最終状態の生の値を `<subject>_ce` に戻すことで、`archsig verify` が自力で `refuted` を再導出できる。 |
| `deadlock_counterexample` | `deadlock_found` | `1` | `Error: Deadlock reached.`（`tla_deadlock_reached`）。どの `operation` ガードも満たせない状態に到達した反例。単一状態の不変条件違反とは明確に区別する。 |
| `liveness_counterexample` | `liveness_violated` | `1` | 時相性質違反（`tla_liveness_violated`）とラッソ（lasso）トレース（`Back to state <K>` / `Stuttering`）を、安全性違反・デッドロック・境界超過から厳密分離して記録する。 |
| `bound_exceeded` | `bound_exceeded` | `2` | `Error: Invariant TypeOK is violated.`（`tla_bound_exceeded`）。`exceeded_variables[]` を `finding.detail` に記録し、範囲を広げた `archsig tla export` コマンドを `next_actions[]` へ返す。 |
| `finite_model_bounded` | `bounded_pass` | `0` | `bounded_variable_count > 0` で `0 states left on queue`・エラーなしで完了。`proof_scope.bounded = true` を設定（一般証明ではない）。 |
| `exact_finite_domain` | `exact_finite_pass` | `0` | `bounded_variable_count == 0`（全変数・引数が `Bool` や列挙型など本来有限の型だけ）でエラーなし完了（`proof_scope.bounded = false`）。 |

### タイムライン保持・回帰テスト化・生計測値（`--record-entity`）

1. **最終状態の原始値還流と全ステップ `trace_steps[]` タイムライン**: 安全性・デッドロック・活性・境界超過の反例では、最終状態の TLA+ 変数値（複数主体や `Option<T>` を含む）を `<subject>_ce`（衝突時は `_ce_2` へ自動連番）に記録し、全ステップとラッソ情報を `trace_steps[]` へ構造化保持（`-H` で `Timeline` 表示）。`next_actions[]` から `archsig verify`・`archsig plan-obs --test-cases --from-tla <handle>`（再現可能な回帰テスト仕様を自動導出）・`archsig solve` へ直結します。
2. **生の TLC 計測値 7 項目だけを記録する（`--record-entity`）**: `.archmap` には結論ラベルを書かず、`states_generated: Z`, `distinct_states: Z`, `depth: Z`, `counterexample_length: Z`, `deadlock_found: Bool`, `type_ok_violated: Bool`, `bounded_variable_count: Z` の 7 項目だけを入れます。有界通過か本来有限域の全網羅（`bounded_variable_count == 0`）かは Law 側で判定するため、有限通過が無条件の証明に化けません。
3. **改ざん・破損ログの厳格検証**: `.tla` ヘッダの `archsig_mapping_digest` 照合・隣接 `.tla`/`.cfg` 整合不一致、モジュール名不一致、未登録不変条件／時相性質違反、不正ラッソ先、連結ログ、通過時の `states left on queue != 0`、空の `State` ブロック、`bounded_variable_count` 矛盾は exit `65`（`invalid`）で止めます。未対応の `tla-mapping.json` `format`/`semantics` は exit `69`（`unsupported`）です。

## 5. 一連の往復コマンド例

```sh
# 1. 整数範囲を指定して TLA+ 仕様を自動生成（活性検証時は --eventually / --fairness を追加）
archsig tla export --law-module SafeRules --snapshot v0 \
  --bound bal=0..12 --param inc.d=1..4 \
  --out .archsig/tla/v0 --create-parents --overwrite

# 2. 生成されたモジュールを TLC で実行し、出力を tlc.log に保存
#    (例: java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC -config SafeRules.cfg SafeRules.tla > tlc.log)

# 3. TLC ログを ArchMap に取り込み、タイムライン確認・再検証・回帰テスト仕様を導出
archsig tla ingest \
  --mapping .archsig/tla/v0/tla-mapping.json \
  --tlc-log .archsig/tla/v0/tlc.log \
  --map maps/claim.archmap --snapshot tla_v0 \
  --record-entity ClaimSchema.TlcCheckRecord --record-subject tlc_v0 -H

archsig verify --snapshot tla_v0 -H
archsig plan-obs --test-cases --from-tla <h_tla_...> -H
```
