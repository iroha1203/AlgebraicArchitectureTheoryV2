# ArchSig ⇔ TLA+（TLC）双方向連携仕様

この文書は、[ArchSig v0.6.0 製品コンセプト §8.3](archsig_v0_6_0_concept.md#83-後段専門検証レイヤ-tla-等の形式手法との双方向連携) および [ArchSig v0.6.0 I/O 仕様](archsig_v0_6_0_io/README.md) に基づき、ArchSig（v0.6.0 統一 DSL）と TLA+（TLC モデル検査器）をプログラミング言語非依存に接続するための双方向対応規約と CLI 仕様を定める。

## 1. 位置づけと不変条件

- **任意・着脱可能な後段レイヤ**: ArchSig 単体利用（ルール検査・修復案探索・影響範囲分析・競合トリアージ）は TLA+ や Java / TLC の有無に一切依存しない。`archsig tla export` と `archsig tla ingest` 自体も純粋 Rust で実装され、実行時に Java / TLC を要求しない。
- **プログラミング言語非依存・統一 DSL 入力**: 対象は統一 DSL の 3 つの基本入力（`*.atoms` / `*.law` / `*.archmap` および `archsig.workspace` / `archsig.lock`）と TLA+ 仕様・TLC 実行ログのみであり、特定プログラミング言語のパーサや実行系に依存しない。
- **有限モデル範囲と一般証明の厳格分離**: 整数境界（`--bound` / `--param`）を課した TLC 通過結果（`finite_model_bounded`）は、指定した有限状態空間と仮定の下での無反例確認（`proof_scope.bounded = true`）であり、無条件の全称証明へ昇格させない。
- **未対応構文・前提不足の fail-closed**: 未観測フィールド、有限境界の未指定・重複矛盾・未使用キー、対応外の型や式、不完全・不整合な TLC ログは、既定値補完や暗黙近似を行わず、統一出力封筒（`archsig.response/1`）と明示的な終了コード（exit `64` / `65` / `69`）で停止する。

## 2. ArchSig → TLA+ 導出規約（`archsig tla export`）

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

* グローバルフラグ `--law PATH`（`.law` ファイルパス指定）と衝突しないよう、対象 Law モジュール名は `--law-module MODULE` で指定する。
* `--on <handle>#<index>` を指定すると、`archsig solve` が出力した修復候補ハンドル上の状態を初期状態 `Init` として直接 TLA+ 仕様を導出できる。

### 2.1 構造対応表

| ArchSig 要素（統一 DSL） | TLA+ 出力（`.tla` / `.cfg`） | 対応関係と条件 |
| --- | --- | --- |
| 対象 `entity` のスカラー・有限直和 field（`Z`, `Bool`, 引数なし有限 `data` enum） | `VARIABLES` の変数、`TypeOK` の型・有限境界制約 | `Z` は明示 `--bound FIELD=MIN..MAX` が必須（初期値が範囲外・短名/完全名の重複矛盾・未使用または `Bool` / `data` への指定は exit `65`）。`Bool` は `BOOLEAN`、引数なし有限 `data` enum（例: `data OrderStatus { Pending; Paid; }`）はコンストラクタ名文字列集合 `{"Pending", "Paid"}`（`bounded_variable_count` 非加算）。その他の型は exit `69` で明示拒否。TLA+ / TLA+2 予約語・`vars`・`Spec`・`TypeOK`・`Init`・`Next`・モジュール名と衝突する識別子は自動退避し、`--module` には標準モジュール名（`Integers`・`Naturals`・`TLC` 等）も禁止する |
| 対象 `snapshot` / `subject`（または `--on <handle>#<idx>`）の既知値 | `Init` 述語の等式連言 | 全対象 field が観測済み（`Known`）であること。未観測（`missing`）field は既定値補完せず exit `65` で拒否 |
| `--law-module` 内の `operation` 宣言 | `Action_<name>` と `Next == \/ Action_...` | `when` ガードは実行前提条件、`x.f' = e;` は次状態等式 `f' = e`、未記載変数は `UNCHANGED <<...>>`。エンティティ以外のスカラーパラメータは状態変数・予約語と非衝突な TLA+ 束縛変数へ写像し、`Z` 型は `--param OPERATION.PARAM=MIN..MAX`（`OPERATION.PARAM` 形式厳格一致）必須。対象エンティティ上の `operation` が 0 件なら exit `65` |
| `invariant required` 宣言 | `Inv_<name>`（`.cfg` の `INVARIANT` へ登録） | 対象 `entity` を単一引数に取る宣言のみ対応（複数引数や別 `entity` 引数は exit `69` で明示拒否）。`when g { body }` は `(g => body)` へ写像。`TypeOK` も `.cfg` へ自動登録し、状態遷移が宣言境界を逸脱した場合も TLC が検出できるようにする（`TypeOK` 違反は設計ルール反証ではなく `bound_exceeded` として分離する） |
| `invariant optional` 宣言 | `.cfg` の検査対象外とし、対応表 `excluded_optional_invariants` へ明記 | 対象 `entity` 決定にも混ぜず、検査対象外であることを対応表へ残す |

### 2.2 対応する式サブセットと fail-closed 境界

- **対応式**: `Bool` / `Z` / 引数なし `data` コンストラクタリテラル（`OrderStatus.Pending` 等）、`(expr : Z|Bool|DataEnum)` 型の明示注釈、対象 `entity` の直接フィールド参照（`x.field`）、`operation` パラメータ参照、非再帰 `view` 関数呼出し（静的展開）、単項 `not`/`-`、二項 `implies`/`or`/`and`/`==`/`!=`/`<`/`<=`/`>`/`>=`/`+`/`-`/`*`、`if c then t else e`、括弧。既定のデッドロック検査設定は `--check-deadlock true`（`CHECK_DEADLOCK TRUE`）であり、明示無効化には `--no-check-deadlock` または `--check-deadlock false` を用いる（併用時は exit `64`）。`next_actions` には対象 `.archmap` の `--map` 付き実行可能コマンドを出力する。
- **明示拒否（exit `69`）**: `forall`/`exists`、`match`、`let`、再帰的・非対応引数付きの `view` 呼出し、`in`、`rem`、`owned`、コンストラクタ引数付き `data`、`Tuple`/`List`/`Set`/`Option`/`Map`/`Ref`/`Owned`/`Q`/`Fp`/`Text` 等の未対応型・未対応構文。
- **原子的公開と symlink 保護**: `.tla`・`.cfg`・`tla-mapping.json` は一時ディレクトリへ書き出して `fsync`（`--no-fsync` 未指定時）した後に原子的に公開する。既存 `--out` への `--overwrite` なし指定および symlink 上書きは exit `64` で拒否する。

### 2.3 対応表フォーマット（`archsig.tla-mapping/1`）

`archsig tla export` は `<Module>.tla`・`<Module>.cfg` と同時に、機械出力 JSON である `tla-mapping.json`（`format: "archsig.tla-mapping/1"`, `semantics: "archsig/0.6.0"`）を出力する。

- 記録項目: `module`, `law_module`, `snapshot`, `subject`, `source_handle?`, `entity`, `source_origin_mode`（元 snapshot の `observed`/`proposed`/`specification`）, `correspondence_kind`（`"finite_model_bounded"` または `"exact_finite_domain"`）, `bounded_variable_count`（有限境界を課した `Z` 状態変数と `Z` パラメータの総数）, `check_deadlock`, `digests`（`law_model_digest`, `archmap_model_digest`, `tla_bytes_digest`, `cfg_bytes_digest`）, `variables[]`（`archsig_field`, `short_field`, `tla_var`, `type`, `init_tla`, `bound?`, `variants?`）, `actions[]`（`archsig_operation`, `short_name`, `tla_action`）, `invariants[]`（`archsig_invariant`, `short_name`, `tla_invariant`）, `excluded_optional_invariants[]`, `assumptions[]`。

## 3. TLA+（TLC）→ ArchSig 還流規約（`archsig tla ingest`）

```sh
archsig tla ingest \
  --mapping OUTPUT_DIR/tla-mapping.json \
  --tlc-log OUTPUT_DIR/tlc.log \
  --map TARGET_MAP.archmap \
  [--root ROOT_DIR] --snapshot NEW_SNAP_ID \
  [--record-entity TypeRef [--record-subject SUBJ_ID]] \
  [--create-parents] [--overwrite] [--no-fsync]
```

### 3.1 根拠・取得手段・対応種別の区別

- **還流先とロック更新**: 統一 DSL の `TARGET_MAP.archmap` に対して、排他ロック（`.archsig/write.lock`）の下で差分スナップショット `snapshot <NEW_SNAP_ID> extends <source_snapshot> by <tlc_origin> { ... }` を `archsig fmt` 正規書式で原子追記する。`--tlc-log` / `--mapping` は `workspace.root` 配下に加えてワークスペース定義ディレクトリ配下（例: `workspace.root` が `../app` でワークスペース側の `.archsig/tla/` に出力した場合）も受理する（ワークスペース外のパスおよびシンボリックリンクは引き続き exit `65` で拒否）。`workspace.root` 配下のファイルのみ `@ "path:L1-L2"` アンカーおよび `archsig.lock` へ登録し、ワークスペース定義ディレクトリ配下の成果物は root 外無効アンカーを書き込まず `note` の `tlc_log=...` 等へ記録する。
- **事実の区分と取得手段（`Origin.mode` / `Origin.kind`）**:
  - [Observation DSL 仕様（`inputs.md` §3.1）](archsig_v0_6_0_io/inputs.md#31-事実の区分modeと取得手段kindの規則) に従い、TLC モデル検査ログの還流結果は実装コード観測（`observed`）へ付け替えない。元 snapshot の `source_origin_mode` が `"specification"` なら `Origin.mode = "specification"`、それ以外（`"proposed"` または `"observed"`）なら `Origin.mode = "proposed"` を付与する。`proposed` スナップショットが `observed` スナップショットを `extends` することは仕様上許可されており、元の実装コード事実の `observed` 由来を汚染しない。
  - `Origin.kind = "runtime_observation"` と（`workspace.root` 配下にある場合）`tlc.log` の該当行範囲アンカー（および `note` 欄への `correspondence_kind`・`verdict`・`bounded_vars`・`assumptions`・`tlc_log` / `tla-mapping.json` パス）を記録する。
- **対応関係の 5 区分（`correspondence_kind` / `verdict`）**:
  - `counterexample_refutation`（`verdict: "counterexample_found"`）: 対応表に登録された `Inv_<name>` が違反した有限反例トレース（通常遷移および初期状態違反 `is violated by the initial state:`）。元の `invariant required` に対する確実な反証根拠となる。
  - `deadlock_counterexample`（`verdict: "deadlock_found"`）: `Error: Deadlock reached.` を検出。単一状態の `invariant required` 違反ではなく、遷移系のデッドロック（どの `operation` ガードも成立しない到達状態）の反例として区別する。
  - `bound_exceeded`（`verdict: "bound_exceeded"`）: `Error: Invariant TypeOK is violated.` を検出。元の設計ルールの反証ではなく、利用者が指定した `--bound` が状態遷移に対して狭すぎることを示すため、`counterexample_refutation` と厳密に分離する。
  - `finite_model_bounded`（`verdict: "bounded_pass"`）: `bounded_variable_count > 0` の有限仮定の下で TLC が `0 states left on queue` でエラーなし完了。有限範囲限定の成立（`proof_scope.bounded = true`）であり、一般証明ではない。
  - `exact_finite_domain`（`verdict: "exact_finite_pass"`）: `bounded_variable_count == 0`（すべての状態変数・パラメータが `Bool` 等の本来有限域のみ）で TLC がエラーなし完了。

### 3.2 結論注入を避けた還流データ構成

1. **トレース最終状態の原始値還流（`counterexample_found` / `deadlock_found` / `bound_exceeded`）**:
   - 最終状態の各 TLA+ 変数値を `tla-mapping.json` で元の ArchSig `entity` の各 field へ逆写像し、新規差分スナップショット内の `subject`（`<subject>_ce`）の原始値として記録する。
   - `counterexample_found`（`Inv_<name>` 違反）では、元の設計ルール（Law）そのものを `archsig verify --snapshot <NEW_SNAP_ID>` で再評価すると、ArchSig 自身が原始値から反証（`refuted`）と型付き反例を独立導出する。
   - `deadlock_found` や `bound_exceeded` では、単一状態の `invariant required` は成立したままのことがあるため、`<subject>_ce` はデッドロック到達状態／境界超過状態の調査用原始値として扱い、設計ルール不変条件の反証とは区別する。
2. **設計案絞り込み・過大一般化防止用の原始観測記録（`--record-entity` 指定時）**:
   - 結論ラベルや定数フラグは `.archmap` へ注入せず、TLC ログと対応表から直接読んだ原始観測値 7 項目（`states_generated: Z`, `distinct_states: Z`, `depth: Z`, `counterexample_length: Z`, `deadlock_found: Bool`, `type_ok_violated: Bool`, `bounded_variable_count: Z`）のみを記録する。
   - Law 側で `candidate_survives_bounded_check`（`distinct_states > 0 and counterexample_length == 0 and not deadlock_found and not type_ok_violated`）と `unbounded_domain_exhausted`（上記に加えて `bounded_variable_count == 0`）を評価することで、有限境界付き通過（`bounded_variable_count > 0`）が自動で無界証明へ昇格しないことを ArchSig 自身が原始値から計算・反証し、`proof_scope.bounded = true` を維持する。
3. **不完全・不整合ログと不正入力・未対応版の fail-closed（exit `65` / `69`）**:
   - モジュール名ヘッダの欠落または不一致（別モデルログのすり替え）、`tla-mapping.json` 未登録の不変条件違反、連結ログ・複数エラー・未知 `Error:` 行、通過時の `states left on queue != 0`・状態数サマリ欠落・探索深さ行欠落、トレース欠落や変数割当が空の `State` ブロック、`tla-mapping.json` の `bounded_variable_count` 矛盾や不正要素、不正な ID / `TypeRef`、`<subject>_ce` との subject ID 衝突は、いずれも exit `65`（`verdict: "invalid"`）で拒否する。
   - `tla-mapping.json` の未対応 `format` / `semantics` は、スキーマ検証より先に判定し、`verdict: "unsupported"` / exit `69` で拒否する。

## 4. 関連文書

- [ArchSig v0.6.0 製品コンセプト §8.3](archsig_v0_6_0_concept.md#83-後段専門検証レイヤ-tla-等の形式手法との双方向連携)
- [ArchSig v0.6.0 I/O 仕様（実行と CLI）](archsig_v0_6_0_io/execution.md)
- [ArchSig v0.6.0 I/O 仕様（Observation DSL・Lock）](archsig_v0_6_0_io/inputs.md)
- [ArchSig 公開用語集](archsig_terminology.md)
- [ArchSig v0.6.0 実装 README](../../tools/archsig_v0.6.0/README.md)
- [同梱 SKILL: TLA+ 双方向連携手順](../../tools/archsig_v0.6.0/skills/archsig-observe/references/tla-bridge.md)
