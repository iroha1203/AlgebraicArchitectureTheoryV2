# ArchSig ⇔ TLA+（TLC）双方向連携仕様

この文書は、[ArchSig v0.6.0 製品コンセプト §8.3](archsig_v0_6_0_concept.md#83-後段専門検証レイヤ-tla-等の形式手法との双方向連携) に基づき、ArchSig（v0.6.0）と TLA+（TLC モデル検査器）をプログラミング言語非依存に接続するための双方向対応規約と CLI 補助仕様を定める。

## 1. 位置づけと不変条件

- **任意・着脱可能な後段レイヤ**: ArchSig 単体利用（ルール検査・修復案探索・影響範囲分析・競合トリアージ）は TLA+ や Java / TLC の有無に一切依存しない。`archsig tla export` と `archsig tla ingest` 自体も純粋 Rust で実装され、実行時に Java / TLC を要求しない。
- **プログラミング言語非依存**: 対象は ArchSig の 3 つの基本入力（スキーマ / Atom 定義・設計ルール / Law・観測データ / ArchMap）と TLA+ 仕様・TLC 実行ログのみであり、特定プログラミング言語のパーサや実行系に依存しない。
- **有限モデル範囲と一般証明の厳格分離**: 整数境界（`--bound` / `--param`）を課した TLC 通過結果（`finite_model_bounded`）は、指定した有限状態空間と仮定の下での無反例確認であり、無条件の全称証明へ昇格させない。
- **未対応構文・前提不足の fail-closed**: 未観測フィールド、有限境界の未指定、対応外の型や式は、既定値補完や暗黙近似を行わず、明示的なエラー（exit `65` または `69`）で停止する。

## 2. ArchSig → TLA+ 導出規約（`archsig tla export`）

```sh
archsig tla export \
  --atom-definition D [--atom-definition D ...] \
  --law L --archmap A [--project FILE] \
  --reading READING [--snapshot SNAPSHOT_ID] [--subject SUBJECT_ID] \
  [--module MODULE_NAME] \
  [--bound FIELD=MIN..MAX ...] [--param ACTION.PARAM=MIN..MAX ...] \
  [--check-deadlock true|false] \
  --out OUTPUT_DIR [--create-parents] [--overwrite]
```

### 2.1 構造対応表

| ArchSig 要素 | TLA+ 出力（`.tla` / `.cfg`） | 対応関係と条件 |
| --- | --- | --- |
| 対象 entity のスカラー field（`Z`, `Bool`） | `VARIABLES` の変数、`TypeOK` の型・有限境界制約 | `Z` は明示 `--bound FIELD=MIN..MAX` が必須（初期値が範囲外なら exit `65`）。`Bool` は `BOOLEAN`。その他の型は exit `69` で明示拒否 |
| 対象 snapshot / subject の既知 Atom 値 | `Init` 述語の等式連言 | 全対象 field が観測済み（`Slot::Known`）であること。未観測 field は既定値補完せず exit `65` で拒否 |
| ルールセット（`reading`）内の `change` 宣言 | `Action_<name>` と `Next == \/ Action_...` | `when` ガードは実行前提条件、`x with { f = e }` は次状態等式 `f' = e`、未更新変数は `UNCHANGED <<...>>`。追加パラメータの `Z` 型は `--param ACTION.PARAM=MIN..MAX` 必須。`change` が 0 件なら exit `65` |
| `law required` 宣言 | `Inv_<name>`（`.cfg` の `INVARIANT` へ登録） | `when g: body` は `(g => body)` へ写像。`TypeOK` も `.cfg` へ自動登録し、状態遷移が宣言境界を逸脱した場合も TLC が検出できるようにする |
| `law optional` 宣言 | `.cfg` の検査対象外とし、対応表 `excluded_optional_laws` へ明記 | 黙って落とさず、検査対象外であることを対応表へ残す |

### 2.2 対応する式サブセットと fail-closed 境界

- **対応式**: `Bool` / `Z` リテラル、対象 entity の直接フィールド参照（`x.field`）、`change` パラメータ参照、単項 `not`/`-`、二項 `implies`/`or`/`and`/`=`/`!=`/`<`/`<=`/`>`/`>=`/`+`/`-`/`*`、`if c then t else e`、括弧。
- **明示拒否（exit `69`）**: `forall`/`exists`、`match`、`let`、関数/`view` 呼出し、`in`、`Tuple`/`List`/`Set`/`Option`/`Data`/`Map`/`Ref`/`Q`/`Fp`/`Text`/`Term` 等の非スカラー・未対応構文。

### 2.3 対応表フォーマット（`archsig.tla-mapping/1`）

`archsig tla export` は `<Module>.tla`・`<Module>.cfg` と同時に `tla-mapping.json`（`format: "archsig.tla-mapping/1"`, `semantics: "archsig/0.6.0"`）を出力する。

- 記録項目: `module`, `reading`, `snapshot`, `subject`, `entity`, `correspondence_kind`（`"finite_model_bounded"` または `"exact_finite_domain"`）, `check_deadlock`, `digests`（`law_model_digest`, `archmap_model_digest`, `tla_bytes_digest`, `cfg_bytes_digest`）, `variables[]`（`archsig_field`, `short_field`, `tla_var`, `type`, `init_tla`, `bound?`）, `actions[]`（`archsig_change`, `tla_action`）, `invariants[]`（`archsig_law`, `tla_invariant`）, `excluded_optional_laws[]`, `assumptions[]`。

## 3. TLA+（TLC）→ ArchSig 還流規約（`archsig tla ingest`）

```sh
archsig tla ingest \
  --mapping OUTPUT_DIR/tla-mapping.json \
  --tlc-log OUTPUT_DIR/tlc.log \
  --archmap BASE_ARCHMAP.json \
  [--root ROOT_DIR] [--snapshot-id NEW_SNAP_ID] \
  [--record-entity QNAME] [--record-subject SUBJ_ID] \
  --out ENRICHED_ARCHMAP.json [--create-parents] [--overwrite]
```

### 3.1 根拠・取得手段・対応種別の区別

- **出典（`sources[]`）**: `tlc.log` と `tla-mapping.json` の全バイト SHA-256 を登録する。`--root` 指定時は相対パスを検査し、`archsig evidence --root ROOT_DIR --all` で鮮度一致を機械照合できる。
- **取得手段（`Origin.mode` / `Origin.kind`）**: TLC の実行観測結果として `Origin.mode = "observed"`, `Origin.kind = "runtime_observation"` を付与し、`locations` に `tlc.log` の判定行・反例最終状態ブロックの UTF-8 byte 半開区間 `[start, end)` を記録する。`Origin.note` に `correspondence_kind`・`verdict`・`assumptions` を明記する。
- **対応関係の 3 区分（`correspondence_kind`）**:
  - `counterexample_refutation`: TLC が具体的な有限反例トレース（不変条件違反またはデッドロック）を検出。元の設計ルールに対する確実な反証根拠となる。
  - `finite_model_bounded`: 整数境界等の有限仮定の下で TLC がエラーなしで完了。有限範囲限定の成立であり、一般証明ではない（`is_bounded_scope = true`, `universal_proof_claimed = false`）。
  - `exact_finite_domain`: すべての状態変数・パラメータが `Bool` 等の本来有限域のみで、境界打ち切りが存在しないモデルの TLC 完了（`is_bounded_scope = false`, `universal_proof_claimed = false`）。

### 3.2 結論注入を避けた還流データ構成

1. **反例最終状態の原始値還流（`verdict == "counterexample_found"`）**:
   - 反例トレースの最終状態（`State N:`）の各 TLA+ 変数値を `tla-mapping.json` で元の ArchSig entity の各 field へ逆写像し、新規 snapshot 内の subject（`<subject>_ce`）の原始 Atom 値として記録する。
   - これにより、元の設計ルール（Law）そのものを `archsig run` で再評価すると、ArchSig 自身が原始値から反証（`refuted`）と型付き反例を独立導出する。
2. **設計案絞り込み・過大一般化防止用の有限検査記録（`--record-entity` 指定時）**:
   - TLC 実行の原始観測値（`states_generated: Z`, `distinct_states: Z`, `counterexample_length: Z`, `is_bounded_scope: Bool`, `universal_proof_claimed: Bool`, `correspondence_kind: Text`）を別 subject へ記録する。
   - `archsig tla ingest` は `universal_proof_claimed` を常に `false` として出力する。設計案絞り込み Law と過大一般化防止 Law（例: `r.is_bounded_scope implies not r.universal_proof_claimed`）を `archsig run` で評価することで、反例が出た設計案を除外し、有限範囲で通過した設計案を前提条件付きで選択できる。
3. **不完全ログの fail-closed**:
   - 完了行と状態数サマリの欠落、構文エラー、中断ログ、反例報告があるのに状態トレースが欠落しているログは、いずれも exit `65` で拒否し、決して通過扱いしない。

## 4. 関連文書

- [ArchSig v0.6.0 製品コンセプト §8.3](archsig_v0_6_0_concept.md#83-後段専門検証レイヤ-tla-等の形式手法との双方向連携)
- [ArchSig 公開用語集](archsig_terminology.md)
- [ArchSig v0.6.0 実装 README](../../tools/archsig_v0.6.0/README.md)
- [同梱 SKILL: TLA+ 双方向連携手順](../../tools/archsig_v0.6.0/skills/archsig-observe/references/tla-bridge.md)
