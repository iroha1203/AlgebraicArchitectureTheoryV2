# TLA+（TLC）との双方向連携手順

## 1. 連携の位置づけ

`when` ガードを持つ状態遷移 `operation` や並行インターリービングの到達性検査は、単一統一 IR から直接 `archsig tla export` で TLA+ 仕様へ導出し、TLC モデル検査結果を `archsig tla ingest` で `.archmap` へ還流する。

- TLA+ や Java/TLC が未導入の環境では `tla export` の仕様導出まで、または既存 TLC ログを用いた `tla ingest` 検証を行える（実バイナリ自体は Java ランタイム不要で完結する）。

---

## 2. ガード付き遷移の検出（`verify --all-words` → `tla export`）

ガード付き `operation` に対して全語安全性検査を実行すると、エンジンは多項式閉包へ無断適用せず、理由付きで判定不能（exit `2`）と `next_actions: [{action: "run_tla", ...}]` を返す。

```sh
archsig verify --snapshot v0 --target SafeRules.safe_cap --all-words --entity ClaimSchema.Acct
# -> exit 2, code: "guarded_operation_requires_model_check"
```

---

## 3. TLA+ 仕様導出（`archsig tla export`）

対象 Law モジュールは、グローバル入力フラグ `--law PATH` と区別するため **`--law-module MODULE`** で指定する。有限状態空間の探索上限は `--bound FIELD=MIN..MAX` と `--param OP.ARG=MIN..MAX` で与える。

```sh
archsig tla export \
  --law-module SafeRules \
  --snapshot v0 \
  --bound bal=0..12 \
  --param inc.d=1..4 \
  --check-deadlock true \
  --out .archsig/tla/run1 \
  --overwrite
```

- 出力先 `--out DIR` に `<Module>_<snap>.tla`、`<Module>_<snap>.cfg`、`tla-mapping.json` が原子的に生成される（既存シンボリックリンク上書きは常に拒否）。
- `solve` 等で得た候補ハンドルから導出する場合は `--on h_sol_XXXXXX#0` を指定する。
- 非スカラー型など TLA+ 導出非対応要素を含む場合は `unsupported`（exit `69`）を返す。

---

## 4. TLC ログの還流（`archsig tla ingest`）と過大一般化防止

TLC の出力ログを `archsig tla ingest` へ渡すと、`.archmap` へ差分スナップショット（反例最終状態および `--record-entity` 指定時は探索メトリクス 7 項目：`states_generated`, `distinct_states`, `depth`, `counterexample_length`, `deadlock_found`, `type_ok_violated`, `bounded_variable_count`）を `proposed` 区分で追記する。

```sh
# 反例ログの還流（exit 1 / refuted）
archsig tla ingest \
  --mapping .archsig/tla/run1/tla-mapping.json \
  --tlc-log tlc-ce.log \
  --map maps/claim.archmap \
  --snapshot tla_ce \
  --record-entity ClaimSchema.TlcCheckRecord

# 反例状態に対する再検査
archsig verify --snapshot tla_ce --target SafeRules.safe_cap
```

- **過大一般化防止（`proof_scope.bounded`）**: 有限の `--bound` / `--param` 下で TLC がエラーなし（`Model checking completed. No error has been found.`）を通過した場合、`tla ingest` は `verdict: "established"`（exit `0`）を返しつつ、必ず **`proof_scope.scope_kind = "bounded_model_check"`** および **`proof_scope.bounded = true`** を付与する。有限境界通過を無条件の全状態証明と混同しないこと。
- **不整合ログ拒否**: mapping の `ir_digest` や変数対応と食い違う不正ログは書き込み前に拒否する（exit `65` / 未対応形式 exit `69`）。
