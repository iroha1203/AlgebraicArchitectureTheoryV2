# TLA+（TLC）との双方向連携手順

## 目次

1. [役割分担と単体完結の維持](#1-役割分担と単体完結の維持)
2. [ArchSig から TLA+ 仕様と対応表を導出する（`archsig tla export`）](#2-archsig-から-tla-仕様と対応表を導出するarchsig-tla-export)
3. [TLC を実行して成立・反例トレースを記録する](#3-tlc-を実行して成立反例トレースを記録する)
4. [TLC 結果と反例を ArchMap へ還流し再検証する（`archsig tla ingest`）](#4-tlc-結果と反例を-archmap-へ還流し再検証するarchsig-tla-ingest)
5. [適用境界・fail-closed 動作と過大一般化の禁止](#5-適用境界fail-closed-動作と過大一般化の禁止)

---

## 1. 役割分担と単体完結の維持

ArchSig 単体は設計ルール検査・修復案探索・影響範囲分析・競合トリアージを担い、複数ワーカーの並行インターリービング・到達可能性・デッドロックといった状態遷移の検査は後段の TLA+（TLC）へ接続して補完する。

- **任意の着脱可能レイヤ**: TLA+ / Java / TLC が未導入の環境でも、ArchSig 単体の全機能と `archsig tla export` / `archsig tla ingest` 自体はそのまま動作する。
- **言語非依存**: 入力は ArchSig の 3 つの基本入力（Atom 定義・Law・ArchMap）と TLA+ 仕様・TLC ログのみであり、実装コードの言語に依存しない。
- **有限モデル範囲の明示**: TLC で検証できたのは明示した有限境界・仮定の下での到達状態空間に限られる。有限モデル通過を無条件の一般証明へ読み替えない。

## 2. ArchSig から TLA+ 仕様と対応表を導出する（`archsig tla export`）

設計案（snapshot / subject）ごとに、ルールセット（`reading`）内の状態変数・許容変更（`change`）・必須保存ルール（`law required`）を `.tla` / `.cfg` / `tla-mapping.json` へ書き出す。`Z` 型の状態フィールドと `change` パラメータには必ず明示的な有限境界（`--bound` / `--param`）を与える。

```sh
"$cli" tla export \
  --atom-definition "$work/definitions.json" \
  --law "$work/laws.law" \
  --archmap "$work/observation.json" \
  --reading ClaimNonAtomic \
  --snapshot cand_a \
  --subject state_a \
  --module ClaimNonAtomic \
  --bound w1_phase=0..2 \
  --bound w2_phase=0..2 \
  --bound claimed=0..2 \
  --bound capacity=1..1 \
  --check-deadlock true \
  --out "$work/tla-cand-a" \
  --create-parents --overwrite
```

出力される 3 ファイル（一時ディレクトリ経由で原子的に公開）:

- `<Module>.tla`: `VARIABLES`, `vars`, `TypeOK`, `Init`, 各 `Action_<change>`, `Next`, `Spec`, 各 `Inv_<law>` を含む TLA+ 仕様（予約語・`vars`・`Spec`・モジュール名・状態変数と衝突する識別子は自動退避）
- `<Module>.cfg`: `INIT`, `NEXT`, `CHECK_DEADLOCK`, `INVARIANT TypeOK`, 各 `INVARIANT Inv_<law>` を含む TLC 設定
- `tla-mapping.json`（`archsig.tla-mapping/1`）: ArchSig の宣言・フィールド・不変条件と TLA+ 識別子の対応表、`source_origin_mode`、`correspondence_kind`（`finite_model_bounded` / `exact_finite_domain`）、`bounded_variable_count`、および全仮定（`assumptions[]`）

## 3. TLC を実行して成立・反例トレースを記録する

Java と `tla2tools.jar` が利用できる環境では、生成した `.tla` / `.cfg` に対して TLC を実行し、標準出力・標準エラー出力を `tlc.log` へ保存する（反例検出時の TLC 終了コードは非 0 になるため、ログを保持して次段へ渡す）。

```sh
java -XX:+UseParallelGC -cp /path/to/tla2tools.jar tlc2.TLC \
  -workers 1 \
  -config "$work/tla-cand-a/ClaimNonAtomic.cfg" \
  "$work/tla-cand-a/ClaimNonAtomic.tla" > "$work/tla-cand-a/tlc.log" 2>&1 || true
```

（デッドロック検査を無効にする場合は `--check-deadlock false` で `.cfg` を生成し、必要に応じて `-deadlock` を付ける。）

## 4. TLC 結果と反例を ArchMap へ還流し再検証する（`archsig tla ingest`）

保存した `tlc.log` と `tla-mapping.json` を元の ArchMap へ取り込み、鮮度検証と再計算を実行する。

```sh
# 1. TLC ログと反例最終状態を根拠付きで ArchMap へ還流
"$cli" tla ingest \
  --mapping "$work/tla-cand-a/tla-mapping.json" \
  --tlc-log "$work/tla-cand-a/tlc.log" \
  --archmap "$work/observation.json" \
  --root "$work" \
  --snapshot-id tla_cand_a \
  --record-entity ClaimModel.TlaCheckRecord \
  --record-subject rec_cand_a \
  --out "$work/observation-after-tla.json" \
  --create-parents --overwrite

# 2. 還流した TLC ログ・対応表の SHA-256 鮮度照合
"$cli" evidence --archmap "$work/observation-after-tla.json" --root "$work" --all

# 3. 元の設計ルールで反例最終状態を再検証し、設計案絞り込み・過大一般化防止 Law で評価
"$cli" run \
  --atom-definition "$work/definitions.json" \
  --law "$work/laws.law" \
  --archmap "$work/observation-after-tla.json" \
  --ask 'ce=check(ClaimNonAtomic.withinCapacity,bind.s=@tla_cand_a/state_a_ce)' \
  --ask 'sel=check(ClaimSelection.candidateSurvivesBoundedCheck,bind.r=@tla_cand_a/rec_cand_a)' \
  --ask 'unbounded=check(ClaimSelection.unboundedDomainExhausted,bind.r=@tla_cand_a/rec_cand_a)' \
  --out "$work/run-after-tla"
```

還流後の確認ポイント:

- **事実の区分と取得手段（`Origin.mode` / `Origin.kind`）**: TLC モデル検査結果は実装コード観測（`observed`）へ付け替えず、元 snapshot が `specification` なら `specification`、それ以外は `proposed` とし、`Origin.kind = "runtime_observation"` と `tlc.log` 内 UTF-8 byte span・SHA-256 を付与する。
- **不変条件違反時（`verdict: "counterexample_found"`, `correspondence_kind: "counterexample_refutation"`）**:
  - 反例トレース最終状態（初期状態違反を含む）の生値が元の entity の subject（`<subject>_ce`）へ書き戻され、元の Law に対する `check` が ArchSig 自身の計算として `refuted` と型付き反例を返す（結論を直接注入しない）。
- **境界超過時（`verdict: "bound_exceeded"`, `correspondence_kind: "bound_exceeded"`）**:
  - `TypeOK` 違反は設計ルール反証と区別され、`type_ok_violated = true` として記録される。`--bound` を広げて再検証する判断根拠になる。
- **デッドロック検出時（`verdict: "deadlock_found"`, `correspondence_kind: "deadlock_counterexample"`）**:
  - 遷移系のデッドロック到達状態を `<subject>_ce` と `deadlock_found = true` として記録し、単一状態の `law required` 違反と区別する。
- **有限モデル通過時（`verdict: "bounded_pass"` / `"exact_finite_pass"`）**:
  - `states_generated`・`distinct_states`・`depth`・`counterexample_length = 0`・`deadlock_found = false`・`type_ok_violated = false`・`bounded_variable_count` の原始観測値のみが記録される。`bounded_variable_count > 0` の場合、`unboundedDomainExhausted` は ArchSig 自身が `refuted` と計算し、有限通過の過大一般化を防ぐ。

## 5. 適用境界・fail-closed 動作と過大一般化の禁止

次の入力・ログは近似や黙認を行わず、明示的なエラーまたは反証として扱う。

- **未観測フィールド（exit `65`）**: 対象 subject に欠測フィールドがある場合、`tla export` は `0`/`false` で埋めず停止する。
- **整数境界の未指定・重複矛盾・未使用指定（exit `65`）**: `Z` 型フィールドまたは `Z` 型 `change` パラメータに `--bound` / `--param` がない場合、短名/完全名が矛盾重複した場合、存在しない対象や `Bool` 型へ指定した場合は停止する。
- **未対応の版・型・構文（exit `69`）**: 未対応の `format` / `semantics`、および非スカラー型（`Ref`/`List`/`Set`/`Map`/`Option`/`Data`/`Term`/`Q`/`Fp`/`Text`）や量化・`match`・`let`・関数呼出しを含む宣言は近似せず停止する。
- **不完全・不整合な TLC ログ（exit `65`）**: モジュール名不一致（別モデルログのすり替え）、未登録不変条件違反、連結ログ・複数エラー・未知 `Error:` 行、通過時の `states left on queue != 0`、状態数サマリ欠落や変数割当が空の `State` ブロック、中断ログを `tla ingest` は拒否する。
- **有限モデル通過の過大一般化禁止**: `finite_model_bounded`（`bounded_variable_count > 0`）の TLC 通過は明示した境界・仮定の下での結果であり、`unboundedDomainExhausted` のような Law による原始値評価および対応表・`Origin.note` の記録によって無条件の一般証明と区別する。
