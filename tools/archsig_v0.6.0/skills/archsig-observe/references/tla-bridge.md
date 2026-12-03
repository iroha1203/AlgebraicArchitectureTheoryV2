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

設計案（snapshot / subject）ごとに、`reading` 内の状態変数・許容変更（`change`）・必須保存ルール（`law required`）を `.tla` / `.cfg` / `tla-mapping.json` へ書き出す。`Z` 型の状態フィールドと `change` パラメータには必ず明示的な有限境界（`--bound` / `--param`）を与える。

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
  --check-deadlock false \
  --out "$work/tla-cand-a" \
  --create-parents --overwrite
```

出力される 3 ファイル:

- `<Module>.tla`: `VARIABLES`, `TypeOK`, `Init`, 各 `Action_<change>`, `Next`, 各 `Inv_<law>` を含む TLA+ 仕様
- `<Module>.cfg`: `INIT`, `NEXT`, `CHECK_DEADLOCK`, `INVARIANT TypeOK`, 各 `INVARIANT Inv_<law>` を含む TLC 設定
- `tla-mapping.json`（`archsig.tla-mapping/1`）: ArchSig の宣言・フィールド・不変条件と TLA+ 識別子の対応表、`correspondence_kind`（`finite_model_bounded` / `exact_finite_domain`）、および全仮定（`assumptions[]`）

## 3. TLC を実行して成立・反例トレースを記録する

Java と `tla2tools.jar` が利用できる環境では、生成した `.tla` / `.cfg` に対して TLC を実行し、標準出力・標準エラー出力を `tlc.log` へ保存する（反例検出時の TLC 終了コードは非 0 になるため、ログを保持して次段へ渡す）。

```sh
java -XX:+UseParallelGC -cp /path/to/tla2tools.jar tlc2.TLC \
  -workers 1 -deadlock \
  -config "$work/tla-cand-a/ClaimNonAtomic.cfg" \
  "$work/tla-cand-a/ClaimNonAtomic.tla" > "$work/tla-cand-a/tlc.log" 2>&1 || true
```

（デッドロック検査を有効にする場合は `-deadlock` を付けず、`--check-deadlock true` で生成した `.cfg` をそのまま使う。）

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

# 2. 還流した TLC ログ・対応表の SHA-256 と UTF-8 byte span の鮮度照合
"$cli" evidence --archmap "$work/observation-after-tla.json" --root "$work" --all

# 3. 元の設計ルールで反例最終状態を再検証し、設計案絞り込み Law で候補を選別
"$cli" run \
  --atom-definition "$work/definitions.json" \
  --law "$work/laws.law" \
  --archmap "$work/observation-after-tla.json" \
  --ask 'ce=check(ClaimNonAtomic.withinCapacity,bind.s=@tla_cand_a/state_a_ce)' \
  --ask 'sel=check(ClaimSelection.candidateSurvivesBoundedCheck,bind.r=@tla_cand_a/rec_cand_a)' \
  --ask 'guard=check(ClaimSelection.noOvergeneralization,bind.r=@tla_cand_a/rec_cand_a)' \
  --out "$work/run-after-tla"
```

還流後の確認ポイント:

- **反例検出時（`verdict: "counterexample_found"`）**:
  - TLC 反例トレース最終状態の生値が元の entity の subject（`<subject>_ce`）へ書き戻されるため、元の Law に対する `check` が ArchSig 自身の計算として `refuted` と型付き反例を返す（結論を直接注入しない）。
  - `Origin.kind = "runtime_observation"` と `tlc.log` 内の UTF-8 byte span が付与され、`evidence --all` で改ざんや陳腐化を検出できる。
- **有限モデル通過時（`verdict: "bounded_pass"` / `"exact_finite_pass"`）**:
  - `states_generated`・`distinct_states`・`counterexample_length = 0`・`is_bounded_scope`・`universal_proof_claimed = false` が記録され、設計案絞り込み Law が成立する。

## 5. 適用境界・fail-closed 動作と過大一般化の禁止

次の入力・ログは近似や黙認を行わず、明示的なエラーまたは反証として扱う。

- **未観測フィールド（exit `65`）**: 対象 subject に欠測フィールドがある場合、`tla export` は `0`/`false` で埋めず停止する。
- **整数境界の未指定（exit `65`）**: `Z` 型フィールドまたは `Z` 型 `change` パラメータに `--bound` / `--param` がない場合、`tla export` は停止する。
- **未対応の型・構文（exit `69`）**: 非スカラー型（`Ref`/`List`/`Set`/`Map`/`Option`/`Data`/`Term`/`Q`/`Fp`/`Text`）や量化・`match`・`let`・関数呼出しを含む宣言は近似せず停止する。
- **不完全・異常終了した TLC ログ（exit `65`）**: 完了行や状態数サマリが欠けたログ、構文エラーや中断ログを `tla ingest` は通過扱いせず拒否する。
- **有限モデル通過の過大一般化禁止**: `finite_model_bounded` の TLC 通過は明示した境界・仮定の下での結果であり、`universal_proof_claimed` を `true` にして一般証明と主張してはならない（過大一般化防止 Law により `refuted` として検出する）。
