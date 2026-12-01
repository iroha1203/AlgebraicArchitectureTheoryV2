# Observed 変更計画・組立てループ

## 目次

1. [共通修復問題ループの概要](#1-共通修復問題ループの概要)
2. [同梱の有限・整数ループ例](#2-同梱の有限整数ループ例)
3. [結果の読み方と `inspect --result` 確認コマンド](#3-結果の読み方と-inspect---result-確認コマンド)
4. [担当別モデルの全体組立て（`assemble` / `assemble_map`）](#4-担当別モデルの全体組立てassemble--assemble_map)
5. [変更後の再観測（`reobserve --alignment`）](#5-変更後の再観測reobserve---alignment)

---

## 1. 共通修復問題ループの概要

要求を満たす変更の有無（`output=decision`）と、実際に採用する元割当ての確定（`output=assignment`）では必要な追加観測が異なる。同じ `RepairProblem` を `prepare` で生成し、`observe`・`scopes`・`solve`・`candidate`・`apply`・`check` の順に繋ぐ。

1. `prepare(Law,using=Change,on=Handle,internal=Handle?,inputs=View?,B)`: 変更対象・内部常時変更単位・未観測入力族を固定した `RepairProblem` を作る。
2. `observe(View,on=$p.problem,within=Handle,output=decision|assignment,B)`: 許可した読取り集合から包含極小の必要スロット集合（`plan`）を求める。
3. ソースを読み足して ArchMap を更新し、同じ問いを再実行する。
4. `scopes($p.problem)` で包含極小な修復可能範囲一覧（`ranges`）を求め、`solve($p.problem,within=$r.ranges[0])` で全解集合を得る。
5. `candidate($s.solutions,index=0)` で元座標の `Assignment` を復元し、`apply($c.assignment,in=$s.solutions)` で適用済み `object` を得る。
6. `check(Law,on=$a.object)` で元 Law を再検査し、実コードへ復元・変更後に新 revision を再観測する。

## 2. 同梱の有限・整数ループ例

`cli`・`skill`・`work` を絶対パスへ設定して実行する（以下は架空の仕様例であり、実 OSS の観測結果ではない）。`--out` は毎回未使用のディレクトリ名を指定する。

```sh
loop_script="$skill/scripts/run-common-loop.sh"
sh "$loop_script" "$cli" "$work/finite-missing" finite missing
sh "$loop_script" "$cli" "$work/finite-observed" finite observed "$work/finite-missing"
sh "$loop_script" "$cli" "$work/finite-reobserved" finite reobserved "$work/finite-observed"

sh "$loop_script" "$cli" "$work/integer-missing" integer missing
sh "$loop_script" "$cli" "$work/integer-observed" integer observed "$work/integer-missing"
sh "$loop_script" "$cli" "$work/integer-reobserved" integer reobserved "$work/integer-observed"
```

- **有限例（`finite.*`）**: `Root.h` は外部確認の Bool、要求は `x/y` が `h` に一致、`z` は自由。`missing` では `decision` が追加読取り不要、`assignment` が `Root.h` を要求する。`observed`（`h=true`）では `scopes` が `{x,y}` を返し、`small` は反証（全体 exit `1`）、`wide` で `candidate(index=0)` を選んで `apply`・`check` が成立する。`reobserved`（`h=false`）では `small` も成立し全体 exit `0` になる。
- **整数例（`integer.*`）**: `h/k` を変更し `h = b` を満たす。未観測 `b` は全整数域として保持し仮値で埋めない。`observed`（`b=2`）では `h=2`・`k` 自由の無限族から `candidate(index=0)`（`k=0`）を復元して適用する。`reobserved`（`b=4`）では `h=4` へ更新し再検査する。
- 入力変更後に `--reuse` を渡した際の identity 不一致 `warnings` は、旧結果を採用せず現在入力から再計算した通知である。

## 3. 結果の読み方と `inspect --result` 確認コマンド

- 通常は stdout の `archsig.summary/1`（調査時は `--format human`）で回答 ID・`status`・主要 `outputs` を確認する。
- 追加読取りの実位置や選択内容を詳しく辿る場合は、保存ディレクトリに対して `archsig inspect --result` を使う。

```sh
"$cli" inspect --result "$work/finite-missing" --answer a --format human
```

全量の証明詳細・入力一覧が必要なときだけ `--evidence` を付ける。

- `plan.requirements[].field` が追加観測すべき `(snapshot, subject, field)`、`locations` が Law 内の使用位置を示す。
- `observe` の `refuted` は「許可した読取り集合では目的を決めきれない」ことを意味し、修復不能とは限らない。
- `candidate` の `index=0` は辞書式または整数核順序での 1 候補にすぎず、最適解・唯一解ではない。選択理由は人間と確認する。

## 4. 担当別モデルの全体組立て（`assemble` / `assemble_map`）

担当別の局所モデルと共有個体対から全体対象を構成する場合は `assemble` を、担当別の原始 correspondence から全体写像を構成する場合は `assemble_map` を使う。

```sh
sh "$skill/scripts/run-common-loop.sh" "$cli" "$work/assembled" assembly observed
```

- `assembly.asks` は 2 担当 A/B を全体 G へ構成し、元 Law 検査・共有個体所属・局所対応の全体写像構成を実行する（全回答 `established`、exit `0`）。
- 局所修復済みの状態を使う場合は `local.<parameter>=$applyId.object`、有限の構造設計候補を切り替える場合は `design.<parameter>=$applyId.object` を明示する。
- 構成後の `$a.object` は `check`/`evaluate`/`localize`/後続 `prepare` の `on` へ渡せる。
- `compose`/`compare` へ渡す写像作用は `$m.configuration_map`（`ConfigurationMap`）、全体構成の検査まとめは `$m.map`（`ModelMapAssembly`）を使う。
- 局所で成立した Law を全体の成立へ読み替えず、構成後の全体 `object` に対して元 Law を検査する。

## 5. 変更後の再観測（`reobserve --alignment`）

組立てを含むモデルの変更前後を一括照合する場合は、`archsig reobserve` へ `--alignment ALIGNMENT_JSON` を渡す。

```json
{
  "before_snapshot": "before",
  "after_snapshot": "after",
  "reading": "Assembly",
  "assembly": "joined",
  "subjects": [["A", "A2"], ["B", "B"], ["G", "G"]],
  "candidates": [{"participant": "a", "previous_candidate": "pick", "current_solve": "solveIt"}]
}
```

```sh
"$cli" reobserve \
  --before-archmap "$work/before.archmap.json" --before-ask-file "$work/before.asks" \
  --atom-definition "$work/definitions.json" --law "$work/laws.law" \
  --archmap "$work/after.archmap.json" --ask-file "$work/after.asks" \
  --alignment "$work/alignment.json" --out "$work/reobserve-assembly"
```

出力の `assembly.candidates[].status`（`retained` / `excluded` / `undetermined`）は候補番号ではなく現在の元 Assignment の所属によって判定される。`assembly.observations` で前回 `needed` だったスロットが現在観測されたかを確認し、未観測が残れば `layout_missing` / `missing` を辿る。
