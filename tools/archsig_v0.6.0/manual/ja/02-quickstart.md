# 第 2 章: クイックスタート

この章では、リリースバンドルの展開・動作確認から始めて、**ルート A（AI エージェント＋同梱 SKILL を使う方法）** と **ルート B（CLI を直接実行して一周する方法）** の 2 通りの始め方を説明します。

---

## 2.1 バンドルの展開と疎通確認

リリースアーカイブを展開したディレクトリを `bundle`、作業用の一時出力先を `work` として変数に固定します。作業出力先 `work` は、対象リポジトリ外、または `.gitignore` で除外されたディレクトリにしておくのが安全です。

```sh
bundle='/path/to/extracted-bundle'
work='/tmp/archsig-quickstart'
cli="$bundle/bin/archsig"          # Windows の場合は "$bundle/bin/archsig.exe"
skill="$bundle/skills/archsig-observe"

mkdir -p "$work"
"$cli" version
```

次のような JSON が返り、終了コードが `0` であれば準備完了です（`version` には使用中のバイナリ版が表示されます）。

```json
{"product":"archsig","version":"0.6.0","semantics":["archsig/0.6.0"]}
```

コマンド一覧や個別コマンドのヘルプは、入力ファイルなしでいつでも確認できます。

```sh
"$cli" --help
"$cli" help run
```

---

## 2.2 同梱アセットによる一括動作確認（任意）

バンドル内のバイナリとサンプルアセットが一通り正常に動くか確かめたい場合は、同梱の検証スクリプトを実行します。Python などの外部ランタイムは不要です。

```sh
sh "$skill/scripts/verify-assets.sh" "$cli" "$work/verify-assets"
```

すべての検証ステップが通過し終了コード `0` で完了すれば、バンドル内の実行環境は正常です。

---

## 2.3 ルート A（推奨）: AI エージェント＋同梱 SKILL で始める

日常の開発では、人間が JSON や Law DSL を手書きするのではなく、**同梱 SKILL（`skills/archsig-observe/SKILL.md`）を AI エージェントに読み込ませて駆動する** のが標準の使い方です。

### 1. AI エージェントへパスを伝える

お使いの AI エージェント（コーディングエージェントや CLI エージェント）に、次の 4 つのパスを明示して SKILL の使用を指示します。

- 同梱 SKILL: `<bundle>/skills/archsig-observe/SKILL.md`
- 実行バイナリ: `<bundle>/bin/archsig`
- 対象リポジトリ: `/path/to/your-repo`（固定したいブランチまたは commit）
- 作業出力先: `/path/to/work-dir`（対象リポジトリ外、または `.gitignore` で除外されたディレクトリを推奨）

### 2. 「4 つ組」で依頼を伝える

エージェントへの最初の依頼では、次の 4 点を短く伝えると精度が上がります。

```text
<bundle>/skills/archsig-observe/SKILL.md に従って、
<bundle>/bin/archsig を使い、出力は /tmp/archsig-work に保存してください。

対象リポジトリ: /path/to/your-repo（対象: src/billing/ 配下の請求処理）
1. 現状の実装: 請求確定とキャンセルの操作・状態更新を観測してほしい
2. 保存するルール（Law）: 確定済み請求は再更新されないこと、合計金額が負にならないこと
3. 許容変更: 割引計算の係数と状態遷移ガードの調整は許可する
4. 目的条件: 現状のルール整合性を検証し、違反があれば修正候補を出してほしい
```

エージェントは SKILL の手順に従い、スキーマ作成 → 観測 → 検証 → 鮮度照合を自動で進め、人間判断が必要なポイントだけを確認に返します。詳しい運用と 4 つの判断ポイントは [第 3 章（同梱 SKILL ガイド）](03-bundled-skill.md) を参照してください。

---

## 2.4 ルート B: CLI を直接実行して一周する

スクリプト組み込み、CI 連携、あるいはツール内部の動作把握のために、同梱サンプルアセット（`skills/archsig-observe/assets/cli-workflow/`）を使って基本コマンドを一周させてみましょう。

> 以下のアセットは動作を確認するための架空の最小仕様例です。

```sh
sample="$skill/assets/cli-workflow"
```

### ステップ 1: スキーマの digest を確認する（`digest`）

Atom 定義ファイルから、名前空間・版・canonical SHA-256 digest を算出します。Law や ArchMap の `digest` 欄にはこの値をそのまま設定します。

```sh
"$cli" digest --atom-definition "$sample/workflow.atoms.json" --format pretty
```

### ステップ 2: 3 つの基本入力を静的検査する（`check`）

構文・型・バージョン・digest・参照整合性を検査します（まだ問いの計算は行いません）。

```sh
"$cli" check \
  --atom-definition "$sample/workflow.atoms.json" \
  --law "$sample/workflow.law" \
  --archmap "$sample/workflow.archmap.json" \
  --format human
```

エラーがなければ終了コード `0` を返します。

### ステップ 3: 宣言と未観測スロットを確認する（`inspect`）

どのルールや対象（subject）が登録されており、どの値が未観測のままかを一覧表示します。

```sh
"$cli" inspect \
  --atom-definition "$sample/workflow.atoms.json" \
  --law "$sample/workflow.law" \
  --archmap "$sample/workflow.archmap.json" \
  --format human
```

### ステップ 4: 問いを実行して結果を保存する（`run`）

プロジェクトマニフェスト（`project.json`）または `--ask` / `--ask-file` で問いを実行します。`--out` に未使用ディレクトリを指定すると、全量の結果（`result.json`）と入力スナップショット（`inputs/`）が保存されます。

```sh
"$cli" run \
  --project "$sample/project.json" \
  --ask-file "$sample/queries.asks" \
  --format human \
  --out "$work/run-1"
```

このサンプル（`queries.asks`）では、値の読み取り（`evaluate`）、ルール検査（`check`）、SHIGURE による保存性検証・修正パラメータ求解（`shigure_preservation` / `shigure_solve`）、さらに未観測スロットの特定（`needed($sh_solve_miss)`）を 1 回の `run` で混在実行しています。未観測値を含む問い（`sh_solve_miss`）があるため、全体は `undetermined` を含む状態（終了コード `2`）となり、`need_sh` が不足している観測項目を返します。

### ステップ 5: 保存済み結果から特定の回答と根拠を抽出する（`inspect --result`）

```sh
"$cli" inspect --result "$work/run-1" --answer sh_solve_ok --evidence --format human
```

### ステップ 6: ソースファイルとの鮮度を照合する（`evidence --all`）

ArchMap に記録されたファイル SHA-256 と UTF-8 バイト範囲が、現在のローカルファイルと一致するかを一括検証します。

```sh
"$cli" evidence \
  --archmap "$sample/workflow.archmap.json" \
  --root "$sample" \
  --all \
  --format human
```

全ファイルが一致していれば `all_fresh: true`（終了コード `0`）になります。実ファイルが書き換わっていると終了コード `1` で古い Atom を報告します。

### ステップ 7: 変更後の再検証で前後を比較する（`reobserve`）

コードや観測を更新したあとは、変更前と変更後の ArchMap を並べて `reobserve` で比較します。

```sh
"$cli" reobserve \
  --before-archmap "$sample/workflow.archmap.json" \
  --before-ask 'bal=check(Workflow.balanced,bind.s=@v1/acc1)' \
  --before-ask 'sh=shigure_solve(Workflow.adjust,snapshot=v1,bind.Ledger=@v1/acc2)' \
  --atom-definition "$sample/workflow.atoms.json" \
  --law "$sample/workflow.law" \
  --archmap "$sample/workflow-v2.archmap.json" \
  --ask 'bal=check(Workflow.balanced,bind.s=@v1/acc1)' \
  --ask 'sh=shigure_solve(Workflow.adjust,snapshot=v1,bind.Ledger=@v1/acc2)' \
  --format human \
  --out "$work/reobserve-1"
```

これで「定義 → 検査 → 実行 → 結果確認 → 鮮度検証 → 変更後再検証」の基本サイクルを一周できました。

---

前章: [第 1 章: 概要と基本概念](01-overview.md) | [目次](README.md) | 次章: [第 3 章: 同梱 SKILL（`archsig-observe`）ガイド](03-bundled-skill.md)
