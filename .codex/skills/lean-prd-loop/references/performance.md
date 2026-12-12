# Lean ビルド性能と高速化

大規模 Lean 形式化では、elaboration 負荷・カーネルの `isDefEq` 滞留・heartbeat 引き上げ・広すぎる import が積み重なると CI が終わらなくなる。Phase 1 の設計から Phase 2 の各 PR まで、次を基準に性能を守る。

## 基準

- **`elaboration` と `type checking`（カーネル）の両方を見る**: `maxHeartbeats` に引っかからなくても、カーネルの `isDefEq` 展開だけで 1 ファイル数分かかることがある。`-Dprofiler=true` で `type checking` 時間も確認する。
- **単一ファイルの時間ゲート（PR 前必須）**: 非集約の単一ファイルは **目安 15 秒以内・上限 30 秒** とする。30 秒超、または最後の tactic 後に `type checking` が滞留するファイルは PR を出さず、下の「重いときの直し方（抽象コア分離・ファイル分割・`simp only` 固定）」で 30 秒以内へ落としてから PR にする（worker が自力で直せなければ親へ返す）。
- **`maxHeartbeats` / `maxRecDepth`**: 既定値（`200000`）で通すのを原則とし、`maxRecDepth` の引き上げは使わない。引き上げで逃げずプロファイルで原因を潰す。どうしても残る宣言は最小件数に留め、直前に理由コメントを書き、PR 本文に一覧で載せる。
- **import 最小化とキャッシュ保護**: 広域 import（`import Mathlib` 等）を避け、必要な葉モジュールだけ import する。多くの上流依存が集まる土台ファイルには重い `Mathlib` 葉（`AlgebraicGeometry` / `MvPolynomial` 等）を不用意に引き込まず、変更頻度を抑えて CI の差分ビルドキャッシュを守る。単一集約ファイル（`AxiomAudit.lean` 等）の肥大化も放置しない。

## 重いときの直し方

- **カーネル `isDefEq` が巨大定義を展開してしまう（`type checking` が重いとき）**:
  - 具体的な重い構造（`GlueData` / `Limits.colimit` / テンソル積上の `ModuleCat` 等）の上で `change` や圏論図式を直接証明せず、一般の環・スキーム・対象に抽象化した補題（抽象コア）で証明してから具体構造へ適用する。
  - 自由変数と非 `rfl` 等式を残したまま高階構成を展開させず、証明冒頭で `subst` して `rfl` 上に落としてから書き換える。
  - 証明項だけが異なる依存引数（`f h` vs `f h.symm.symm` 等）をカーネルの暗黙照合に任せず、`Subsingleton.elim` + `congrArg` で明示的に橋渡しする。
- **`simp` / `aesop` が重い**: `simp?` で最小集合を拾って `simp only [...]` に固定する。等式変形は `rw [...]` や `calc` に落とす。
- **定義の展開・長い証明が重い**: 公開 `def` / `structure` に `@[simps]`・`ext`・計算補題を揃え、下流で `unfold` / `dsimp [Def]` を繰り返さない。必要に応じて `structure` 包装や `@[irreducible]` で展開を抑える。長い証明の途中ステップは `private lemma` へ切り出し、値の中身が不要な中間事実は `let` ではなく `have` を使う。
- **型クラス探索（`synthInstance`）が詰まる**: `letI` / `haveI` のスコープを最小に閉じ、遅い呼び出しに型注釈や `@foo ...` の明示引数を与える。既存インスタンスと競合するローカル instance を避ける。
- **具体例・反例と並列性**: `NormNum` 等の計算を伴う具体例・反例は本体モジュールと別ファイルに分け、共通の薄い定義から横に広がる依存構成を保つ。

## 計測・プロファイル

PR 前に変更・新規ファイルで確認し、重いファイルの計測結果とオプション指定件数を PR 本文に載せる。ファイルを編集せず CLI フラグでプロファイルすると、オプションの消し忘れを防げる。

```bash
# 単一ファイルの時間・elaboration / type checking 内訳
/usr/bin/time -p lake env lean -Dprofiler=true -Dprofiler.threshold=500 <target-file>

# 型クラス探索の詰まりを調べる場合
lake env lean -Dtrace.profiler=true -Dtrace.Meta.synthInstance=true <target-file>

# オプション残存・広域 import 確認（profiler / trace.* はコミット前に必ず 0 件）
rg -n "set_option\s+(maxHeartbeats|maxRecDepth|synthInstance|profiler|trace\.)" <changed-files>
rg -n "^import\s+Mathlib(\s|$)" <changed-files>
```

## CI 時間の悪化防止と節目の振り返り

- **PR ごとの CI 増分チェック**: 差分ビルド工程が 5 分超に跳ね上がった場合や全体所要時間が直近 `main` より 2 分以上増えた場合は、単体の計測と CI の Build 時間・再コンパイル数・キャッシュ再利用数を分けて確認する。未計測は明記し、キャッシュ条件が違う実行の時間差だけで証明の性能劣化と判定しない。主因に応じて重い証明や上流 import を改善する。
- **節目の点検**: 章・部の切れ目で、CI 実行時間の推移・`maxHeartbeats` 件数・最も重いファイル群・キャッシュの効き方を確認する。CI 完走を脅かす傾向があれば、次の機能追加より先に性能改善（抽象コア分離・import 最小化・単一集約ファイルの分割）を自走で入れてから先へ進む。
