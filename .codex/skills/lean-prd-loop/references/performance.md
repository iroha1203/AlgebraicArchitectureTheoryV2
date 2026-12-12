# Lean ビルド性能と高速化

大規模 Lean 形式化では、elaboration 負荷・カーネルの `isDefEq` 滞留・heartbeat 引き上げ・広すぎる import が積み重なると CI が終わらなくなる。Phase 1 の設計から Phase 2 の各 PR まで、次を基準に性能を守る。

## 基準

- **`elaboration` と `type checking`（カーネル）の両方を見る**: `maxHeartbeats` に引っかからなくても、カーネルの `isDefEq` 展開だけで 1 ファイル数分かかることがある。`-Dprofiler=true` で `type checking` 時間も確認する。
- **単一ファイルの時間ゲート（PR 前必須）**: 非集約の単一ファイルは **目安 15 秒以内・上限 30 秒** とする。30 秒超、または最後の tactic 後に `type checking` が滞留するファイルは PR を出さず、下の「重いときの直し方（抽象コア分離・ファイル分割・`simp only` 固定）」で 30 秒以内へ落としてから PR にする（worker が自力で直せなければ親へ返す）。
- **`maxHeartbeats` / `maxRecDepth`**: 既定値（`200000`）で通すのを原則とし、`maxRecDepth` の引き上げは使わない。引き上げで逃げずプロファイルで原因を潰す。どうしても残る宣言は最小件数に留め、直前に理由コメントを書き、PR 本文に一覧で載せる。
- **import 最小化とキャッシュ保護**: 広域 import（`import Mathlib` 等）を避け、必要な葉モジュールだけ import する。多くの上流依存が集まる土台ファイルには重い `Mathlib` 葉（`AlgebraicGeometry` / `MvPolynomial` 等）を不用意に引き込まず、変更頻度を抑えて CI の差分ビルドキャッシュを守る。単一集約ファイル（`AxiomAudit.lean` 等）の肥大化も放置しない。

## 上流を編集する前の確認

既存の定義、可視性、import を変更する前に、最新の基準 commit で参照元を調べる。以下はリポジトリ直下で行う。スクリプトは Git と記録を読み、Lean を起動しない。

```bash
tool=.codex/skills/lean-prd-loop/scripts/lean_pr.py
python3 "$tool" impact origin/main "$path"
```

複数パスも指定できる。各件数は自身を含み、全体は重複を除く。トップレベルの入口も含めて `Formal` 内の import を逆向きにたどった見積もりで、実際の再ビルド数は CI ログで測る。広く参照されるファイルでは公開済み API の利用、下流での補題の証明、共有箇所の変更をまとめる案を先に比較し、上流の変更が必要なら理由と影響件数を残す。

## 単体記録の集計

PR 前、修正後、main 同期後、再開時は、対象を commit に固定して一覧を再生成する。未コミット分は含まれない。`base` は最新の対象ブランチ、`head` は対象 commit、`logs` は単体記録のディレクトリ。相手がいれば `--peer "$other_head"` を件数分追加する。

```bash
mkdir -p .tmp
tool=.codex/skills/lean-prd-loop/scripts/lean_pr.py
python3 "$tool" report "$base" "$head" --receipts "$logs" > .tmp/lean-pr.json
```

- 初回は `--receipts` を省ける。各 head と base の merge base からの差分を使う。`files` の `change` は新規・改名先を `added`、既存変更を `modified` とする。import だけの入口と AxiomAudit は `shared`、削除・改名前は `removed` に分ける。`overlap` は `Formal.lean` と `Formal/` 以下の Lean ファイルに限って peer と重なるパスを示す。他の変更や未指定の PR・予定パスは [統合前に別途照合する](integration.md#共有ファイルの順番)。
- 計測前に対象と依存ソースが固定した commit に一致し、使うビルド済み依存もそのソースに対応することを確かめる。対象1件の計測ごとに次の形式で JSON を1ファイル保存する。`has_sorry_dependency` は検査で判明した結果を入れ、不明なら `null` とする。対象の SHA-256 は計測直前・直後に実ファイルで採り、`inputs_sha256` は**計測時点**の一覧から取る。事後に最新の値を古いログに書き足さない。

```json
{"target":"Formal/Example.lean","sha256":"計測前の値","source_after":"計測後の値","inputs_sha256":"計測時の値","exit":0,"extra_options":[],"seconds":4.25,"has_sorry_dependency":false}
```

- `inputs_sha256` は対象・推移的な Formal 依存の各ソースと toolchain・Lake 設定・manifest のハッシュから生成する。ソースの静的照合なので使用した実行環境、生成物、特殊な import、集約の区分は別途確認する。入口に宣言もある場合は分類を点検し、集約をローカルで実行しない。
- `matched` は固定した head での記録の一致を示す。共通祖先から base 側で対象・推移依存・設定が変わった場合は `sync_required` と `changed_on_base` を確認し、同期後に再集計する。統合予定 tree の CI は別に確認する。
- `pending`、`overlap`、`head_in_base` のいずれかがあれば終了値1、実行エラーは2。`head_in_base` は対象が基準に含まれ、差分が空であることを示す。過去の PR は実マージの第1親を base、第2親を head にして照合する。未計測と結果不明はゼロ扱いしない。`verify_inputs` は旧ログ・探索用ログ・依存不一致などを示す。計測時の依存・検証条件とログの対応を独立に確認できる場合だけ根拠を添えて使う。`incomplete` は未記録、`check_failed` は検証失敗・上限超過・条件違反を含むので、欠けた項目を確認し、失敗は原因を直す。複数候補は現行の記録を選別する。証拠が不足した対象だけを親が個別に確認し、全件実行のループに渡さない。
- PR 本文の件数、最長時間、上限変更とその理由、公開・監査登録数を最終差分と照合して更新する。`maxHeartbeats_hits` は変更ファイル内の文字列の候補。単体対象が0件のときは対象外と明記し、対象があるのに `max_seconds` が未確定ならそのまま合格にしない。集計はカーネル監査や内容査読を代替しない。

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

PR 本文には追加オプションなしの単体計測結果とオプション指定件数を載せる。集計用の `--receipts` ディレクトリには通常計測（`extra_options` は `[]`）だけを保存する。診断用の profiler・trace のログは別のディレクトリに保存し、通常計測と混ぜない。

```bash
# 集計用の通常計測。親が指定した非集約ファイル1件の real 秒を記録する
/usr/bin/time -p lake env lean <target-file>

# 以下は診断用。elaboration / type checking 内訳
/usr/bin/time -p lake env lean -Dprofiler=true -Dprofiler.threshold=500 <target-file>

# 型クラス探索の詰まりを調べる場合
lake env lean -Dtrace.profiler=true -Dtrace.Meta.synthInstance=true <target-file>

# オプション残存・広域 import 確認（profiler / trace.* はコミット前に必ず 0 件）
rg -n "set_option\s+(maxHeartbeats|maxRecDepth|synthInstance|profiler|trace\.)" <changed-files>
rg -n "^import\s+Mathlib(\s|$)" <changed-files>
```

## CI 時間の悪化防止と節目の振り返り

- PR の統合予定 tree とマージ後の main を別行で記録する。各行に commit・tree・job URL・全体秒数・Build 秒数・再ビルド件数・キャッシュ再利用件数を残す。SHIGURE ではビルド後の `SHIGURE audit stamps verified` の `freshly built` と `reused from verified cache` を使う。`SHIGURE cache prune` の `kept` はビルド前の保持数であり、保持後に再ビルドするものも含む。記録がない項目は未計測とする。
- **PR ごとの CI 増分チェック**: 差分ビルド工程が 5 分超に跳ね上がった場合や全体所要時間が直近 `main` より 2 分以上増えた場合は、単体の計測と CI の Build 時間・再コンパイル数・キャッシュ再利用数を分けて確認する。未計測は明記し、キャッシュ条件が違う実行の時間差だけで証明の性能劣化と判定しない。主因に応じて重い証明や上流 import を改善する。
- **節目の点検**: 章・部の切れ目で、CI 実行時間の推移・`maxHeartbeats` 件数・最も重いファイル群・キャッシュの効き方を確認する。CI 完走を脅かす傾向があれば、次の機能追加より先に性能改善（抽象コア分離・import 最小化・単一集約ファイルの分割）を自走で入れてから先へ進む。
