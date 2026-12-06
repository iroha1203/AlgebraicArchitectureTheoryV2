# 第 6 章: CLI コマンド・問いリファレンス

この章では、ArchSig の全 11 サブコマンド、共通オプション、目的別に整理した全 44 問い、および混在実行とハンドル参照の書き方をまとめます。

---

## 6.1 全 11 サブコマンド一覧

すべてのオプションは `--flag value` と `--flag=value` の両形式を受け付けます（`inspect` は入力検査と保存結果抽出の 2 モードがあるため 2 行に分けて記載しています）。

| サブコマンド | 概要 | 代表的な構文 |
| --- | --- | --- |
| `digest` | Atom 定義の manifest と canonical SHA-256 digest を出力する | `archsig digest --atom-definition D ... [--project FILE]` |
| `check` | Atom 定義・Law・ArchMap の構文・型・digest・参照を静的検査する（計算しない） | `archsig check --atom-definition D ... --law L [--archmap A] [--project FILE] [--out DIR]` |
| `inspect`（入力） | 入力の宣言・snapshot・subject・未観測スロットを一覧表示する | `archsig inspect --atom-definition D ... [--law L] [--archmap A] [--project FILE]` |
| `inspect`（結果） | 保存済み `result.json`（`archsig.result/4`）から指定回答と証拠を抽出する | `archsig inspect --result DIR [--answer ID ...] [--evidence]` |
| `run` | ルール検査・修復探索・競合の優先度付けなど各種の問いを依存順に実行する | `archsig run --atom-definition D ... --law L --archmap A (--ask 'ID=Q' ... \| --ask-file PATH) [--project FILE] [--out DIR] [--root REPO_DIR]` |
| `reobserve` | 変更前（`--before-*`）と変更後を 1 プロセスで再検証し、判定変化を比較する | `archsig reobserve [--before-atom-definition D ...] [--before-law L] --before-archmap A (--before-ask 'ID=Q' \| --before-ask-file PATH) --atom-definition D ... --law L --archmap A (--ask 'ID=Q' \| --ask-file PATH) [--alignment JSON] [--out DIR]` |
| `evidence` | 指定 Atom またはリポジトリ全体（`--root REPO_DIR --all`）のファイル SHA-256・UTF-8 バイト範囲・行範囲を鮮度検証する | `archsig evidence --archmap A (--atom SNAP/ATOM ... \| --root REPO_DIR --all) [--source ID=FILE ...]` |
| `impact` | `--root` 下の古い観測から、再確認が必要なルール・問いの影響範囲（`invalidation_cone`）を算出する | `archsig impact --atom-definition D ... --law L --archmap A --root REPO_DIR [--ask 'ID=Q' ... \| --ask-file PATH]` |
| `law-fibers` | 完全列挙した有限対応表 JSON について「同じ観測値ならルール判定も一致するか」を検査する | `archsig law-fibers --table TABLE.json` |
| `tla` | `tla export` で TLA+ 仕様（`.tla`/`.cfg`/対応表）を導出し、`tla ingest` で TLC ログと反例を ArchMap へ還流する | `archsig tla export ... --reading R --out DIR` / `archsig tla ingest --mapping MAP.json --tlc-log TLC.log --archmap A --out OUT.json` |
| `version` | バイナリのバージョンと対応仕様版（`semantics`）を出力する（`--version` も同等） | `archsig version [--format json\|pretty\|human]` |
| `help` | コマンドの使い方とオプション一覧を表示する（`--help` / `-h` も同等） | `archsig help [COMMAND]` |

- `reobserve` で `--before-atom-definition` または `--before-law` を省略すると、現在側のファイルが引き継がれます。
- `--atom-definition`・`--ask`・`--ask-file`・`--shigure-limit`・`--answer`・`--atom`・`--source`・`--bound`・`--param` は複数回指定できます（同一キーの重複はエラー）。

---

## 6.2 共通・制御オプション一覧

| フラグ | 対象コマンド | 動作 |
| --- | --- | --- |
| `--project FILE` | `check` / `run` / `digest` / `inspect` / `evidence` / `impact` / `tla export` | `archsig.project/1` マニフェストを読み込む（CLI 明示フラグが優先） |
| `--ask 'ID=QUESTION'` | `run` / `reobserve` / `impact` | 問いを 1 件指定する。`$id` 参照がシェル展開されないよう単一引用符で囲む |
| `--ask-file PATH` | `run` / `reobserve` / `impact` | 1 行 1 問いのファイルを読む（空行と `#` コメントを無視。`-` で標準入力から読込） |
| `--root REPO_DIR` | `evidence` / `impact` / `run` / `tla ingest` | `evidence --all` と `impact` のファイル照合基準、`run` では `shigure_multisource` 結果へ 1-based 行範囲を付与、`tla ingest` では `Location.path` 相対化基準 |
| `--format json\|pretty\|human` | `help` 除く全コマンド | 出力形式。既定は 1 行の `json`。人間確認時は `human` または `pretty` |
| `--detail concise\|full` | `run` / `reobserve` | SHIGURE 回答の stdout 詳細度（既定 `concise`、`--out` の `result.json` は常に全量保存） |
| `--out PATH` | `check` / `run` / `reobserve` / `tla` | 出力先のディレクトリまたはファイル（既定では既存パス・symlink の上書きを拒否） |
| `--create-parents` | `check` / `run` / `reobserve` / `tla` | `--out` の不足する親ディレクトリを自動作成する |
| `--overwrite` | `check` / `run` / `reobserve` / `tla` | 一時領域での検証完了後、既存の `--out` を原子的に置換する |
| `--no-fsync` | `check` / `run` / `reobserve` / `tla` | 保存時の `fsync` を省略する（一時・テスト用途向け） |
| `--reuse OLD_DIR` | `run` | 過去の保存結果を非信頼候補として現在入力から再検査する（SHIGURE 問いには再利用せず現在入力から再計算） |
| `--jobs N` | `version` / `help` 除く全コマンド | 並列ワーカー数（既定 `1`）。SHIGURE の独立計算や `evidence --all` / `impact` のハッシュ照合を決定論的に並列化（出力は `--jobs 1` とバイト同一） |
| `--timeout DURATION` | `version` / `help` 除く全コマンド | 実行時間の上限（例: `500ms`, `30s`, `2m`, `1h`）。超過時は協調停止し exit `124` |
| `--shigure-limit KEY=N` | `run` / `reobserve` | SHIGURE の 50 種リソース上限を正整数で個別に上書きする（反復指定可） |
| `--max-file-bytes N` | `version` / `help` 除く全コマンド | 入力・結果ファイルの読込上限バイト数（既定 `67108864` = 64 MiB） |
| `--verbose` / `--progress` | `version` / `help` 除く全コマンド | 実行フェーズと各問いの進捗を stderr へ出力する（stdout の JSON を汚さない） |

---

## 6.3 目的別の全 44 問い一覧

ArchSig の全 44 問いは、次の 6 つの利用目的から選べます。構文中の `B` はパラメータ束縛（`bind.p=@snap/subj`、固定引数名と衝突しなければ `p=@snap/subj` 可）、`?` は省略可能を意味します。

### 目的 1: 値の確認とルール検査（6 問い）

| 問い | 構文 | 役割 |
| --- | --- | --- |
| `evaluate` | `evaluate(Reading.view,on=Handle?,B)` | 観測値から純粋な導出値（`view`）を計算する |
| `check` | `check(Reading.law,on=Handle?,B)` | ルール（`law`）の成否を判定する（未束縛パラメータは型の全域で全称検査） |
| `build` | `build(Reading,on=@snap/root)` | 指定 root 上のアーキテクチャ対象（`object`）と操作代数（`algebra`）を構成する |
| `map` | `map(N.Corr,on=@snap/c,reading=R,to_reading=R2?,kind=configuration\|object_algebra?)` | 対応写像（`correspondence`）が構造・操作を保存するかを検査する |
| `compose` | `compose($f.operation,then=$g.operation)` | 操作・経路・写像同士を合成して整合性を検査する |
| `compare` | `compare($a,to=$b,kind=value\|word\|action\|relation\|diagnostics,along=$op?)` | 2 つの結果について値・操作語・作用・関係・診断の対応を比較する |

### 目的 2: 不足情報の特定と部分評価（3 問い）

| 問い | 構文 | 役割 |
| --- | --- | --- |
| `needed` | `needed($id)` | 任意の問い ID（SHIGURE 問い含む）が判定不能になった原因の未観測スロット一覧を返す |
| `observe` | `observe(View\|$obs.plan,on=$p.problem,within=Handle,output=decision\|assignment,B)` | 修復の可否判定または採用解の確定に必要な最小の追加観測セットを求める |
| `shigure_partial` | `shigure_partial(Target[, snapshot=Id][, bind...])` | 未観測値を含んだまま三値論理（強 Kleene）・超評価・アフィン正規化で部分評価し、矛盾時は極小不整合部分集合（MUS）を抽出する |

### 目的 3: 変更案・修復候補の探索（12 問い）

| 問い | 構文 | 役割 |
| --- | --- | --- |
| `prepare` | `prepare(Reading.law,using=Reading.chg,on=Handle,internal=Handle?,inputs=View?,B)` | 変更対象・許容変更・未観測入力を固定した修復問題（`RepairProblem`）を作る |
| `scopes` | `scopes($p.problem)` | ルールを満たすために変更が必要な包含極小の変更範囲（`ranges`）を列挙する |
| `solve` | `solve(Reading.law,using=Reading.chg,on=Handle,B)` / `solve($p.problem,within=Handle,mode=existence\|solutions?)` | 指定した変更範囲での解の存在判定または全解集合を求める |
| `repair` | `repair(Reading.law,using=Reading.chg,on=Handle,B)` | 変更による一意な修復解と修復済み対象（`object`）を求める |
| `candidate` | `candidate($s.solutions,index=0)` | 計算済みの解集合から 0 始まりインデックスで 1 候補の割当てを復元する |
| `apply` | `apply($c.assignment,in=$s.solutions)` | 選択した候補割当てを適用した対象（`object`）を生成し、後続 `check` 等へ渡す |
| `quotient` | `quotient(Reading.view,on=$s.domain\|$s.solutions,law=QName?,fiber.at=$y.value?,B)` | 同じ `view` 値を持つ候補同士でルール判定が一致するか（観測の十分性）を検査する |
| `shigure_preservation` | `shigure_preservation(Target[, ...])` | 変更操作が保存ルールと全許可操作語を保つ条件を多項式残差（residual ideal）から判定する（通常ルールからの自動変換可） |
| `shigure_solve` | `shigure_solve(Target[, ...])` | 条件付き解空間から修正パラメータを求解・復元してモデル上で検算する。解なし時は検算証拠（`empty_witness`）を返す（自動変換可） |
| `shigure_interaction` | `shigure_interaction(Target[, ...])` | 保存条件の破綻に関わる相互作用変数数と極小の不成立部分族を算出する（自動変換可） |
| `shigure_repair_obs` | `shigure_repair_obs(Target[, ...])` | 適応的問い合わせ決定木、凍結範囲の三項保存則、整数アフィン修復の剰余/自由障害分離と反証対、上書き置換と許可範囲×観測費用のパレート極小前線（非凸含む）を計算する |
| `shigure_safe_scheme` | `shigure_safe_scheme(Target[, ...])` | 無ガード全域多項式操作族の下で任意長の操作語に耐える最大安全状態集合と安定語長 $m_0$・全語閉包恒等式・非被約および双対数プローブ安全性を計算し、破綻時は反例操作語を導出する |

### 目的 4: 複数ソースの競合優先度付けと差分再利用（3 問い）

| 問い | 構文 | 役割 |
| --- | --- | --- |
| `shigure_multisource` | `shigure_multisource(Target[, ...])` | 複数情報源（静的解析・LLM・仕様等）の高次矛盾を列挙し、最小の根拠セット・最小費用組合せ・確認優先項目（`triage_items`）を計算する（自動変換可） |
| `shigure_revision` | `shigure_revision(Target[, ...])` | 変更前後の影響範囲（`invalidation_cone`）と影響外不変性を計算し、作用素不変な更新では Smith normal form（SNF）の計算結果を再利用して解を復元する（自動変換可） |
| `shigure_occurrence` | `shigure_occurrence(Target[, ...])` | 使用文脈に基づく同値性・別名解析を行い、文脈同値分類や分離に必要な最小属性数を計算する |

### 目的 5: チーム分担統合・複数 PR 統合・段階移行（9 問い）

| 問い | 構文 | 役割 |
| --- | --- | --- |
| `assemble` | `assemble(View,on=@snap/root,along=View,B,local.<p>=Handle...,design.<p>=Handle?)` | 担当別の局所モデルと共有個体対から全体対象（`object`）を組み立てる |
| `assemble_map` | `assemble_map(View,from=$a.assembly,to=$b.assembly,B)` | 担当別の対応写像から全体写像（`configuration_map` / `map`）を組み立てる |
| `shigure_diagram` | `shigure_diagram(Target[, ...])` | 分岐した複数変更（複数 PR 等）の合流・図式補完と可換残差を計算し、全頂点・全辺を復元検算する |
| `shigure_path` | `shigure_path(Target[, ...])` | 固定・拡大プロトコル間の段階移行経路を探索・連結・細分し、拒否ステップを診断する |
| `shigure_transfer` | `shigure_transfer(Target[, ...])` | 状態移行リフト・共通操作語の保存・旧操作語の持ち上げ・多段合成の定義域関係を検証する |
| `shigure_visibility` | `shigure_visibility(Target[, ...])` | 許容変更範囲全体での局所可視性と公開共有照合の忠実性（偽一致の有無）を検査し、包含極小・費用最小の追加公開インターフェースを計算する |
| `shigure_migration_plan` | `shigure_migration_plan(Target[, ...])` | 段階移行の同時変更幅・最小橋集合と段階配置・有限状態グラフ最短遷移部分グラフ・木分解 min-plus DP と比較 groupoid 復元を計算する |
| `shigure_multi_lift` | `shigure_multi_lift(Target[, ...])` | 3 本以上の並行変更の混合・三重持ち上げ障害（標数 $2, 3$ 対応）、有限自己同型群の非可換重なり補正と可換 Čech 一致、将来要求持ち上げ・Fitting 滑らかチャート・表示変化時の失われる接方向を計算する |
| `shigure_open_repair` | `shigure_open_repair(Target[, ...])` | 閉部分観測のみに基づく双対汎関数での外部非依存修復不能証拠・環境補完許容反例、境界固定を伴う安全な内部置換（共有関係保存と境界固定反例、複数境界変数の $\mathbb{F}_p$ 反例含む）、細分化不変性と厳密同型対照を検証する |

### 目的 6: 高度な代数・幾何解析（11 問い）

以下は、複数解釈への頑健性や、局所と大域の食い違いを代数的・幾何的手法で詳しく調べる詳細機能です。

| 問い | 構文 | ソフトウェア検証上の用途（使用する数学手法） |
| --- | --- | --- |
| `localize` | `localize($b.object,law=QName?,using=QName?,B)` | 公開範囲（`local`）に沿って局所観測系（`LocalSystem`）を構成し、局所ごとの整合準備を行う |
| `diagnose` | `diagnose($l.system,degree=1?,side=equation\|semantic?)` | 局所整合から大域整合へ貼り合わせる際の障害の有無を計算する（有限コホモロジー診断） |
| `shigure_robustness` | `shigure_robustness(Target[, ...])` | 観測と整合する複数の解釈候補すべて（または一部）のもとで設計案が成り立つ頑健性を判定する |
| `shigure_chevalley` | `shigure_chevalley(Target[, ...])` | 設計案が成立するパラメータ領域を 4 区分（全成立・全不成立・混在・空）へ分類し、有理点や大域解を探す（代数閉包上の構成可能像） |
| `shigure_observations` | `shigure_observations(Target[, ...])` | 結論が割れる解釈候補を見分けるために必要な、包含極小かつ最小費用の追加観測セットを算出する |
| `shigure_lift` | `shigure_lift(Target[, ...])` | 1 次近似の修正を次の段階へ持ち上げられるか、どの関係式が障害になるかを解析する（syzygy による平方零リフト複体） |
| `shigure_artin` | `shigure_artin(Target[, ...])` | 有限次の検証でどこまで異常を検出できるか（初回障害次数）と係数環変更の影響を判定する（Artin 商試験） |
| `shigure_diagnostics` | `shigure_diagnostics(Target[, ...])` | パラメータ変化に伴う診断空間の次元変化・層別・合流（Mayer–Vietoris）を調べる（診断複体） |
| `shigure_atlas` | `shigure_atlas(Target[, ...])` | 有限グラフ上のモデル細分化の前後で修復構造が保たれるか（修復同型・反例）を検証する |
| `shigure_hankel_realization` | `shigure_hankel_realization(Target[, ...])` | 有限長までの入出力表から到達性・可観測性（整数域では双対全射性と余核 torsion を分離）・最小線形実現復元および 2 つの最小実現間の有界長同型または最短分離語を計算する |
| `shigure_integer_obstruction` | `shigure_integer_obstruction(Target[, ...])` | 有限素数冪局所判定＋CRT による整数修復判定と SNF 合意検算・比較写像の零性反映判定・離散 Hodge–Laplacian スペクトル積と調和レギュレータ・双対周期下界を計算する |

---

## 6.4 混在実行・複数 subject 束縛・上流結果の参照

1 回の `archsig run` で、複数の問いを自由に組み合わせて実行できます。ArchSig は `$id` による依存関係を自動でトポロジカル順に解決し、指定した順序で回答を返します（依存が循環している場合は exit `64`）。

```sh
"$cli" run --project "$work/project.json" \
  --ask 'base=evaluate(Ledger.balance,bind.s=@v/acc1)' \
  --ask 'rep=repair(Ledger.balanced,using=Ledger.adjust,on=@v/root)' \
  --ask 'sh=shigure_solve(Ledger.adjust,snapshot=v,bind.Account=@v/acc1,architecture=$rep,limit=$base.value)' \
  --ask 'need=needed($sh)' \
  --out "$work/mixed-run"
```

- **単一引用符の徹底**: POSIX シェルで `$rep` や `$sh` が空文字へ展開されないよう、`--ask '...'` は必ず単一引用符で囲みます（`--ask-file` を使うと引用符ミスを避けられます）。
- **複数 subject の指定**: 同じ型の subject が snapshot 内に複数ある場合、SHIGURE 問いでは `snapshot=<Snap>,bind.<Entity>=@<Snap>/<Subject>`（`<Entity>` は完全名 `N.E` または短縮名 `E`）で対象を固定します（未指定で曖昧な場合は候補一覧付きで exit `65`）。
- **上流結果の受け渡し**: スカラー値は `<Param>=$id[.field]`、構成済みの対象（`Architecture`）は `architecture=$id` で SHIGURE 問いへ渡せます。

---

前章: [第 5 章: 実践利用ケース集](05-use-cases.md) | [目次](README.md) | 次章: [第 7 章: トラブルシューティング・制約・用語集](07-troubleshooting.md)
