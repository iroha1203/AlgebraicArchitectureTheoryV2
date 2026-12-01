# 全 36 問いルーティングと SHIGURE 運用

## 目次

1. [4 つ組タスク定式化と目的別ルーティング](#1-4-つ組タスク定式化と目的別ルーティング)
2. [Observed 19 問いの構文と出力](#2-observed-19-問いの構文と出力)
3. [SHIGURE 17 問いの構文と出力](#3-shigure-17-問いの構文と出力)
4. [混在実行・ハンドル連携・`reobserve`・多源トリアージ](#4-混在実行ハンドル連携reobserve多源トリアージ)
5. [係数域と点域の整合・複数実現と診断の解釈規律](#5-係数域と点域の整合複数実現と診断の解釈規律)
6. [よくある落とし穴](#6-よくある落とし穴)

---

## 1. 4 つ組タスク定式化と目的別ルーティング

実務依頼を「**(1) 現状実現・(2) 保存 Law・(3) 許容変換 $H$・(4) 目的評価条件 $P$**」へ整理し、目的に対応するコマンドと問いを選ぶ。全 36 問いを毎回実行する必要はない。

| 目的 | 使うコマンド・問い |
| --- | --- |
| 初期語彙 digest・入力検査・欠測一覧・鮮度確認・差分影響 | `digest` → `check` → `inspect` → `evidence --root --all` → `impact` |
| 基本の値読取り・要求検査・対象構築・写像比較 | `evaluate`, `check`, `build`, `map`, `compose`, `compare` |
| 担当別モデルの全体組立て・局所対応からの全体写像 | `assemble`, `assemble_map` |
| 変更可能性探索・修復・必要情報計画・十分商・欠測確認 | `prepare`, `observe`, `scopes`, `solve`, `repair`, `candidate`, `apply`, `quotient`, `needed` |
| 多項式・アフィン領域の意味保存・条件付き解空間・変数相互作用（通常 `reading` 自動 lowering 可） | `shigure_preservation`, `shigure_solve`, `shigure_interaction` |
| 複数 PR 統合（図式補完）・段階移行経路・有効状態の移送 | `shigure_diagram`, `shigure_path`, `shigure_transfer` |
| 複数解釈族下の頑健性・Chevalley 四分類・最小追加観測集合 | `shigure_robustness`, `shigure_chevalley`, `shigure_observations` |
| 局所化・コホモロジー診断・高次変形 lift・Artin 試験・診断層・Atlas 細分化 | `localize`, `diagnose`, `shigure_lift`, `shigure_artin`, `shigure_diagnostics`, `shigure_atlas`, `law-fibers` |
| 出現同定・部分提示と開領域・改訂再利用・多源衝突と検証トリアージ（AAT 第17〜19章） | `shigure_occurrence`, `shigure_partial`, `shigure_revision`, `shigure_multisource`（`run --root`）, `reobserve` |

## 2. Observed 19 問いの構文と出力

`B` は宣言 parameter の束縛（`bind.p=Handle`、固定引数名と衝突しなければ `p=Handle` 可）。`?` は省略可能。

| 問い | 構文 | 主な出力 field と意味 |
| --- | --- | --- |
| `build` | `build(Reading,on=@snap/root)` | `proposition`, `object`（Architecture）, `algebra`（ObjectAlgebra） |
| `assemble` | `assemble(View,on=@snap/root,along=View,B,local.<p>=Handle...,design.<p>=Handle?)` | `proposition`, `assembly`, `object`, `algebra`。担当別 root と共有対から全体対象を構成 |
| `assemble_map` | `assemble_map(View,from=$a.assembly,to=$b.assembly,B)` | `proposition`, `candidate`, `configuration_map`, `map`（ModelMapAssembly） |
| `evaluate` | `evaluate(Reading.view,on=Handle?,B)` | `value`, `evaluation`。全 parameter を束縛し純粋読取りを評価 |
| `check` | `check(Reading.law,on=Handle?,B)` | `proposition`, `evaluation`。未束縛 parameter は型の全域で全称量化 |
| `map` | `map(N.Corr,on=@snap/c,reading=R,to_reading=R2?,kind=configuration\|object_algebra?)` | `candidate`, `proposition`, `operation`（configuration 保存時）, `map` |
| `compose` | `compose($f.operation,then=$g.operation)` | `proposition`, `operation` または `map`（Operation 同士・Path 同士・ConfigurationMap 同士を合成） |
| `compare` | `compare($a,to=$b,kind=value\|word\|action\|relation\|diagnostics,along=$op?)` | `comparison`, `proposition`。`along` は `kind=diagnostics` のみ必須 |
| `localize` | `localize($b.object,law=QName?,using=QName?,B)` | `system`（LocalSystem）, `proposition`。`using` 省略は固定観測系 |
| `diagnose` | `diagnose($l.system,degree=1?,side=equation\|semantic?)` | `diagnostic`, `space`（Cohomology）, `class`（Class）, `proposition` |
| `solve`（直接） | `solve(Reading.law,using=Reading.chg,on=Handle,B)` | `domain`（CandidateSpace）, `solutions`（SolutionSet）, `proposition` |
| `solve`（問題） | `solve($p.problem,within=Handle,mode=existence\|solutions?)` | `range`（ChangeRange）, `solutions`（solutions モード時）, `proposition` |
| `repair` | `repair(Reading.law,using=Reading.chg,on=Handle,B)` | `domain`, `solutions`, `existence`, `proposition`, `repair`, `object`（元 Assignment 一意時のみ） |
| `quotient` | `quotient(Reading.view,on=$s.domain\|$s.solutions,law=QName?,fiber.at=$y.value?,B)` | `quotient`, `proposition`（law 指定時）。型付き Law 評価族が同一 view 値上で一定か検査 |
| `needed` | `needed($id)` | `plan`（ObservationPlan）。Observed・SHIGURE 双方の問い ID から欠測スロットと未決理由を取得 |
| `prepare` | `prepare(Reading.law,using=Reading.chg,on=Handle,internal=Handle?,inputs=View?,B)` | `problem`（RepairProblem）, `proposition` |
| `scopes` | `scopes($p.problem)` | `ranges`（`List<ChangeRange>`、包含極小範囲一覧。`$r.ranges[0]` で選択）, `proposition` |
| `candidate` | `candidate($s.solutions,index=0)` | `assignment`（Assignment）, `proposition`。完全な有限または整数アフィン解集合から 0 始まり復元 |
| `apply` | `apply($c.assignment,in=$s.solutions)` | `proposition`, `selection`, `object`（後続 `check`/`localize`/`prepare` へ渡せる） |
| `observe` | `observe(View\|$obs.plan,on=$p.problem,within=Handle,output=decision\|assignment,B)` | `plan`（RepairObservation）, `proposition`, `solutions`（追加読取り不要で共通解確定時） |

## 3. SHIGURE 17 問いの構文と出力

すべての SHIGURE 問いは `shigure_<種別>(Target[, snapshot=Id][, bind.<Name>=@Snap/Subj][, <Param>=$id[.field]][, architecture=$id])` の形をとり、`outputs.shigure`（`ShigureOutcome`）を返す。

| 問い | 頭語 `Target` | 主な計算内容と `ShigureOutcome` 専用欄 |
| --- | --- | --- |
| `shigure_preservation` | `shigure task` または通常 `Reading.Change` / `Reading` | 意味保存変更の残差 ideal・商環での状態 Law 閉性・全許可語の保存（`residual_ideal`, `restored`） |
| `shigure_solve` | 同上 | 条件付き解空間 $\mathcal{F}_{a,H,P}$ の求解、空性 witness または操作・状態 Law・$h$/$\tau$ 復元と再評価検算（`empty_witness`, `restored`） |
| `shigure_interaction` | 同上 | 閉条件残差 ideal の座標面支持から相互作用変数数と極小不成立部分族を算出（`interaction`） |
| `shigure_diagram` | `shigure diagram` | 四角形・鎖・一般有限図式の補完、可換残差、全頂点・全辺の復元と再評価検算（`diagram`） |
| `shigure_path` | `shigure path` | `find`/`concatenate`/`subdivide`・拡大 protocol 実行経路の探索と拒否ステップ診断（`path`） |
| `shigure_transfer` | `shigure transfer` | 有効状態移送 lift、共通操作語保存（`word_checks`）、旧語 lift（`old_word_lifts`）、多段合成定義域関係（`transfer`） |
| `shigure_robustness` | `shigure robustness` | 複数解釈族 $U_b$ と候補族 $C_b$ の fiber 非空性・3 量化・存在型 witness・全係数安定性・粗/細比較（`robustness`） |
| `shigure_chevalley` | `shigure chevalley` | 代数閉包上の構成可能像と Chevalley 四分類（`robust_all_pass`/`all_fail`/`mixed`/`empty_realizations`）・有理点 probe・大域切断（`chevalley`） |
| `shigure_observations` | `shigure observations` | 異判定対に対する観測十分性・不足 witness・全包含極小十分観測集合（1 要素削除反例対付き）・費用順位（`observations`） |
| `shigure_lift` | `shigure lift` | 全 syzygy 平方零 lift 複体・障害類 $o_P$・リフト復元・$T_{\mathrm{raw}}$ 比較・相対 cone・宣言被覆・affine 修復・冗長生成族比較・étale descent（`lift`） |
| `shigure_artin` | `shigure artin` | 原始消去・構文次数上界 $D$・全 Artin 試験の初回検出次数 $\nu$・普遍初回障害 $\kappa_u$・合成則・base change（`artin`） |
| `shigure_diagnostics` | `shigure diagnostics` | 固定 label 整数診断複体・係数変更 vs 値域再生成・多項式 readout 層別・合流 Mayer–Vietoris・$R$-点 vs 幾何点 stalk・次元実現（`diagnostics`） |
| `shigure_atlas` | `shigure atlas` | 有限グラフ実 adapter・SAGA 符号・指定類 $o_b,\kappa_b$・頂点/辺制約修復・Atlas 細分化 C0–C6 と修復 fiber 同型・忘却/拡張言語反例（`atlas`） |
| `shigure_occurrence` | `shigure occurrence` | 最小機能閉包・衝突導出列・反復細分（文脈同値・分離文脈・最粗健全商）・補助属性最小値域 $\kappa$（`occurrence`） |
| `shigure_partial` | `shigure partial` | 有限表/アフィン整合性と MUS・強 Kleene 三値評価（正格 `let`）と超評価/アフィン正規化・4 量化 $E/U/G/Q$・開領域局所網羅とアフィン一意修復（`partial`） |
| `shigure_revision` | `shigure revision` または通常 `Reading` | 非空追記の単調保存・無効化錐 $\operatorname{Cone}(\Delta)$ と錐外射影不変性・SNF $UMV=D$ 検算と作用素不変時の再利用復元（`revision`） |
| `shigure_multisource` | `shigure multisource` または通常 `Reading` | 高次多源衝突の全包含極小集合列挙・最小由来支持・費用最小化・検証後再評価・優先度付きトリアージ（`multisource`） |

## 4. 混在実行・ハンドル連携・`reobserve`・多源トリアージ

### 同一 `run` での Observed＋SHIGURE＋`needed` 混在実行

1 回の `archsig run` で Observed 問い・SHIGURE 問い・`needed($shigure_id)` を混在指定でき、依存順（トポロジカル順）に評価し指定順で回答を返す（閉路は `cycle` / exit `64`）。

```sh
"$cli" run --project "$work/project.json" \
  --ask 'base=evaluate(Ledger.balance,bind.s=@v/acc1)' \
  --ask 'rep=repair(Ledger.balanced,using=Ledger.adjust,on=@v/root)' \
  --ask 'sh=shigure_solve(Ledger.adjust,snapshot=v,bind.Account=@v/acc1,architecture=$rep,limit=$base.value)' \
  --ask 'need=needed($sh)' \
  --out "$work/mixed-run"
```

- **複数 subject 束縛**: Law 内に `observed @snap/subj.N.E.f` を直接書くか、実行時に `snapshot=v,bind.<Name>=@v/subj` を渡す。`<Name>` には対象 entity 名（完全名 `N.E` または短縮名 `E`、明示 SHIGURE 宣言では座標名も可）を指定する。特に `shigure_multisource` の通常 `reading` 自動 lowering では entity 名（`N.E` または `E`）の一致が必須（パラメータ名では照合されない）。
- **上流結果の注入**: `<Param>=$id[.field]`（Observed/SHIGURE スカラー結果の注入）、`architecture=$rep`（Observed 構成済み `Architecture` を返す回答 ID を `$id` で渡して ArchMap を上書き注入）。
- **欠測追跡**: `needed($sh)` は SHIGURE 問いが `unobserved_dependency` のときも欠測 `Slot` 一覧を `ObservationPlan` として返す。

### `reobserve` の SHIGURE 連携

`reobserve` に SHIGURE 問い（または Observed との混在問い）を渡すと、出力の `shigure` 欄へ次が自動出力される。`--alignment` は Observed 組立て専用であり、SHIGURE / 混在 `reobserve` では併用不可（exit `64`）のため、対象の対応づけは `bind.<Entity>=@Snapshot/Subject` または `@Snapshot/Subject.field` で行う。

- `transitions`: 各問い ID ごとの変更前後の `status` と変化有無
- `delta_slots`: 変更前後 ArchMap 間の差分スロット一覧
- `snf_reuse`: 作用素不変時の SNF 再利用結果（`reused_snf`, `umv_verified`, `reeval_verified`）

### `Snapshot.candidates` 多源トリアージ（`run --root`）

複数の観測源（静的解析・LLM 読解候補・実行観測等）から競合候補が出た場合、上書きせずに ArchMap の `Snapshot.candidates` へ保持し、`--root REPO_DIR` 付きで `shigure_multisource` を実行する。

```sh
"$cli" run --project "$work/project.json" --root "/path/to/target-repo" \
  --ask 'tri=shigure_multisource(OrderReading,snapshot=v,bind.Order=@v/order1)' \
  --format human
```

出力の `multisource.triage_items[]` は優先度（`high_llm_candidate` → `medium_conflict` → `low_unverified`）、種別（`conflict_set` / `support_candidate` / `insufficient_candidates`）、`origin_kinds`、および `--root` 解決済みの 1-based 行範囲（`line_start` / `line_end`）を返す。

## 5. 係数域と点域の整合・複数実現と診断の解釈規律

### 係数域と点域の対応規則

| `domain` | 受理される `point_domain` | 拒否される組合せ（exit `65`） |
| --- | --- | --- |
| `Z` | `algebraic_closure`, `Q_points`（$\mathbb{Z}\hookrightarrow\mathbb{Q}$）, `Z_points`, `universal_ring`（`eval_condition` のみ） | `Fp_points(p)` |
| `Q` | `algebraic_closure`, `Q_points`, `universal_ring`（`eval_condition` のみ） | `Z_points`, `Fp_points(p)` |
| `Fp(p)` | `Fp_points(p)`（同一素数 `p`）, `universal_ring`（`eval_condition` のみ） | `algebraic_closure`, `Q_points`, `Z_points`, 法不一致の `Fp_points(q)` |

- `shigure chevalley` は `domain Q`/`Z` かつ `point_domain algebraic_closure` のみ受理する。
- `shigure robustness` / `chevalley` / `observations` のトップレベル `point_domain` には `universal_ring` を指定できない（全係数移送安定性は `check_universal_ring true;` で調べる）。
- 明示 `shigure task` に対する `shigure_interaction` では、`eval_condition` を省略するか、指定する場合は `point_domain universal_ring;` にする必要がある（それ以外の点域は `applicability_condition_not_met` / exit `2`）。
- `domain Z` かつ状態 Law を持つ商環上のパラメトリック判定では、`shigure_preservation` / `shigure_interaction` は点域に関わらず `quotient_ideal_out_of_scope`（exit `2`）、`shigure_solve` は `algebraic_closure` 以外（`Z_points` / `Q_points` / `universal_ring`）で `quotient_ideal_out_of_scope` となる。有理数係数で表現できる場合は `domain Q`（または `shigure_solve` と `point_domain algebraic_closure;` の併用）を使う。
- `algebraic_closure` 上で非空でも、`Q_points` や `Z_points` に点があるとは限らない（例: $x^2 + 1 = 0$）。また `Q_points` と `Z_points` の非線形存在判定は `nonlinear_point_existence_out_of_scope`（exit `2`）を返す。

### 複数実現族・診断次元・モデル検算の解釈規律

- **複数実現族と空ファイバー**: 観測と整合する複数の実現を 1 点へ恣意的に絞り込まない。`fiber_non_empty.non_empty == false`（`vacuously_true_empty_fiber == true`）の空実現ファイバーを「全実現で成立」と報告しない。
- **診断 Betti 次元 $\beta_1$ と指定障害類**: 診断層の次元 $\beta_1$ の増減だけで意味的な修復障害を断定しない。実際の障害判定は指定障害類 $o_b$ / $\kappa_b$（`o_b_is_zero`, `kappa_b_is_zero`）および Atlas 細分化条件 C0–C6（`condition_c.all_passed`・`repair_fiber_isomorphism_verified`）と分けて読む。
- **モデル検算のスコープ**: `reevaluation.scope == "mathematical_model_reevaluation"` は数学表示上での検算であり、実コードへの復元時は遷移の原子性・位相前提・外部副作用を確認したうえで新 revision を再観測する。

## 6. よくある落とし穴

- **変更 root（`on`）と量化束縛（`bind`）の混同**: `solve(Law,using=Chg,on=@v/target)` では `on` が変更対象 root を選ぶだけで、Law の未束縛 parameter は別 snapshot を含む同型 subject 全体へ全称量化される。特定個体だけに課す Law なら `bind.p=@v/target` を明示する。全個体への要求なら他個体の反証は正当な結果であり、通すためだけに `bind` 追加や subject 削除をしない。
- **存在問いの誤置換**: `exists` を含む Law は候補探索であり、単一対象への `bind` へ書き換えない。
- **`repair` の非一意と不存在の混同**: `repair` が `refuted`（exit `1`）でも、`existence == established` なら解は存在し複数ある（非一意）。非一意を修復不能と読み替えない。複数候補から選ぶ場合は `prepare` → `solve` → `candidate` → `apply` を使う。
- **局所公開の合計と成分**: `local` が合計 `x + y` だけを公開しているとき、各成分 `x`, `y` は独立に読めないため `localize` が `visibility_insufficient` になり得る。各成分が必要な場合は Tuple などで明示公開する。
