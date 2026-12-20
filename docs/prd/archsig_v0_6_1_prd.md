# ArchSig v0.6.1 PRD（テスト設計の正式統合・実機バグ修正・ソルバ強化・構造再利用・高速化）

| 項目 | 内容 |
| --- | --- |
| 状態 | Draft |
| 対象配置 | `tools/archsig/**`, `docs/tool/archsig_v0_6_0_io/**`, `docs/tool/archsig_tla_bridge.md`, `tools/archsig/skills/**`, `tools/archsig/manual/**`, `tools/archsig/README*.md` |
| 関連 Issue | `#7119`（`Q` 型 `0` vs `0/1` 費用差異バグ）, `#6249`（有界整数差分不等式 A 案）, `#6376`（ArchSig SHIGURE 全体トラッキング） |
| 基準仕様・参照先 | [ArchSig v0.6.0 製品コンセプト](../tool/archsig_v0_6_0_concept.md), [ArchSig v0.6.0 I/O 仕様](../tool/archsig_v0_6_0_io/README.md), [ArchSig 公開用語集](../tool/archsig_terminology.md), [TLA+ 連携仕様](../tool/archsig_tla_bridge.md), [SHIGURE 論文 第6章](../../outreach/paper/shigure/ja/06-test-design.md)・[第7章](../../outreach/paper/shigure/ja/07-evaluation.md)・[第8章](../../outreach/paper/shigure/ja/08-observation.md)・[第9章](../../outreach/paper/shigure/ja/09-repair.md)・[付録B](../../outreach/paper/shigure/ja/appendix-b-reproduction.md) |
| 適用ガイドライン | [Tooling 編集ガイドライン](../tool/guideline.md), [Workflow guideline](../workflow/guideline.md), [PRD guideline](guideline.md), [語彙ルール](../workflow/vocabulary.md) |
| 実行ループ | `$prd-loop`（最終完了判定は `$prd-completion-review` 独立 2 lane） |
| CI 変更要否 | 不要（既存の ArchSig Rust テスト CI をそのまま利用し、準備・コンパイル・テスト合計 3 分以内を維持する） |

---

## 1. 問い

> 既存の 16 CLI コマンド体系・統一 DSL・統一出力封筒（`archsig.response/1`）・三層分離と `undetermined` 規律を一切崩さずに、SHIGURE 論文の実証実験で発見した **テスト設計（開発サイクル 02）**、**幾何学的構造の再利用**、**局所消去の高速化**、および **実機ドッグフーディングと監査で特定した重大バグ・ソルバ崖・UX 摩擦** を ArchSig v0.6.1 本体と同梱 SKILL へ統合し、Python 補助スクリプトに頼っていた主要ワークフローを ArchSig 単体で決定論的・高速・正確に完結させられるか。

---

## 2. 現状診断

ArchSig v0.6.0（`cdd60d6e` 相当）は統一 DSL・統一 IR・25 種の内部バックエンド・16 CLI コマンド・6 本の同梱 SKILL を備え、SHIGURE 論文の第I〜III部の大半を無改変で計算できた。一方、論文の実コード実証（Geth EIP-4895）・異分野 12 例・コード監査、および実機バイナリを用いた 3 系統（EC アプリ開発／テスト設計・パズル／複数チーム合成・ストレス）のドッグフーディングを通じて、次の具体的課題が一次証拠付きで明らかになった。

1. **正しさ・信頼性に直結する実機バグ**
   * **Issue `#7119`**: `solve --optimize scope` で `Q` 型フィールドの初期値を `0` と書くと `0/1` と書いた場合と `changed_scope`・`cost / scope_cost / total_cost` が食い違う（[restore.rs](../../tools/archsig/crates/compiler/src/solve/restore.rs), [value_ops.rs](../../tools/archsig/crates/eval/src/value_ops.rs)）。
   * **3 方向 `compose --merge` の偽 `ESTABLISHED`**: 同一スロットを異なる値へ衝突更新する 3 ハンドルを `--merge` すると、2 方向では `REFUTED` なのに 3 方向では離散スロット衝突検査を飛ばして `triple_lift` へ直行し `ESTABLISHED`（exit `0`）を返す。
   * **`plan-obs --check-fibers` の誇大証明スコープ**: 1〜2 主体しかない有限スナップショットの標本チェックを `ESTABLISHED`＋`Scope: exact_algebraic_model`＋`bounded=false` と報告してしまう。
   * **ワークスペース全体の `Z`/`Q`・`Bool`/enum 汚染**: 別エンティティに `Z` フィールドが 1 つあるだけで無関係な純 `Q` エンティティの `solve` と `plan-obs --interpretation` が `mixed Z and Q scalar types` で全滅する。同様に [visibility.rs](../../tools/archsig/crates/compiler/src/compose/visibility.rs) が `in_scope` 外の `Bool`/enum で `is_numeric_only = false` を立て、`Z`/`Q` 変更が即 `undetermined` になる。
   * **`plan-obs --adaptive` の決定木非表示＆誤 `Next Actions`**: `evidence.json` には最適決定木と最適第 1 手が計算されているのに `-H` / `show` / `explain` に一切表示されず、`Next Actions` も静的 hitting set だけを出して最適第 1 手を落とす。
   * **`plan-obs --interpretation --change` の評価順序バグ**: 全分岐で代入済みのスロットに対し、分岐代入前のベーススナップショットだけを見て `unobserved_dependency` で失敗する。
   * **その他の実機バグ**: `diff v1 v2` の継承 `Ref<T>` 偽変更（`@v1/subj` vs `@v2/subj`）、`compose --assemble --join EntityA.field==EntityB.field` の全不一致、`compose --internal-replace` の 0-finding `REFUTED`、`solve --optimize scope,cost` の enum `allow` 失敗（[optimize_lower.rs](../../tools/archsig/crates/compiler/src/solve/optimize_lower.rs) の列挙型「未観測」誤報告含む）、`triage` の enum 競合候補未対応、`status` の未参照宣言サイレント欠落。
2. **`next_actions[]` と CLI ガードレールの矛盾**
   * [status_findings.rs](../../tools/archsig/crates/ir/src/status_findings.rs) が SKILL 禁止の裸 `archsig lock --rehash` を出し、`lock --check` が `line_shifted` のみでも `lock --relocate` ではなく失敗する `archsig lock` を案内する。
   * [export.rs](../../tools/archsig/crates/tla/src/export.rs) が `tlc ... && archsig tla ingest ...` を出して反例発見時（TLC 非 0 終了）に `ingest` を飛ばす。
   * `solve` の `tla export` 提案が `<MOD>` プレースホルダのままになっており、分離ワークスペースの `--workspace`/`--root` も `next_actions[]` から欠落している。
3. **テスト設計（開発サイクル 02）の未統合**
   * 論文第6章・8.6節の「目標粒度（検出 / 判定 / 最小編集 / 状態復元）に応じたテスト条件比較」「初回観測値によるファイバー自動絞り込み→2手目の適応選択」「観測値からの最小編集復号」が本体になく Python 補助スクリプトに依存していた。
   * `plan-obs --adaptive` で同値分割の重複排除と到達不能層の枝刈りがなく、`stratum limit (128)` や 16 クエリ上限に容易に到達した。また同梱 SKILL に 02 テスト設計担当の SKILL が欠けていた。
4. **ソルバの表現力・診断の崖**
   * **Issue `#6249`**: `Z` 型パラメータの有界整数・差分不等式（$x_i - x_j \le c$、$-1 \le d \le 1$ 等）が未対応で、初期化順序問題や論文 6.5 節の 7 件最小編集表が直接解けない。
   * `Q` 半空間ソルバ（[halfspace.rs](../../tools/archsig/crates/shigure/src/algebra/halfspace.rs)）が等式を 2 本の不等式へ展開し固定逆順で消去するため行爆発を起こしやすく、厳密不等式 `<`/`>` も未対応。
   * `solve` 系（[lower_expr.rs](../../tools/archsig/crates/compiler/src/solve/lower_expr.rs)）で不変フィールドによる `if`/`match`/`=>` 条件分岐と `Q`/`Fp` の `!=` が即 `undetermined` になり、アフィン `Q`+`invertible` でも Gröbner 計算へ落ちてしまう（[system_solve.rs](../../tools/archsig/crates/shigure/src/algebra/system_solve.rs) の潜在バグ含む）。
   * `solve --diagnose` の `derived_tor1` は 2 者間のみで 3 者以上の循環合意（定理 9.8）や RHS 衝突時の共有変数を取り逃がす。`solve --rational-relax` は最小素数法ではなく `4`/`8` 等を返す場合がある。
   * 同一ワークスペースに `BeforeLaw` と `AfterLaw` を同居させると `verify`/`solve` が全 Law を同時に強制してしまう。
5. **幾何学的構造の再利用と局所消去の性能問題**
   * 論文 7.2〜7.3 節で、Ariadne 不能証明書（定理 4.7）と可動方向の像（命題 4.9）を保存すれば許可範囲・要求方向変更に対して 100% 再判定できることが実証されたが、CLI からハンドル経由で再照会する経路がない。
   * 論文 7.5 節で、64 パッチの局所消去（2639 ms）が全体消去（547 ms）より遅いことが実測された。[ariadne.rs](../../tools/archsig/crates/shigure/src/algebra/ariadne.rs) の木構築が毎回 $O(m^3)$ の全対比較（64 パッチで 43,680 対）を行っていることが主要因候補として特定されている。
6. **PR 影響分析・`-H` 表示・TLA+ 連携の摩擦**
   * `diff --impact` が未モデル化の新規変更ファイルを 0 影響と区別せず、増分再検証も外部スクリプト任せ。
   * `-H` が `solve --why-not` で生 IR AST を 3 重ダンプし、小さな値・行列・分岐名・反例引数・`certificates` を `array(1 item(s))` / `object(4 keys: ...)` に潰す。内部マングル名（`v_Schema_Entity_field`, `ext_...`）、日英混在、typo（`一次非減性`）、誤 `kind` タグ（`help`/`init`/`status` の `candidate_solution`、`diff --impact` の `regression`）、`explain` の `drifted` 警告漏れ、`init --name` 小文字時の架空ファイル構文エラーがある。
   * `tla export` の不足 `--bound`/`--param` が 1 件ずつ報告され、`tla ingest` が `TypeOK` 超過変数を特定せず既存 `--bound`/`--param` を落としたコマンドを提案している。

---

## 3. 設計原則と不変条件

1. **新規 CLI サブコマンドを追加しない**: 既存の 16 コマンド体系（`init`, `fmt`, `lock`, `record`, `status`, `verify`, `solve`, `compose`, `triage`, `plan-obs`, `diff`, `show`, `explain`, `tla`, `version`, `help`）を維持し、全機能は既存コマンドのフラグ拡張・出力充実・内部最適化として統合する。
2. **三層分離・パーサ非内蔵・結論注入禁止の厳守**: Schema（`.atoms`）・Law（`.law`）・Observation（`.archmap`）の文法分離と、ArchSig バイナリ本体の言語・フレームワーク非依存性を維持する。テスト設計の言語別・現場別手順は同梱 SKILL（`archsig-test-design`）側へ置く。
3. **判定不能（`undetermined`）規律と適用条件・証明スコープの誠実な報告**: 未観測・適用条件外・無限解集合・資源上限超過は近似や暗黙フォールバックで誤った `established` / `refuted` にせず、正確な理由コード付き `undetermined`（exit `2`）を返す。有限標本チェックを `exact_algebraic_model` / `bounded=false` と偽装せず、構造再利用（`solve --from`）も適用条件を満たさない場合は暗黙流用しない。
4. **`--no-cache` バイト完全一致不変条件と後方互換性**: キャッシュや局所／全体消去の自動切替によって出力封筒・証跡の意味が変わってはならない。既存の v0.6.0 ワークスペース入力との後方互換性を維持する。
5. **仕様同期**: 新規フラグ・出力フィールド・理由コード・計算範囲の拡張は、実装と同じ変更の中で [ArchSig I/O 仕様](../tool/archsig_v0_6_0_io/README.md)（v0.6.1 追補）および関連文書へ同期する。

---

## 4. 要求仕様（全 6 グループ）

### Group A：重大バグ修正・スコープ分離・ガードレール整合
* **A1（Issue `#7119`：`Q` 型リテラル正規化）**: `Q` 型フィールドにおける整数リテラル `n` と有理数リテラル `n/1` を、文脈型付け・IR 構築・候補復元・値比較・再評価の全経路で同一の有理数として扱う。異なる係数域の変数間の暗黙変換は引き続き禁止する。
* **A2（列挙型最適化の誤報告修正＋有限 enum の `solve --optimize` 対応）**: `optimize_lower.rs` で初期化済みの列挙型フィールドを「未観測（`unobserved_dependency`）」と誤報告しないようにする。また、通常の `solve`（`finite_repair`）が既に正確な費用・最小範囲を算出できる有限 enum `allow` に対し、`solve --optimize scope,cost` でも同様に費用・範囲最適化結果を返す（適用外の場合も正確な適用外理由コードを返す）。
* **A3（ワークスペース全体の型・スコープ汚染の解消）**:
  1. `compose --visibility`（`visibility.rs`）の数値専用判定（`is_numeric_only`）を `in_scope` フィールドのみに限定する。
  2. `solve` および `plan-obs --interpretation` の係数環統一検査（`Z` vs `Q`）を、対象エンティティ・対象 `--change`・参照 `--target` の連結成分に属するフィールド・不変条件のみに限定する。
  3. `plan-obs --interpretation --change` の未観測スロット検査を、各分岐の代入適用後に行う（全分岐で代入済みのスロットを未観測扱いしない）。
* **A4（`compose` / `diff` / `status` の実機バグ修正）**:
  1. **3 方向以上の `compose --merge`**: `triple_lift` / `multi_lift` へ進む前に、全ハンドル間の離散スロット衝突（同一スロットへの異なる値代入）を必ず検査し、衝突がある場合は `REFUTED`（exit `1`）と衝突詳細（実際のハンドル／変更名付き）を返す。
  2. **`compose --assemble --join`**: `EntityA.field==EntityB.field` 書式（および修飾名）でスナップショット間の同値類を正しく結合できるように修正する。
  3. **`compose --internal-replace` の棄却根拠出力**: `REFUTED` 時に 0-finding で終わらせず、具体的な反例・障害 witness および理由を `findings[]` と `explain` へ出力する。
  4. **`diff v1 v2` の継承 `Ref<T>` 比較**: `extends` で継承され変更されていない `Ref<T>` フィールドを、スナップショット接頭辞（`@v1/subj` vs `@v2/subj`）の差だけで `slot_changed` と誤報告しないようにする。
  5. **`status` の宣言一覧網羅**: 他宣言から参照されていない `view` / `operation` / `change` / `correspondence` / `migration` を落とさず、全宣言を正確に数え一覧する。
* **A5（`next_actions[]` と CLI 案内の罠修正）**:
  1. `stale_content` 時の `next_actions[]` から裸の `archsig lock --rehash` を廃し、アンカー指定付き `archsig lock --rehash --anchor "<path>:<range>"`（および人間確認ゲートまたは `diff --impact` 案内）へ変更する。
  2. `lock --check` で `line_shifted` のみの場合は `archsig lock` ではなく `archsig lock --relocate` を提案する。
  3. `tla export` の `RunTla` テンプレートを TLC の非 0 終了時でも `tla ingest` が実行される形（例：`{ tlc ... > log || true; } && archsig tla ingest ...`）へ修正する。
  4. `solve` の `tla export` 提案で `<MOD>` プレースホルダではなく実際の Law モジュール名を埋め、明示指定された `--workspace` / `--root` を生成する `next_actions[].command` へ伝播する。
* **A6（`plan-obs` の決定木可視化と証明スコープ誠実化）**:
  1. `plan-obs --interpretation ... --adaptive` の応答・`-H`・`show`・`explain` で、「観測前の共通解存在（`pre_observation_common_solution`）」と「適応決定木による全分岐決定可能性（`adaptive_tree_decidable`）」を明示分離し、最適決定木（`adaptive_cost` vs `static_cost`、ユーザー分岐名付き）を描画し、最適第 1 手クエリを `Next Actions` 先頭へ出力する。
  2. `plan-obs --check-fibers` が有限スナップショット上の標本対チェックを行う場合、`exact_algebraic_model` / `bounded=false` と誇大報告せず `bounded=true` 等の正確な証明スコープを返し、主体数 `< 2` や `--target` が `--expose` 外フィールドを読む場合は明示警告（または未検証注意）を付与する。

### Group B：SHIGURE テスト設計の正式機能化（`plan-obs` / `verify` 拡張＋同梱 SKILL）
* **B1（目標粒度 `--goal` と複数テスト条件の比較選択）**:
  * `plan-obs` に `--goal detect | decide | repair | identify` を追加する（`--check-fibers` / `--interpretation` と併用）。
    * `detect`: 正常集合と異常集合の分離（異常有無の検出）
    * `decide`: 指定 `--target`（または件数・述語値）の一致判定
    * `repair`: 同一観測値（観測ファイバー）に属する全候補に共通の有効編集（最小費用編集を含む）が存在するかの判定（SHIGURE 命題 1.15）
    * `identify`: 候補（元の状態・配置）の一意復元
  * 複数の観測条件候補（複数 `--expose` / `--view` またはテスト条件群）が与えられたとき、各条件の「割れファイバー数・反例対・観測費用・目標達成可否」を比較し、目標を満たす最小費用の条件を返す。
* **B2（実測値ファイバー絞り込み＋ 2 手目適応選択）**:
  * `plan-obs` に `--observe <slot=val,...>`（反復・CSV 可）を追加し、`--from <plan-obs-handle>` または `--interpretation` と組み合わせて、実測値に整合する候補のみ（観測ファイバー）へ自動絞り込みを行えるようにする。
  * 絞り込み後の残存候補が空なら `empty_interpretation_fiber`（`undetermined`）、1 目標に定まるなら即確定、割れが残るなら残存候補のみを対象に次手の最小費用テスト条件（または `--adaptive` 決定木）を返す。
* **B3（`plan-obs --adaptive` の同値分割重複排除と到達不能層枝刈り）**:
  * 活性候補集合上で同一の分割を誘導する観測クエリを自動的に同値類へまとめ、最小費用代表のみを探索対象とする（同値エイリアスは証跡に記録）。
  * 全活性候補で充足不能な回答選択肢を層構築前に枝刈りする。必要に応じて上限設定（`--max-strata` またはワークスペース上限）も尊重する。
* **B4（観測結果からの共通修復・最小編集復号）**:
  * ファイバー絞り込み後に `--goal repair` が成立する場合、全候補に共通する最小費用の編集案（および検証済みハンドル）を出力し、`verify --on <handle>` や `solve` とそのまま連鎖できるようにする。
* **B5（`plan-obs --from-trace` のホールドアウト予測 `--predict`）**:
  * `plan-obs --from-trace <id> --max-state-dim N --predict <word,...>` により、復元した最小線形実現（Hankel モデル）から未観測語に対する出力予測値を直接返す。
* **B6（`verify --all-words` の操作集合フィルタ `--op`）**:
  * `verify --all-words --op <OP>...` を追加し、`.law` を編集せずに指定した操作部分集合のみで全語安全性を検証できるようにする。
* **B7（同梱 SKILL `archsig-test-design` の新設）**:
  * `tools/archsig/skills/archsig-test-design/SKILL.md`（および必要参照）を新設し、開発サイクル 02（故障モデル定義 → `plan-obs --goal ...` によるテスト条件設計・比較 → 実測・`record` → 初回割れ時の `--observe` による 2 手目選択 → 最小編集の復号・検証）を AI エージェントが一気通貫で実行できる手順を整備する。既存 `archsig-help`・`_shared` からも導線を接続する。

### Group C：`solve` / `triage` / `verify` 表現力と診断の拡張
* **C1（Issue `#6249` A 案：有界整数・差分不等式の `solve` 対応）**:
  * 既知整数定数と `Z` パラメータの差分制約（$x_i - x_j \le c$、厳密不等式は整数性により $c-1$、等式は二方向、定数上下限 $l \le x_i \le u$）の連言を扱う専用ソルバ経路を `solve` に追加する。
  * `BigInt` による差分グラフ閉包で負閉路（矛盾 → `refuted`）または全パラメータの有限上下限を導出し、有限直積を全列挙して元の式・`when` ガード・更新を通常 Evaluator で全件再検査する。
  * 全候補域（`CandidateSpace`）と有限解集合（`SolutionSet`）を混同せず、上下限が閉じていない無限解系は引き続き理由付き `undetermined`、列挙上限超過は `resource_limit_exceeded` / `interrupted` とする。
  * 論文 6.5 節の 7 件編集式（$z + 3d_C + d_G + 2d_V = 3,\; d_C, d_G, d_V \in \{-1, 0, 1\}$）および `#6249` の初期化順序問題（406 解）を ArchSig 単体で解けること。
* **C2（`Q` 半空間ソルバの高速化と厳密不等式 `<`/`>` 対応）**:
  * `halfspace.rs` で等式制約を 2 本の不等式へ複製せず RREF で前消去し（Farkas / IIS 証跡用の乗数 `eq_comb` を厳密保持）、min-product（`uppers * lowers` 最小）消去順と正スカラー正規化重複排除を導入する。
  * `FmRow` に `strict: bool` を持たせ、`Q` 上の厳密不等式（`<`, `>`）を `solve` で厳密に扱う。
* **C3（固定条件 `if` / `match` / `=>` / `||` の静的特化）**:
  * `ChangeConstraintLowerer`（`lower_expr.rs`）で、条件部・検査対象が不変の既知フィールドのみに依存する `if` / `match` / `=>` / `||` を事前評価して活性分岐のみへ低下させる（`solve` / `solve --optimize` / `solve --future-req` の全経路に効かせる）。
* **C4（`Q`/`Fp` の `!=` 自動低下とアフィン `Q`+`invertible` 高速経路）**:
  * 体（`Q`, `Fp`）上の `lhs != rhs` を `invertible(lhs - rhs)` へ自動低下する（`Z` 上は単元 $\pm 1$ と同値でないため fail-closed を維持）。
  * 全等式がアフィンかつ `!invs_q.is_empty()` の `Q` 系で、まず RREF で $V = p + \mathrm{span}(K)$ を求め、各 $g_i(p + K t) \not\equiv 0$ の検査と厳密標本生成を行う高速経路を有効化する（`system_solve.rs` の `kernel_basis.is_empty()` 時における `invs_q` 未検査の潜在バグも同時修正）。
* **C5（多者間線形合意空間 $N$ と最小素数法報告）**:
  * `solve --diagnose` に SHIGURE 定理 9.8 の $s$ 者間線形合意空間 $N = \ker(\bigoplus_{i=1}^s L_i \to V^*)$ を算出する `linear_syzygy_agreement` 証跡を追加する（共有線形形式の基底、$\dim N$、2 者照合の十分性 $N_2 = N$、現在値のずれ $\delta_\lambda$）。
  * `solve --rational-relax` で整数障害の反例法として最小素数（または最小単因子）を報告する。
* **C6（`triage` の有限 enum (`data`) 競合候補対応）**:
  * `triage` が `data` 列挙型（および `Bool`）スロット上の複数由来競合候補を `undetermined` に落とさず、確認優先度・影響不変条件・最小確認集合としてトリアージできるようにする。
* **C7（`verify` / `solve` の `--law-module <MOD>` 絞り込み）**:
  * `compose --internal-replace` や `--compare-reading` のために複数バージョンの Law（例：`BeforeLaw`, `AfterLaw`）を同一ワークスペースに置く場合でも、`verify` / `solve` で対象モジュールを `--law-module <MOD>` で明示選択できるようにする。

### Group D：幾何学的構造の再利用と局所消去の高速化
* **D1（`solve --from <handle>` による構造再利用）**:
  * `solve --optimize scope` が生成した Ariadne 不能証明書（定理 4.7）および `solve --future-req` が生成した可動方向の像（命題 4.9）を、ハンドルに紐づく再利用可能な構造として保存・ロードできるようにする。
  * `solve --from <handle>` により、(1) 許可範囲（`fix`/`allow` 部分集合）を変えた修復可否再判定を不能証明書から、(2) `--req-dir` を変えた要求方向再判定を可動方向の像から、解き直さず高速に判定する。
  * 適用前提（同一スナップショット・同一構造・線形性・係数域一致）を厳密検査し、条件外の場合は暗黙流用せず明示理由付きで通常求解へフォールバックするか `undetermined` / usage error を返す。
* **D2（局所消去の高速化と自動切替）**:
  * `ariadne.rs` のマージ木構築における $O(m^3)$ 全対比較を、隣接関係ベース探索および木構造キャッシュにより削減する。
  * パッチ数・内部変数数・キャッシュ命中見込みに基づき、局所消去と全体消去を自動選択する（出力封筒・証跡の `--no-cache` バイト完全一致を厳守）。
  * 論文 7.5 節と同じ 2 / 8 / 64 パッチ代表規模入力で実行時間・最大 RSS の前後比較ベンチマークを実測し、64 パッチ変更時の総実行時間を全体消去並み以下へ改善する。

### Group E：PR 影響分析・`-H` 表示・TLA+ 連携の磨き込み
* **E1（`diff --impact` 強化と単一パス増分再検証）**:
  * `diff --impact` で変更パスを `matched_anchors` と `unmodeled_paths` に分類し、`.archmap` にアンカーが存在しない変更パスを `unmodeled_changed_path` として明示報告する。
  * `--changed -` で stdin からの改行区切りパス入力（`git diff --name-only | archsig diff --impact --changed -`）を受理する。
  * `verify --from-diff <diff-handle>`（または `diff --impact --reverify`）により、影響を受けた宣言のみを再検証し、非影響宣言の先行判定を引き継いで単一パスで統合結果を返す（前提となる先行ハンドル不一致時は fail-closed）。
* **E2（`-H` / `explain` / CLI 出力品質の抜本改善）**:
  * `--human` (`-H`) で欠測スロット・`RecordObservation` の `suggested_locations`（`path:L1-L2`）を出力する。
  * `solve --why-not` の生 IR AST ダンプ（および 3 重出力）を表面 DSL 表記へ置換する。
  * `-H` で小さな配列・行列・分岐名・反例引数・`certificates` 要約を `array(1 item(s))` / `object(4 keys: ...)` に潰さず直接表示し、内部マングル名（`v_Schema_Entity_field`, `ext_...`）を `Entity.field` へ復元する。
  * `explain` の言語統一・人間可読な `reevaluation` 要約・`ir_sync == "drifted"` 時の `NextAction` 明示を行う。
  * 生 JSON 埋め込みエラー文字列の解消、typo（`verify --all-words` の `一次非減性`）修正、`help`/`init`/`status` の `[candidate_solution]` 誤タグおよび `diff --impact` の `[regression]` 誤タグ修正、`init --name` の CLI 引数バリデーション（架空ファイル構文エラー廃止）、`compose --help` の必須／任意フラグ表記修正を行う。
* **E3（`tla export` / `tla ingest` 改善）**:
  * `tla export` で不足している `--bound` / `--param` キーを 1 件ずつではなく一括報告する（コピペ可能なフラグ例付き）。
  * `tla ingest` の `TlcOutcomeKind::BoundExceeded` 時に、最終状態と `tla-mapping.json` の `variables[].bound` を照合して `exceeded_variables[]` を `finding.detail` に記録し、既存の `--bound`/`--param` を保持したまま超過変数の範囲を広げた `archsig tla export` コマンドを `next_actions[]` に出力する。
  * `archsig-spec-check/SKILL.md` の `guarded_operation_requires_model_check` 案内から `../_shared/references/tla-bridge.md` へ直接リンクする。

### Group F：バージョン・仕様書・マニュアル・実測同期
* `tools/archsig/Cargo.toml` および CLI `version` 出力を `0.6.1` へ更新する。
* `docs/tool/archsig_v0_6_0_io/`（`README.md`, `execution.md`, `computations.md`, `results.md`, `validation.md`）、`docs/tool/archsig_tla_bridge.md`、`tools/archsig/README*.md`、`tools/archsig/manual/`、および関連 SKILL を v0.6.1 の挙動と完全同期する。

---

## 5. 受け入れ条件（Acceptance Criteria）

| ID | 受け入れ条件 | 一次証拠（テスト・実測） |
| --- | --- | --- |
| **AC1** | **#7119・列挙型最適化・スコープ汚染バグ修正**: (1) `#7119` の `0` vs `0/1` 両表記で `changed_scope == {pair.a, pair.x}`・`cost == scope_cost == total_cost == 1`、`1` vs `1/1` で費用 `2` が完全一致する。(2) 列挙型初期値が「未観測」と誤報告されず、`solve --optimize scope,cost` が有限 enum `allow` で費用・範囲を返す。(3) `compose --visibility` のスコープ外 `Bool`/enum 漏れ、`solve`/`plan-obs --interpretation` の無関係エンティティ `Z`/`Q` 汚染、`plan-obs --interpretation --change` の分岐代入前未観測判定がすべて解消する。 | 単体・統合・CLI 回帰テスト（修正前失敗→修正後成功を確認） |
| **AC2** | **`compose` / `diff` / `status` 実機バグ修正**: (1) 衝突する 3 ハンドルの `compose --merge H1 H2 H3` が偽 `ESTABLISHED` を返さず `REFUTED`（exit `1`）と衝突詳細を返す。(2) `compose --assemble --join EntityA.field==EntityB.field` がスナップショット間を正しく結合する。(3) `compose --internal-replace` の `REFUTED` が具体的な反例・障害 finding を返す。(4) `diff v1 v2` が未変更の継承 `Ref<T>` を `slot_changed` と報告しない。(5) `status` が未参照宣言を含む全宣言を正確に一覧する。 | 統合・CLI 回帰テスト |
| **AC3** | **`next_actions[]` と `plan-obs` 信頼性修正**: (1) `stale_content` 時に裸の `lock --rehash` が出ず、`lock --check` の `line_shifted` のみ時は `lock --relocate` を提案する。(2) `tla export` の提案コマンドが TLC 非 0 終了時でも `tla ingest` を実行する。(3) `solve` の `tla export` 提案が実モジュール名を埋め、`--workspace`/`--root` が伝播する。(4) `plan-obs --check-fibers` が有限標本チェックを `exact_algebraic_model`/`bounded=false` と報告しない。(5) `plan-obs --adaptive` が最適決定木（ユーザー分岐名付き）を描画し、最適第 1 手クエリを `Next Actions` 先頭に出す。 | CLI 統合テスト（JSON・`-H` 出力検証） |
| **AC4** | **テスト設計（目標粒度比較＋適応絞り込み＋重複排除）**: (1) SHIGURE 論文第6章の 2 項目出金（`1,1` / `1,2` / `1,3` Gwei＋入口追加）に対し、`plan-obs --goal detect|decide|repair|identify` が論文表と一致する割れ数・最小費用選択を返す。(2) 8.6 節の初回観測→`--observe` ファイバー絞り込み→2 手目（`0,1` Gwei）選択および同値分割重複排除により 81 候補・時計問題が上限超過せず完結する。 | 論文再現統合テスト＋CLI E2E テスト |
| **AC5** | **観測復号・Hankel 予測・`--op` フィルタ・同梱 SKILL**: (1) ファイバー絞り込み後の共通最小編集が `plan-obs --goal repair` / `solve` で復号・`verify --on` で再検証できる。(2) `plan-obs --from-trace --predict` が論文 8.6 節の 4 手ホールドアウト予測と一致する。(3) `verify --all-words --op` が操作部分集合を正しくフィルタする。(4) `tools/archsig/skills/archsig-test-design/` が追加され、資産検証・導線整合を満たす。 | 統合テスト＋SKILL 検証＋代表題材通し実行 |
| **AC6** | **有界整数・差分不等式（#6249 A 案）**: (1) `#6249` の初期化順序問題で全 406 解・非一意判定・上限 3 の唯一解 `(1,2)`・上限 2 の空・矛盾サイクル・`BigInt`・無限解系 `undetermined` が仕様どおり動作する。(2) 論文 6.5 節の 7 件最小編集式が ArchSig 単体で解け、全 7 案が最小費用・再評価一致する。 | 単体・統合・CLI テスト（`CandidateSpace` と `SolutionSet` 分離確認含む） |
| **AC7** | **`Q` 不等式・条件特化・`!=`・多者線形合意・`triage` enum・`--law-module`**: (1) `Q` の `<`/`>` および等式＋不等式混合系が RREF 前消去で高速・正確に解け、Farkas/IIS 証跡を保つ。(2) 固定条件 `if`/`match`/`=>` が `solve` 3 モードで静的特化される。(3) `Q`/`Fp` の `!=` が `invertible` へ低下しアフィン `Q`+`invertible` が Gröbner なしで解ける（`Z` の `!=` は fail-closed 維持）。(4) `solve --diagnose` が 4 音源の輪（定理 9.8）の共有線形形式・$\dim N$・ずれを返し、`--rational-relax` が最小素数法 `2` を報告する。(5) `triage` が有限 enum 競合を処理し、`verify`/`solve` が `--law-module` で対象 Law を絞り込める。 | 単体・統合・論文例再現テスト |
| **AC8** | **構造再利用（`solve --from <handle>`）**: (1) Ariadne 不能証明書から全許可範囲の可否再判定（論文 7.2 節 64 通り相当）が通常求解と 100% 一致する。(2) 可動方向の像から要求方向変更の再判定（論文 7.3 節相当）が通常求解と 100% 一致する。(3) 構造・スナップショット不一致や非線形条件外では暗黙流用せず fail-closed / 通常求解フォールバックする。 | 統合・CLI E2E テスト（正例＋負例） |
| **AC9** | **局所消去の高速化・自動切替**: (1) 2 / 8 / 64 パッチ代表入力で `--no-cache` 出力が既存結果とバイト完全一致（または数学的同値＋正規化一致）し、全解が再評価を通る。(2) 64 パッチ変更時の総実行時間・最大 RSS を変更前後で実測比較し、大幅な時間短縮を確認・記録する。 | ベンチマーク実測記録＋回帰テスト |
| **AC10** | **`diff --impact`・`-H`/`explain`・TLA+ 連携改善**: (1) `diff --impact` が未モデル化パスを `unmodeled_changed_path` として報告し、`--changed -` と単一パス増分再検証が全件 `verify` と一致する。(2) `-H` が欠測スロット `suggested_locations`・表面 DSL `why-not`・展開済み小配列/分岐名/非マングル名を表示し、誤タグ・typo・生 JSON 埋め込み・`init --name` 構文エラー・`explain` 言語混在/`drifted` 警告漏れが解消する。(3) `tla export` が不足 `--bound`/`--param` を一括報告し、`tla ingest` が `TypeOK` 超過変数と拡張済み `--bound` コマンドを返す。 | CLI E2E テスト＋TLA+ 統合テスト |
| **AC11** | **仕様同期・非破壊・品質基準**: 新規 CLI サブコマンドが追加されていない（16 コマンド維持）、`cargo test` / `clippy` / `fmt` / `git diff --check` / 不可視 Unicode 検査が全通過し、恒久仕様書・README・manual・SKILL が v0.6.1 実装と同期している。 | CI 実行ログ＋差分監査＋独立 2 lane `prd-completion-review` |

---

## 6. Failure Contract（この作業での失敗判定条件）

次のいずれかに該当した場合、本 PRD は未完了・失敗と判定する。

1. 新規のトップレベル CLI サブコマンドを追加した。
2. 未観測・適用条件外・無限解集合（例：上下限のない整数不等式）・構造再利用の前提不一致を、黙って近似・`established`・`refuted` へ倒した。
3. 衝突する 3 方向 `compose --merge` が `ESTABLISHED` を返す、または有限スナップショットの `plan-obs --check-fibers` が `exact_algebraic_model` / `bounded=false` と誇大報告する状態が残った。
4. `Q` 型リテラル修正（#7119）で、異なる係数域（`Z` 変数と `Q` 変数など）の暗黙変換を許してしまった。
5. 有界整数差分不等式（#6249 A 案）で、`CandidateSpace` を解集合へすり替えたり、通常 Evaluator による全件再検査を省いたりした。
6. 局所消去の高速化・自動切替により、`--no-cache` との出力一致不変条件や解の健全性が崩れた、またはコード読解のみで実測ベンチマークを取らずに完了とした。
7. 既存の v0.6.0 統合テスト・E2E テストの退行、アサーション弱化、または CI 合計時間 3 分超過が発生した。
8. 恒久仕様書（`docs/tool/archsig_v0_6_0_io/` 等）や同梱 SKILL を更新せず実装のみ先行させた。

---

## 7. 実装計画（依存順・進行ステップ）

実際の Issue / PR の分割・統合単位は `$prd-loop` 側で到達点とレビュー可能性から判断する。

1. **Step 1（土台・重大バグ修正：Group A）**
   * Issue `#7119`、列挙型最適化、スコープ汚染 3 点、`compose --merge`/`--assemble --join`/`--internal-replace`、`diff` `Ref<T>`、`status` 宣言欠落、`next_actions[]` 罠、`plan-obs` 決定木可視化・`--check-fibers` スコープ修正を先行解消し、すべて回帰テストで固定する。
2. **Step 2（ソルバ表現力・診断・`triage` 拡張：Group C）**
   * 有界整数・差分不等式（#6249 A 案）を先行実装して論文 6.5 節の最小編集求解を通す。続いて `Q` 半空間ソルバ改善（RREF 前消去＋`<`/`>`）、固定条件静的特化、`!=` 自動低下＆アフィン `Q`+`invertible` 高速化、多者線形合意空間 $N$（定理 9.8）・最小素数法報告、`triage` enum 対応、`verify`/`solve` の `--law-module` を統合する。
3. **Step 3（SHIGURE テスト設計統合：Group B）**
   * `plan-obs --adaptive` の同値分割重複排除・到達不能層枝刈りを土台に、`--goal detect|decide|repair|identify`、`--observe` ファイバー絞り込み＋ 2 手目選択、最小編集復号、`--from-trace --predict`、`verify --all-words --op` を実装し、同梱 SKILL `archsig-test-design` を整備する。
4. **Step 4（構造再利用・局所消去高速化：Group D）**
   * `solve --from <handle>`（Ariadne 不能証明書・可動方向の像の再判定）を実装し、続けて `ariadne.rs` 木構築のボトルネック解消・局所／全体消去の自動切替と 2/8/64 パッチ実測ベンチマークを実施する。
5. **Step 5（PR 影響分析・`-H` 出力品質・TLA+ 連携：Group E）**
   * `diff --impact` の未モデル化検知・`--changed -`・単一パス増分再検証、`-H`/`explain`/`why-not`/`init --name`/`compose --help` の抜本磨き込み、`tla export` 一括不足報告・`tla ingest` `TypeOK` 超過変数案内を実装する。
6. **Step 6（仕様同期・バージョン更新・最終 QA：Group F）**
   * `0.6.1` バージョン更新、恒久仕様書・README・manual・SKILL 同期、`archsig-qa-loop` 相当の通し実測、および独立 2 lane `$prd-completion-review` を経て本 PRD を削除する。

---

## 8. 対象外（Non-goals — v0.7.0 以降へ送る項目）

* `archsig record --on <handle>#<idx>`（候補の `proposed` スナップショット直接実体化）および `record --dry-run` / `--batch` 複数エラー集約
* Hankel 復元ハンドルから `verify --on <handle> --all-words` への直接接続
* 2 エンティティ以上不変条件の `verify` `partial` バックエンド対応、および離散＋数値混在 `change` の `solve --why-not` 対応
* 高次変形障害 `solve --future-req --order <m>`（$m \ge 2$、定理 10.2）および同時変更幅 $K_w$ `compose --migrate --step-width <w>`（定理 9.3）
* 無限解集合を含む一般整数不等式表現（Issue `#6249` B 案）
* 導来代数幾何・高次トポス理論（余接複体・高次降下等）の全面拡張、実コードパーサ内蔵、および FieldSig / SFT 連携

---

## 9. 停止条件

次の場合は実装・反復を止め、人間へ判断を仰ぐ。

1. 既存 v0.6.0 の DSL 文法・統一出力封筒スキーマ・既存フラグの破壊的変更が必要になった場合。
2. 局所消去の自動切替や `solve --from <handle>` の再利用範囲について、健全性と性能のトレードオフ判断が必要になった場合。
3. テスト設計（`--goal repair` の復号等）で、仕様未定義の境界や人間による製品語彙判断が必要になった場合。
4. CI 実行時間が 3 分制限に抵触し、テスト構成や CI 変更の承認が必要になった場合。
5. 保護対象文書（`outreach/paper/**` 等）の更新が必要になった場合（本 PRD では保護対象を編集しない）。
