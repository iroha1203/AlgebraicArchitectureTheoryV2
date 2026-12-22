# ArchSig v0.6.1 PRD（第VII部再構成・Law 駆動 QA・TLA+ 疎結合強化・セルフホスティング）

| 項目 | 内容 |
| --- | --- |
| 状態 | Draft |
| 対象配置 | `tools/archsig/**`, `tools/archsig/self_model/**`, `docs/tool/archsig_v0_6_0_io/**`, `docs/tool/archsig_tla_bridge.md`, `docs/tool/guideline.md`, `tools/archsig/skills/**`, `tools/archsig/manual/**`, `tools/archsig/README*.md` |
| 関連 Issue | `#7119`（`Q` 型 `0` vs `0/1` 費用差異バグ）, `#6249`（有界整数差分不等式 A 案）, `#6376`（ArchSig SHIGURE 全体トラッキング） |
| 基準仕様・参照先 | [ArchSig v0.6.0 製品コンセプト](../tool/archsig_v0_6_0_concept.md), [ArchSig v0.6.0 I/O 仕様](../tool/archsig_v0_6_0_io/README.md), [ArchSig 公開用語集](../tool/archsig_terminology.md), [TLA+ 連携仕様](../tool/archsig_tla_bridge.md), [SHIGURE 数学本文 第22章](../aat/algebraic_geometric_theory/part_7/chapter_22_reconstruction_from_local_models.md)・[第23章](../aat/algebraic_geometric_theory/part_7/chapter_23_finite_determination_and_minimal_realizations.md)・[第24章](../aat/algebraic_geometric_theory/part_7/chapter_24_uniform_finiteness_of_polynomial_operations.md), [SHIGURE 論文 第6章](../../outreach/paper/shigure/ja/06-test-design.md)・[第7章](../../outreach/paper/shigure/ja/07-evaluation.md)・[第8章](../../outreach/paper/shigure/ja/08-observation.md)・[第9章](../../outreach/paper/shigure/ja/09-repair.md)・[付録B](../../outreach/paper/shigure/ja/appendix-b-reproduction.md) |
| 適用ガイドライン | [Tooling 編集ガイドライン](../tool/guideline.md), [Workflow guideline](../workflow/guideline.md), [PRD guideline](guideline.md), [語彙ルール](../workflow/vocabulary.md) |
| 実行ループ | `$prd-loop`（最終完了判定は `$prd-completion-review` 独立 2 lane） |
| CI 変更要否 | 不要（既存の ArchSig Rust テスト CI をそのまま利用し、準備・コンパイル・テスト合計 3 分以内を維持する） |

---

## 1. 問い

> 既存の 16 CLI コマンド体系・統一 DSL・統一出力封筒（`archsig.response/1`）・三層分離・外部ツールとの疎結合性・`undetermined` 規律を一切崩さずに、次の 4 領域を ArchSig v0.6.1 のエンジン強化と同梱 SKILL へ統合し、Python 補助スクリプトや手書き TLA+・手書き QA 表に頼っていた主要ワークフローを決定論的・高速・正確に完結させられるか。
>
> - **基盤と性能**: 実機ドッグフーディングで特定した重大バグ修正、ソルバ表現力拡張、幾何学的構造の再利用、局所消去の高速化、`-H` 出力品質改善
> - **第VII部「再構成」エンジン**: 有限決定（分離 vs 延長）、局所表からの復元・再同定 groupoid、最小実現ハンドルの全コマンド直結、`record --on` 閉ループ
> - **Law 駆動 QA テスト設計と TLA+ 疎結合強化**: 統一 Law からの境界値・ネガティブ・カバレッジ・`diff`/`tla` 連動 QA 計画、および DSL 非汚染な TLA+ 表現力・全ステップ反例還流の拡充
> - **セルフホスティング開発**: ArchSig 自身のアーキテクチャ規律を統一 DSL セルフモデルとして管理し、ArchSig 自身で検証しながら開発する体制の確立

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
3. **Law 駆動 QA テスト設計の未統合**
   * 論文第6章・8.6節の「目標粒度（検出 / 判定 / 最小編集 / 状態復元）に応じたテスト条件比較」「初回観測値によるファイバー自動絞り込み→2手目の適応選択」「観測値からの最小編集復号」が本体になく Python 補助スクリプトに依存していた。
   * 設計・実装後に既存の統一 Law をそのまま QA テスト設計へ流す仕組み（境界値・同値分割・ガード分岐ケース導出、不変条件ごとの最小ネガティブケース、操作列／TLC 反例リグレッションシナリオ、仕様［Law］識別カバレッジ診断、`diff --impact` 連動の最小 QA リグレッション計画、言語非依存 Given/When/Then テスト設計仕様出力）が欠けていた。
   * `plan-obs --adaptive` で同値分割の重複排除と到達不能層の枝刈りがなく、`stratum limit (128)` や 16 クエリ上限に容易に到達した。また同梱 SKILL にテスト設計・QA 担当の SKILL が欠けていた。
4. **ソルバの表現力・診断の崖**
   * **Issue `#6249`**: `Z` 型パラメータの有界整数・差分不等式（$x_i - x_j \le c$、$-1 \le d \le 1$ 等）が未対応で、初期化順序問題や論文 6.5 節の 7 件最小編集表が直接解けない。
   * `Q` 半空間ソルバ（[halfspace.rs](../../tools/archsig/crates/shigure/src/algebra/halfspace.rs)）が等式を 2 本の不等式へ展開し固定逆順で消去するため行爆発を起こしやすく、厳密不等式 `<`/`>` も未対応。
   * `solve` 系（[lower_expr.rs](../../tools/archsig/crates/compiler/src/solve/lower_expr.rs)）で不変フィールドによる `if`/`match`/`=>` 条件分岐と `Q`/`Fp` の `!=` が即 `undetermined` になり、アフィン `Q`+`invertible` でも Gröbner 計算へ落ちてしまう（[system_solve.rs](../../tools/archsig/crates/shigure/src/algebra/system_solve.rs) の潜在バグ含む）。
   * `solve --diagnose` の `derived_tor1` は 2 者間のみで 3 者以上の循環合意（定理 9.8）や RHS 衝突時の共有変数を取り逃がす。`solve --rational-relax` は最小素数法ではなく `4`/`8` 等を返す場合がある。
   * 同一ワークスペースに `BeforeLaw` と `AfterLaw` を同居させると `verify`/`solve` が全 Law を同時に強制してしまう。
5. **幾何学的構造の再利用と局所消去の性能問題**
   * 論文 7.2〜7.3 節で、Ariadne 不能証明書（定理 4.7）と可動方向の像（命題 4.9）を保存すれば許可範囲・要求方向変更に対して 100% 再判定できることが実証されたが、CLI からハンドル経由で再照会する経路がない。
   * 論文 7.5 節で、64 パッチの局所消去（2639 ms）が全体消去（547 ms）より遅いことが実測された。[ariadne.rs](../../tools/archsig/crates/shigure/src/algebra/ariadne.rs) の木構築が毎回 $O(m^3)$ の全対比較（64 パッチで 43,680 対）を行っていることが主要因候補として特定されている。
6. **SHIGURE 第VII部「再構成」のエンジン未接続**
   * 操作グラフによる有限決定（定理 23.1：連結成分写像 $j: \pi_0(G[F]) \to \pi_0(G)$ による分離不足 vs 延長障害の診断）がエンジンになく、局所整合な解が大域へ延長できない原因と観測不足の原因を切り分けられない。
   * 局所観測表の整合族からの対象・射・比較同型の復元（定理 22.2 / 22.5）および有限行列修復族の再同定（ゲージ自由度 $C_S^0$ の作用 groupoid、定理 23.2）が構造化出力として整備されていない。
   * `plan-obs --from-trace` で復元した Hankel 最小実現（定理 23.9 / 23.10）を正規ハンドルとして `verify --on <handle> --all-words` / `solve` / `tla export` へ直接流す経路、および復元・修復ハンドルを `.archmap` の `proposed` スナップショットへ直接実体化する `record --on <handle>#<idx>` が欠けている。
7. **TLA+（TLC）疎結合双方向連携の表現力・反例還流・UX の壁**
   * 現行の `tla export` は「単一エンティティ・単一主体」かつ `match` / `let` / `rem` / `Option<T>` 非対応であり、複数主体が競合する並行プロトコルや `data` enum 分岐を含む実戦 Law が exit `69` で弾かれる。
   * 活性（Liveness / ソフトロック検出）や状態空間制約（`CONSTRAINT`）・対象アクション絞り込み（`--op`）を DSL 非汚染のまま射影する手段がない。
   * `tla ingest` は反例の最終状態（`<subj>_ce`）しか戻さず、どの操作列で壊れたかを示す反例トレース全ステップの構造化証跡・タイムライン表示が欠落している。
   * `tla export` の不足 `--bound`/`--param` が 1 件ずつ報告され、前回設定の再引き継ぎ経路もなく、`tla ingest` が `TypeOK` 超過変数を特定せず既存 `--bound`/`--param` を落としたコマンドを提案している。
8. **PR 影響分析と `-H` / `explain` 表示の摩擦**
   * `diff --impact` が未モデル化の新規変更ファイルを 0 影響と区別せず、増分再検証も外部スクリプト任せ。
   * `-H` が `solve --why-not` で生 IR AST を 3 重ダンプし、小さな値・行列・分岐名・反例引数・`certificates` を `array(1 item(s))` / `object(4 keys: ...)` に潰す。内部マングル名（`v_Schema_Entity_field`, `ext_...`）、日英混在、typo（`一次非減性`）、誤 `kind` タグ（`help`/`init`/`status` の `candidate_solution`、`diff --impact` の `regression`）、`explain` の `drifted` 警告漏れ、`init --name` 小文字時の架空ファイル構文エラーがある。

---

## 3. 設計原則と不変条件

1. **新規 CLI サブコマンドを追加せず、統一 DSL 仕様を可能な限り変更しない**: 既存の 16 コマンド体系（`init`, `fmt`, `lock`, `record`, `status`, `verify`, `solve`, `compose`, `triage`, `plan-obs`, `diff`, `show`, `explain`, `tla`, `version`, `help`）と v0.6.0 統一 DSL（`.atoms` / `.law` / `.archmap`）の文法を維持する。第VII部「再構成」・QA テスト設計・TLA+ 連携強化を含む全機能は、DSL を肥大化させず既存コマンドのフラグ拡張・ハンドル連携・内部エンジン強化として統合する。
2. **三層分離・パーサ非内蔵・結論注入禁止の厳守**: Schema（`.atoms`）・Law（`.law`）・Observation（`.archmap`）の文法分離と、ArchSig バイナリ本体の言語・フレームワーク非依存性を維持する。テスト設計の言語別・現場別手順は同梱 SKILL（`archsig-test-design`）側へ置く。
3. **判定不能（`undetermined`）規律と適用条件・証明スコープの誠実な報告**: 未観測・適用条件外・無限解集合・資源上限超過は近似や暗黙フォールバックで誤った `established` / `refuted` にせず、正確な理由コード付き `undetermined`（exit `2`）を返す。有限標本チェックを `exact_algebraic_model` / `bounded=false` と偽装せず、構造再利用（`solve --from`）も適用条件を満たさない場合は暗黙流用しない。
4. **`--no-cache` バイト完全一致不変条件と後方互換性**: キャッシュや局所／全体消去の自動切替によって出力封筒・証跡の意味が変わってはならない。既存の v0.6.0 ワークスペース入力との後方互換性を維持する。
5. **後段ツール（TLA+ / TLC・各言語テストフレームワーク）との疎結合性の厳守**: `archsig tla export` / `archsig tla ingest` は純粋 Rust のファイル生成・解析のみに徹し、Java / TLC ランタイムの要求や直接起動による密結合を持ち込まない。統一 DSL（`.atoms` / `.law` / `.archmap`）へ TLA+ 固有構文を混入させず、活性・制約・境界指定は `tla export` の射影設定として疎結合に与える。同様に、QA テスト設計でも本体へ特定言語のテストコード生成器（pytest / JUnit / Vitest / Playwright 等）を持ち込まず、言語非依存の構造化テスト設計仕様（Given / When / Then）の出力までに徹し、各言語のテストコード化や手動 QA 表化は同梱 SKILL（`archsig-test-design`）側へ疎結合に委ねる。
6. **仕様同期**: 新規フラグ・出力フィールド・理由コード・計算範囲の拡張は、実装と同じ変更の中で [ArchSig I/O 仕様](../tool/archsig_v0_6_0_io/README.md)（v0.6.1 追補）・[TLA+ 連携仕様](../tool/archsig_tla_bridge.md) および関連文書へ同期する。
7. **セルフホスティングの原則（ArchSig で ArchSig を開発する）**: v0.6.1 以降、ArchSig 自身の設計仕様・変更影響・QA テスト観点を ArchSig 自身の統一 DSL ワークスペース（セルフモデル）で管理し、実コードへのソースアンカー同期と自己検証を回しながら開発を進める（結論注入は禁止し、実コードの原始観測から Law を計算する）。

---

## 4. 要求仕様（全 9 グループ）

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
  3. **`compose --internal-replace` の反証根拠出力**: `REFUTED` 時に 0-finding で終わらせず、具体的な反例・障害 witness および理由を `findings[]` と `explain` へ出力する。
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

### Group B：SHIGURE テスト設計・Law 駆動 QA サポートの正式機能化（`plan-obs` / `verify` 拡張＋同梱 SKILL）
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
* **B7（Law からの境界値・同値分割・ガード分岐テストケース自動導出）**:
  * `plan-obs --test-cases`（境界値・同値分割・ガード分岐導出モード）を追加し、統一 Law の `invariant required`（等式・不等式）・`operation` の `when` ガード・`data` enum 分岐から、境界点（on-point / off-point）・同値類代表・ガード通過／拒否の境界ケースを決定論的に生成する。
  * 出力はテストフレームワーク非依存の構造化テスト設計仕様（`Given` 初期状態 / `When` 操作・入力 / `Then` 期待 Law 判定・確認すべき観測スロット・根拠 Law 宣言・ソースアンカー）として `evidence` に記録し、`-H` では QA レビューへそのまま使える Markdown テスト設計表を表示する。無界・未観測で境界点が一意に構成できないケースは仮に生成せず理由コード付き `undetermined` または未生成理由を明示する。
* **B8（不変条件ごとの最小ネガティブケースと操作列・TLC 反例リグレッションシナリオ抽出）**:
  * 各 `invariant required` をちょうど 1 つだけ破る最小逸脱ケース（ネガティブテスト仕様：「このテストが通れば実装が Law を破っている」検証ケース）を自動生成し、全生成ケースが通常 Evaluator で期待どおりの判定になることを保証する。
  * `operation` 群の各実行・ガード拒否を網羅する最小遷移列、および `tla ingest` が還流した反例トレース（`trace_steps[]`）を、同一の Given / When / Then 形式のリグレッションテスト仕様へ変換・出力できるようにする（例：`plan-obs --test-cases --from-tla <tla-ingest-handle>`）。
* **B9（仕様［Law］識別カバレッジ診断とテスト漏れ検出）**:
  * `plan-obs --coverage` を追加し、現在定義された観測条件・テストケース集合に対して、どの `invariant`・どの `when` ガード分岐・どの故障仮説が「未観測」または「正常と観測ファイバーが割れていない（バグがあってもテストで見抜けない）」かを数学的に診断し、未カバー項目と追加すべき最小費用のテスト条件を返す。
* **B10（`diff --impact` 連動の最小 QA リグレッション計画）**:
  * `plan-obs --test-cases --from-diff <diff-handle>`（および `diff --impact` からの `next_actions[]` 連携）により、PR の変更差分で影響を受ける `invariant`・`operation`・ソースアンカーのみを対象にした最小費用の QA リグレッションテスト計画を自動生成する（先行ハンドル不一致は fail-closed、未モデル化変更パスは `unmodeled_changed_path` 警告を引き継ぐ）。
* **B11（同梱 SKILL `archsig-test-design` の新設と疎結合なテストコード／QA 表化）**:
  * ArchSig 本体へ特定言語のテストコード生成器を持ち込まない疎結合性を維持し、`tools/archsig/skills/archsig-test-design/SKILL.md`（および必要参照）を新設する。
  * 設計・実装後のテスト設計・QA ワークフロー（統一 Law から `plan-obs --test-cases` / `--coverage` / `--from-diff` / `--from-tla` で QA テスト設計仕様を生成 → リポジトリ言語の自動テストコードまたは手動 QA チェックリストへ変換 → 実測・`record` → テスト失敗時に故障モデル＋`--observe` による 2 手目選択・原因特定・最小編集の復号と検証）を AI エージェントが一気通貫で実行できる手順を整備する。既存 `archsig-help`・`_shared` からも導線を接続する。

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

### Group E：SHIGURE 第VII部「再構成」エンジンの統合（DSL 非変更・既存コマンド拡張）
統一 DSL の文法・構文を一切肥大化させず、既存の 3 入力と統一 IR 上のエンジン強化として第VII部（第22〜24章）の再構成・有限決定・最小実現復元を統合する。
* **E1（操作グラフによる有限決定：分離 vs 延長の自動診断 — 定理 23.1）**:
  * 既存 DSL の `operation`・`expose`・`correspondence` から誘導される操作グラフ $G$ と観測部分集合 $F$ に対し、連結成分写像 $j: \pi_0(G[F]) \to \pi_0(G)$ を計算するエンジン経路を `plan-obs`（および `compose --assemble`）へ追加する。
  * **分離不足**（$j$ 非全射：未観測の連結成分と最小追加観測頂点）と **延長障害**（$j$ 非単射：大域連結だが $G[F]$ で分断されている成分対と最小追加辺）を厳密分離して `evidence`・`findings[]`・`next_actions[]` へ出力する（無限成分や前提外は fail-closed）。
* **E2（局所観測表からの大域モデル・全解・再同定 groupoid の完全復元 — 定理 22.2 / 22.5・定理 23.2）**:
  * 大域モデルの事前存在を仮定せず、局所表の整合族（全域性・一意性・原始 Law 充足）から対象・すべての射（非可逆射を含む）・比較同型を復元するエンジン経路を `compose --assemble` / `solve` へ統合する。
  * 実効的な体上の有限行列修復族（`solve`）において、特解＋核基底 $h = h_0 + \sum_i t_i z_i$ に加え、再同定（ゲージ自由度 $C_S^0$ の作用 $h \mapsto h + d^0 b$ と核 $\ker d^0$）を算出して本質的に異なる設計解の商（作用 groupoid）を構造化証跡へ出力し、不能時は反証データ／線形不能証明書 $\psi$ を返す。有限担体では全解表・比較射・不能反証データを有限計算で出力する（無限担体・非実効域は fail-closed）。
* **E3（最小実現の再構成ハンドル → 全コマンド直結 — 定理 23.9 / 23.10）**:
  * `plan-obs --from-trace` が復元した最小線形実現（Hankel モデル）を正規の再利用可能ハンドルとして永続化し、`verify --on <handle> --all-words`、`solve --on <handle>`、`tla export --on <handle>`、`plan-obs --test-cases --on <handle>` へ直接渡せるようにする（DSL 文法変更なし）。
  * 必要語長 $2N-1$ 不足や非線形操作は引き続き `unobserved_dependency` / `applicability_condition_not_met` で fail-closed とする。
* **E4（再構成・修復ハンドルのスナップショット実体化 `record --on <handle>#<idx>` と一様語長所属恒等式証明 — 定理 24.3 / 24.4）**:
  * `archsig record --on <handle>#<idx>` を追加し、`solve`・`plan-obs --from-trace`・`compose --assemble` が出力した検証済みハンドルから、`proposed` スナップショットを統一 DSL（`.archmap`）へ直接・原子的に実体化できるようにする（`observed` 由来を汚染しない）。
  * `verify --all-words`（`safe_scheme`）の出力証跡へ、定理 24.3 の普遍語長安定化に伴う所属恒等式証明（membership certificate）と独立再検証結果を明示付与する。

### Group F：TLA+（TLC）疎結合双方向連携の大幅強化
ArchSig の純粋 Rust・Java/TLC 非依存・統一 DSL 非汚染という疎結合原則を厳守したまま、`tla export` と `tla ingest` の表現力・反例還流・運用 UX を実戦水準へ引き上げる。
* **F1（既存統一 DSL の式・型表現力の TLA+ 写像拡張）**:
  * 統一 DSL へ TLA+ 固有文法を追加せず、既存 DSL の `match`（→ TLA+ `CASE`）、`let`（→ `LET ... IN`）、`rem`（→ `%`）、およびスカラー／有限 enum 上の `Option<T>` を `tla export` の対応サブセットへ拡張する（未対応型・未対応構文は引き続き exit `69` で fail-closed）。
* **F2（複数エンティティ・複数主体による並行インターリービングのエクスポート）**:
  * 現行の「単一エンティティ・単一主体」制限を解除し、複数エンティティ（例：`Order` × `Inventory`）や同一エンティティの複数主体（例：`--subject w1 --subject w2`）に跨る `operation`・`invariant required` を、非衝突な状態変数・主体別アクション族として TLA+ へ導出できるようにする。
  * 複数主体時も全対象フィールドの観測済み検査・`--bound`（主体修飾または型修飾）・`tla-mapping.json` の逆写像を維持し、未観測や境界不足は引き続き exit `65` で fail-closed とする。
* **F3（DSL 非汚染の活性・状態空間制約射影とアクション絞り込み）**:
  * 統一 DSL へ時相論理構文を混ぜず、`tla export` の射影フラグとして、`--op <OP>...`（対象 `operation` の絞り込み）、`--state-constraint <VIEW>`（既存 `Bool` `view` の `CONSTRAINT` 射影）、および `--eventually <VIEW>`＋`--fairness weak|strong|none`（既存 `Bool` `view` からの到達性・活性 `PROPERTIES` 射影と公平性指定）を追加する。
  * `tla ingest` で活性違反（`Temporal properties were violated.` / lasso トレース）を新たな対応区分（`liveness_counterexample` / `verdict: "liveness_violated"`、exit `1`）として、安全性違反・デッドロック・`TypeOK` 超過・有限通過と厳密に区別して還流する。
* **F4（反例トレース全ステップの構造化還流・タイムライン表示・次手接続）**:
  * `tla ingest` が最終状態 `<subj>_ce` の原始値還流に加え、TLC ログの反例トレース全ステップ（`State 1 → Action → State 2 → ... → State N` のアクション名・状態値・前後差分・lasso ループ開始点）を構造化 `evidence`（`trace_steps[]`）として保持し、`-H` で人間可読なタイムライン表示を行う。
  * 反例・デッドロック・活性違反の `next_actions[]` から、元の Law での独立再検証（`verify`）・再現テスト設計（`plan-obs` / `archsig-test-design`）・修復検討（`solve`）へ繋がる実行可能コマンドを出力する（結論ラベルの `.archmap` 注入は引き続き禁止）。
* **F5（疎結合 UX の摩擦ゼロ化：一括境界案内・`--from-mapping` 引き継ぎ・`TypeOK` 超過案内）**:
  * `tla export` で不足している `--bound` / `--param` キーを 1 件ずつではなく一括報告し、初期値を含むコピペ可能な推奨フラグ例を出力する。
  * `tla export --from-mapping <tla-mapping.json>` により、前回エクスポートの `--bound` / `--param` / `--check-deadlock` / `--op` 等を引き継ぎつつ変更分だけ上書き再生成できるようにする。
  * `tla ingest` の `TlcOutcomeKind::BoundExceeded` 時に、最終状態と `tla-mapping.json` の `variables[].bound` を照合して `exceeded_variables[]` を `finding.detail` に記録し、既存の `--bound`/`--param` を保持したまま超過変数の範囲を広げた `archsig tla export` コマンドを `next_actions[]` に出力する。
  * `archsig-spec-check/SKILL.md` の `guarded_operation_requires_model_check` 案内から `../_shared/references/tla-bridge.md` へ直接リンクし、同リファレンスも v0.6.1 拡張へ同期する。

### Group G：PR 影響分析・`-H` 表示品質の磨き込み
* **G1（`diff --impact` 強化と単一パス増分再検証）**:
  * `diff --impact` で変更パスを `matched_anchors` と `unmodeled_paths` に分類し、`.archmap` にアンカーが存在しない変更パスを `unmodeled_changed_path` として明示報告する。
  * `--changed -` で stdin からの改行区切りパス入力（`git diff --name-only | archsig diff --impact --changed -`）を受理する。
  * `verify --from-diff <diff-handle>`（または `diff --impact --reverify`）により、影響を受けた宣言のみを再検証し、非影響宣言の先行判定を引き継いで単一パスで統合結果を返す（前提となる先行ハンドル不一致時は fail-closed）。
* **G2（`-H` / `explain` / CLI 出力品質の抜本改善）**:
  * `--human` (`-H`) で欠測スロット・`RecordObservation` の `suggested_locations`（`path:L1-L2`）を出力する。
  * `solve --why-not` の生 IR AST ダンプ（および 3 重出力）を表面 DSL 表記へ置換する。
  * `-H` で小さな配列・行列・分岐名・反例引数・`certificates` 要約を `array(1 item(s))` / `object(4 keys: ...)` に潰さず直接表示し、内部マングル名（`v_Schema_Entity_field`, `ext_...`）を `Entity.field` へ復元する。
  * `explain` の言語統一・人間可読な `reevaluation` 要約・`ir_sync == "drifted"` 時の `next_actions[]` 明示を行う。
  * 生 JSON 埋め込みエラー文字列の解消、typo（`verify --all-words` の `一次非減性`）修正、`help`/`init`/`status` の `[candidate_solution]` 誤タグおよび `diff --impact` の `[regression]` 誤タグ修正、`init --name` の CLI 引数バリデーション（架空ファイル構文エラー廃止）、`compose --help` の必須／任意フラグ表記修正を行う。

### Group H：ArchSig セルフホスティング開発基盤（ArchSig で ArchSig を開発・検証する）
* **H1（ArchSig セルフモデルワークスペースの構築）**:
  * `tools/archsig/self_model/` に、ArchSig 自身のアーキテクチャ不変条件（16 コマンド体系・統一 IR 起点・三層分離・疎結合境界［Java/TLC・テストフレームワーク非依存］・`undetermined` 規律・ハンドル受け渡し仕様等）を統一 DSL（`.atoms` / `.law` / `.archmap` / `archsig.workspace` / `archsig.lock`）で記述し、`tools/archsig/crates/**` の実コードへソースアンカーで結ぶ（結論注入禁止、原始観測事実のみを記録）。
* **H2（ブートストラップ開発ループと自己検証）**:
  * v0.6.1 の各実装ステップにおいて、ArchSig 自身（現行ビルドおよび新ビルド）で `lock --check`・`diff --impact`・`verify`・`plan-obs --test-cases` / `--coverage` を回しながら変更影響と不変条件を確認して開発を進める。
  * 実装完了後、新たにビルドした v0.6.1 バイナリ自身で `tools/archsig/self_model/` を自己検証し、`verify` が `established`（exit `0`）かつ `lock --check` 陳腐化ゼロであることを一次証拠として固定する。
* **H3（テストへの組み込みとガイドライン手順同期）**:
  * `tools/archsig/self_model/` の自己検証（`verify`・`lock --check`）を ArchSig の自動テストスイートへ軽量に組み込み（CI 合計 3 分以内を維持）、[Tooling 編集ガイドライン](../tool/guideline.md) のセルフホスティング運用規律に沿って実パスや検証手順を同期する。

### Group I：バージョン・仕様書・マニュアル・実測同期
* **I1（バージョン更新）**: `tools/archsig/Cargo.toml` および CLI `version` 出力を `0.6.1` へ更新する。
* **I2（恒久仕様書・マニュアル・SKILL 同期）**: `docs/tool/archsig_v0_6_0_io/`（`README.md`, `execution.md`, `computations.md`, `results.md`, `validation.md`）、`docs/tool/archsig_tla_bridge.md`、`tools/archsig/README*.md`、`tools/archsig/manual/`、および関連 SKILL を v0.6.1 の挙動と完全同期する。

---

## 5. 受け入れ条件（Acceptance Criteria）

| ID | 受け入れ条件 | 一次証拠（テスト・実測） |
| --- | --- | --- |
| **AC1** | **#7119・列挙型最適化・スコープ汚染バグ修正**: (1) `#7119` の `0` vs `0/1` 両表記で `changed_scope == {pair.a, pair.x}`・`cost == scope_cost == total_cost == 1`、`1` vs `1/1` で費用 `2` が完全一致する。(2) 列挙型初期値が「未観測」と誤報告されず、`solve --optimize scope,cost` が有限 enum `allow` で費用・範囲を返す。(3) `compose --visibility` のスコープ外 `Bool`/enum 漏れ、`solve`/`plan-obs --interpretation` の無関係エンティティ `Z`/`Q` 汚染、`plan-obs --interpretation --change` の分岐代入前未観測判定がすべて解消する。 | 単体・統合・CLI 回帰テスト（修正前失敗→修正後成功を確認） |
| **AC2** | **`compose` / `diff` / `status` 実機バグ修正**: (1) 衝突する 3 ハンドルの `compose --merge H1 H2 H3` が偽 `ESTABLISHED` を返さず `REFUTED`（exit `1`）と衝突詳細を返す。(2) `compose --assemble --join EntityA.field==EntityB.field` がスナップショット間を正しく結合する。(3) `compose --internal-replace` の `REFUTED` が具体的な反例・障害 finding を返す。(4) `diff v1 v2` が未変更の継承 `Ref<T>` を `slot_changed` と報告しない。(5) `status` が未参照宣言を含む全宣言を正確に一覧する。 | 統合・CLI 回帰テスト |
| **AC3** | **`next_actions[]` と `plan-obs` 信頼性修正**: (1) `stale_content` 時に裸の `lock --rehash` が出ず、`lock --check` の `line_shifted` のみ時は `lock --relocate` を提案する。(2) `tla export` の提案コマンドが TLC 非 0 終了時でも `tla ingest` を実行する。(3) `solve` の `tla export` 提案が実モジュール名を埋め、`--workspace`/`--root` が伝播する。(4) `plan-obs --check-fibers` が有限標本チェックを `exact_algebraic_model`/`bounded=false` と報告しない。(5) `plan-obs --adaptive` が最適決定木（ユーザー分岐名付き）を描画し、最適第 1 手クエリを `Next Actions` 先頭に出す。 | CLI 統合テスト（JSON・`-H` 出力検証） |
| **AC4** | **テスト設計（目標粒度比較＋適応絞り込み＋重複排除）**: (1) SHIGURE 論文第6章の 2 項目出金（`1,1` / `1,2` / `1,3` Gwei＋入口追加）に対し、`plan-obs --goal detect|decide|repair|identify` が論文表と一致する割れ数・最小費用選択を返す。(2) 8.6 節の初回観測→`--observe` ファイバー絞り込み→2 手目（`0,1` Gwei）選択および同値分割重複排除により 81 候補・時計問題が上限超過せず完結する。 | 論文再現統合テスト＋CLI E2E テスト |
| **AC5** | **観測復号・Hankel 予測・`--op` フィルタ**: (1) ファイバー絞り込み後の共通最小編集が `plan-obs --goal repair` / `solve` で復号・`verify --on` で再検証できる。(2) `plan-obs --from-trace --predict` が論文 8.6 節の 4 手ホールドアウト予測と一致する。(3) `verify --all-words --op` が操作部分集合を正しくフィルタする。 | 統合テスト＋CLI E2E テスト |
| **AC6** | **Law 駆動 QA テスト設計・カバレッジ診断・`diff`/`tla` 連動・同梱 SKILL**: (1) `plan-obs --test-cases` が統一 Law から境界点（on/off-point）・同値分割・ガード通過／拒否・各 `invariant required` 単独違反の最小ネガティブケース・最小遷移列を Given/When/Then 形式（JSON＋`-H` Markdown 表）で出力し、全ケースが通常 Evaluator で期待判定と一致する（無界・未観測は仮に生成せず fail-closed）。(2) `plan-obs --coverage` が未観測／未分離ファイバー（テスト漏れ）と最小追加テスト条件を特定する。(3) `plan-obs --test-cases --from-diff <diff-handle>` が影響 Law に絞った最小 QA リグレッション計画を、`--from-tla <tla-ingest-handle>` が反例トレースからのリグレッションテスト仕様を生成する。(4) `tools/archsig/skills/archsig-test-design/` が追加され、資産検証・導線整合・代表題材通し実行を満たす。 | 単体・統合・CLI E2E テスト＋SKILL 検証＋代表題材通し実行 |
| **AC7** | **有界整数・差分不等式（#6249 A 案）**: (1) `#6249` の初期化順序問題で全 406 解・非一意判定・上限 3 の唯一解 `(1,2)`・上限 2 の空・矛盾サイクル・`BigInt`・無限解系 `undetermined` が仕様どおり動作する。(2) 論文 6.5 節の 7 件最小編集式が ArchSig 単体で解け、全 7 案が最小費用・再評価一致する。 | 単体・統合・CLI テスト（`CandidateSpace` と `SolutionSet` 分離確認含む） |
| **AC8** | **`Q` 不等式・条件特化・`!=`・多者線形合意・`triage` enum・`--law-module`**: (1) `Q` の `<`/`>` および等式＋不等式混合系が RREF 前消去で高速・正確に解け、Farkas/IIS 証跡を保つ。(2) 固定条件 `if`/`match`/`=>` が `solve` 3 モードで静的特化される。(3) `Q`/`Fp` の `!=` が `invertible` へ低下しアフィン `Q`+`invertible` が Gröbner なしで解ける（`Z` の `!=` は fail-closed 維持）。(4) `solve --diagnose` が 4 音源の輪（定理 9.8）の共有線形形式・$\dim N$・ずれを返し、`--rational-relax` が最小素数法 `2` を報告する。(5) `triage` が有限 enum 競合を処理し、`verify`/`solve` が `--law-module` で対象 Law を絞り込める。 | 単体・統合・論文例再現テスト |
| **AC9** | **構造再利用（`solve --from <handle>`）**: (1) Ariadne 不能証明書から全許可範囲の可否再判定（論文 7.2 節 64 通り相当）が通常求解と 100% 一致する。(2) 可動方向の像から要求方向変更の再判定（論文 7.3 節相当）が通常求解と 100% 一致する。(3) 構造・スナップショット不一致や非線形条件外では暗黙流用せず fail-closed / 通常求解フォールバックする。 | 統合・CLI E2E テスト（正例＋負例） |
| **AC10** | **局所消去の高速化・自動切替**: (1) 2 / 8 / 64 パッチ代表入力で `--no-cache` 出力が既存結果とバイト完全一致（または数学的同値＋正規化一致）し、全解が再評価を通る。(2) 64 パッチ変更時の総実行時間・最大 RSS を変更前後で実測比較し、大幅な時間短縮を確認・記録する。 | ベンチマーク実測記録＋回帰テスト |
| **AC11** | **SHIGURE 第VII部「再構成」エンジン（DSL 非変更）**: (1) 操作グラフの有限決定（定理 23.1）で分離不足（$j$ 非全射）と延長障害（$j$ 非単射・3頂点道 $0-1-2$ 反例等）を正確に分離診断し、最小追加観測を提示する。(2) 局所観測表からの大域モデル・射復元（定理 22.2 / 22.5）と有限行列修復の再同定 groupoid（$C_S^0$ 作用・$\ker d^0$・不能時 $\psi$、定理 23.2）が動作する。(3) `plan-obs --from-trace` の最小実現復元ハンドルを `verify --on <handle> --all-words` / `solve --on <handle>` / `tla export --on <handle>` / `plan-obs --test-cases --on <handle>` へ直接渡せる（語長不足・非線形は fail-closed）。(4) `record --on <handle>#<idx>` が `proposed` スナップショットを原子的に実体化し（`observed` 非汚染）、`verify --all-words` が定理 24.3 の所属恒等式証明を証跡出力する。 | 単体・統合・CLI E2E テスト（正例＋定理 23.1 / 23.2 / 23.9 反例テスト） |
| **AC12** | **TLA+（TLC）疎結合双方向連携の大幅強化**: (1) `tla export` が `match`/`let`/`rem`/`Option<T>`、複数エンティティ・複数主体インターリービング、`--op`・`--state-constraint`・`--eventually`＋`--fairness`（DSL 非汚染）を純粋 Rust・Java/TLC 非依存のまま正確に出力する（未対応構文・未観測は引き続き fail-closed）。(2) `tla ingest` が反例トレース全ステップ（`trace_steps[]`・アクション名・状態差分・lasso 開始点）を構造化証跡と `-H` タイムラインへ出力し、活性違反（`liveness_violated`）を安全性違反・デッドロック・`TypeOK` 超過・有限通過と厳密分離する。(3) `tla export` の不足 `--bound`/`--param` 一括報告・`--from-mapping` 引き継ぎ、および `tla ingest` の `TypeOK` 超過変数特定＋拡張済み `--bound` コマンド提案が動作する。 | TLA+ 単体・統合・CLI E2E テスト（TLC ログフィクスチャ＋実 TLC 通過・反例・デッドロック・活性違反・境界超過の 5 区分検証） |
| **AC13** | **`diff --impact`・`-H`/`explain` 品質改善**: (1) `diff --impact` が未モデル化パスを `unmodeled_changed_path` として報告し、`--changed -` と単一パス増分再検証が全件 `verify` と一致する。(2) `-H` が欠測スロット `suggested_locations`・表面 DSL `why-not`・展開済み小配列/分岐名/非マングル名を表示し、誤タグ・typo・生 JSON 埋め込み・`init --name` 構文エラー・`explain` 言語混在/`drifted` 警告漏れが解消する。 | CLI E2E テスト |
| **AC14** | **セルフホスティング・自己検証（ArchSig で ArchSig を開発する）**: (1) `tools/archsig/self_model/` に ArchSig 自身のアーキテクチャ規律が統一 DSL（原始観測＋実コードアンカー、結論注入なし）として整備されている。(2) 新ビルドした ArchSig v0.6.1 バイナリ自身による自己検証（`verify`・`lock --check`・`diff --impact`・`plan-obs --test-cases`）が通過し（`verify` `established` かつ陳腐化ゼロ）、自動テストへ組み込まれ、`docs/tool/guideline.md` の運用規律と整合している。 | セルフモデル自己検証ログ＋自動テスト＋ガイドライン照合 |
| **AC15** | **仕様同期・非破壊・品質基準**: 新規 CLI サブコマンドが追加されていない（16 コマンド維持）、統一 DSL の破壊的変更がない、`cargo test` / `clippy` / `fmt` / `git diff --check` / 不可視 Unicode 検査が全通過し、恒久仕様書（`archsig_tla_bridge.md`・`guideline.md` 含む）・README・manual・SKILL が v0.6.1 実装と同期している。 | CI 実行ログ＋差分監査＋独立 2 lane `prd-completion-review` |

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
8. TLA+ 連携の拡張において、Java / TLC ランタイムへの密結合依存を持ち込んだ、統一 DSL へ TLA+ 固有構文を混入させた、または活性違反・`TypeOK` 超過・有限通過（`bounded=true`）を安全性違反や無条件証明と混同した。
9. QA テスト設計の拡張において、特定言語のテストフレームワーク（pytest / JUnit / Vitest 等）への密結合依存を持ち込んだ、または通常 Evaluator 未検証の境界値・ネガティブテストケースを期待判定付きで出力した。
10. 第VII部「再構成」エンジンの統合において、統一 DSL の不要な文法変更・破壊的変更を行った、語長不足・無限担体・非実効域を誤って再構成成立とした、または `record --on <handle>#<idx>` が元の `observed` 由来を汚染した。
11. ArchSig 自身のセルフモデル（`tools/archsig/self_model/`）が v0.6.1 バイナリ自身の `verify` / `lock --check` を通過しない、または結論注入で自己検証を形骸化させた。
12. 恒久仕様書（`docs/tool/archsig_v0_6_0_io/`・`docs/tool/archsig_tla_bridge.md`・`docs/tool/guideline.md` 等）や同梱 SKILL を更新せず実装のみ先行させた。

---

## 7. 実装計画（依存順・進行ステップ）

実際の Issue / PR の分割・統合単位は `$prd-loop` 側で到達点とレビュー可能性から判断する。

0. **Step 0（セルフホスティング基盤の立ち上げ：Group H1）**
   * `tools/archsig/self_model/` に ArchSig 自身のアーキテクチャ規律と実コードアンカーを構築し、現行ビルドの `archsig` で `verify`・`lock --check` が通る状態を作る。以降の Step 1〜7 では ArchSig 自身による影響分析・検証・テスト設計を回しながら開発を進める。
1. **Step 1（土台・重大バグ修正：Group A）**
   * Issue `#7119`、列挙型最適化、スコープ汚染 3 点、`compose --merge`/`--assemble --join`/`--internal-replace`、`diff` `Ref<T>`、`status` 宣言欠落、`next_actions[]` 罠、`plan-obs` 決定木可視化・`--check-fibers` スコープ修正を先行解消し、すべて回帰テストで固定する。
2. **Step 2（ソルバ表現力・診断・`triage` 拡張：Group C）**
   * 有界整数・差分不等式（#6249 A 案）を先行実装して論文 6.5 節の最小編集求解を通す。続いて `Q` 半空間ソルバ改善（RREF 前消去＋`<`/`>`）、固定条件静的特化、`!=` 自動低下＆アフィン `Q`+`invertible` 高速化、多者線形合意空間 $N$（定理 9.8）・最小素数法報告、`triage` enum 対応、`verify`/`solve` の `--law-module` を統合する。
3. **Step 3（SHIGURE テスト設計・Law 駆動 QA サポート統合：Group B）**
   * `plan-obs --adaptive` の同値分割重複排除・到達不能層枝刈りを土台に、`--goal detect|decide|repair|identify`、`--observe` ファイバー絞り込み＋ 2 手目選択、最小編集復号、`--from-trace --predict`、`verify --all-words --op` を実装する。さらに Law からの境界値・同値分割・ガード分岐・最小ネガティブケース・操作列シナリオ出力（`plan-obs --test-cases`）、仕様［Law］識別カバレッジ診断（`plan-obs --coverage`）、`--from-diff` / `--from-tla` 連動 QA リグレッション計画、および同梱 SKILL `archsig-test-design` を整備する。
4. **Step 4（構造再利用・局所消去高速化：Group D）**
   * `solve --from <handle>`（Ariadne 不能証明書・可動方向の像の再判定）を実装し、続けて `ariadne.rs` 木構築のボトルネック解消・局所／全体消去の自動切替と 2/8/64 パッチ実測ベンチマークを実施する。
5. **Step 5（SHIGURE 第VII部「再構成」エンジン統合：Group E）**
   * 操作グラフによる有限決定（分離 vs 延長、定理 23.1）、局所表からの大域モデル復元・再同定 groupoid（定理 22.2 / 22.5・定理 23.2）、最小実現ハンドルの全コマンド直結（定理 23.9 / 23.10）、`record --on <handle>#<idx>` による `proposed` スナップショット実体化、および `verify --all-words` の所属恒等式証明証跡（定理 24.3）を DSL 非変更・エンジン強化として実装する。
6. **Step 6（TLA+ 疎結合双方向連携の大幅強化：Group F）**
   * `match`/`let`/`rem`/`Option<T>` 写像拡張、複数エンティティ・複数主体インターリービング出力、DSL 非汚染の `--op`/`--state-constraint`/`--eventually`/`--fairness` 射影、`tla ingest` の反例トレース全ステップ還流・`-H` タイムライン・活性違反区分、不足 `--bound`/`--param` 一括報告・`--from-mapping` 引き継ぎ・`TypeOK` 超過変数案内を実装し、`docs/tool/archsig_tla_bridge.md` と `tla-bridge.md` SKILL を同期する。
7. **Step 7（PR 影響分析・`-H` 出力品質の磨き込み：Group G）**
   * `diff --impact` の未モデル化検知・`--changed -`・単一パス増分再検証、`-H`/`explain`/`why-not`/`init --name`/`compose --help` の抜本磨き込みを実装する。
8. **Step 8（自己検証の完了・仕様同期・バージョン更新・最終 QA：Group H2–H3 / Group I）**
   * 新ビルドした v0.6.1 バイナリ自身で `tools/archsig/self_model/` の自己検証（`verify`・`lock --check`・`diff --impact`・`plan-obs --test-cases`）を完了して自動テストへ組み込み、`docs/tool/guideline.md` の手順同期、`0.6.1` バージョン更新、恒久仕様書・README・manual・SKILL 同期、`archsig-qa-loop` 相当の通し実測、および独立 2 lane `$prd-completion-review` を経て本 PRD を削除する。

---

## 8. 対象外（Non-goals — v0.7.0 以降へ送る項目）

* `archsig record --dry-run` / `--batch` 複数エラー集約
* 2 エンティティ以上不変条件の `verify` `partial` バックエンド対応、および離散＋数値混在 `change` の `solve --why-not` 対応
* 高次変形障害 `solve --future-req --order <m>`（$m \ge 2$、定理 10.2）および同時変更幅 $K_w$ `compose --migrate --step-width <w>`（定理 9.3）
* 無限解集合を含む一般整数不等式表現（Issue `#6249` B 案）
* 導来代数幾何・高次トポス理論（余接複体・高次降下等）の全面拡張、実コードパーサ内蔵、および SFT 連携

---

## 9. 停止条件

次の場合は実装・反復を止め、人間へ判断を仰ぐ。

1. 既存 v0.6.0 の DSL 文法・統一出力封筒スキーマ・既存フラグの破壊的変更が必要になった場合。
2. 局所消去の自動切替や `solve --from <handle>` の再利用範囲について、健全性と性能のトレードオフ判断が必要になった場合。
3. テスト設計（`--goal repair` の復号等）で、仕様未定義の境界や人間による製品語彙判断が必要になった場合。
4. CI 実行時間が 3 分制限に抵触し、テスト構成や CI 変更の承認が必要になった場合。
5. 保護対象文書（`outreach/paper/**` 等）の更新が必要になった場合（本 PRD では保護対象を編集しない）。
