# 第 5 章: 実践利用ケース集（全 9 シナリオ）

[← 第 4 章: 入出力の仕組みと読み方](04-inputs-and-outputs.md) | [目次へ戻る](README.md) | [第 6 章: CLI コマンドリファレンスへ進む →](06-cli-and-queries.md)

同梱の [資産検証スクリプト](../../skills/archsig-observe/scripts/verify-assets.sh) は、以下 9 つのシナリオすべてを統一 DSL 入力・`archsig.response/1` 出力のみで自動再現検証します。

---

## ケース 1: 基本ルールチェック（API 認証・割引上限・前提ガード）
- **サンプル資産**: `skills/archsig-observe/assets/uc1-basic-rules/`
- **流れ**:
  1. `archsig record --map maps/billing.archmap --snapshot v1 --origin sa_ok --mode observed --via static_analysis --at src/invoice.rs:1-1 --subject inv_ok:Invoice --set ...`（同一 `--origin` の事実単位 `--at` 付与や `--batch <FILE|->` による一括記録、`archsig.lock` 自動更新に対応）
  2. `archsig verify --snapshot v1 -H` → 適合対象は `established`（exit `0`）、`when` 前提不成立行は `not_applicable` として区別
  3. 違反対象を含む `v2` で `archsig verify --snapshot v2` → `refuted`（exit `1`）、`findings[0].locations` に 1-based 実ファイル行範囲が付与される

## ケース 2: コード全体を読まない段階検知・部分評価・全語安全・閉部分不能証明
- **サンプル資産**: `skills/archsig-observe/assets/uc2-partial-safety-closed/`
- **流れ**:
  1. 未観測（`missing`）を含む `v_miss` に `archsig verify --snapshot v_miss` → `undetermined`（exit `2`）＋ `next_actions: [plan-obs]` → `archsig plan-obs --from <handle>` で不足スロットを特定
  2. 矛盾する未確認候補を含む `v_part` で `partial` バックエンドが極小不整合集合（MUS）を抽出
  3. 無ガード多項式または有限制御（`Bool`/有限 `data`/`Option`/タプル）ガード付き区分多項式 `operation` に対し `archsig verify --all-words --entity NodeSchema.Node [--param-val d=1] --target NodeRules.k_ok` で安定語長 $m_0$ と最大安全スキーム／全制御位置の閉包恒等式／最短反例語を計算
  4. `archsig verify --closed-scope --expose NodeRules.api --change NodeRules.adj` で 2 セル複体と双対汎関数による外部非依存修復可能性を検証

## ケース 3: 変更前の修復案探索・最適化・将来要求耐性
- **サンプル資産**: `skills/archsig-observe/assets/uc3-solve-optimize-future/`
- **流れ**:
  1. `archsig solve --change Rules.fix_pair --snapshot v0` → 複数有効解時は `established`（exit `0`）＋候補ハンドル `h_...#0, #1, ...`（`show h#0`・`explain h`・`verify --on h#0` で内容確認と元ルール上独立再検証）。`Bool`/有限 `data` enum と `Z`/`Q`/`Fp` を混在させたパラメータ、大標数 `Fp(p)` の非線形代数制約、非線形 `Z`/`Q` の Hensel–Newton 単純根持ち上げにも対応
  2. 不成立条件では `archsig solve --change Rules.unsat_chg --diagnose` → `refuted`（exit `1`）＋検算証拠 `empty_witness`（`Fp`-Gröbner・複製余代数大域空性・`Z` 素数冪局所障害 `hensel_local_obstruction` を含む）・反復矢印連鎖における Mittag–Leffler / $\lim^1$ 大域整合障害 `tower_lim1_obstruction` ＋極小不整合制約群。共通解が存在する場合でも `--diagnose` は複数ルール群間の冗長・退化交差（`derived_intersection_tor1_nonzero`）を警告として診断し、特定の割当案がなぜ却下されるかを知りたい場合は `solve --change Rules.fix_pair --why-not s.slot=val` で `fix`/`allow`/`goal`/`invertible`/`invariant` 違反を一括診断できる
  3. `archsig solve ... --optimize scope[,cost]` で包含極小修復範囲・観測費用パレート前線（多パッチ結合系ではアリアドネ局所消去と `.archsig/cache/subgraph/` DAG キャッシュで `--no-cache` と 1 バイト同一の出力を維持しつつ高速算出）を、`--future-req Rules.future_tax --req-dir rate=1 --compare-law AltRules` で将来要求に対する 1 次持ち上げ障害と表現変更比較を算出

## ケース 4: 継続改修の鮮度確認・`lock --relocate`・影響範囲・境界固定内部置換
- **サンプル資産**: `skills/archsig-observe/assets/uc4-freshness-diff-replace/`
- **流れ**:
  1. 実ファイルへ行挿入または編集した状態で `archsig status --freshness` → `line_shifted` / `stale_content`（exit `1`）。この状態で `archsig lock` は既存アンカーを上書きせず安全停止（exit `1`）
  2. 位置のみ移動なら `archsig lock --relocate` で `.archmap` 行範囲と `archsig.lock` を原子的追従更新
  3. `archsig diff --impact` で統一 IR 依存グラフ上の影響範囲だけを抽出、`archsig diff v0 v1 --snf-reuse` でスナップショット比較と SNF 再利用を確認
  4. `archsig compose --internal-replace --expose BeforeLaw.pub_api --before-law BeforeLaw --after-law AfterLaw` で境界固定での内部置換安全性を検証

## ケース 5: 静的解析＋LLM＋仕様書の競合トリアージと解消比較
- **サンプル資産**: `skills/archsig-observe/assets/uc5-triage-conflicts/`
- **流れ**:
  1. `archsig record --map maps/cfg.archmap --snapshot v1 --candidate --origin o_llm --mode proposed --via llm_candidate --at src/cfg.rs:2-2 --set o1.discount=10`
  2. `archsig triage --snapshot v1` → `refuted`（exit `1`）、極小衝突集合 MUS・最小根拠候補・確認優先度（`high_llm_candidate` 最優先）と 1-based 行範囲付き `findings[]` を返却
  3. 人間確認後に `record --remove candidate` または `v2 extends v1` で確定値を記録すると候補が自動解消され、`archsig diff v1 v2` が `established` への改善を示す

## ケース 6: チーム分担統合・並行 PR 合流・可視性補完・段階移行
- **サンプル資産**: `skills/archsig-observe/assets/uc6-compose-migrate/`
- **流れ**:
  1. 担当別スナップショットを `archsig compose --assemble --correspondence OrgRules.link_map --snapshots v_ord,v_inv --join o1.id==i1.oid` で統合
  2. 複数 `solve` ハンドルを `archsig compose --merge <h1#0> <h2#0>` で可換合流（3 本+ PR、3 パッチ+ 非可換重なり、および `symmetry` 付き可逆プロトコルの Holonomy / 往復リフト整合検証に対応）
  3. `archsig compose --visibility --expose OrgRules.pub_api --change OrgRules.chg_inv` で最小追加公開セット・偽一致反例を抽出
  4. `archsig compose --migrate OrgRules.rollout --correspondence OrgRules.link_map --max-steps 2` で同時変更幅・最小一時橋・状態遷移・自動木分解最適経路に加え、周期連接塔での $\lim^1$ 大域整合障害（有限段成立のみで誤って `established` としない）を検査
  5. `archsig compose --compare-reading --coarse CoarseLaw --fine FineLaw --coeff-target Fp(2)` で剰余演算化によるガード同時成立のすり抜け入力や出力値の一意性破綻、およびフレームに依存しない線形遷移モード一致を検査

## ケース 7: 多言語・マイクロサービス横断整合と別名解析
- **サンプル資産**: `skills/archsig-observe/assets/uc7-multilang-aliases/`
- **流れ**:
  1. `.go` / `.ts` / `.rs` アンカーをそれぞれ持つ `v_go` / `v_ts` / `v_rs` に対し `archsig verify` が拡張子や言語名に依存せず同一判定を返す
  2. `candidate alias u1 == b1` に対し `archsig triage --aliases --correspondence SvcRules.cross_map --expose SvcRules.pub --snapshot v_alias` で使用文脈に基づく同値性・分離反例、`when` ガード定義域の衝突（`guarded_op_domain_conflict`）、正規化代表元の有無および背後自由度（`K_Y`）を検出

## ケース 8: 並行処理・ガード付き遷移の TLA+（TLC）双方向連携
- **サンプル資産**: `skills/archsig-observe/assets/uc8-tla-bridge/`
- **流れ**:
  1. 数値比較や無限型に依存する `when` ガード付き `operation`（例: `d >= 1`）に対し `archsig verify --all-words` を実行すると `guarded_operation_requires_model_check`（exit `2`）＋ `next_actions: [run_tla]` を返却（`Bool` や有限 `data` enum のみのガードは単体で `--all-words` 決定可能）
  2. `archsig tla export --law-module SafeRules --snapshot v0 --bound bal=0..12 --param inc.d=1..4 --out tla_out` で `.tla` / `.cfg`（既定 `CHECK_DEADLOCK TRUE`、`--no-check-deadlock` で無効化可） / `tla-mapping.json` を導出（`Z`, `Bool`, 引数なし有限 `data` enum, 非再帰 `view` に対応）
  3. TLC の反例ログ／通過ログを `archsig tla ingest --mapping ... --tlc-log ... --map ... --record-entity ClaimSchema.TlcCheckRecord` で `.archmap` の `proposed` スナップショットへ還流（`workspace.root` と分離されたワークスペース dir 配下も読込可、通過時は `proof_scope.bounded = true`）

## ケース 9: 曖昧レガシーの適応的観測計画・最小線形実現復元・整数障害
- **サンプル資産**: `skills/archsig-observe/assets/uc9-plan-obs-trace-int/`
- **流れ**:
  1. `archsig plan-obs --interpretation legacy_interp --target IntR.tax_bounded --adaptive` で 3 量化頑健性・費用順極小観測集合・適応的決定木・パラメータ付き線形遷移モードの入れ替わり診断を取得（整合分岐 0 件時は `empty_interpretation_fiber`＋`vacuously_true_empty_fiber: true`）
  2. `archsig plan-obs --from-trace legacy_fsm --max-state-dim 2 --check-minimality` で入出力トレースから最小線形実現を復元（`--compare` で最短分離語比較も可）
  3. `Z` 型 `solve --change CellZR.fix_z --target CellZR.odd_z`（`2 * z == 1`）で有理可解・整数不可解に対する有限素数冪障害と SNF 合意・調和下界を確認
