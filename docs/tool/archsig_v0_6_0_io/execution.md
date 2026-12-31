# AI ネイティブ CLI・実行仕様

本書は、ArchSig v0.6.x（仕様識別子 `archsig/0.6.0`）の CLI コマンド体系（全 16 コマンド・増設なし）、共通フラグ、ハンドル連鎖、終了コード規約、協調中断、並列実行、および外部形式手法（TLA+）連携の実行規約を定める。

旧版の `--ask 'id=shigure_...(Target,...)'` 文字列埋め込み構文、44 種の問い名、手動 SHA-256 取得コマンド（`digest`）および個別補助コマンド（`evidence`, `impact`, `reobserve`, `law-fibers`）は、すべて本仕様の統一コマンド体系へ統合・刷新する。

---

## 1. CLI 設計の原則

1. **既定で厳密 JSON（AI 向け）、`-H` / `--human` で人間向け整形表示**:
   * 標準出力は既定で 1 行の決定論的な正規 JSON 封筒（`archsig.response/1`）を返す（TTY 判定による暗黙切替は行わない）。
   * 人間が確認するときは `-H` / `--human` を付けるだけで、要約・反例・コード行・次アクションが整形表示される。
2. **ワークスペース自動認識 ＋ 単発実行の両立**:
   * カレントディレクトリ（または `--workspace PATH`）に `archsig.workspace` があれば自動で全入力を読み込む。
   * ワークスペースなしでも `--root` / `--schema` / `--law` / `--map` で明示指定できる。
   * `--snapshot` を省略した場合は、`archsig.workspace` の `default_snapshot`、未指定時は `extends` DAG に唯一の極大（子を持たない）スナップショットがあればそれを選択する。極大スナップショットが複数ある分岐 DAG で未指定の場合は `ambiguous_default_snapshot`（exit `64`）を返す。
3. **SHA-256 と byte span の安全自動管理**:
   * 利用者や AI がハッシュやバイトオフセットを手動計算するコマンド経路を廃止する。`record` / `lock` が自動管理し、既存アンカーの陳腐化を無断上書きしない。CI 等での厳格固定は `--locked` で保証する。
4. **型付きハンドル連鎖（`h_...`）**:
   * すべての計算コマンドは `.archsig/store/` に型付き結果を保存し、短い決定論的ハンドル（例: `h_sol_7f3a`、候補選択は `h_sol_7f3a#0`）を返す。後続の `verify` / `compose` / `plan-obs` / `diff` / `tla export` は `--on h_sol_7f3a#0` や `--from h_ver_12b0` で直接参照できる。

---

## 2. 共通グローバルフラグ

すべてのコマンドで以下のオプションを同じ意味で受理する（`--flag=value` 形式も可）。

| フラグ | 説明 | 既定値 |
| --- | --- | --- |
| `--workspace PATH` | `archsig.workspace` の明示指定 | カレントの `archsig.workspace` |
| `--root PATH` | ソースリポジトリのルート（`workspace` の `root` を上書き） | `workspace.root` |
| `--schema PATH`（複数可） | Schema DSL（`.atoms`）の明示指定 | `workspace.schemas` |
| `--law PATH`（複数可） | Law DSL（`.law`）の明示指定 | `workspace.laws` |
| `--map PATH`（複数可） | Observation DSL（`.archmap`）の明示指定 | `workspace.maps` |
| `--locked` | `archsig.lock` の更新を禁止し、1 バイトでも鮮度ずれがあれば exit `65` で停止 | 無効 |
| `--no-root` | 実ファイル照合を省略（抽象モデル検証用） | 無効 |
| `--no-cache` | `.archsig/cache/` のキャッシュを使わず全再計算 | 無効 |
| `-H`, `--human` | 人間向け整形出力（`--format human` の短縮形） | `--format json` |
| `--format json\|pretty\|human` | 標準出力の形式 | `json` |
| `--full-evidence` | 省略せず監査証跡の全量を stdout へ展開 | 無効（既定は軽量封筒＋`evidence_ref`） |
| `--limit KEY=N`（複数可） | 50 項目の SHIGURE 計算上限を明示変更（例: `--limit max_buchberger_pairs=8192`） | `workspace` / 既定値 |
| `--timeout DURATION` | 計算タイムアウト（例: `30s`, `5m`）。超過時は exit `124` | 無制限 |
| `--jobs N` | 決定論的並列ワーカー数（出力順序・SHA-256 は `--jobs 1` と完全一致） | `1` |
| `--max-file-bytes N` | 読込ファイルの最大バイト数上限 | `67108864`（64 MiB） |
| `--out DIR` | 結果バンドル・監査証跡・TLA+ 出力先ディレクトリ（既存時は `--overwrite` 必須） | `.archsig/` のみ |
| `--overwrite` | `--out DIR` が既に存在する場合の上書きを許可（symlink 上書きは常に禁止） | 無効 |
| `--create-parents` | `--out DIR` 等の親ディレクトリを自動作成 | 無効 |
| `--no-fsync` | 出力公開時の `fsync` を省略（高速テスト用） | 無効（既定は `fsync` 有効） |
| `--verbose` / `--progress` | 進捗・選択バックエンド情報を stderr へ出力（stdout JSON を汚さない） | 無効 |

---

## 3. コマンド一覧と完全仕様（全 16 コマンド）

### 3.1 準備・保守コマンド（5 種）

#### `archsig init [--name NAME] [--root PATH] [--dir PATH]`
* 新規ワークスペースを初期化する。`archsig.workspace` と空の `schemas/` / `laws/` / `maps/` を生成し、`.archsig/` を `.gitignore` へ案内する。
* `--name` はディレクトリ生成前に統一 DSL の `UpperIdent` 規則（組込み型名不可）で検証し、不正値はファイルシステムへ触れず exit `64`（`invalid_workspace_name`）で拒否する。

#### `archsig fmt [--check] [PATHS...]`
* 対象ワークスペース（または指定ファイル）の `.workspace` / `.atoms` / `.law` / `.archmap` を唯一の正規書式へ整形する（宣言に紐付く `///` ドキュメントコメントは冪等に保持し、非保持トリビアである `//` 行コメントは正規書式化時に除去される）。
* `--check` 指定時はファイルを書き換えず、1 箇所でも差分があれば exit `1` を返す（CI 用）。

#### `archsig lock [--check | --relocate | --rehash [--anchor "path:L1-L2"]]`
* **既定（フラグなし）**: 未ロックの新規アンカー・Schema canonical digest を `archsig.lock` へ原子追記し、既存ロック済みアンカーを実ファイルと照合する。既存アンカーに 1 件でも `excerpt_digest` 不一致（`line_shifted` / `stale_content` / `missing_file`）があれば **上書きせず** exit `1`（`refuted`）で停止する。
* **`--check`**: ファイルを書き換えず、鮮度ずれ・未ロック項目があれば差分詳細付きで exit `1` を返す。`line_shifted` のみ時は `--relocate` を提案し、`stale_content` 時は裸の `--rehash` を出さず対象アンカー個別の確認を促す。
* **`--relocate`**: `line_shifted`（元の `excerpt_digest` と完全一致する抜粋が同一ファイル内にただ 1 箇所だけ存在）に限り、`.archmap` 内の行範囲アンカーと `archsig.lock` を原子的トランザクションで同時に追従更新する。`stale_content` や複数一致（曖昧）は追従を拒否して報告する。
* **`--rehash [--anchor "..."]`**: 実コードの変更を確認したうえで、`stale_content` アンカーの `byte_span` と `excerpt_digest` を現在の実ファイルへ明示的に再計算・更新する。

#### `archsig record`（AI ネイティブ観測追記・更新コマンド）
AI エージェントが JSON や byte offset を手書きせず、排他ロック（`.archsig/write.lock`）の下で安全かつ 1 コマンドで `.archmap` 更新と新規アンカーの `archsig.lock` 登録を完結させる。

```sh
# 1. 確定事実の記録（同一 --origin を再利用し、今回指定した --at は事実単位アンカーとして付与）
archsig record --map maps/billing.archmap --snapshot v1 \
  --origin sa_billing --at services/billing/invoice.rs:18-45 --via static_analysis \
  --subject inv_cancel:Invoice \
  --set status=InvoiceStatus.Cancelled \
  --set subtotal=1000 --set discount=200

# 2. JSON / JSONL による一括記録（--batch FILE | -）
#    ファイルパスまたは `-`（stdin）から複数操作を 1 排他トランザクションで原子適用・ロック更新する
archsig record --map maps/billing.archmap --batch - <<'EOF'
{"snapshot":"v1","origin":"sa_billing","via":"static_analysis","mode":"observed","at":"services/billing/invoice.rs:18-45","subject":"inv_cancel:Invoice","set":{"amount":"1000"}}
{"snapshot":"v1","origin":"sa_billing","via":"static_analysis","mode":"observed","at":"services/billing/invoice.rs:60-72","subject":"inv_cancel:Invoice","set":{"discount":"200"}}
EOF

# 3. 複数情報源の未確認競合候補・別名候補の記録（確認コストは Law 側 observe_cost で管理）
archsig record --map maps/billing.archmap --snapshot v1 \
  --candidate --origin llm_wrapper --at services/billing/wrapper.rs:10-28 \
  --mode proposed --via llm_candidate \
  --set inv_cancel.discount_cap=300

archsig record --map maps/billing.archmap --snapshot v1 \
  --candidate --origin llm_wrapper --mode proposed --via llm_candidate \
  --note "請求 ID と注文側参照の同一視候補" \
  --alias inv_cancel==order_ref_1

# 4. 差分スナップショット・削除・解釈分岐・操作トレース・ハンドル実体化の記録
archsig record --map maps/billing.archmap --snapshot v2 --extends v1 \
  --origin sa_billing --at services/billing/invoice.rs:20-35 --via static_analysis \
  --set inv_cancel.discount_cap=300

archsig record --map maps/billing.archmap --snapshot v2 \
  --remove candidate inv_cancel.discount_cap --origin spec_doc

archsig record --map maps/billing.archmap --interpretation legacy_tax --on v1 \
  --branch tax_exempt --origin llm_wrapper --mode proposed --via llm_candidate \
  --at services/billing/tax.rs:5-12 \
  --set inv_cancel.discount_cap=0

archsig record --map maps/billing.archmap --trace legacy_fsm --on Invoice \
  --observing Q --origin run_trace --mode proposed --via runtime_observation \
  --note "請求割引モジュールの入出力トレース標本" \
  --entry '[]=0' --entry '[apply_discount(1)]=1' --entry '[apply_discount(1),apply_discount(1)]=2'

archsig record --map maps/billing.archmap --snapshot v2 \
  --origin sa_billing --at services/billing/invoice.rs:1-45 --via static_analysis \
  --complete Billing.Invoice --where org==org_main

# 5. 検証済みハンドル（solve / plan-obs --from-trace / compose --assemble）の proposed スナップショット実体化
archsig record --map maps/billing.archmap --on h_sol_7f3a#0 --snapshot cand_fix_0

# 6. triage / triage --compare の人間確認済み候補を observed via human_adopted へ昇格記録
archsig record --map maps/billing.archmap --adopt h_tri_9a1b#0 --snapshot v2_adopted --extends v1 --origin human_adjudicated
```

* 主要フラグ: `--map`, `--batch <FILE|->`, `--on <HANDLE>[#<IDX>]`, `--adopt <TRIAGE_HANDLE>[#<IDX>]`, `--snapshot`, `--extends`, `--origin ID`, `--mode observed|proposed|specification`, `--via KIND`, `--at PATH:L1-L2`, `--note TEXT`, `--subject ID:TypeRef`, `--owned-by SUBJ_ID`, `--set FIELD=VAL`（複数可）, `--complete <TypeRef> [--where <Field>==<Subj>]`, `--candidate`, `--alias S1==S2`, `--remove subject|field|complete|candidate ...`, `--interpretation ID --on SNAP --branch ID [--param NAME:Type]... [--where EXPR]`, `--trace ID --on TypeRef[,...] --observing TypeExpr --entry '...'`。
* `--on <handle>[#<idx>]` は `solve`・`plan-obs --from-trace`・`compose --assemble` の検証済みハンドルから `proposed`（元由来が `specification` 時は `specification`）のスナップショットを原子追記し、元の `observed` 由来を一切汚染しない（`--mode observed` 指定や陳腐化ハンドルは exit `64` / `65` で拒否）。
* `--adopt <triage_handle>[#<idx>]` は `triage` / `triage --compare` の候補を `observed via human_adopted` として原子追記し、対象スロットに残る競合 `candidate` を自動整理する（`triage` 以外のハンドル・範囲外インデックス・陳腐化/改ざんハンドル・`--mode`/`--via` 矛盾指定は exit `64` / `65` で拒否）。
* `--origin` の再利用と `--subject` の冪等 upsert: 既存 `origin` と `(mode, kind)` が一致する場合は新しい `origin` を重複生成せず、`--at` を各事実・対象ノードへ付与する。同一スナップショット（または `extends` 親チェーン上）の既存 `subject` への同じ型・所有者での再指定は既存定義に統合され、型不一致のみ `subject_type_mismatch`（exit `65`）で拒否する。`--remove candidate` は単独除去時に `--origin ID` で由来絞り込みでき、`--extends` や `--set` との併用時は `TARGET@origin` で由来を指定できる（省略時は全由来を対象とする）。
* `--set` の値は統一 DSL の `ValueExpr` 構文でパースされ、Schema に対して即時型検査される。型不一致・存在しない行範囲・結論注入・由来 `mode` 違反（`observed_snapshot_mode_violation`）・同一 `subject`/`update` ブロック内の重複フィールド代入（`duplicate_field_assignment`）・異由来上書き（同一スナップショット内で `static_analysis` または `human_adopted` の確定事実に対する異なる値の異由来 `llm_candidate` 上書き: `cross_origin_overwrite_blocked`）は、`archsig record` 書込み前および `.archmap` 静的検査（`status` / `verify` 等）の双方で拒否され（`--batch` では 1 件でも失敗すると `.archmap` と `archsig.lock` をロールバック）、ファイルは一切汚れない（exit `65`）。`cross_origin_overwrite_blocked` および `observed_snapshot_mode_violation` 発生時は `candidate` による併存記録と `archsig triage` を案内する（別スナップショット間の `extends` + `update`、同値再記録、同一由来、`human_adopted` による確定昇格、`candidate` 併存は許可）。
* 明示的な `--at path:L1-L2` を伴う `archsig record` による再観測では、当該アンカーの `byte_span`・`excerpt_digest`（および同一ファイルに他の未再観測ドリフトが無い場合はファイル `digest`/`bytes`）を `archsig.lock` へ原子的に同期更新する。未再観測の他アンカーの `excerpt_digest` は無断上書きしない（ずれ検知時は警告と `lock --relocate` 案内を返す）。

#### `archsig status [--freshness]`
* 旧 `check` + `digest` + `inspect` + `evidence --all` を 1 コマンドに統合。
* 全入力ファイルの構文・型・参照・結論注入検査を実行し、未参照宣言を含む全宣言一覧・スナップショット一覧・未観測スロット一覧（`missing_slots`）・語彙 digest・`archsig.lock` との実ファイル鮮度照合結果（`fresh` / `line_shifted` / `stale_content` / `missing_file`）をまとめて返す。
* 鮮度ずれが 1 件でもあれば `verdict: "refuted"`（exit `1`）、IR 構築時の固定資源上限超過（`max_cech_simplices` 等）があれば `verdict: "undetermined"`（exit `2`）、静的エラーがあれば exit `65`。

---

### 3.2 中核計算コマンド（6 種）

#### `archsig verify`
設計ルール検証・値評価・欠測下部分評価・全語安全性・閉部分観測の修復不能証明・単一パス増分再検証を実行する。

```sh
archsig verify                                       # 全 required invariant を既定 snapshot で一括検証（1 invariant あたり既定上限 50 件まで違反列挙）
archsig verify --target BillingRules.non_negative_total --snapshot v1
archsig verify --law-module BillingRules --snapshot v1
archsig verify --max-violations 10 --snapshot v1     # 1 invariant あたりの違反列挙上限を 10 件に変更
archsig verify --all-violations --snapshot v1        # max_enum_points 内の全違反タプルを取得
archsig verify --include-optional --snapshot v1      # required に加え optional を非ブロッキング warning として併記監査
archsig verify --eval BillingRules.net_amount --bind inv=@v1/inv_cancel
archsig verify --on h_sol_7f3a#0                     # solve / 最小線形実現ハンドル上で再検証
archsig verify --from-diff h_dif_12ab [--baseline h_ver_90cd]  # 影響宣言のみ再検証し非影響宣言は eval_digest 整合継承
archsig verify --all-words [--entity Invoice] [--target BillingRules.non_negative_total] \
  [--op apply_discount] [--param-val apply_discount.delta=1] [--dual-probe] --snapshot v1
archsig verify --closed-scope --expose ModA.pub,ModB.pub \
  --change ModA.local_fix --snapshot v1              # 閉部分観測の外部非依存不能証明
```

* 通常評価経路では、`max_enum_points` 内のタプルを走査し、既定で 1 `invariant` あたり最大 **50 件** までの違反タプルを `findings[]`（`code: "invariant_violated"`）へ列挙する。
  * `--max-violations <N>`（`N >= 1`、0 や非整数は exit `64`）で 1 `invariant` あたりの列挙上限を変更でき、`--all-violations` で `max_enum_points` 内の全違反タプルを取得できる。`--max-violations` と `--all-violations` の併用、および `--eval` / `--all-words` / `--closed-scope` との併用は不可（exit `64`）。
  * 走査した違反総数と打ち切り有無は、各 `invariant_violated` の `detail`（`violation_index`, `total_violations`, `truncated`）、応答 `summary`、および監査証跡 `certificates.verify_violations` に明記する（`--jobs N` でも `--jobs 1` と順序・内容が一致する）。
* `--include-optional` は対象ワークスペース（`--law-module` 指定時はそのモジュール）内の全 `invariant optional`（明示 `--target` で既に必須評価対象に含めたものを除く）を `required` とあわせて評価し、`optional` の違反・未観測を `severity: "warning"`（`detail.role: "optional"`）および `certificates.optional_invariants` として報告する。欠測を含む `partial` 経路を含め、すべての `required` が成立していれば全体の `verdict` は `established`（exit `0`）を維持する（`--eval` / `--all-words` / `--closed-scope` とは併用不可、exit `64`。キャッシュキーは `--include-optional` 有無で分離）。
* `--law-module <MOD>` で検証対象の Law モジュールを絞り込める。`--all-words --op <OP>`（複数可）で検査対象の `operation` 部分集合を絞り込める（多エンティティ `invariant` を含む場合は `undetermined` exit `2` と `tla export` 案内を返す）。`--on <handle>` は修復候補ハンドルに加え、`plan-obs --from-trace` の最小線形実現ハンドル（`--all-words` 併用可）も受理する（具体割当てを持たない `pareto_point` ハンドルは exit `65` `empty_candidate` で拒否する）。
* `--from-diff <diff-handle> [--baseline <verify-handle>]` は、`diff --impact` が算出した影響 Law 宣言のみを再評価し、非影響宣言は先行 `verify` ハンドル（対象スナップショット自身または `extends` 祖先スナップショットの検証ハンドル）から `eval_digest`（依存型・ネスト `data` 型/`is_finite`・`FnCall`・全 50 上限・スナップショット）完全一致を検証したうえで継承し、全件 `verify` と一致する統合結果を単一パスで返す。非影響宣言が 0 件かつ `--baseline` 未指定時はベースラインなしで単一パス完了する。先行ハンドル不在・曖昧・ダイジェスト不一致・陳腐化 diff ハンドルは暗黙流用せず fail-closed（exit `65`）とし、先行 `undetermined_*` は常に再評価する。また `--snapshot <S> --locked` は `<S>` とその `extends` 祖先鎖で参照されるアンカーに限定して鮮度検査する。
* `--bind param=@snap/subj` で特定個体へ束縛可能（`--all-words` / `--closed-scope` との併用は不可、exit `64`）。未束縛のエンティティ引数は対象スナップショット内の全適合個体へ全称展開される。
* 型全体全称 `forall x: E` を持つ `invariant` に対し、`.archmap` に `complete E`（またはファイバー条件と整合する `complete E where field == subj`、フィルタ対象型個体が 0 件時は当該対象型の無条件 `complete`）が無い場合は `undetermined`（`unobserved_dependency`）と `--complete` 記録案内を返し、具体的反例が見つかっている場合は `refuted` を保持する。
* `--closed-scope` では複数 `expose` パッチと複数エンティティ引数に対し、非恒等輸送係数・局所対象外の `required invariant` 由来の周囲拡張引き戻し・1-based ソース位置を伴う不能証拠を検証する。

#### `archsig solve`
保存ルールを守りながら、修復案・変更パラメータ・最小変更範囲・パレート最適案・将来要求耐性・構造再利用を探索する。

```sh
archsig solve --change BillingRules.adjust_discount --snapshot v1 [--law-module BillingRules] [--target BillingRules.non_negative_total] [--bind inv=@v1/inv_cancel]
archsig solve --change FleetLaw.fix_svc --snapshot v1 --each-violating [--jobs 4]
archsig solve --change BillingRules.adjust_discount --snapshot v1 --diagnose
archsig solve --change BillingRules.adjust_discount --snapshot v1 --optimize scope|cost|scope,cost
archsig solve --change BillingRules.adjust_discount --snapshot v1 \
  --future-req BillingRules.new_tax_rule [--future-req RoadmapRules.other_req]... [--req-dir tax_rate=1] [--compare-law AltRules] [--rational-relax]
archsig solve --change BillingRules.adjust_discount --snapshot v1 --rational-relax
archsig solve --from h_sol_prev[#0] [--allow-scope a.x,b.y | --freeze a.x | --change BillingRules.adjust_discount] [--req-dir tax_rate=1] [--snapshot v1]
archsig solve --on h_obs_minreal --change DynRules.adjust_step
archsig solve --change BillingRules.adjust_discount --snapshot v1 \
  --why-not order1.discount=10
```

* `--law-module <MOD>` で適用する Law モジュールを、`--target <DECL>` で対象 `invariant` を、`--bind param=@snap/subj` で特定個体への束縛を指定できる。`--on <handle>` は `plan-obs --from-trace` の最小線形実現ハンドルを受理する。2 段以上の `Ref<E>` 連鎖参照および `Set<有限型>` 有限修復にも対応する。
* `--each-violating` は単一エンティティ引数の `change` に対し、対象スナップショット上で違反している同型エンティティ群（`fix <optional_invariant>` を含む）を自動抽出し、独立部分スナップショット上で（`--jobs` 決定論並列に）個別修復→互いに素なパッチを合成→フルスナップショット上で全対象不変条件および `fix <field>` を独立再評価した単一ハンドルを返す（`goal` / `invertible` / `when` / `fix <view>` を持つ `change` は `undetermined` (`applicability_condition_not_met`)、結合不変条件違反や修復不能個体がある場合は `refuted` / `undetermined` で fail-closed。非単一エンティティ `change` や `--bind`/`--from`/`--on`/`--optimize`/`--why-not`/`--diagnose`/`--future-req`/`--rational-relax` との併用は exit `64`）。また標準 `solve` の候補順位付けではベースライン維持により変更コスト・変更スロット数が最小の解を優先し、`-H` の `changes:` 表示では変更済みスロットのみを表示する。
* `--optimize scope` は変更スロット数 `|scope|` 最小化、`--optimize cost` は重み付き `allow ... cost C` 最小化を主目的として区別し、`Q` 線形不等式（`rational_halfspace`）・離散多候補 `allow`・`fix` 済み変数の非線形 invariant 定数畳み込みに対応する。
* `--from <handle>[#<IDX>]` は先行 `solve` の Ariadne 不能証明書・`--future-req` 可動方向の像（movable image）・`--optimize` の Pareto スコープ証明書（`pareto_scopes`）を再利用し、スコープ制約付き具体パッチ合成や `--allow-scope SLOTS`（CSV または `none`）・`--freeze SLOTS`・`--change DECL`・`--req-dir P=V` による再判定を実行する（`--change` 省略可。構造・ターゲット・スナップショット不一致や非線形条件外では暗黙流用せず fail-closed または通常求解へフォールバック）。
* `--future-req` は複数回指定およびクロスモジュール `Module.req` 参照に対応し、`Z` スキーマでは `--rational-relax` 併用により明示的な `Z → Q` 緩和評価が可能。
* 既定では Law の型（`Z` なら厳密整数解、`Q` なら厳密有理解、`Fp(p)` なら素体解）を厳守する。`--rational-relax` を明示したときのみ、`Z` 型問題に対する有理緩和との比較および最小素数法を併記する（整数解と有理解を混同しない）。
* 解が複数ある場合は `verdict: "established"` とし、候補一覧（`h_sol_...#0`, `#1`, ...）および自由度（核基底・アフィン空間表示）を返す。
* 解がない場合は `verdict: "refuted"`（exit `1`）とし、解なしの検算証拠（`empty_witness`）に加え、自動で極小不成立制約群（`interaction`）や素数冪障害（`integer_obstruction`）を `findings[]` へ返す。また、`change` 内 `goal` / `invertible` が `allow` 変更対象フィールドをプライムなし（事前状態）のみで参照し不成立に寄与した場合は `goal_references_pre_state_of_allowed_slot`（`warning`）で `x.f'` 修正ヒントを付与し、単一エンティティ引数の `change` が複数個体同時違反またはスコープ外個体違反で `refuted` となった場合は `out_of_scope_subject_violations`（`warning`）および個別の `--bind <param>=@<snap>/<subj>` 実行候補を `next_actions[]` へ出力する。
* `--why-not <subject>.<field>=<value>[,...]`（反復・CSV 可、`=missing` で欠測指定可）は、**指定したフィールドのみを変更し、未指定フィールドはすべて元のスナップショット値（baseline）を維持する完全パッチ照会**として評価する。
  * `fix`（フィールド・`view`）・`allow`（有限範囲／整数・有理・素体の像到達性）・`goal` / `invertible`・保存 `invariant` を短絡せず一括検査し、`why_not_fix_violated` / `why_not_allow_out_of_scope` / `why_not_goal_violated`（`goal_kind`: `"goal" | "invertible"`） / `why_not_invariant_violated` として表面 DSL 表記の却下理由（または有効時 `established`）を返す。
  * 未指定の連動 `allow` スロットの baseline が欠測しており到達可能性判定に影響する場合は無制約として扱わず `undetermined`（`unobserved_dependency` + `missing_slots`）を返す。未指定で baseline 固定された連動 `allow` スロットとの競合で到達不能となった場合は、`why_not_allow_out_of_scope` の `detail` に `pinned_unspecified_slots` と原因スロットを明示する。
  * 代数 `allow` 像上で自由パラメータが残存し `goal` または `invertible` がパラメータを参照する場合は、単一特殊解での誤った `refuted` を行わず、`goal` 等式を連立求解するか決定範囲外として `undetermined`（`nonlinear_point_existence_out_of_scope` 等）を返す。列挙・計算上限超過時は `undetermined`（`resource_limit_exceeded` + `adjust_limit`）を返す。
  * `--diagnose` / `--optimize` / `--future-req` / `--rational-relax` / `--max-candidates` とは併用不可（exit `64`）。

#### `archsig compose`
複数担当モデルの統合・複数 PR の合流・公開境界補完・内部置換安全性・段階移行・解像度比較を一貫して扱う。

```sh
# 1. 担当別モデル（2 担当または 3 担当以上）の全体統合（--join の未定義 entity/field は exit 65）
archsig compose --assemble --snapshots v1_order,v1_inv,v1_billing \
  (--correspondence OrderInvLink,InvBillingLink | --join order.id==billing.order_id)

# 2. 並行変更（2 本 PR の合流 / 3 本以上の三重障害・Z/不等式/多エンティティ具体フォールバック / 3 パッチ以上の非可換重なり補正 / `--law-module` による共通 Base Law のみでの部分合流検証）
archsig compose --merge h_pr_a#0 h_pr_b#0 [--law-module BaseRules]
archsig compose --merge h_pr_a#0 h_pr_b#0 h_pr_c#0 [--change BillingRules.ambient_change] [--law-module BaseRules]
archsig compose --merge --expose P1,P2,P3 --correspondence Link12,Link23,Link13 --snapshot v1

# 3. 公開インターフェースの局所可視性・偽一致検出・最小追加公開補完（複数 expose 指定可、実 DSL フィールド名出力・盲点時は coverage_gap）
archsig compose --visibility --expose ModA.public_api --expose ModB.public_api \
  --change BillingRules.adjust_discount [--snapshot v1]

# 4. 境界固定での安全な内部実装置換検証（置換前後の内部 Law を明示比較）
archsig compose --internal-replace --expose BillingRules.public_api \
  --before-law ImplV1 --after-law ImplV2 [--correspondence ImplV1ToV2] \
  [--change SharedScope] [--snapshot v1]

# 5. 段階移行計画（同時変更幅・最小橋・Bool/enum phase when・分岐 DAG after・到達可能段階バッグ枝刈り・多段状態移送）
archsig compose --migrate BillingRules.rollout_v2 \
  --correspondence BillingRules.v1_to_v2[,BillingRules.v2_to_v3] \
  --max-steps 4 [--from-phase p0 --to-phase p_final] [--require-full-domain]

# 6. 粗／細読みの解像度・診断・零性反映・係数変更比較
archsig compose --compare-reading --coarse CoarseRules --fine FineRules \
  --correspondence FineToCoarse [--coeff-target Fp(2)] --snapshot v1
```

#### `archsig triage`
複数情報源の競合トリアージ（有限 enum・有限 `Text` 候補集合の競合・ベースライン違反区分含む）、マルチ観測者スナップショット間比較（`--compare`）、および多言語・複数サービス間の別名／文脈同値性解析を実行する。

```sh
archsig triage [--law-module BillingRules] [--target BillingRules.discount_within_cap] --snapshot v1
archsig triage --compare obs_auditor obs_architect obs_qa [--law-module BillingRules] [--target BillingRules.discount_within_cap]
archsig triage --aliases [--law-module SvcRules] [--correspondence SvcMap] [--expose SvcRules.public_api] [--context-closed] --snapshot v1
```

* `--compare <SNAP1> <SNAP2> [<SNAP3>...]` は 2 つ以上のスナップショット間でスロット値・由来と `verify` 判定を比較し、一致時は `established`（exit `0`）、分裂時は判定反転を伴うスロットを最優先とする `observer_disagreement`・`certificates.observer_comparison`・採用候補 `candidates[]`（3 観測者以上の多数決案含む）および `record --adopt` 案内を返す（1 スナップショットのみ・重複・`--aliases` 併用は exit `64`、未存在スナップショットは exit `65`）。

#### `archsig plan-obs`
未確定・複数解釈・レガシー解析での最小観測計画、適応絞り込み、操作グラフ有限決定、最小線形実現復元、および Law 駆動 QA テスト設計・カバレッジ診断を計算する。

```sh
archsig plan-obs --from h_ver_12b0 [--observe a.x=1] # 未決ハンドルから欠測スロットと最小追加観測を計算
archsig plan-obs --snapshot v1 --change BillingRules.adjust_discount [--target BillingRules.discount_within_cap]
archsig plan-obs --interpretation legacy_tax \
  [--change BillingRules.adjust_discount] [--target BillingRules.discount_within_cap] \
  [--goal detect|decide|repair|identify] [--observe k=v]... [--adaptive] [--max-strata N]
archsig plan-obs --from-trace legacy_fsm --max-state-dim 2 \
  [--predict 'op1->op2']... [--compare new_fsm_or_law_module] [--check-minimality]
archsig plan-obs --check-fibers --expose BillingRules.public_api \
  --target BillingRules.non_negative_total [--goal detect|decide|repair|identify] --snapshot v1
archsig plan-obs --test-cases [--snapshot v1 | --on h_obs_minreal] [--law-module BillingRules] \
  [--from-diff h_dif_12ab | --from-tla h_tla_34cd] [-H]
archsig plan-obs --coverage [--snapshot v1] [--interpretation legacy_tax] [--expose Mod.pub]... [--goal G]
archsig plan-obs --op-graph [--snapshot v1] [--expose Mod.pub]... [--law-module BillingRules]
```

* `--goal detect|decide|repair|identify` は観測の目標粒度（違反検知・可否判定・共通修復確定・完全識別）を指定し、目標ごとのファイバー割れ数と最小費用観測を比較・選択する（`--goal repair` は有限型に加え `Z`/`Q` 線形 `allow` 変更にも対応）。`--observe K=V`（複数可）は既知となった観測結果で解釈ファイバーを絞り込み、次手の最適観測および共通最小編集の復号へ接続する。
* `--max-state-dim N`（多 sort 時は `--max-state-dim EntityA=2 --max-state-dim EntityB=1` 形式も可）でブラックボックス最小線形実現の状態次元上界 $N$ を指定する（観測 Hankel 階数が $N$ 未満のときは観測階数での再合成を試み、`Z` 上の SNF 障害時は `snf_diagonals` を `findings[].detail` に示す）。`--predict W`（複数可、`'op1->op2'` / `'op1,op2'` / `'op1.op2'` 形式）は復元した最小線形実現によるホールドアウト語出力予測を算出する。復元ハンドルはそのまま `verify --on <h> --all-words`・`solve --on <h>`・`tla export --on <h>`・`plan-obs --test-cases --on <h>`・`record --on <h>#0` へ直結できる。
* `--compare <id>` は別の `trace` ID または線形 `operation` を持つ Law モジュール名の双方を受理する。
* `--test-cases` は統一 Law（現行対象は単一エンティティ引数の `invariant` / `operation` 宣言；多エンティティ引数宣言・無界・未観測は仮に生成せず `omitted_cases` へ明示）から境界点（on/off-point）・同値分割・ガード通過／拒否・各 `invariant required` 単独違反の最小ネガティブケース・最小操作列を Given/When/Then 形式（JSON＋`-H` Markdown 表）で導出し、全ケースを通常 Evaluator で検算する。`--from-diff <diff-handle>` で影響 Law に絞った最小 QA リグレッション計画、`--from-tla <tla-ingest-handle>` で反例トレース（lasso 戻り操作・多エンティティデッドロック含む）からのリグレッションテスト仕様を生成する。
* `--coverage` は単一エンティティ引数の `invariant` / `operation` / `expose` 宣言について観測・テスト観点で未分離・未観測のファイバー（テスト漏れ、`ViewCall`・有限 `when` ガードを含む有限 enum 境界含む）と最小追加テスト条件（単一フィールドで分離不能な結合 invariant に対する最小 2 フィールド組含む）を特定し、`established` / `refuted` / `undetermined` いずれでも診断結果 `certificates.coverage_diagnosis` を記録する（代表個体の参照 ID は `--test-cases` と一致する `TC-XX`、カバレッジ用の追加個体展開は `COV-XX` を採番）。
* `--op-graph` は操作グラフの有限決定を実行し、分離不足（`op_graph_separation_deficit`）と延長障害（`op_graph_extension_obstruction`）を厳密分離して最小追加観測を提示する。

#### `archsig diff`
実ファイル変更による影響範囲の算出（旧 `impact`）と、変更前後スナップショットまたは候補ハンドルとの再検証・退行検知・SNF 再利用（旧 `reobserve`）を統合する。

```sh
archsig diff --impact                                # archsig.lock と実ファイルの差分から影響範囲を精密算出
archsig diff --impact --changed src/a.rs,src/b.rs    # 指定パス集合からの影響範囲＋未モデル化パス分類
git diff --name-only | archsig diff --impact --changed -  # stdin 改行区切りパス入力
git diff -U0 | archsig diff --impact --changed-diff -     # Unified Diff ハンク行範囲による精密影響解析
archsig diff v1 v2 [--snf-reuse]                     # v1 → v2 の全差分スロット・判定遷移・退行・SNF再利用
archsig diff v1 --on h_sol_7f3a#0                    # 候補ハンドル適用前後の比較
archsig diff v1 v2 --target BillingRules.non_negative_total
```

* `--changed -` は stdin から改行区切りの変更パスを受理する（他パスとの併用可、`--changed -` / `--changed-diff -` の stdin 重複指定は exit `64` `duplicate_stdin`）。空 stdin は 0 件として扱い `archsig.lock` へ暗黙フォールバックしない。NUL バイト・非 UTF-8・`--max-file-bytes` 超過は exit `65` で fail-closed とする。
* `--changed-diff <PATH|->` は Unified Diff（`git diff -U0` / 標準 `git diff`）の `+++` と `@@` ハンクから変更行範囲 `path:L1-L2`（削除ファイルは `path:file`）を抽出し、登録アンカーと区間重なりを持つ宣言だけを精密に影響判定する（コンテキスト行やアンカー外ハンクは無関係宣言を巻き込まず、アンカー外変更は `unmodeled_changed_path` として報告する。ハンク欠如の不正 diff や存在しないファイルは exit `65`、`--impact` なしは exit `64`）。またスナップショットヘッダ起点（`snapshot S by o_header`）のみの暗黙継承が独自フィールド由来を持つ `subject` の未観測スロットへ過剰ファンアウトしないよう依存辺を分離する。
* `.archmap` にアンカーが存在しない変更パスは `unmodeled_paths` として分類し、`unmodeled_changed_path`（`warning`）で明示報告するとともに、`next_actions[]` に `archsig verify --from-diff <handle>` を提案する。

---

### 3.3 証拠照会・外部形式手法ハブ（3 種）と情報コマンド（2 種）

#### `archsig show <handle> [--evidence] [--candidate INDEX]`
* `.archsig/store/` に保存されたハンドル（`h_...`）の詳細・候補割当て・監査証跡（`evidence.json`）を抽出・表示する。

#### `archsig explain <handle>[#<IDX>] [--candidate IDX]`
* 保存済みハンドル（`h_...`）の根拠を `.archsig/store/` と `.archsig/evidence/` からオフライン照会する（ストア／証跡は変更しない）。
* 参照元の `handle` / `evidence_ref` / `proof_scope` を保持し、`explain_observed_facts`（計算依存スロットの観測値・欠測スロット `state: "missing"`・切り捨て情報 `total_fact_count` / `truncated` / `omitted_count` / `missing_fact_count` / `facts_scope`・現在ワークスペースとの同期状態 `ir_sync`: `"matched" | "drifted" | "offline" | "load_error" | "lower_error"`）・`explain_applicability`（証跡に記録された実検査のみを表示し未実施検査を合成しない）・`explain_backend_and_evidence`（英語統一された使用バックエンド理由・展開済み証明証跡要約・`caveat`）・`explain_reevaluation` の 4 件の `findings[]` を `verdict: "established"` で返す（構文不正ハンドルは exit `64`、未知・破損ハンドルおよび不正な由来文字列を含む破損証跡は exit `65`）。
* `ir_sync == "drifted"` の場合は `-H` 冒頭に `WARNING [DRIFTED]` を表示し、元の主要フラグ（`--snapshot`・`--change`・`--eval`・`--impact` 等）を復元した再実行コマンドと `archsig lock --check` を `next_actions[]` に返す。
* `-H` / `--human` 指定時は 4 セクション構造（Observed Facts & Sources / Applicability Checks / Backends & Evidence Summary / Re-evaluation & Verification）で英語統一・展開表示する。

#### `archsig tla export` / `archsig tla ingest`
統一 IR から直接 TLA+（TLC）へ双方向接続する（詳細規約は [archsig_tla_bridge.md](../archsig_tla_bridge.md) と同期する）。Law ファイル指定のグローバルフラグ `--law PATH` と衝突しないよう、対象 Law モジュール名は `--law-module MODULE` で指定する。

```sh
# 1. 統一 IR（単一/複数主体スナップショット、修復候補ハンドル、最小線形実現ハンドル）から
#    .tla / .cfg / tla-mapping.json を導出（不足 --bound/--param は一括報告）
archsig tla export --law-module ClaimRules \
  --snapshot cand_a --subject w1 --subject w2 \
  --bound w1.phase=0..2 --bound w2.phase=0..2 --bound claimed=0..2 \
  --param claim_step.worker=1..2 \
  [--module CustomTlaModule] [--op claim_step] [--state-constraint ClaimRules.valid_window] \
  [--eventually ClaimRules.all_settled --fairness weak] \
  [--check-deadlock true|false | --no-check-deadlock] \
  --out .archsig/tla/cand_a --create-parents --overwrite

# 前回マッピング引き継ぎ（変更分のみ上書き再生成）またはハンドル直結
archsig tla export --from-mapping .archsig/tla/cand_a/tla-mapping.json \
  --bound claimed=0..4 --out .archsig/tla/cand_a_wider --create-parents --overwrite
archsig tla export --law-module ClaimRules --on h_sol_7f3a#0 \
  --bound w1_phase=0..2 --bound claimed=0..2 --no-check-deadlock \
  --out .archsig/tla/cand_h0 --create-parents --overwrite

# 2. TLC 実行ログを .archmap の差分スナップショット（proposed / specification）と
#    構造化 trace_steps[] / 6 区分対応（活性違反・TypeOK 超過変数特定含む）として還流
archsig tla ingest --mapping .archsig/tla/cand_a/tla-mapping.json \
  --tlc-log .archsig/tla/cand_a/tlc.log \
  --map maps/claim.archmap --snapshot tla_cand_a \
  --record-entity TlcCheckRecord --record-subject tlc_cand_a
```

#### `archsig version` / `archsig help [COMMAND]` / `<COMMAND> --help` (`-h`)
* バイナリ版数（`Cargo.toml` の版数、例: `0.6.1`）・仕様識別子 `archsig/0.6.0` と各コマンドのヘルプを返す。
* 全 16 コマンド（`archsig tla export --help` / `archsig tla ingest --help` を含む）で `--help` / `-h` を受理し、モード別の必須／任意オプションを終了コード `0` で表示する。
* 各計算コマンドで選択された実行モードと両立しないモード外フラグ（例: `--closed-scope` 無しの `--expose`/`--change`、`--all-words` 無しの `--dual-probe`、`--aliases` 無しの `--expose` 等）は黙殺せず、終了コード `64`（`conflicting_flags`）で拒否する。

---

## 4. 終了コード規約（全コマンド統一）

| 終了コード | 対応 `verdict` | 意味 | 備考 |
| ---: | --- | --- | --- |
| `0` | `"established"` | 全確定・違反／反証なし、または保守・情報コマンド成功 | 正常完了 |
| `1` | `"refuted"` | 違反・反証・競合・解なし・鮮度ずれ・`fmt --check` 差分を検出 | 正常な計算結果としての反証 |
| `2` | `"undetermined"` | 未観測依存・空ファイバー・適用条件外・計算上限超過を含む | エラーではなく正常な判定不能 |
| `64` | `"usage"` | CLI 引数・フラグ組合せ不正、既定スナップショット曖昧 | ファイルは変更しない |
| `65` | `"invalid"` | 入力 DSL 構文／型／参照／結論注入エラー、`--locked` 鮮度不一致 | ファイルは変更しない |
| `69` | `"unsupported"` | 外部連携先や要求機能が未対応 | — |
| `70` | `"error"` | I/O 失敗・内部エラー | 失敗記録ファイルを残さない |
| `124` | `"interrupted"` | `--timeout` 超過による協調中断（`interrupt_kind: "timeout"`） | 確定済み結果を保持 |
| `130` | `"interrupted"` | `SIGINT` による協調中断（`interrupt_kind: "SIGINT"`） | 確定済み結果を保持 |
| `143` | `"interrupted"` | `SIGTERM` による協調中断（`interrupt_kind: "SIGTERM"`） | 確定済み結果を保持 |
