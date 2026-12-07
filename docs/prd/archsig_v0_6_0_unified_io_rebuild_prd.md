# ArchSig v0.6.0 統一 DSL・AI ネイティブ I/O 全面刷新 実装 PRD

| 項目 | 内容 |
| --- | --- |
| 状態 | Draft |
| 対象配置 | `tools/archsig_v0.6.0/**`、`tools/archsig_v0.6.0/skills/archsig-observe/**`、`tools/archsig_v0.6.0/manual/**`、`tools/archsig_v0.6.0/README.md` |
| 一次仕様（恒久参照先） | [I/O 仕様全体](../tool/archsig_v0_6_0_io/README.md)（[definitions](../tool/archsig_v0_6_0_io/definitions.md) / [inputs](../tool/archsig_v0_6_0_io/inputs.md) / [law](../tool/archsig_v0_6_0_io/law.md) / [computations](../tool/archsig_v0_6_0_io/computations.md) / [execution](../tool/archsig_v0_6_0_io/execution.md) / [results](../tool/archsig_v0_6_0_io/results.md) / [validation](../tool/archsig_v0_6_0_io/validation.md)）、[TLA+ 双方向連携仕様](../tool/archsig_tla_bridge.md) |
| 上位方針・規律 | [製品コンセプト](../tool/archsig_v0_6_0_concept.md)、[三層責務分担](../tool/archmap_lawpolicy_archsig_responsibility_charter.md)、[公開用語集](../tool/archsig_terminology.md)、[Tooling 編集ガイドライン](../tool/guideline.md)、[PRD guideline](guideline.md) |
| 実行ループ・監査経路 | `$prd-loop`（PR 監査: `tool-review` 独立 1 lane、節目実測 QA: `$archsig-qa-loop`、最終完了判定: `prd-completion-review` 独立 2 lane） |
| CI 要件 | `.github/workflows/tool.yml` の `archsig-v060` 経路（`cargo nextest` 6 分割）を維持し、準備・コンパイル・テスト合計 **3 分以内** を実測確認する（CI への新規恒久追加は人間の明示承認なしに行わない） |

> 本書は実装作業のあいだだけ有効な作業仕様である。DSL 文法・型規則・SHIGURE 向け自動変換・CLI 仕様・出力封筒・適合基準の恒久仕様は上記一次仕様へ一元配置し、本書には重複転記しない（完了後は [PRD guideline](guideline.md) の 5 条件を満たした時点でアーカイブを残さず削除する）。

---

## 1. 問い（Product / Engineering Question）

本 PRD の採否を決める問いを、次の一文に固定する。

> **既存の純粋代数・ソルバ資産（`archsig-shigure`）を壊さず活かしたうえで、`tools/archsig_v0.6.0/` の入出力・中間表現・自動変換・CLI・同梱 SKILL・マニュアルを確定済み統一 DSL 仕様へ全面刷新し、JSON 入力・SHA-256/UTF-8 byte span 手計算・旧 28 種専用行列 DSL・旧コード・デッドコード・未使用依存をすべて完全撤去した単一の AI ネイティブ CLI（全 15 コマンド・統一出力封筒 `archsig.response/1`）上で、全 25 内部バックエンド・全 9 実践ユースケース・必須負例 N-1〜N-12・TLA+ 双方向連携を抜けなく貫通させられるか。**

---

## 2. 現状診断（コード一次根拠）

作業開始時点における `tools/archsig_v0.6.0/`（Rust 2024 edition、5 クレート構成、ソース＋テスト計 647,688 行）を実測診断した結果は以下の通りである。

### 2.1 クレート別実測規模と構造的負債

| クレート | ファイル数 | 行数 | 1,000 行超ファイル | 資産区分・刷新方針 |
| --- | ---: | ---: | ---: | --- |
| `archsig-common` | 13 | 4,066 | 0 件 | **継承・整理**: Canonical JSON 出力、`Control` 協調中断、読込上限（64 MiB）、診断・SHA-256 基盤を継承しつつ、廃止済みの原始 `Type::Path` / `Type::Term`・旧 JSON 型 wire（`types.rs`）・旧 JSON pointer `Location::Definition`（`issue.rs`）を整理し、50 項目 `limit` キー定義（`limits`）を共通配置する |
| `archsig-input` | 119 | 59,292 | 5 件（最大 `law/expr.rs` 1,839 行） | **全面置換→撤去**: 旧 JSON（`archmap/2`, `atom-definition/1`, `project/1`）および旧 Law＋28 種 `shigure ...` 宣言（`law/` 43,504 行）を新 `archsig-lang` へ置換後に完全撤去 |
| `archsig-computation` | 406 | 274,346 | **68 件**（`observed/environment.rs` 12,587 行、`observed/evaluate.rs` 12,484 行、`observed/result.rs` 6,618 行等） | **直交再設計→撤去**: 旧 AST へ密結合し肥大化停止線（1,000 行）を大幅に超過。基本評価・有限修復/`scopes`・`assemble`・`needed`/`observe`・`check-fibers` を `UnifiedIR` 上で `archsig-eval` として直交再構成し旧クレートを撤去 |
| `archsig-shigure` | 258 | 145,165 | 1 件（`solver/family_eval.rs` 1,004 行） | **中核資産を純化継承**: 詳細は §2.2 の通り。`algebra/`・`solver/`・`ir/`・`limits.rs`・`control.rs`（計約 124,453 行）を中核計算核として維持し、`convert/`（17,606 行）と `bridge/`（3,084 行）を新 `archsig-compiler` へ置換 |
| `archsig`（CLI） | 50 | 24,109 | 0 件 | **全面刷新**: `src/platform/`（OS シグナル制御、`unsafe` 4 箇所は `src/platform/unix.rs` のみ）を継承する際、`src/platform/mod.rs` の旧 `archsig_input::result::Signal` / `crate::run::Signals` 依存（`archsig_common::control::Signal` へ一本化）および旧 `--reuse`/`--source` 補助関数（`read_reuse_result_nofollow`, `split_source_binding`）を整理し、旧 `--ask` CLI・個別補助コマンド・`src/commands/impact_graph.rs`（`push_fail_closed` 22 箇所）・旧出力形式を全 15 コマンドと単一レンダラへ刷新 |
| `tests/` | 275 | 140,710 | — | **刷新**: `Cargo.toml` で `autotests = false` が設定されており、`integration.rs`（1）配下に `cli_shigure*.rs`（13）・`observed_*.rs`（90）・その他旧結合テスト（`archmap_*.rs`, `definition_*.rs`, `law_*.rs`, `object_*.rs`, `configuration*.rs`, 旧 `cli_*.rs` 等 96）・`tests/common/**`（75）が存在する。統一 DSL 適合テスト（全 9 ケース・N-1〜N-12・自己モデル・ベンチマーク）へ再編成し、旧結合テスト・旧フィクスチャおよび未参照孤立 `.rs` ファイルを完全撤去 |

* 補足実測: リポジトリ内 `todo!()` / `unimplemented!()` は **0 件**、`unsafe` は `src/platform/unix.rs` の POSIX シグナル処理 4 箇所のみ（計算核・入力核は `unsafe` 0 件）。一方、`Cargo.toml` には `default-members` が旧 5 クレート固定で書かれており（`.github/workflows/tool.yml` は `--workspace` なしの `cargo nextest run` を実行するため、新クレート追加時に `default-members` を更新または廃止しないと CI から無言スキップされる）、コード全体で `#[allow(...dead_code...)]` が 161 箇所、`#[allow(...unused...)]` が 3 箇所存在する。
* 外向け文書・資産: `tools/archsig_v0.6.0/README.md` は現在リリース差し止め注記と旧 `--ask` / JSON 例を記載。同梱 SKILL（`skills/archsig-observe/`、88 ファイル）およびマニュアル（`manual/ja/`, `manual/en/`、計 17 ファイル）も旧 JSON・旧 44 問い前提のまま残存している。

### 2.2 `archsig-shigure` の依存分離診断（最重要の移植根拠）

`crates/shigure/src/` 内の `archsig_input` 参照を全走査した一次根拠は次の通りである:

1. `crates/shigure/src/algebra/`（23 ファイル・13,231 行）: **`archsig_input` 依存 0 件**。完全独立の純粋代数核（厳密有理数・任意精度整数・素体・多変数多項式・Gröbner・syzygy・SNF・合同細分・行列演算等）。
2. `crates/shigure/src/ir/`（54 ファイル・28,466 行）および `crates/shigure/src/solver/`（131 ファイル・82,150 行）: 本番コード側の `archsig_input` 依存は **`VisibilitySupportKind`** と **`HankelLawKind`** の 2 つの小型 enum のみ。ほか単体テスト 3 ファイル（`tests_open_repair.rs`, `tests_hankel.rs`, `tests_int_obs.rs`）が旧パーサを補助利用しているため、これら 3 ファイルはテスト削除せず `archsig-shigure::ir` の直接構築へ移行してテストカバレッジを維持する。
3. `crates/shigure/src/limits.rs`（506 行）と `control.rs`（100 行）: 50 項目の SHIGURE 計算上限と協調中断フック。`archsig_input` 非依存。
4. `crates/shigure/src/convert/`（41 ファイル・17,606 行、うち `lower_*.rs` 21 ファイルおよび `ToShigure*Task` 23 Trait）と `bridge/`（6 ファイル・3,084 行）: 旧 `archsig_input` に全面依存する変換層であり、全面削除対象。
5. `crates/shigure/src/ir/result.rs` の `ShigureOutcome`: 計 31 フィールド（うちバックエンド別の縦割り `Option<...>` が 22 欄）を持つ旧出力構造体である。外部出力は統一出力封筒 `archsig.response/1`＋`evidence.json` へ移行し、内部戻り値もタグ付き `enum`（`SolverDetail`）へ置換して 22 欄 `Option` 構造体を廃止する。

したがって、`VisibilitySupportKind` と `HankelLawKind` を `archsig-shigure::ir` へ内製化するだけで、**約 124,000 行の純粋代数・全 25 ソルバ資産を `archsig-input` から完全に切り離して無傷で継承できる**。

---

## 3. 全体設計・クレート再編・不変条件

### 3.1 目標クレート構成と厳密依存 DAG

依存の向きを単方向 DAG に固定し、下位クレートから上位クレートおよび旧 `observed/` への逆依存を一切許さない。

```text
archsig-common
  │   基盤: Canonical JSON 出力・Control 協調中断（Signal 統一）・50 項目 limit キー定義（limits）・
  │         読込上限（64 MiB）・SHA-256・共通診断（旧 Type::Path/Term・旧 JSON pointer 撤去済み）
  ├──► archsig-lang
  │      統一字句・型検査・結論注入検査・Workspace（50 項目 limit キー検証含む）/Schema/Law/ArchMap/Lock
  │      パーサ・Schema Canonical Digest・archsig fmt・archsig.lock 安全解決（--relocate / --rehash）
  │        │
  │        ▼
  │    archsig-ir
  │      UnifiedIR（8 コンポーネント）・双方向精密 DependencyGraph・型付きハンドルストア
  │      （.archsig/store/）・evidence.json・archsig.response/1 統一出力封筒・行番号逆写像
  │        │
  │        ├──► archsig-eval
  │        │      基本 Evaluator・有限修復核（部品表現＋scopes）・assemble/assemble_map・
  │        │      needed/observe・対応表十分性検査（check-fibers）
  │        ├──► archsig-tla
  │        │      統一 IR（operation＋invariant＋--on handle）⇔ TLA+ 双方向ハブ
  │        │      （export / ingest / tla-mapping.json / 7 原始メトリクス還流）
  │        └──► archsig-compiler ◄────────────────────┐
  │               UnifiedIR → 全 25 SHIGURE バックエンド IR 自動変換・適用条件検査・      │
  │               計算結果の元式再評価検算＆ソース逆写像・コマンド単位キャッシュ・diff/revision │
  │                                                   │
  └──► archsig-shigure ───────────────────────────────┘
         純化継承: algebra/・ir/・solver/・limits.rs（50 項目）・control.rs
         （archsig-input 依存・convert/・bridge/・旧 22 欄 ShigureOutcome を全廃しタグ付き SolverDetail へ整理）
                                      │
                                      ▼
                                 archsig-cli（ライブラリ）
                                   全 15 コマンド・共通フラグ・排他ロック（.archsig/write.lock）・
                                   -H/--human 単一レンダラ・並列実行（--jobs）・終了コード制御
                                      │
                                      ▼
                                   archsig（薄い CLI バイナリ + src/platform/）
```

### 3.2 設計不変条件（[Tooling 編集ガイドライン](../tool/guideline.md) および一次仕様準拠）

1. **単一入力・単一 IR の徹底**: 全 15 コマンドは `archsig-lang` → `archsig-ir` の単一経路のみを通る。JSON 入力フォールバック、旧 `shigure ...` 宣言、バックエンド専用バイパス入力を一切設けない。
2. **ファイル肥大化停止線（1,000 行上限）**: 新規作成および改修するすべての Rust ソースファイルは目安 1,000 行未満に保ち、直交分解（型 × 演算 × 問い × 欠測の共通表現化）で組合せ爆発を抑止する。既存 `crates/shigure/src/solver/family_eval.rs`（1,004 行）も責務分割して 1,000 行未満へ収める。
3. **型安全な不変条件**: 未観測（`Missing`）と観測済みの零・空・不在（`Known(0 / [] / {} / none)`）、未検証と検証済み、モデル検算と実コード検証を型レベルで分離する。不正入力を既定値・無制限予算・成功へ黙って変換しない。
4. **出力と監査証跡の分離**: 全コマンドは stdout に 1 行の正規 JSON（`archsig.response/1`）を返し、長大な証明データ（Gröbner 基底・SNF 行列・syzygy 等）は `.archsig/evidence/<handle>.json` へ分離する。`-H` / `--human` は全コマンド共通の単一レンダラで `archsig.response/1` から描画する。
5. **過渡期の CI 常時グリーンと `default-members` 同期**: `.github/workflows/tool.yml` は `--workspace` なしの `cargo nextest run --manifest-path tools/archsig_v0.6.0/Cargo.toml` を実行するため、Stage A 冒頭で `Cargo.toml` の冗長な固定 `default-members` を廃止する（または新設クレート追加と同時に必ず `default-members` へ登録する）。これにより Stage A/B で新設する全クレートのビルドと単体テストが CI で確実に実行され、偽グリーンを起こさずに最終段階で旧クレート・旧コード・旧フィクスチャを完全撤去できる。

---

## 4. 受け入れ条件（AC-01〜AC-13）

各 AC の詳細仕様は一次仕様（[docs/tool/archsig_v0_6_0_io/](../tool/archsig_v0_6_0_io/README.md) および [docs/tool/archsig_tla_bridge.md](../tool/archsig_tla_bridge.md)）を正とし、以下の一次証拠（自動テスト・実バイナリ E2E・機械スキャン・実測記録）すべてが揃うことを完了条件とする。

| AC | 対象領域・要求 | 必須の一次証拠（検証方法） |
| --- | --- | --- |
| **AC-01** | **統一 DSL 言語核（`archsig-lang`）**: [definitions.md](../tool/archsig_v0_6_0_io/definitions.md)・[inputs.md](../tool/archsig_v0_6_0_io/inputs.md)・[law.md](../tool/archsig_v0_6_0_io/law.md) の全 EBNF・字句規則（負号分離・整定数の `Q` 文脈型付け・浮動小数点拒否）・厳密型システム（`Fp(p)` 素数検査・`Owned<E, self\|parent>`・`arrow` 端点 `from`/`to`・`Pattern` 網羅性・型注釈・`rem`・`owned<E>`）・結論注入の決定論的検査（§1.5 全宣言対象）・Schema Canonical Digest・`archsig fmt`（`--check` 含む）を実装すること。 | 全 4 種 DSL パーサ／型検査／結論注入の単体テスト、同梱 `examples/*` の無エラー解析・`archsig fmt` 2 回適用バイト一致・`fmt --check` exit `0`、負例 N-1〜N-5 の exit `65` テスト。 |
| **AC-02** | **Workspace・Lock 安全管理・`record`・保守コマンド**: `archsig.workspace`（`default_snapshot`・分岐 DAG 時の exit `64`）・`archsig.lock`（厳密 `byte_span [start, end)`・4 分類鮮度照合・既存不一致時の上書き禁止・`--relocate` 原子追従・`--rehash` 明示更新・`--check`・`--locked` exit `65`）・`archsig record`（全フラグ・`.archsig/write.lock` 排他制御・既存ロック済みアンカー保護）・`archsig init`・`archsig status` を実装すること。 | 行移動・1 バイト改変・複数一致曖昧移動・並列 `record` 競合・`extends` 確定更新時の継承 `candidate` 自動解消・`proposed extends observed` 許可と逆流拒否・負例 N-7 を網羅する統合／E2E テスト。 |
| **AC-03** | **統一 IR・出力封筒・ハンドルストア・`show`・情報コマンド**: `UnifiedIR` 8 コンポーネント・全 7 プリミティブ精密 `DependencyGraph`・`.archsig/store/` 型付きハンドル（`<handle>#<idx>`・入力変更時の `stale_handle` 検知）・`archsig.response/1`（8 種 `verdict` と 10 種終了コード完全対応・`interrupt_kind`・`null` 許容規則・`proof_scope`・`next_actions[]`）・全コマンド共通 1-based 行番号逆写像・`.archsig/evidence/<handle>.json`・`archsig show`・`-H`/`--human` 単一レンダラ・`version` / `help` を実装すること。 | IR 構築・依存グラフ精密性・ハンドル失効・全 8 `verdict`×10 終了コード・`--full-evidence`・`-H` 出力構造・`--out`/`--overwrite`/symlink 拒否の統合／E2E テスト。 |
| **AC-04** | **`archsig verify` 全経路貫通**: [computations.md §2.1](../tool/archsig_v0_6_0_io/computations.md#21-verify検証部分評価全語安全性閉部分不能証明) の全 4 経路（基本 Evaluator・`partial` 三値論理＋MUS・`--all-words` [`safe_scheme`: 安定語長 $m_0$・最大安全スキーム・`--param-val`・`--dual-probe`・ガード付き操作時の `guarded_operation_requires_model_check`]・`--closed-scope --expose ... --change ...` [`open_repair`: 2 セル複体と双対汎関数 $\lambda$]）および `--eval`・`--bind`・`--on <handle>#<idx>` を実装すること。 | 4 経路すべての成立・反証・`undetermined`（欠測・ガード付き操作・非体係数・境界漏れ）と `locations[]` 行番号解決を検証する単体＋E2E テスト。 |
| **AC-05** | **`archsig solve` 全経路貫通**: [computations.md §2.2](../tool/archsig_v0_6_0_io/computations.md#22-solve修復変更パラメータ探索最適化障害診断将来要求耐性) の全経路（有限修復/`scopes`・整数 SNF・有理半空間・`shigure_solve`/`preservation`・自動/`--diagnose` [`interaction`/`integer_obstruction`/`lift`/`artin`]・`--optimize` [`repair_obs`: 個別 `allow` 費用・`rem(e,m)` 整数剰余観測・パレート前線・凍結保存則]・`--future-req` [`multi_lift`: 追加スカラー引数・`--req-dir`・`--compare-law`]・`--rational-relax`）と元式独立再評価検算を実装すること。 | 全 7 経路の成立・複数解（N-11）・解なし（`empty_witness`＋自動障害診断）・`Z`/`Q`/`Fp(p)` 型厳守・負例 N-8・`verify --on h#0` 連鎖の単体＋E2E テスト。 |
| **AC-06** | **`archsig compose` 全経路貫通**: [computations.md §2.3](../tool/archsig_v0_6_0_io/computations.md#23-compose分担統合複数-pr-合流公開境界内部置換段階移行解像度比較) の全 6 モード（`--assemble` [3 担当以上・複数 `--correspondence`・`--join`]・`--merge` [2 本 `diagram` / 3 本+ `multi_lift.triple_lift`＋`--change` / 3 パッチ+ `nonabelian_overlap` 自動群閉包]・`--visibility` [複数 `--expose`・`optional_reads`・偽一致反例]・`--internal-replace` [`--before-law`/`--after-law`・漏れ検出]・`--migrate` [`named_bridges` / `state_graph` / 自動木分解 `tree_groupoid` / `path` / 多段 `transfer`＋`--require-full-domain`]・`--compare-reading` [`--coarse`/`--fine`/`--correspondence`/`--coeff-target` による `diagnostics`/`atlas`/`integer_obstruction` 零性反映・調和下界]）を実装すること。 | 全 6 モードの成立・反証・適用条件外（無界探索 N-9・非連結・公開不足・境界漏れ）と自動木分解・自動群生成の検算テスト。 |
| **AC-07** | **`archsig triage` 全経路貫通**: [computations.md §2.4](../tool/archsig_v0_6_0_io/computations.md#24-triage競合トリアージ別名文脈同値性解析) の既定トリアージ（`multisource`: 2 源整合・3 源以上高次衝突 MUS・`--target` 最小根拠セット・Law `observe_cost` / 既定 `1` の費用計算・優先度と 1-based 行範囲）および `--aliases`（`occurrence`: `candidate alias` 同一視要求・固定値/出現 sort 自動分類・文脈同値細分・最小補助属性分離数 $\kappa$）を実装すること。 | 3 源高次矛盾・優先度順・行番号付与・多言語横断別名分離・上限超過時の `undetermined` を確認する統合＋E2E テスト。 |
| **AC-08** | **`archsig plan-obs` 全経路貫通**: [computations.md §2.5](../tool/archsig_v0_6_0_io/computations.md#25-plan-obs次に確認すべき最小箇所複数解釈最小線形実現復元) の全 4 経路（`--from <handle>` [`needed`/`observe`]・`--interpretation` [`robustness` 3 量化・多項式 `branch` による `chevalley` 4 領域分類・`observations` 費用順極小集合・`--adaptive` 決定木・空ファイバー時の `empty_interpretation_fiber`＋`vacuously_true_empty_fiber`]・`--from-trace` [`hankel_realization`: 多 sort・`--max-state-dim`・語長 $2N-1$ 検証・`--compare` 対 `trace`/Law・`--check-minimality`]・`--check-fibers` [`--expose`/`--view`＋`--target`]）を実装すること。 | 4 経路すべての成立・反証・語長不足 `unobserved_dependency`・空ファイバー負例 N-12 の単体＋E2E テスト。 |
| **AC-09** | **`archsig diff`・横断実行品質・判定不能 26 種**: [computations.md §2.6, §3, §4](../tool/archsig_v0_6_0_io/computations.md#26-diff影響範囲変更後再検証計算再利用と-tla外部ハブ) に従い、`diff --impact`（統一 IR 精密影響範囲、`push_fail_closed` 全廃）・`diff <snap1> <snap2>` および `diff <snap1> --on <handle>#<idx>`（退行検知＋SNF 再利用 `revision`）・全 26 種判定不能理由コード・50 項目 SHIGURE 計算上限（負例 N-10）・協調中断（`SIGINT`/`SIGTERM`/`--timeout`）・並列決定論性（`--jobs 1` と `--jobs 4` のバイト完全一致）・第 1 段コマンド単位キャッシュ等価性を実装すること。 | `diff --impact` で無関係宣言が巻き込まれない精密性テスト、SNF 再利用と拒否 2 コード（`operator_not_uniquely_determined` / `operator_revision_reuse_rejected`）、並列決定論性・キャッシュ等価性・協調中断安全性（exit `124`/`130`/`143`＋破損ファイル 0 件）の自動テスト。 |
| **AC-10** | **TLA+ 双方向連携（`archsig-tla`）**: [archsig_tla_bridge.md](../tool/archsig_tla_bridge.md) に従い、統一 IR（`operation`＋`invariant`＋`--law-module`＋`--bound`/`--param`＋`--on <handle>#<idx>`）からの `tla export`（`.tla`/`.cfg`/`tla-mapping.json` の原子的公開・symlink 保護・非スカラー/未対応式の exit `69` 拒否）と、`tla ingest`（`.archmap` への `proposed`/`specification` 差分スナップショット還流・排他ロック・5 種 `correspondence_kind`・`--record-entity` 7 原始メトリクス・過大一般化防止 `proof_scope.bounded = true`・不整合ログ exit `65` / 未対応版 exit `69`）を実装すること。 | ユースケース 8 全手順（反例・デッドロック・`TypeOK` 境界超過・有限境界通過・無界厳密通過・ハンドル起点 export・不整合ログ拒否）の自動テスト（Java/TLC 実行時非依存）。 |
| **AC-11** | **全 9 ユースケース E2E・負例 N-1〜N-12・自己モデル・ベンチマーク・CI 3 分以内**: [validation.md](../tool/archsig_v0_6_0_io/validation.md) の全 9 実践ユースケース E2E、全 12 負例（N-1〜N-12）、表現不変性、自己モデル適合（循環禁止）を実バイナリ E2E で貫通させ、代表規模ベンチマーク（数百対象・数千 Atom 級＋主要 SHIGURE 題材）の実行時間と最大 RSS を実測記録し、`.github/workflows/tool.yml` の `archsig-v060` テスト合計が **3 分以内** であることを確認すること。 | 実バイナリ E2E テスト全通過、`/usr/bin/time -l` による代表規模ベンチマーク実測表、CI 実行時間実測ログ、`cargo test --doc --workspace` 通過、`clippy` / `rustfmt` 違反ゼロ。 |
| **AC-12** | **同梱 SKILL・マニュアル・README 全面同期**: `tools/archsig_v0.6.0/skills/archsig-observe/`（`SKILL.md`・`references/`・全 9 ユースケース最小統一 DSL 資産 `assets/`・`scripts/verify-assets.sh`、Python 非依存、旧 JSON SKILL 資産は完全撤去）・`tools/archsig_v0.6.0/manual/{README,ja/*,en/*}.md`・`tools/archsig_v0.6.0/README.md`（リリース差し止め注記の扱い確認含む）を新 I/O 仕様へ全面同期すること。 | `sh tools/archsig_v0.6.0/skills/archsig-observe/scripts/verify-assets.sh` 実バイナリ全通過、公開用語集・語彙ルール禁止語 0 件、リンク切れ・末尾空白・不可視 Unicode 0 件。 |
| **AC-13** | **旧コード・孤立ファイル・デッドコード・未使用依存の完全削除とゼロ化検証**: §5.2 の Must-Not-Remain 全項目（旧 JSON 入力パーサ・旧 28 種 `shigure ...` 宣言パーサ・`crates/input/`・`crates/shigure/src/convert/lower_*.rs` 21 ファイルおよび `ToShigure*Task` 23 Trait・`crates/shigure/src/bridge/`・旧 22 欄 `ShigureOutcome`・旧 `--ask` パーサおよび旧 CLI サブコマンド・`crates/computation/src/observed/` を含む `crates/computation/`・`tests/` 配下の全旧結合テスト群 [`cli_shigure*.rs` 13 件・`observed_*.rs` 90 件・その他旧結合テスト 96 件・旧 `tests/common/**` 75 件]・旧 JSON/旧 `shigure` フィクスチャ・旧 SKILL 資産・継承層 `archsig-common` / `src/platform/` 内の旧残骸）を完全削除し、`autotests = false` 下でモジュール木から未参照の孤立 `.rs` ファイルを 0 件、`#[allow(dead_code)]` / `#[allow(unused*)]` 隠蔽を 0 件にしたうえで、全ターゲット警告ゼロおよび `Cargo.toml` / `Cargo.lock` の未使用依存ゼロを検証すること。 | `cargo clippy --workspace --all-targets --manifest-path tools/archsig_v0.6.0/Cargo.toml -- -D warnings`（`dead_code`, `unused_imports`, `unreachable_code` 含む）0 警告通過、全クレート `lib.rs` / `main.rs` / `tests/integration.rs` のモジュール木到達性スキャンによる孤立 `.rs` ファイル **0 件**、`#[allow(dead_code)]` / `#[allow(unused*)]` 検索 0 件、Must-Not-Remain 機械スキャン 0 件、全 `Cargo.toml` / `Cargo.lock` の未使用依存監査 0 件。 |

---

## 5. 失敗判定条件（Failure Contract）と Must-Not-Remain（残存禁止一覧）

### 5.1 失敗判定条件（Failure Contract）
次のいずれか 1 件でも該当した時点で、当該実装・PR・完了判定は **不合格（Needs Revision）** とする。

1. **三層分離・結論注入違反**: `.archmap` から `.law` を参照できる、あるいは [definitions.md §1.5](../tool/archsig_v0_6_0_io/definitions.md#15-結論注入禁止識別子全入力共通決定論的規則) の禁止識別子が素通りする。
2. **暗黙補完・近似ごまかし**: `missing` を `0`/`false`/`none`/`[]` と同一視する、`Z` 問題を暗黙に `Q` で解く、適用条件外・空ファイバー・上限超過を `established` / `refuted` へ丸める、または有限境界 TLC 通過を無界証明へ昇格させる。
3. **陳腐化の隠蔽**: `archsig lock` や `archsig record` が既存ロック済みアンカーの `excerpt_digest` 不一致を無断上書きする。
4. **検算抜け・決定論性破綻**: `solve`/`compose`/`plan-obs` の復元結果が元式独立再評価検算を通らない、または `--jobs 1` と `--jobs 4`・キャッシュ有無で stdout / `evidence.json` に 1 バイトでも差異が生じる。
5. **ファイル肥大化・デッドコード隠蔽・品質規約違反**: 新規・変更ファイルが 1,000 行を超過する、`#[allow(dead_code)]` や `#[allow(unused*)]` で未使用コードや旧経路を隠蔽する、未使用依存を `Cargo.toml` / `Cargo.lock` へ残す、または `todo!()`・`unimplemented!()`・根拠なき `unsafe` / `unwrap()` を残す。
6. **テスト・ベンチマーク未実測**: 静的読解のみで性能や E2E 通過を主張する、またはアサーション弱化・予算緩和でテストを通す。

### 5.2 Must-Not-Remain（完了時に `tools/archsig_v0.6.0/` 配下へ残してはならないもの）

| 残存禁止項目 | 対象・検証手段（完了時に 0 件必須） |
| --- | --- |
| 旧 JSON 入力経路 | `archsig.atom-definition/1`・`archsig.archmap/2`・`archsig.project/1` のパーサ、`--atom-definition` / `--archmap` / `--project` CLI フラグ、`*.atoms.json` / `*.archmap.json` フィクスチャ |
| 旧 28 種 `shigure ...` 専用宣言 DSL・旧変換層 | `crates/input/`、`crates/shigure/src/convert/`（`lower_*.rs` 21 ファイルおよび `ToShigure*Task` 23 Trait）、`crates/shigure/src/bridge/`、および `.law` 内の旧 `shigure <kind>` 宣言パーサ・フィクスチャ |
| 旧 `--ask` 文字列埋め込み CLI・44 問い名・旧補助サブコマンド | `--ask` / `--ask-file` 文字列パーサ、`archsig run` / `digest` / `check` / `inspect` / `evidence` / `impact` / `reobserve` / `law-fibers` の旧コマンド群 |
| 手動 SHA-256 / UTF-8 byte span 入力必須経路 | ユーザー入力ファイル内での `digest` / `byte_span` / `sha256` 手書き要件 |
| 肥大化した旧 `observed/` クレートと重複経路 | `crates/computation/src/observed/` を含む `crates/computation/` 全体（274,346 行・1,000 行超 68 ファイル） |
| 旧結合テスト・旧フィクスチャ・旧 SKILL 資産・孤立 `.rs` ファイル | `tests/` 配下の全旧結合テスト群（`cli_shigure*.rs` 13 件・`observed_*.rs` 90 件・`archmap_*.rs` / `definition_*.rs` / `law_*.rs` / `object_*.rs` / `configuration*.rs` / 旧 `cli_*.rs` 等 96 件・旧 `tests/common/**` 75 件）、旧 JSON / 旧 `shigure` フィクスチャ、旧 JSON 前提の `skills/archsig-observe/assets/`、および `autotests = false` 下で `lib.rs` / `main.rs` / `tests/integration.rs` から `mod` 到達できない未参照（孤立）`.rs` ファイル |
| 継承層（`archsig-common` / `src/platform/`）の旧残骸 | `crates/common/src/types.rs` の旧原始 `Type::Path` / `Type::Term` / 旧 JSON 型 wire、`crates/common/src/issue.rs` の旧 JSON pointer `Location::Definition`、`src/platform/mod.rs` の `archsig_input::result::Signal` 依存・`read_reuse_result_nofollow`・`split_source_binding` |
| `impact` の `push_fail_closed` 一括押し込め | `push_fail_closed`（旧 `src/commands/impact_graph.rs` 22 箇所） |
| 縦割り 22 欄 `ShigureOutcome` 旧出力形式 | `ShigureOutcome` のバックエンド別 `Option` 縦割り構造体および基本チェックと SHIGURE エンジン別の旧出力形式 |
| `archsig-shigure` の `archsig-input` 依存・未使用依存 | `crates/shigure/Cargo.toml` 内の `archsig-input` 依存行、および全ワークスペース `Cargo.toml` / `Cargo.lock` の未使用クレート依存 |
| デッドコード隠蔽・未実行テスト・禁止語・旧文書記述 | `#[allow(dead_code)]`・`#[allow(unused*)]`（`clippy --all-targets -- -D warnings` での隠蔽禁止）、`#[ignore]` 放置、`todo!()`/`unimplemented!()`、[公開用語集](../tool/archsig_terminology.md) / [語彙ルール](../workflow/vocabulary.md) 禁止語、旧 JSON/旧 `--ask` を案内する README・manual・SKILL 文面 |

---

## 6. 段階的実装計画（垂直スライス・依存順）

実際の Issue / PR の分割・統合粒度は `$prd-loop` 側で到達点とレビュー可能性から判断する（AC と PR 番号の 1 対 1 固定は行わない）。実装は次の依存順（Stage A → B → C）で常に CI グリーンを保ちながら進める。

### Stage A: `archsig-shigure` 純化・`archsig-common` 整理・統一 DSL/IR 基盤の構築（並走準備）
1. **ワークスペース CI 同期と共通基盤整理**: `tools/archsig_v0.6.0/Cargo.toml` の固定 `default-members` を廃止し（または全 `members` 自動対象化）、新クレート追加時から `.github/workflows/tool.yml` の `cargo nextest` で確実にビルド・テストされる状態を確立する。あわせて 50 項目 `limit` キー一覧と既定値を `archsig-common::limits` へ共通配置する（`archsig-lang` と `archsig-shigure` の双方が非循環に参照可能）。
2. **ソルバ核の依存分離とテスト移行**: `VisibilitySupportKind` と `HankelLawKind` を `archsig-shigure::ir` へ内製化し、`crates/shigure/src/solver/` の単体テスト 3 ファイル（`tests_open_repair.rs`, `tests_hankel.rs`, `tests_int_obs.rs`）をテストカバレッジを落とさず `archsig-shigure::ir` 直接構築へ移行する。また `solver/family_eval.rs`（1,004 行）を 1,000 行未満へ分割する（全既存代数・ソルバ単体テスト緑を維持）。
3. **`archsig-lang` 構築**: 共通字句・型システム・全 4 入力 DSL（`archsig.workspace` の 50 項目 `limit` キー検証含む）＋`archsig.lock` のパーサ・静的検査・結論注入検査・Canonical Digest・`archsig fmt`・安全ロック解決（`--relocate` / `--rehash`）を実装する（AC-01, AC-02 基盤）。
4. **`archsig-ir` 構築**: `UnifiedIR`（8 コンポーネント）・精密 `DependencyGraph`・`.archsig/store/` ハンドルストア・`archsig.response/1` 統一出力封筒・`evidence.json`・行番号逆写像を実装する（AC-03 基盤）。

### Stage B: 計算核・SHIGURE 自動変換・TLA+ ハブの垂直スライス構築
各垂直スライスは「統一 DSL 入力 → `UnifiedIR` → バックエンド計算 → 元式再評価検算 → `archsig.response/1`＋`evidence.json`」まで一気通貫させて検証する。
1. **垂直スライス 1（評価核＋`verify` 貫通）**: `archsig-eval`（基本評価・有限修復/`scopes`・`assemble`・`needed`/`observe`・`check-fibers`）および `archsig-compiler` の `verify` 経路（`partial`・`safe_scheme`・`open_repair` 閉不能証明）を構築する（AC-04 基盤）。
2. **垂直スライス 2（`solve` 貫通）**: 整数 SNF・有理半空間・`shigure_solve`/`preservation`・自動診断（`interaction`/`integer_obstruction`/`lift`/`artin`）・`--optimize`（`repair_obs`）・`--future-req`（`multi_lift`）の自動変換を構築する（AC-05 基盤）。
3. **垂直スライス 3（`compose` 貫通）**: `--assemble`・`--merge`（`diagram` / `multi_lift` 3 本+・非可換重なり自動群生成）・`--visibility`・`--internal-replace`・`--migrate`（`named_bridges` / `state_graph` / 自動木分解 `tree_groupoid` / `path` / 多段 `transfer`）・`--compare-reading`（`diagnostics` / `atlas` / `integer_obstruction` 零性反映・調和下界）を構築する（AC-06 基盤）。
4. **垂直スライス 4（`triage` / `plan-obs` / `diff` 貫通）**: `multisource`・`occurrence`・`robustness`/`chevalley`/`observations`/`repair_obs.adaptive`・`hankel_realization`・`revision`（精密 `--impact`＋SNF 再利用）・第 1 段コマンド単位キャッシュ・全 26 種判定不能理由を構築する（AC-07, AC-08, AC-09 基盤）。
5. **垂直スライス 5（`archsig-tla` 双方向ハブ）**: 統一 IR・`operation`・`--on <handle>#<idx>` 起点の `tla export` と `.archmap` 差分還流・7 原始メトリクス対応の `tla ingest` を構築する（AC-10 基盤）。
6. **垂直スライス 6（`archsig-cli` ライブラリと新 E2E テスト群）**: 全 15 コマンド・`-H`/`--human` 単一レンダラ・`.archsig/write.lock` 排他ロック・協調中断・並列決定論性（`--jobs`）をライブラリ `archsig-cli` として構築し、旧 `archsig` バイナリおよび旧 `tests/integration.rs` を壊さずに並走させながら AC-01〜AC-11 の新 E2E・負例 N-1〜N-12・自己モデルテストを全通過させる。

### Stage C: 原子的切替・旧資産完全撤去・文書/SKILL 同期・実測 QA
1. **原子的切替と旧資産・孤立ファイル・デッドコード完全撤去（Atomic Cutover & Cleanup）**: `tools/archsig_v0.6.0/src/main.rs` の入口を `archsig-cli` へ切替え（`src/platform/` は `archsig_common::control::Signal` へ一本化し旧 `archsig_input` 依存・`read_reuse_result_nofollow`・`split_source_binding` を削除）、`archsig-common` から旧 `Type::Path`/`Type::Term`・旧 JSON 型 wire・旧 JSON pointer `Location::Definition` を撤去し、新統一 DSL E2E テスト群を `tests/integration.rs` へ昇格させると **同時に**、旧クレート `crates/input/`・`crates/computation/`（`observed/` 全体）・`crates/shigure/src/convert/`（`lower_*.rs` 21 ファイルおよび `ToShigure*Task` 23 Trait）・`crates/shigure/src/bridge/`・旧 `ShigureOutcome`（22 欄 `Option` をタグ付き `SolverDetail` へ整理）・旧 `impact_graph.rs`・旧 `--ask` / 旧サブコマンド CLI コード・`tests/` 配下の全旧結合テスト群（`cli_shigure*.rs` 13 件・`observed_*.rs` 90 件・その他旧結合テスト 96 件・旧 `tests/common/**` 75 件）・旧 JSON/旧 `shigure` フィクスチャを完全撤去する。あわせて `archsig-shigure` から `archsig-input` 依存および全 `Cargo.toml` / `Cargo.lock` の未使用依存を削除し、`#[allow(dead_code)]` / `#[allow(unused*)]` 0 件・未参照孤立 `.rs` ファイル 0 件・`cargo clippy --workspace --all-targets -- -D warnings` 全通過・Must-Not-Remain 0 件・CI 3 分以内を確定する（AC-13）。
   * **節目実測 QA 1（`$archsig-qa-loop`）**: 切替直後の実バイナリで Mac 実機ベンチマーク（実行時間・最大 RSS）と全 9 ユースケース通し実測を行い、性能退行や使い勝手の穴を早期に洗い出す。
2. **同梱 SKILL・マニュアル・README 全面同期**: `skills/archsig-observe/`（全 9 ケース最小統一 DSL 資産＋`verify-assets.sh`）・`manual/{ja,en}/`・`tools/archsig_v0.6.0/README.md` を更新する（AC-12）。
   * **最終実測 QA 2（`$archsig-qa-loop`）＋最終完了判定（`prd-completion-review` 独立 2 lane）**: 同梱 SKILL からの通し実測・ベンチマーク最終確認・全 AC 一次証拠突合を完了させる。

---

## 7. 対象外（Non-Goals）

1. **`tools/archsig/`（旧 v0.5.x）・`tools/fieldsig/`・`tools/archview/` の変更**: 本 PRD の対象は `tools/archsig_v0.6.0/` に限定する。
2. **`Formal/`（Lean 形式化）・`docs/aat/`・`docs/sft/`・`website/` の変更**: 数学本文・Lean 証明・公開サイト更新は対象外とする。
3. **第 2 段 IR 部分グラフ DAG キャッシュの先回り実装**: [computations.md §4.3](../tool/archsig_v0_6_0_io/computations.md#43-決定論的キャッシュの段階導入境界) に従い、本 PRD では第 1 段（コマンド単位キャッシュ＋SNF 再利用）までを必須とし、部分グラフ単位 DAG キャッシュは代表規模ベンチマーク実測後の別検討とする。
4. **プログラミング言語固有パーサの内蔵および Java/TLC 実行時依存**: 言語固有の解析知識は同梱 SKILL 側に置き、`archsig` バイナリは純粋 Rust 単一バイナリとして完結させる。
5. **CI ワークフローへの無承認恒久追加**: `.github/workflows/tool.yml` への新 job/step 追加は人間の明示承認なしに行わない。

---

## 8. 停止条件（Stop Conditions）

次のいずれかに該当した場合、`$prd-loop` は場当たり的な回避や仕様の勝手な拡張を行わず、一次証拠と論点を整理して停止し人間へ判断を戻す。

1. **一次仕様の未定義境界・矛盾の発見**: 実装中に `docs/tool/archsig_v0_6_0_io/` または `docs/tool/archsig_tla_bridge.md` の未定義境界や数学的矛盾が顕在化した場合（先に恒久仕様書を改訂・合意してから実装を再開する）。
2. **既存数学ソルバ核の理論的欠陥**: 継承対象の `archsig-shigure` 代数・ソルバ核で反証不能な数学的誤りが見つかり、設計判断や理論本文との照合が必要になった場合。
3. **性能・CI 上限の超過**: 代表規模ベンチマークで旧版比の著しい性能・メモリ退行が生じた場合、または `.github/workflows/tool.yml` の `archsig-v060` 経路が 3 分以内に収まらない場合（CI 構成変更には人間の承認を要する）。
4. **外部公開判断の要否**: `tools/archsig_v0.6.0/README.md` のリリース差し止め注記の解除、または GitHub release / tag 公開の判断に到達した場合。
5. **レビュー差し戻しの反復上限**: 同一論点で独立レビュー（`tool-review` / `prd-completion-review`）から 3 ラウンドを超えて差し戻された場合。
