# ArchSig v0.6.x（現行 v0.6.1）I/O 仕様（Unified DSL / AI-Native Edition）

この仕様は、ArchSig v0.6.x 系列（現行 v0.6.1、プロトコル意味論識別子 `archsig/0.6.0` 非破壊維持）のすべての入出力・DSL・統一中間表現（IR）・SHIGURE 向け自動変換・CLI・出力仕様を定める一次仕様（Source of Truth）である。
製品像と設計原則は [製品コンセプト](../archsig_v0_6_0_concept.md)、三層分離の根拠と責務範囲は [Tooling 編集ガイドライン](../guideline.md#責務範囲3つの基本入力)、外向け語彙は [公開用語集](../archsig_terminology.md) に従う。

---

## 1. 設計の 5 原則（不変条件）

1. **入力から JSON を全廃し、厳格な単一系統 DSL へ統一する**
   * 人間および AI エージェントが記述・保守する入力（ワークスペース・Schema・Law・ArchMap）は、すべて **同一の字句規則・同一の型システム・同一の正規フォーマッタ（`archsig fmt`）** に従う専用 DSL で記述する。
   * 自由度の高い汎用データ書式（JSON / YAML / TOML 等）を入力として受理しない。正規表現法は 1 通り（One Canonical Form）に固定する。
   * 機械処理用の出力（stdout、保存済み証拠ファイル、TLA+ 出力対応表）のみ、決定論的な正規 JSON（`archsig.response/1` 等）を用いる。
2. **暗号学的ハッシュ・バイト位置の手計算を全廃する（`archsig.lock` モデル）**
   * 作者（人間／AI）が記述する `.atoms` / `.law` / `.archmap` には、**SHA-256 ダイジェストも UTF-8 バイトオフセットも一切書かない**。
   * ソース参照は `@ "path/to/file.rs:42-58"` のような 1-based 行範囲アンカーで記述する。
   * 語彙の canonical digest、実ファイルの SHA-256、解決済み UTF-8 バイト範囲と抜粋ハッシュは、CLI が安全に管理する **`archsig.lock`** に隔離して固定する（既存アンカーの陳腐化を無断上書きせず、`lock --relocate` と `lock --rehash` を分離する）。
3. **単一の統一アーキテクチャ IR と SHIGURE 向け自動変換（2 重エンジン・28 種専用 DSL の全廃）**
   * 基本チェックと SHIGURE 代数ソルバの二重 I/O を廃止する。Law は **7 つのアーキテクチャ語彙プリミティブ**（`view` / `expose` / `invariant` / `operation` / `change` / `correspondence` / `migration`）だけで記述し、行列・鎖複体・Čech コサイクル・群表・木分解バッグなどの数学内部表現を外部入力として受け取らない。
   * 3 つの基本入力から単一の **統一アーキテクチャ IR** を構成し、コンパイラ層が問題の型・係数域・ガード有無・変更本数に応じて最適な内部計算バックエンド（有限列挙・SNF・Gröbner・syzygy・Artin・Chevalley・Hankel・離散 Hodge・TLA+ 等）を自動選択・検証する。
4. **AI ネイティブなワークフローと型付きハンドル連鎖**
   * CLI は AI エージェント（同梱 SKILL）による自律運用を第一級前提として設計する。
   * 観測追記は `archsig record`（排他ロック・即時型検査付き）で安全に実行でき、すべての計算コマンドは同一の **統一出力封筒（`archsig.response/1`）** で `verdict`・次段へ渡せる型付き `handle`・行番号解決済み `findings[]`・機械可読な `next_actions[]`・`proof_scope` を返す。
5. **三層分離と判定不能（`undetermined`）規律の型レベル強制**
   * **Schema（語彙と型）**・**Observation（事実・未確認候補・解釈分岐・操作トレース）**・**Law（ルール・公開境界・操作・許容変更・対応・移行）** の 3 層を文法レベルで分離し、結論注入（判定語・違反フラグ・障害行列の入力）を構文・型検査で拒否する。
   * 未観測値を零や偽で補完しない。適用条件外・未観測・空ファイバー・計算上限超過は近似せず、理由コードと次アクション付きの `undetermined`（exit `2`）を正常出力として返す。

---

## 2. 全体アーキテクチャ（4 層構成）

```text
[Layer 1: 3つの基本入力（厳格 DSL のみ。SHA-256 / byte span / 数学行列を一切含まない）]
  archsig.workspace  : ワークスペース構成・入力ファイル・既定スナップショット・既定上限
  schemas/*.atoms    : Schema（共通語彙・型・意味・所有・アラインメント）
  laws/*.law         : Law（view / expose / invariant / operation / change / correspondence / migration）
  maps/*.archmap     : Observation（事実・競合候補・別名候補・解釈分岐・操作トレース・差分 Snapshot）
  archsig.lock       : [自動管理] 語彙 digest・ファイル SHA-256・UTF-8 byte span の固定記録

            │  Parser / Type Checker / Lock Resolver
            ▼

[Layer 2: 統一アーキテクチャ IR & SHIGURE 向け自動変換コンパイラ]
  Unified IR         : 対象・操作・公開境界・不変条件・変更仕様・対応・移行・候補族・依存グラフ・Provenance
  Problem Compiler   : IR から各数学問題へ自動変換＋適用条件の自動検証＋計算結果のソース逆写像

            │  Backend Dispatch（ユーザー／AI は内部バックエンド名を選ばない）
            ▼

[Layer 3: 内部計算バックエンド（SHIGURE 代数核・有限評価核・TLA+ ハブ）]
  ・有限関係・三値論理（強 Kleene）・極小不整合集合（MUS）
  ・厳密線形（Q/Fp RREF）・整数 SNF・素数冪障害（CRT）・離散 Hodge–Laplacian 調和下界
  ・多変数多項式・Gröbner 基底・Rabinowitsch・syzygy・Artin 商・Chevalley 構成可能像・安全状態スキーム
  ・依存グラフ・経路探索・状態グラフ最短路・自動木分解 DP・Hankel 最小線形実現・文脈同値細分
  ・外部ハブ: TLA+（TLC）仕様導出（export）と反例トレース還流（ingest）

            │  Uniform Envelope Renderer（共通行番号解決・キャッシュ・監査証跡分離）
            ▼

[Layer 4: AI ネイティブ CLI & 統一出力封筒（archsig.response/1）]
  準備・保守 : init / fmt / lock / record / status
  計算・検証 : verify / solve / compose / triage / plan-obs / diff
  照会・連携 : show / explain / tla (export / ingest)
  情報表示   : version / help
```

---

## 3. ワークスペース構成とファイル種別

| ファイル / 拡張子 | 役割 | 記述者 | 含めてよいもの | 含めてはならないもの |
| --- | --- | --- | --- | --- |
| `archsig.workspace` | ワークスペース定義 | 人間 / AI（`init` 生成可） | リポジトリ root、入力パス、既定スナップショット、既定計算上限 | 観測値、SHA-256、計算結果 |
| `*.atoms` | Schema（Atom 定義） | 人間 / AI | 語彙、型、意味説明、所有関係、型アラインメント | 観測値、ルール判定、digest 手書き |
| `*.law` | Law（設計ルール） | 人間 / AI | `view` / `expose` / `invariant` / `operation` / `change` / `correspondence` / `migration` | 特定 snapshot 実測値、結論注入、行列・鎖複体などのソルバ内部表現 |
| `*.archmap` | Observation（観測データ） | AI（`record` 推奨）/ 人間 | 由来付き原始事実、競合候補、別名候補、解釈分岐、操作トレース、行範囲アンカー | 判定語、違反フラグ、確認コスト、cover、SHA-256、byte offset |
| `archsig.lock` | 再現性・鮮度ロック | **ArchSig CLI 自動生成のみ** | 語彙 canonical digest、実ファイル SHA-256、解決済み UTF-8 byte span と抜粋ハッシュ | 手編集 |
| `.archsig/` | 実行ストア（`.gitignore` 推奨） | **ArchSig CLI 自動管理** | 型付き結果ハンドル（`h_...`）、監査証跡 `evidence.json`、キャッシュ、排他ロック | 一次入力 |

---

## 4. 仕様文書の構成

| 文書 | 規定する内容 |
| --- | --- |
| [Schema DSL 仕様](definitions.md) | 共通字句規則、厳密型システム、`.atoms` 文法（EBNF）、所有・矢印・データ型・アラインメント、静的検査と `archsig fmt` 規約 |
| [Observation DSL・Workspace・Lock 仕様](inputs.md) | `archsig.workspace`、`.archmap` 文法（EBNF）、由来 3 分離、欠測／不在／競合候補／別名候補／解釈分岐／操作トレース、`archsig.lock` 安全管理と鮮度検証 |
| [統一 Law DSL 仕様](law.md) | `.law` 文法（EBNF）、7 つの直交プリミティブ、純粋式・パターン・組み込み演算・型規則・結論注入禁止、旧 28 種 SHIGURE 専用 DSL 廃止の整理 |
| [統一 IR・SHIGURE 向け自動変換・計算範囲](computations.md) | 統一アーキテクチャ IR、全 38 内部バックエンドへの SHIGURE 向け自動変換規則、適用条件検査、判定不能（`undetermined`）規律、50 項目 SHIGURE 計算上限、段階的キャッシュ再利用 |
| [AI ネイティブ CLI・実行仕様](execution.md) | 全 16 コマンド（準備・保守 5・計算 6・照会/連携 3・情報 2）の厳密な構文・フラグ、ハンドル連鎖、終了コード規約、協調中断、並列実行、`tla` 双方向ハブ連携 |
| [統一出力封筒と監査証跡](results.md) | `archsig.response/1` スキーマ、型付きハンドル、`findings[]`（自動行番号解決）、`next_actions[]`、`proof_scope`、`evidence.json`、`--human` 表示形式 |
| [代表 9 ユースケース適合基準と負例](validation.md) | 代表 9 ケースすべての E2E 適合シナリオ、負例（結論注入・欠測・ガード分岐・非線形・鮮度ずれ・上限超過・空ファイバー）の必須挙動 |

---

## 5. 実践ユースケースの貫通保証

本仕様は [実践利用ケース集](../../../tools/archsig/manual/ja/05-use-cases.md)（全 11 シナリオ）を包含する以下の代表 9 ユースケースを、専用バイパスや裏口フォーマットなしで単一の I/O 上で完結させる。

| # | ユースケース | 使用する入力要素 | 使用コマンド |
| --- | --- | --- | --- |
| 1 | 仕様・コーディング規約チェック | `.atoms` + `invariant` + `.archmap` | `record` → `verify` |
| 2 | コード全体を読まない段階検知・部分評価・全語安全・閉部分不能証明 | 欠測付き `.archmap` + `invariant` + `operation` + 複数 `expose` + `change` | `verify` ↔ `plan-obs` → `record` |
| 3 | 仕様変更前の修復案探索・最小範囲・パレート・将来要求耐性 | `change` + `invariant` + `operation` | `solve` → `verify --on <handle>` |
| 4 | 継続改修の鮮度確認・影響絞り込み・再検証・境界固定内部置換 | `archsig.lock` + 差分 `snapshot` + `expose` + 置換前後 Law | `status` / `lock --relocate` → `diff` / `compose --internal-replace` |
| 5 | 静的解析＋LLM＋仕様書の競合トリアージ | `candidate` + `Origin.kind` + Law `observe_cost` | `record --candidate` → `triage` → `diff` |
| 6 | 分担統合・複数 PR（2本/3本+）合流・最小公開補完・段階移行 | `correspondence` + 複数 `expose` + `change` + `migration` | `compose`（`--assemble` / `--merge` / `--visibility` / `--migrate`） |
| 7 | 多言語・マイクロサービス横断整合・別名解析 | 共通 `.atoms` + 言語横断 `.archmap`（`candidate alias`）+ `correspondence` | `verify` / `triage --aliases` / `compose` |
| 8 | 並行処理・デッドロックの TLA+（TLC）双方向連携 | `operation` + `invariant` + `.archmap` | `tla export` → TLC → `tla ingest` → `verify` |
| 9 | 曖昧レガシーの最小確認箇所・最小線形実現復元・整数障害判定 | `interpretation` / `trace` + `Z` 型 `change` | `plan-obs` / `solve` |
