# ArchSig v0.6.0

## リリース状況

度重なる実行時の審査の誤判定により、作業の進行が難しいため、ArchSig v0.6.0のリリースは差し止めする。

共通のスキーマ（Atom 定義）を参照する設計ルール（Law）と観測データ（ArchMap）から、ルール整合性の検証・修復案の探索・影響範囲分析・複数情報源の競合トリアージを計算する CLI ツールです。代数・制約ソルバエンジン **SHIGURE** を内蔵し、結果から型・根拠・ソースコードの元位置を確認できます。

## ビルド

リポジトリルートで実行します。Rust 2024 edition 対応のツールチェーンを使用してください。

```bash
cargo build --manifest-path tools/archsig_v0.6.0/Cargo.toml --release
export PATH="$PWD/tools/archsig_v0.6.0/target/release:$PATH"
archsig version
```

（開発ビルドは `--release` なしで `target/debug` に出力されます）

## 開発時のクレート・モジュール構成

Cargo workspaceは次の順に依存します。下位から上位への依存はありません。

| package | 担当 | entry point |
| --- | --- | --- |
| `archsig-common` | 型・名前・JSON（ネスト深度 `256` 上限）・読込上限（既定 `64 MiB`）・canonical 表現・診断（スニペット/類似候補/`PanicInfo`）・中断制御（`Control`/`SharedControl`/timeout） | `crates/common/src/lib.rs` |
| `archsig-input` | スキーマ（Atom 定義）・設計ルール（Law）・観測データ（ArchMap、複数情報源の競合候補 `candidates`・複数エラー一括収集）・`archsig.project/1` マニフェスト検査、入力と結果の共通表示 | `crates/input/src/lib.rs` |
| `archsig-computation` | 基本のモデル構築・値評価・ルール検査・修復探索（`observed`）と owner 補完 | `crates/computation/src/lib.rs` |
| `archsig-shigure` | SHIGURE エンジンの中間表現・50 項目の計算上限（`BigInt`/項数・適応的状態数・パレート範囲数・移行頂点/状態/木分解 bag 組数・可視性補完候補/有限表行数・安全状態スキーム安定語長/生成元数・Fitting 小行列式組合せ数/非可換自己同型群探索ステップ数・閉被覆セル/スコープ数・有限ハンケル語数/行列次元・整数複体次元/素因数分解ステップ数ガード含む）・多項式/構成可能集合/syzygy/Artin 商/有限加群コホモロジー/同値性解析/欠測部分評価/SNF/競合トリアージ/可視性補完/適応的決定木/凍結保存則/整数十分性/上書きパレート/段階移行幅・状態遷移・比較 groupoid・全域多項式操作の最大安全状態集合・三重持ち上げ障害/非可換重なり整合/将来要求耐性・閉被覆内部置換/外部非依存修復不能・有限入出力表最小線形実現復元・整数障害の有限素数冪判定/零性反映/調和レギュレータ計算コア・各ソルバ・協調中断・通常ルールからの自動変換（`bridge/`） | `crates/shigure/src/lib.rs` |
| `archsig` | OS 依存分離（`src/platform/`）・統一 CLI（`src/cli/`）・サブコマンド（`src/commands/`: `digest` / `inspect` / `evidence --all` / `impact` / `tla`）・基本チェックと SHIGURE エンジンの統合ランナー（`src/run/unified.rs`, `shigure/parallel.rs`, `shigure/concise.rs`, `reobserve_shigure.rs`）・終了コード制御（`src/main.rs`） | `src/lib.rs`、`src/main.rs` |

下位4 packageのmanifestとソースはそれぞれ`crates/<名前>/`に置きます。
依存の向きは `archsig-common` → `archsig-input` → `archsig-computation` / `archsig-shigure` → `archsig` であり、
`archsig-shigure` は `crates/computation/src/observed/` へ依存しません。
各モジュールは担当crateで一度だけコンパイルします。統合テストも
`archsig_input::archmap`、`archsig_computation::observed`、`archsig_shigure::solver` など所有crateを直接参照し、
CLI packageから下位モジュールを再公開しません。
検査済み入力は共有参照のgetterで読み取り、上位crateから構築・更新できません。

workspaceの`default-members`は5 packageすべてです。既存のmanifest指定の
`cargo test`とCIのnextest partitionで、各crateのunit testとCLIの統合テストを実行します。
`-p archsig`だけでは下位crateのunit testを実行しません。
`cargo test --doc --workspace --manifest-path tools/archsig_v0.6.0/Cargo.toml`で
入力の不変性を含むdoctestを検査できます。

`test-support` featureはdev-dependencyだけから有効にし、停止しない制御と既存の
最終検算失敗の注入をcrate間テストへ提供します。通常のbuildでは無効です。
ビルド速度の改善はこの分割の目的ではありません。

## 実行

`archsig --help`と`archsig help run`で引数と例を確認できます。

`run` では、値を読む問いと要求を確かめる問いをまとめて渡せます。

```bash
archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/counter.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/counter.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/counter.archmap.json \
  --ask 'n=evaluate(CountCheck.amount,s=@v/s)' \
  --ask 'ok=check(CountCheck.nonnegative,s=@v/s)' \
  --ask 'audit=check(CountAudit.bounded,s=@v/s)'
```

## 結果を読む

標準出力に一行のJSON summaryを返します。`answers`から値・状態・反例・未決理由を読めます。
次の表示例は`jq`を使用します。上のコマンドに`| jq '.answers[] | {id, status, outputs}'`を付けて確認できます。

全量の値と入力を保存する場合は、上のコマンドへ`--out result-counter`を追加します。
標準出力の回答と警告は同じまま、`result`欄に保存先が加わります。
保存先には既存ディレクトリの下の未使用パスを指定します。
`result-counter/result.json`の`answers`から、型付きの値を持つ`nodes`を参照できます。

検査だけなら次を繰り返し実行できます。保存する場合だけ`--out`を加えます。

```bash
archsig check --atom-definition tools/archsig_v0.6.0/tests/fixtures/counter.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/counter.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/counter.archmap.json
```

上の `run` の例は3件とも `established`、値は2、終了コードは0です。
要求が成り立たない回答は `refuted`、入力から決まらない回答は `undetermined` と理由を返します。
実行失敗は標準エラー出力の機械可読JSONと終了コードで確認できます。
終了コードと中断時の扱いは実行仕様を参照してください。

### SHIGURE エンジンの実行例

SHIGURE エンジンを使う宣言を含む入力では、修正パラメータの求解・全域多項式操作に対する全語不変な最大安全状態集合と安定語長の導出・複数変更の統合・3 本以上の並行変更の三重持ち上げ障害と将来要求耐性診断・非可換重なり貼り合わせ補正・閉被覆からの外部非依存修復不能証拠と境界固定の安全な内部置換検証・有限入出力表からの最小線形実現復元と有界長同型比較・整数複体の有限素数冪修復判定と比較写像の零性反映/離散 Laplacian 調和レギュレータ検証・最小公開インターフェース補完・段階移行（同時変更幅・一時接続資源・費用最適化を含む）・頑健性・同値性解析・欠測を含む部分評価・変更前後の差分再利用・複数情報源の競合トリアージ・適応的観測決定木とパレート最適化など、25 種別の問いを実行できます（目的別の一覧は [ArchSig 公開用語集](../../docs/tool/archsig_terminology.md) を参照）。

#### 修正パラメータの求解（`shigure_solve`）

```bash
archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-ledger/ledger.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-ledger/ledger.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-ledger/ledger.archmap.json \
  --ask 'p6c=shigure_solve(LedgerMigration.P6cEditableBusy)' \
  --ask 'p6d=shigure_solve(LedgerMigration.P6dFixedOldBusy)'
```

1 つ目の問いは解が存在し（`established`、パラメータ `rho = 1` と更新後の操作・ルールを復元してモデル上で検算一致）、2 つ目の問いは制約を満たす解が存在しないこと（`refuted`、解なしの検算証拠付き）を返すため、反証ありとして終了コード 1 になります。

#### 複数変更の統合・段階移行・状態移行（`shigure_diagram` / `shigure_path` / `shigure_transfer`）

```bash
archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase2/phase2.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase2/diagrams.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase2/phase2.archmap.json \
  --ask 'sq=shigure_diagram(DiagSuite.ForkSquareStateMap)'

archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase2/phase2.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase2/paths.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase2/phase2.archmap.json \
  --ask 'p51=shigure_path(PathSuite.LedgerP51Paths)' \
  --ask 'p52=shigure_path(PathSuite.LedgerP52ProtocolPaths)'

archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase2/phase2.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase2/transfers.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase2/phase2.archmap.json \
  --ask 'g3=shigure_transfer(TransferSuite.G3ThreeStepChain)' \
  --ask 'p53=shigure_transfer(TransferSuite.P53BusyRefuted)'
```

- 1 つ目のコマンド: 分岐した 2 つの変更を合流させる統合パラメータ（`k = "1"`）を復元します（`established`, 終了コード 0）。
- 2 つ目のコマンド: 固定プロトコル間・拡大プロトコル間の有効な段階移行経路を探索します（両件 `established`, 終了コード 0）。
- 3 つ目のコマンド: 3 段の状態移行合成（`domain_relation = "full_isomorphic"`, `established`）と、移行不能な状態遷移の反証（`refuted`, 終了コード 1）を返します。

#### 複数解釈下の頑健性・領域分類・最小追加観測・判定不能理由

```bash
archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase3/phase3.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase3/robustness.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase3/phase3.archmap.json \
  --ask 'ex=shigure_robustness(RobustnessSuite.ExistentialRob)' \
  --ask 'prov=shigure_robustness(RobustnessSuite.ProvenanceRob, snapshot=snap1)'

archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase3/phase3.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase3/chevalley.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase3/phase3.archmap.json \
  --ask 'four=shigure_chevalley(ChevalleySuite.FourRegionsChev)' \
  --ask 'w5=shigure_chevalley(ChevalleySuite.W5Chev)' \
  --ask 'w6=shigure_chevalley(ChevalleySuite.W6Chev)'

archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase3/phase3.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase3/observations.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase3/phase3.archmap.json \
  --ask 'w4=shigure_observations(ObsSuite.W4Obs)' \
  --ask 'nd=shigure_observations(ObsSuite.NoDiffObs)'

archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase3/phase3.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase3/silence.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase3/phase3.archmap.json \
  --ask 'miss=shigure_robustness(SilenceSuite.MissingObsRob, snapshot=snap_missing)' \
  --ask 'nl=shigure_robustness(SilenceSuite.NonlinearRob, snapshot=snap1)'
```

- 1 つ目のコマンド: 複数の解釈候補にまたがる頑健性チェックと解の復元を実行します（両件 `established`, 終了コード 0）。
- 2 つ目のコマンド: 解が存在するパラメータ領域を 4 区分（全成立・全不成立・混在・空）へ分類し、有理点の探索や係数環に対する安定性を検証します（全件 `established`, 終了コード 0）。
- 3 つ目のコマンド: 結論を確定するために追加確認が必要な最小の観測項目セット（`["e1"]` と `["e2", "e3"]`）と費用順位を計算します（両件 `established`, 終了コード 0）。
- 4 つ目のコマンド: 未観測項目への依存（`unobserved_dependency`）や適用範囲外の非線形問題（`nonlinear_point_existence_out_of_scope`）を、理由付きの判定不能（`undetermined`、`status = "partial"`, 終了コード 2）として返します。

#### 同値性解析・欠測を含む部分評価・変更前後の差分再利用・複数情報源の競合トリアージ

```bash
archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/phase5.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/occurrence.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/phase5.archmap.json \
  --ask 'quot=shigure_occurrence(OccAC3.Prop17_8Quotient)' \
  --ask 'attr=shigure_occurrence(OccAC3.Ex17_12AttrOk)'

archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/phase5.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/partial.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/phase5.archmap.json \
  --ask 'kl=shigure_partial(PartAC4.KleeneStrictLet, snapshot=snap1)' \
  --ask 'mus=shigure_partial(PartAC4.Ex18_2Mus)'

archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/phase5.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/revision.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/phase5.archmap.json \
  --ask 'cone=shigure_revision(RevAC5.Ex19_5ConeSpan, snapshot=snap1)' \
  --ask 'snf=shigure_revision(RevAC5.Thm19_7SnfZ2Ok)'

archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/phase5.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/multisource.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/phase5.archmap.json \
  --ask 'supp=shigure_multisource(MultiAC6.Ex19_13MinimalSupports)' \
  --ask 'conf=shigure_multisource(MultiAC6.Thm19_9ThreeWayConflict)'

archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/phase5.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/silence.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase5/phase5.archmap.json \
  --ask 'unobs=shigure_occurrence(SilenceAC7.OccUnobs, snapshot=snap_missing)' \
  --ask 'unsup=shigure_partial(SilenceAC7.PartUnsup)' \
  --ask 'force=shigure_revision(SilenceAC7.RevForceReuse)'
```

- 1 つ目のコマンド: 使用文脈に応じた同値性分類と補助属性の最小分離数を計算します（両件 `established`, 終了コード 0）。
- 2 つ目のコマンド: 未観測値を含む三値論理評価と、矛盾を引き起こす極小不整合部分集合（MUS）の抽出を実行します（`mus` が `refuted` のため終了コード 1）。
- 3 つ目のコマンド: 変更時の影響範囲の算出と、作用素不変な更新に対する Smith normal form（SNF）計算結果の再利用復元を確認します（両件 `established`, 終了コード 0）。
- 4 つ目のコマンド: 複数情報源の競合候補から最小費用の根拠セットと 3 源高次矛盾を検出します（`conf` が `refuted` のため終了コード 1）。
- 5 つ目のコマンド: 未観測依存（`unobserved_dependency`）・非対応の候補空間クラス（`unsupported_completion_class`）・作用素変更時の再利用拒否（`operator_revision_reuse_rejected`）を理由付き `undetermined`（`status = "partial"`, 終了コード 2）として返します。

#### 高度な代数・幾何解析（詳細機能: `shigure_lift` / `shigure_artin` / `shigure_diagnostics` / `shigure_atlas`）

高次の変形障害・次数打ち切り判定・診断層の層別・有限グラフ細分化などの高度な数学的解析も CLI から実行できます。

```bash
archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/phase4.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/lift.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/phase4.archmap.json \
  --ask 'h1=shigure_lift(LiftAC3.H1Full, snapshot=snap1)' \
  --ask 'h2=shigure_lift(LiftAC3.H2RedundantQ)' \
  --ask 'h10=shigure_lift(LiftAC3.H10FinishSnap)'

archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/phase4.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/artin.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/phase4.archmap.json \
  --ask 'h4=shigure_artin(ArtinAC4.H4Artin, snapshot=snap1)' \
  --ask 'h5=shigure_artin(ArtinAC4.H5Chain3)' \
  --ask 'h6=shigure_artin(ArtinAC4.H6BaseChangeF2)'

archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/phase4.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/diagnostics.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/phase4.archmap.json \
  --ask 'w1=shigure_diagnostics(DiagnosticsAC5.W1NonFlatF2)' \
  --ask 'w2=shigure_diagnostics(DiagnosticsAC5.W2SheafQ)' \
  --ask 'd1=shigure_diagnostics(DiagnosticsAC5.D1DimRealization)'

archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/phase4.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/atlas.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/phase4.archmap.json \
  --ask 'solv=shigure_atlas(AtlasAC6.H8TriangleSolvable, snapshot=snap1)' \
  --ask 'w3=shigure_atlas(AtlasAC6.W3Refinement8Pt)'

archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/phase4.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/silence.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-phase4/phase4.archmap.json \
  --ask 'unobs=shigure_lift(SilenceAC7.LiftUnobserved, snapshot=snap_missing)' \
  --ask 'm2=shigure_lift(SilenceAC7.LiftNotSquareZero)' \
  --ask 'h7=shigure_artin(SilenceAC7.ArtinH7Infinite)'
```

1 つ目は syzygy による 1 次リフト修復と冗長生成族の障害比較（終了コード 1）、2 つ目は Artin 試験の初回障害次数と係数環変更（$\mathbb{Z}\to\mathbb{F}_2$）の比較（終了コード 1）、3 つ目は診断複体の係数比較・層別・Mayer–Vietoris 合流・次元実現（全件 `established`, 終了コード 0）、4 つ目は有限グラフ上の可解修復と 8 点細分化における修復同型・反例比較（終了コード 1）、5 つ目は適用条件外（`unobserved_dependency` / `square_zero_condition_violated` / `non_noetherian_infinite_presentation`）に対する理由付き `undetermined`（終了コード 2）を返します。

## 仕様

- [ArchSig 公開用語集](../../docs/tool/archsig_terminology.md): 外向け標準語彙、最小核概念 6 語、独自造語・研究内部記号の言い換え表。
- [I/O 仕様](../../docs/tool/archsig_v0_6_0_io/README.md): Atom 定義・Law・ArchMap と問いの全体像。
- [実行仕様](../../docs/tool/archsig_v0_6_0_io/execution.md): コマンド、問い、出力と終了コード。
- [型付き結果](../../docs/tool/archsig_v0_6_0_io/results.md): 回答、値、根拠と入力の元位置。
- [TLA+（TLC）双方向連携仕様](../../docs/tool/archsig_tla_bridge.md): `archsig tla export` / `archsig tla ingest` による状態・操作・保存ルールの TLA+ 導出と TLC 結果・反例トレースの ArchMap 還流規約。

## 観測の補助と同梱 SKILL

同梱の `skills/archsig-observe/`（入口 `SKILL.md`・`agents/openai.yaml`・参照文書 `references/` 7 文書・検証スクリプト `scripts/verify-assets.sh`・最小資産 `assets/`）は、全 CLI コマンドと全 44 問い（ルール検査・修復案探索・影響範囲分析・競合トリアージ・SHIGURE 高度解析）および後段 TLA+ 連携（`tla export` / `tla ingest`）を単一 Rust 実行ファイルのみで駆動します。既存の静的解析ツールが使える環境では言語非依存の取り込み方針（`references/static-analysis-intake.md`）に従って機械確定できる事実を `Origin.kind = "static_analysis"` で取り込み、LLM 読解や仕様との食い違いを `Snapshot.candidates` と `shigure_multisource` でトリアージできます。並行性・状態遷移のモデル検査が必要な場合は `references/tla-bridge.md` に沿って TLA+（TLC）へ仕様を導出し、結果・反例トレースを根拠付きで ArchMap へ還流できます。静的解析ツールや TLA+ が未導入の環境でも単体＋LLM 読解のみで完結します。利用時に Python を要求しません。

```sh
archsig evidence --archmap observation.json --atom snapshot/atom --source code=source.rs
archsig law-fibers --table table.json
sh tools/archsig_v0.6.0/skills/archsig-observe/scripts/verify-assets.sh tools/archsig_v0.6.0/target/release/archsig /tmp/archsig-verify
```

`evidence` は既存参照を辿り、ローカルファイルの SHA-256・UTF-8 byte span と抜粋を照合します。
`law-fibers` は完全列挙した有限対応表について「同じ観測値ならルール判定も一致するか」を検査します。
両者の入力と出力、読解側の前提は [観測補助の実行仕様](../../docs/tool/archsig_v0_6_0_io/execution.md#8-観測補助) に従います。
結果は標準出力 JSON、エラーは標準エラー出力 JSON です。保存先の指定は不要です。

## 運用・発見性・制御コマンド

- **`digest` / `inspect` / `inspect --result`**:
  `archsig digest --atom-definition D ...` は一時 Law 不要でスキーマの manifest と SHA-256 digest を返します。
  `archsig inspect --atom-definition D [--law L] [--archmap A]` は宣言・snapshot・subject・未観測スロットを一覧し、
  `archsig inspect --result DIR [--answer ID] [--evidence]` は保存済み `result.json`（基本チェックの `nodes` 参照解決を含む）から指定回答を抽出します。
- **入力省力化と出力詳細制御**:
  `--flag=value`、`--ask-file PATH`（`-` で stdin 読込）、明示マニフェスト `--project PATH`（`archsig.project/1`）、
  `--format json|pretty|human`、`--detail concise|full`（SHIGURE stdout は既定 `concise`、監査全量は `--detail full` または `--out` の `result.json`）、
  `--create-parents` / `--overwrite` / `--no-fsync`、`--verbose` / `--progress` に対応します。
- **リポジトリ一括鮮度検証・影響範囲分析・競合トリアージ**:
  `archsig evidence --root REPO_DIR --all` で出典と `observed` Atom を一括鮮度検証し、`archsig impact --root REPO_DIR ...` で古くなった観測からの影響範囲（`invalidation_cone`）を分類します。
  ArchMap の `Snapshot.candidates` に記録した複数情報源の競合候補は、`shigure_multisource` と `run --root REPO_DIR` で 1-based 行範囲付きの確認優先度付け（トリアージ）へ直結できます。
- **混在実行・複数 subject・通常ルールからの自動変換**:
  同じ `archsig run` で基本チェック・修復の問い、SHIGURE エンジンの問い、`needed($id)` を混在実行でき、`@snapshot/subject.field` / `bind.<Name>=@Snapshot/Subject`・通常ルールセット（`reading`）からの SHIGURE 向け自動変換・`reobserve` での変更後再検証を利用できます。
- **協調中断・並列実行・リソース上限**:
  `--timeout DURATION`（超過時 exit `124`、`details.reason: "timeout"`）、`--jobs N`（SHIGURE 独立計算と `evidence --all` の決定論的並列化）、
  `--max-file-bytes N`（既定 64 MiB）、`--shigure-limit KEY=N`（50 項目の SHIGURE 計算上限）を指定できます。

## 代表規模ベンチマーク（実測条件と結果）

- **測定環境・条件**: Apple Silicon Mac 上で `cargo build --manifest-path tools/archsig_v0.6.0/Cargo.toml --release`（`opt-level = 3`, `lto = "thin"`, `codegen-units = 1`）を `/usr/bin/time -l` で各 3 回計測（対照ベースライン `e5f6257e6` と最適化後 `47586144d` の比較、および統合監査時点 `8f3bfe5a6` での追試確認）。出力は全ケースで `--jobs 1`・`--detail full` と SHA-256 一致を確認しています。

| ベンチマーク | 条件・比較 | 実測結果 |
| --- | --- | --- |
| 基本チェック 301 subjects（302 subjects / 3,311 atoms、`check(B.Rule)` 非束縛 `run`） | `e5f6257e6` vs `47586144d`（`--release`, 3 回平均） | `32.35s → 6.23s`（**5.19x 高速化**、stdout SHA-256 一致；`8f3bfe5a6` 追試中央値 `6.18s` / 最大 RSS `~190 MiB`） |
| 基本チェック 301 subjects（`check(B.Rule,s=@s/sub_0)` 束縛 `run`） | `e5f6257e6` vs `47586144d`（`--release`, 3 回平均） | `0.02s → 0.02s`（退行なし） |
| SHIGURE `lift` 120 問（stdout `--detail concise` 既定化・RSS） | `--detail full`（`e5f6257e6`）vs 既定 `concise`（`47586144d`） | stdout `253,167 B → 145,927 B`（**-42.4%**）、最大 RSS `14.33 MB → 11.81 MB`（**-17.6%**） |
| SHIGURE `chevalley` 180 問（`--jobs` 並列化） | `--jobs 1` vs `--jobs 4`（`47586144d`） | `0.14s → 0.06s`（**2.33x 高速化**、stdout SHA-256 一致） |
| `evidence --root --all` 200 ファイル × 512 KiB（約 100 MiB） | `--jobs 1` vs `--jobs 4`（`47586144d`） | `0.32s → 0.08s`（**4.00x 高速化**、stdout SHA-256 一致） |
| SHIGURE `safe_scheme` 4 題材（$\mathbb{Q}$ 多変数非可換・$\mathbb{Z}$ 非被約 `x^2=0`＋双対数・$\mathbb{Z}$ 非単項・$\mathbb{F}_7$ 3 変数多項式） | Apple Silicon Mac `--release --detail full` `/usr/bin/time -l` | `0.00s–0.01s real`、最大 RSS `7.16–7.48 MiB`（`7,503,872–7,847,936 B`） |
| SHIGURE `multi_lift` 3 題材（$\mathbb{Q}$ 3 重障害 $x_1 x_2 x_3 - y^2 = 0$・将来要求 $xy - t = 0$ 滑らか/特異点比較・$S_3$ 4 パッチ非可換重なり） | Apple Silicon Mac `--release --detail full` `/usr/bin/time -l` | `0.00s–0.02s real`、最大 RSS `6.97–7.64 MiB`（`7,307,264–8,011,776 B`） |
| SHIGURE `open_repair` 3 題材（$\mathbb{Q}$ 閉被覆外部非依存修復不能＋周囲引き戻し・$\mathbb{F}_3$ 3 スコープ内部置換・細分化＋厳密同型対照） | Apple Silicon Mac `--release --detail full` `/usr/bin/time -l` | `0.00s real`、最大 RSS `7.28–7.44 MiB`（`7,634,944–7,798,784 B`） |
| SHIGURE `hankel_realization` 3 題材（$\mathbb{Q}$ 2-sort 有限表最小実現復元・$\mathbb{Z}$ SNF gcd 復元・$\mathbb{Q}$ 3 状態有界長同型比較/最短分離語） | Apple Silicon Mac `--release --detail full` `/usr/bin/time -l` | `0.00s–0.01s real`、最大 RSS `7.02–7.17 MiB`（`7,356,416–7,520,256 B`） |
| SHIGURE `integer_obstruction` 3 題材（$2^2$ 非可解＋写像錐反証・CRT 多素数冪可解修復・向き付き三角形調和レギュレータと双対周期下界） | Apple Silicon Mac `--release --detail full` `/usr/bin/time -l` | `0.00s–0.02s real`、最大 RSS `6.86–6.98 MiB`（`7,192,576–7,323,648 B`） |
