# ArchSig v0.6.0

## リリース状況

度重なる実行時の審査の誤判定により、作業の進行が難しいため、ArchSig v0.6.0のリリースは差し止めする。

共通の Atom 定義を参照する Law・ArchMap から、観測した値と設計上の要求の
成立・反証・未決を計算する CLI ツールです。結果から型、根拠、入力の元位置を確認できます。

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
| `archsig-common` | 型・名前・JSON（ネスト深度 `256` 上限）・読込上限（既定 `64 MiB`）・canonical表現・診断（スニペット/類似候補/`PanicInfo`）・中断制御（`Control`/`SharedControl`/timeout） | `crates/common/src/lib.rs` |
| `archsig-input` | 定義・Law・ArchMap（多源 `candidates`・複数エラー一括収集）・`archsig.project/1` マニフェスト検査、入力と結果の共通表示 | `crates/input/src/lib.rs` |
| `archsig-computation` | construction・observedとowner補完 | `crates/computation/src/lib.rs` |
| `archsig-shigure` | SHIGURE 原始表示 IR・33 項目一元上限 `ShigureLimits`（`BigInt`/項数ガード含む）・多項式/構成可能集合/syzygy/Artin 商/有限加群コホモロジー/出現同定/三値評価/SNF/多源支持計算コア・各ソルバ・`Control` 協調中断・通常 `reading` 自動 lowering (`bridge/`) | `crates/shigure/src/lib.rs` |
| `archsig` | OS 依存分離 (`src/platform/`)・統一 CLI (`src/cli/`)・サブコマンド (`src/commands/`: `digest` / `inspect` / `evidence --all` / `impact`)・Observed+SHIGURE 統合ランナー (`src/run/unified.rs`, `shigure/parallel.rs`, `shigure/concise.rs`, `reobserve_shigure.rs`)・`ExitCode` 終了 (`src/main.rs`) | `src/lib.rs`、`src/main.rs` |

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

### SHIGURE の実行例

SHIGURE 宣言を含む入力では、`shigure_preservation`・`shigure_solve`・`shigure_interaction`・
`shigure_diagram`・`shigure_path`・`shigure_transfer`・`shigure_robustness`・`shigure_chevalley`・
`shigure_observations`・`shigure_lift`・`shigure_artin`・`shigure_diagnostics`・`shigure_atlas`・
`shigure_occurrence`・`shigure_partial`・`shigure_revision`・`shigure_multisource` の 17 種別の問いを実行できます。

```bash
archsig run --atom-definition tools/archsig_v0.6.0/tests/fixtures/shigure-ledger/ledger.atoms.json \
  --law tools/archsig_v0.6.0/tests/fixtures/shigure-ledger/ledger.law \
  --archmap tools/archsig_v0.6.0/tests/fixtures/shigure-ledger/ledger.archmap.json \
  --ask 'p6c=shigure_solve(LedgerMigration.P6cEditableBusy)' \
  --ask 'p6d=shigure_solve(LedgerMigration.P6dFixedOldBusy)'
```

この例では `p6c` が `established`（`rho = 1`・`finish` と Busy Law を復元し再評価一致）、
`p6d` が `refuted`（検算済みの解なし witness 付き）となり、反証を含むため終了コードは 1 です。

図式補完・変更経路・有効状態の移送は対応する問いで実行します。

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

1 つ目の例は四角形補完（`k = "1"`, `established`, 終了コード 0）、
2 つ目の例は固定 protocol 間 4 順序と拡大 protocol 4 実行経路（両件 `established`, 終了コード 0）、
3 つ目の例は 3 段移送合成（`domain_relation = "full_isomorphic"`, `established`）と Busy 状態移送反証（`p53` が `refuted`, 終了コード 1）を返します。

複数解釈族の頑健性判定・Chevalley 四分類・包含極小の追加観測は次のように実行します。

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

1 つ目の例は存在型 witness 復元（`w = "2"`, `reevaluation.matched = true`）と 4 種由来保持の頑健成立（両件 `established`, 終了コード 0）、
2 つ目の例は Chevalley 4 領域分類・有理 fiber probe / Laurent 障害・双対数全係数移送対照（全件 `established`, 終了コード 0）、
3 つ目の例は W4 の両包含極小集合（`["e1"]` と `["e2", "e3"]`）＋費用順位と差なし空集合解（両件 `established`, 終了コード 0）、
4 つ目の例は未観測座標依存（`unobserved_dependency`）と非線形有理点範囲外（`nonlinear_point_existence_out_of_scope`）を理由付き `undetermined`（`status = "partial"`, 終了コード 2）として返します。

全 syzygy 平方零 lift・全 Artin 試験・診断層 $B_\pi$・有限グラフ実 adapter と Atlas 細分化は次のように実行します。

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

1 つ目の例は H1 の affine 修復・H2 の冗長生成族障害比較（`refuted`）・H10 `finish_snap` の相対リフト復元（`reevaluation.matched = true`）を返します（反証を含むため終了コード 1）。
2 つ目の例は H4（$\nu = 2$）・H5（$\nu = 8$, 鋭い構文次数上界 8）・H6（$\mathbb{Z}\to\mathbb{F}_2$ で $\nu: 2 \to 3$, $D_2$ 像零）を返します（終了コード 1）。
3 つ目の例は W1 の $\mathbb{Z}\to\mathbb{F}_2$ 非 flat 対比・W2 の 5 stratum 層別と Mayer–Vietoris 合流・D1 の 4 probe 次元実現を返します（全件 `established`, 終了コード 0）。
4 つ目の例は H8 三角形の可解修復（`solv` が `established`）と W3 の 8 点細分化（Condition C0–C6 全合格・全修復 fiber 同型・F7/H12 反例、非移送反例を含むため `w3` が `refuted`）を返します（終了コード 1）。
5 つ目の例は未観測座標依存（`unobserved_dependency`）・平方零違反（`square_zero_condition_violated`）・非 Noetherian 無限表示（`non_noetherian_infinite_presentation`）を理由付き `undetermined`（`status = "partial"`, 終了コード 2）として返します。

出現同定・部分提示・改訂・多源衝突は次のように実行します。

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

1 つ目の例は最粗健全商・例 17.12 の属性値域分離（両件 `established`, 終了コード 0）、
2 つ目の例は正格 `let` / 排中律と例 18.2 の MUS 抽出（`mus` が `refuted` のため終了コード 1）、
3 つ目の例は例 19.5 の無効化錐と $2p=b$ の SNF 再利用復元（両件 `established`, 終了コード 0）、
4 つ目の例は例 19.13 の費用最小由来支持と 3 源高次衝突（`conf` が `refuted` のため終了コード 1）、
5 つ目の例は未観測座標依存（`unobserved_dependency`）・非対応補完クラス（`unsupported_completion_class`）・作用素改訂再利用拒否（`operator_revision_reuse_rejected`）を理由付き `undetermined`（`status = "partial"`, 終了コード 2）として返します。

## 仕様

- [I/O 仕様](../../docs/tool/archsig_v0_6_0_io/README.md): Atom 定義・Law・ArchMap と問いの全体像。
- [実行仕様](../../docs/tool/archsig_v0_6_0_io/execution.md): コマンド、問い、出力と終了コード。
- [型付き結果](../../docs/tool/archsig_v0_6_0_io/results.md): 回答、値、根拠と入力の元位置。

## 観測の補助と同梱 SKILL

同梱の `skills/archsig-observe/`（入口 `SKILL.md`・`agents/openai.yaml`・参照文書 `references/` 5 文書・検証スクリプト `scripts/verify-assets.sh`・最小資産 `assets/`）は、全 10 CLI コマンド・全 36 問い（Observed 19 種＋SHIGURE 17 種）・AAT 第VI部観測規律を単一 Rust 実行ファイルのみで駆動します。利用時に Python を要求しません。

```sh
archsig evidence --archmap observation.json --atom snapshot/atom --source code=source.rs
archsig law-fibers --table table.json
sh tools/archsig_v0.6.0/skills/archsig-observe/scripts/verify-assets.sh tools/archsig_v0.6.0/target/release/archsig /tmp/archsig-verify
```

`evidence` は既存参照を辿り、ローカルファイルのSHA256・UTF-8 byte spanと抜粋を照合します。
`law-fibers` は完全列挙した有限表の等号から反例対・partition・descentを計算します。
両者の入力と出力、読解側の前提は[観測補助の実行仕様](../../docs/tool/archsig_v0_6_0_io/execution.md#8-観測補助)に従います。
結果は標準出力JSON、エラーは標準エラー出力JSONです。保存先の指定は不要です。

## 運用・発見性・制御コマンド

- **`digest` / `inspect` / `inspect --result`**:
  `archsig digest --atom-definition D ...` は一時 Law 不要で語彙 manifest と SHA-256 digest を返します。
  `archsig inspect --atom-definition D [--law L] [--archmap A]` は宣言・snapshot・subject・未観測スロットを一覧し、
  `archsig inspect --result DIR [--answer ID] [--evidence]` は保存済み `result.json`（Observed の `nodes` 参照解決を含む）から指定回答を抽出します。
- **入力省力化と出力詳細制御**:
  `--flag=value`、`--ask-file PATH`（`-` で stdin 読込）、明示マニフェスト `--project PATH`（`archsig.project/1`）、
  `--format json|pretty|human`、`--detail concise|full`（SHIGURE stdout は既定 `concise`、監査全量は `--detail full` または `--out` の `result.json`）、
  `--create-parents` / `--overwrite` / `--no-fsync`、`--verbose` / `--progress` に対応します。
- **リポジトリ一括検査・無効化錐・多源トリアージ**:
  `archsig evidence --root REPO_DIR --all` で出典と `observed` Atom を一括検証し、`archsig impact --root REPO_DIR ...` で無効化錐 $\operatorname{Cone}(\Delta)$ による影響分類を計算します。
  ArchMap の `Snapshot.candidates` による多源候補は `shigure_multisource` と `run --root REPO_DIR` で 1-based 行範囲付きトリアージへ直結できます。
- **混在実行・複数 subject・通常 `reading` 接続**:
  同じ `archsig run` で Observed 問い・SHIGURE 問い・`needed($id)` を混在実行でき、`@snapshot/subject.field` / `bind.<Name>=@Snapshot/Subject`・通常 `reading` 自動 lowering・`reobserve` SHIGURE 連携を利用できます。
- **協調中断・並列実行・資源上限**:
  `--timeout DURATION`（超過時 exit `124`、`details.reason: "timeout"`）、`--jobs N`（SHIGURE wave と `evidence --all` の決定論的並列化）、
  `--max-file-bytes N`（既定 64 MiB）、`--shigure-limit KEY=N`（33 上限）を指定できます。

## 代表規模ベンチマーク（実測条件と結果）

- **測定環境・条件**: Apple Silicon Mac 上で `cargo build --manifest-path tools/archsig_v0.6.0/Cargo.toml --release`（`opt-level = 3`, `lto = "thin"`, `codegen-units = 1`）を `/usr/bin/time -l` で各 3 回計測（対照ベースライン `e5f6257e6` と最適化後 `47586144d` の比較、および統合監査時点 `8f3bfe5a6` での追試確認）。出力は全ケースで `--jobs 1`・`--detail full` と SHA-256 一致を確認しています。

| ベンチマーク | 条件・比較 | 実測結果 |
| --- | --- | --- |
| Observed 301 subjects（302 subjects / 3,311 atoms、`check(B.Rule)` 非束縛 `run`） | `e5f6257e6` vs `47586144d`（`--release`, 3 回平均） | `32.35s → 6.23s`（**5.19x 高速化**、stdout SHA-256 一致；`8f3bfe5a6` 追試中央値 `6.18s` / 最大 RSS `~190 MiB`） |
| Observed 301 subjects（`check(B.Rule,s=@s/sub_0)` 束縛 `run`） | `e5f6257e6` vs `47586144d`（`--release`, 3 回平均） | `0.02s → 0.02s`（退行なし） |
| SHIGURE `lift` 120 問（stdout `--detail concise` 既定化・RSS） | `--detail full`（`e5f6257e6`）vs 既定 `concise`（`47586144d`） | stdout `253,167 B → 145,927 B`（**-42.4%**）、最大 RSS `14.33 MB → 11.81 MB`（**-17.6%**） |
| SHIGURE `chevalley` 180 問（`--jobs` 並列化） | `--jobs 1` vs `--jobs 4`（`47586144d`） | `0.14s → 0.06s`（**2.33x 高速化**、stdout SHA-256 一致） |
| `evidence --root --all` 200 ファイル × 512 KiB（約 100 MiB） | `--jobs 1` vs `--jobs 4`（`47586144d`） | `0.32s → 0.08s`（**4.00x 高速化**、stdout SHA-256 一致） |
