# SHIGURE Lean 形式化 PRD（第IV部：局所変更・修復・障害・有限断片から大域へ + 付録C基礎）

| 項目 | 内容 |
| --- | --- |
| 状態 | Draft |
| 対象配置 | `Formal/SHIGURE.lean`, `Formal/SHIGURE/Part4.lean`, `Formal/SHIGURE/Part4/**`, `Formal/SHIGURE/AxiomAudit/Part4*.lean`, `Formal/SHIGURE/AxiomAudit.lean` |
| 親計画 Issue | GitHub Issue `#6439` |
| 数学本文（Tier 1 参照先） | [第10章](../aat/algebraic_geometric_theory/part_4/chapter_10_descent_of_realizations_and_changes.md), [第11章](../aat/algebraic_geometric_theory/part_4/chapter_11_ariadne_relative_repairs.md), [第12章](../aat/algebraic_geometric_theory/part_4/chapter_12_deformations_and_obstructions.md), [第13章](../aat/algebraic_geometric_theory/part_4/chapter_13_fragments_and_globalization.md), [付録C](../aat/algebraic_geometric_theory/appendix_c_homological_constructions.md)（C.1–C.4, C.8–C.9）, [共通記号](../aat/algebraic_geometric_theory/notation.md) |
| 適用ガイドライン | [AAT guideline](../aat/guideline.md), [Lean 品質基準](../aat/lean_quality_standard.md), [Workflow guideline](../workflow/guideline.md), [PRD guideline](guideline.md), [語彙ルール](../workflow/vocabulary.md) |
| 実行ループ | `$lean-prd-loop` |
| CI 変更要否 | 不要（既存の `.github/workflows/lean.yml` ジョブ `SHIGURE build and kernel audit` が `Formal/SHIGURE/**`、`Formal/SHIGURE.lean`、`Formal/SHIGURE/AxiomAudit/**` を自動対象とする） |

---

## 1. 問い

> 既存の `Formal/SHIGURE/Part1/**`・`Formal/SHIGURE/Part2/**`・`Formal/SHIGURE/Part3/**` および現行の `Formal/SHIGURE` 独立 CI・分割公理監査基盤の上で、`Formal/AG/`・`Formal/Util/`・`research/lean/ResearchLean/` を一切 import せずに、数学本文の第IV部（第10–13章）および付録 C（C.1–C.4, C.8–C.9）のすべての定義・構成・設定（12 件、および付録 C.1/C.3/C.4 の標準構成）、番号付き証明付き主張（44 件、および付録 C.1/C.3/C.4 の無番号証明事項ならびに節内の明示比較・適用主張）、および番号付き具体例（16 件、ならびに本文中の無番号具体例・反例）を、仮定の追加や結論の弱化なしに Lean カーネルで検証できるか。

---

## 2. 現状診断

- 数学本文 `docs/aat/algebraic_geometric_theory/` において、第IV部（第10–13章、1,692 行）および付録 C の該当節（C.1–C.4, C.8–C.9）は、第I部の宣言文脈と局所モデル、第II部のテンソル・複製実現と忠実平坦係数 descent・相対幾何・モジュライ、第III部の意味保存変更・多項式実現方式・条件付き変更族 $\mathcal F^\partial_{a,H,V}$・図式補完 $\mathcal D_{J,K_{\mathrm{fix}},d}$ の上に、以下を構成する：
  - **第10章（実現と変更の descent）**：テンソル実現・多項式実現・層実現（および native モデルの宣言方向）に対する文脈方向・係数方向それぞれの対象と全射の有効 descent、混合正方形（式(10.1)）による 2 方向（および有限多方向）descent の順序交換同型 $\Xi:A^{UC}\cong A^{CU}$、局所的な許容条件・評価条件の下での図式補完と条件付き変更族の descent、ならびに厳密 matching。
  - **第11章（固定部分と変更範囲に相対的な修復の全体――アリアドネ）**：型付き 0–3 セル表示と圏の塔 $\mathcal E\xrightarrow p\mathcal B\xrightarrow q\mathcal D$ における強い opcartesian 因子分解・射影の核 $A_v$・核輸送 $\rho_e$・欠陥 $\delta_f$・3 次までの相対複体 $C_{\mathrm{fix}}^\bullet, C_S^\bullet$、修復 groupoid $\mathscr R_S(K)$ の分類と第 8 章の補完・条件付き変更族による回復、ホモトピー引き戻しと統合障害群 $\Omega$、任意体上の有限次元線形核における一度の局所生成 $\mathcal I_i$ と厳密合成 $\mathrm{Glue}_S(\mathcal I_i)$、双対空間による横断集合・極小範囲分類、外部と整合する内部置換と文脈同値、記号的生成と値更新、内部辺分割の不変性、アフィン操作の塔への実現と 5 つの数値例、原始操作比較のホモトピーファイバーと圏同値判定、凍結部分の双対完全列、ならびに閉部分表示からの不能証拠保存と外部非依存置換。
  - **第12章（変形・特異性・修復の障害）**：平方零拡大に沿う持ち上げ障害と余接複体 $\mathrm{Ext}^1_A(L_{A/k},M)$、完全体有理点での正則列・ヤコビ行列と滑らかさの同値判定、局所持ち上げの差の Čech 1-コサイクルと SAGA（修復語商と方程式残差商の自然同型、および原始巡回操作からの完全性・層条件の証明族）、可換自己同型の Čech 2-コサイクルと二重複体総微分・アフィン操作持ち上げ比較、複数 Law の導来交差 $\mathrm{Tor}_j^B(A_1,A_2)$、部分変更での恒等的保存と台・消滅次数、Law 生成余法係数 $\mathcal I/\mathcal I^2$ による指定切断の一次持ち上げ、二変更混合障害と三重障害集合・不定性、非可換重なりの周回・共役・補正による貼り合わせ、指定一次要求の障害、標準的な滑らかなチャートでのべき零/Hensel 持ち上げと Fitting イデアル、ならびに理論変更による障害除去の非表示同値。
  - **第13章（有限部分から大域へ）**：filtered 部分理論族からの対象・全射の逆極限圏同型と問い合わせ復元条件、cofiltered 有限解集合および可算全射塔からの大域存在、可算閉部分表示塔に対する導来逆極限 $R\!\lim D_n$ と短完全列 $0\to\lim^1 H^{q-1}\to H^q(D)\to\lim H^q\to 0$・Mittag–Leffler 消滅、交互列 protocol における Čech 類・$\lim^1$ 類・原始拡大 $\mathrm{Ext}^1$・余接複体平方零持ち上げの同一指定類比較、ならびに安定した塔での有限決定。
  - **付録 C（C.1–C.4, C.8–C.9）**：関係加群と二項複体 $N_{A/k}$・単体的自由多項式分解による全余接複体 $L_{A/k}$ と 3 つの標準比較・低次数比較（補題 C.1）、有理点での局所判定（補題 C.2）、自由分解・導来テンソル・Tor・単体的代数分解一致・Koszul 複体（補題 C.3）、可算塔と導来逆極限・Mittag–Leffler 消滅（C.4）、テンソル後の交差の増分と Tor 連結射（命題 C.10）、有限表示からの Fitting イデアル（補題 C.11）、および単純根の一意性と完備局所環の Hensel 性（補題 C.12）。
- `Formal/SHIGURE/` 配下には第I部（`Part1/**`）、第II部（`Part2/**`）、第III部（`Part3/**` + `Part3.lean`）、および分割済み公理監査構造（`AxiomAudit/**` + 薄い集約入口 `AxiomAudit.lean`）が完了・マージ済みであり、`.github/workflows/lean.yml` の `SHIGURE build and kernel audit` ジョブが孤立 import 検査、`lake build +Formal.SHIGURE`、全宣言の構文/標準公理依存検査、およびカーネル公理監査を自動実行する。
- Lean 環境は `leanprover/lean4:v4.28.0` / `mathlib v4.28.0` であり、`Formal/SHIGURE/Part4/` および `Formal/SHIGURE/Part4.lean` は未作成である。

---

## 3. 全体設計と不変条件

### 3.1 完全独立の不変条件（`Formal/AG` 等との非依存）

- `Formal/SHIGURE/**` および `Formal/SHIGURE.lean` が import できるのは `Mathlib.*`、`Std.*`、`Lean.*`、`Formal.SHIGURE.*`（`AssertStandardAxiomsTest` を除く）のみとする（既存の `check_shigure_imports.lean` による機械検査を維持する）。
- `Formal/SHIGURE/Part4/**` からは既存の `Formal/SHIGURE/Part1/**`、`Formal/SHIGURE/Part2/**`、`Formal/SHIGURE/Part3/**`（定義 3.3、第 4 章のテンソル・複製実現、第 5 章の周囲環、定理 6.5、構成 7.5、命題 7.9、例 7.11、定義 8.1、補題 8.4、定義 8.5、定理 8.6、構成 8.8、系 8.9、定義 8.11、補題 B.4–B.5 等）を直接再利用して接続する。
- `Formal/SHIGURE/AxiomAudit/` の既存 Part 監査ファイルは編集せず、新規モジュール `Formal/SHIGURE/AxiomAudit/Part4*.lean` を追加し、`Formal/SHIGURE/AxiomAudit.lean` に import を追加する（[AAT guideline](../aat/guideline.md#shigure-の形式化) に従う）。
- `Formal.lean`、`Formal/AG/`、`Formal/Util/`、`research/lean/`、`.github/workflows/lean.yml` は本 PRD では変更しない。

### 3.2 数学本文との整合・mathlib 接続・Lean 品質・ビルド性能規律

- すべての新規宣言は [Lean 品質基準](../aat/lean_quality_standard.md) に従う：
  - **§1.1 material premise の三分類申告**：PR 本文で各定理の仮定を「本文由来（部・定理番号つき）」「解消済み（解消宣言名つき）」「未解消」に分類して申告する。未解消仮定を持つ定理は本 PRD の完了根拠としない。
  - **§1.2 premise 使用性**：未使用引数を残さない。
  - **§1.3–§2.3 API 接続義務と mathlib 重複実装の禁止**：
    - mathlib v4.28.0 に存在する概念（`CategoryTheory`, `CategoryTheory.Groupoid`, `CategoryTheory.Equivalence`, `CategoryTheory.Limits`, `CategoryTheory.GrothendieckTopology`, `CategoryTheory.Sheaf`, `HomologicalComplex`, `SimplicialObject`, `LinearMap`, `Module.Dual`, `Submodule`, `TensorProduct`, `MvPolynomial`, `Derivation`, `KaehlerDifferential`, `Ideal`, `Localization`, `IsLocalRing`, `RingTheory.Regular.RegularSequence`, `Matrix.det`, `AlgebraicGeometry.Scheme`, `TopologicalSpace`, `CompactSpace`, `PadicInt` 等）はそのまま用いるか、やむを得ず別表現を選ぶ場合は `Implementation notes` に理由を明記し comparison 同値・関手・同型で直接接続する。
    - 2 方向 descent 圏、型付き 0–3 セル表示とアリアドネ相対複体、ホモトピー引き戻し、SAGA の意味側・方程式側前層、二項複体 $N_{A/k}$ と単体的余接複体 $L_{A/k}$、Koszul 複体、Fitting イデアル、Hensel 局所環、導来逆極限 $R\!\lim$ などの上位構成は `Formal/SHIGURE/Part4/` 内に小さく定義し、mathlib および Part 1–3 の概念との明示的な同値・接続定理を備える。
  - **§1.4 instance ペア**：新規の `Prop` 述語・局所性条件・修復可能性・持ち上げ可能性・正則列・Hensel 条件・Mittag–Leffler 条件に対し、肯定・否定の双方の witness を備える（本文の番号付き 16 例および無番号具体例・反例を直接形式化する）。
  - **§2.1–§2.5**：小さい定義、data と `Prop` の分離、definitional escape 禁止、API 設計規律（mathlib 準拠：公開の主要定義に `ext` / `@[simps]` / constructor / destructor / 特徴づけ補題を定義と合わせて提供）、自明でない表現選択への `Implementation notes` 記載。
  - **§4.1 標準公理検査**：許容するカーネル公理は `propext`, `Classical.choice`, `Quot.sound` のみ。`axiom`, `admit`, `sorry`, `unsafe`, `native_decide`, `debug.skipKernelTC` を禁止する。
- **基礎環・集合論・宇宙・標数の規約**（[共通記号](../aat/algebraic_geometric_theory/notation.md)・第10–13章・付録 C）：
  - 基礎環 $k, B$ および係数環 $R$ は単位元を持つ任意の可換環とし、零環を含める（体・完全体・非零環・整数環 $\mathbb Z$ 等が必要な主張・例では本文どおり明示的に仮定する）。環射は単位元を保つ。
  - 標数に制限を置かない主張（特に定理 11.7–11.13、定理 12.11、設定 12.15・定理 12.16［$2,6$ での除算なし］、例 12.17、例 12.22 等）は任意標数で証明する。
  - 被覆添字・変数集合 $\Lambda$・filtered / cofiltered 添字圏 $I$・セル集合（無限表示を許す構成 13.4・定理 11.24 等）は、本文で有限と明記された箇所を除き任意の小さい集合・圏（空集合許容を含む）として扱い、勝手な有限化・非空化・固定化を行わない。
- **Lean build 運用（hard rule）とビルド性能**：
  - [AAT guideline](../aat/guideline.md) の Lean build 運用に従い、サブエージェントの `lake build` は全面禁止とし、ローカル確認は単一ファイル `lake env lean <target-file>` および親による対象モジュール `lake build <module>` とする。フル `lake build` は CI（`lake build +Formal.SHIGURE`）で行う。
  - ビルド性能を守るため、広域 `import Mathlib` を禁止し、上流の共通定義ファイルを薄く保って下流へ横に広げる構成を採る。`set_option maxHeartbeats` の引き上げに頼らず既定値（`200000`）を原則とし、具体例・反例は本体モジュールと別ファイルへ分離する。単体ファイルの elaboration + カーネル確認が 30 秒を超える場合は抽象補題へ分解する。

### 3.3 推奨モジュール配置

```text
Formal/
├── SHIGURE.lean
└── SHIGURE/
    ├── AxiomAudit.lean
    ├── AxiomAudit/
    │   └── Part4*.lean                       -- トピック別の新規監査モジュール群
    ├── Part1/ ...
    ├── Part2/ ...
    ├── Part3/ ...
    ├── Part4.lean                            -- 第IV部 集約入口
    └── Part4/
        ├── DoubleDescent/
        │   ├── SettingsAndDescentCat.lean    -- 第10章 10.1: 設定 10.1, 定義 10.2
        │   ├── EffectiveDescent.lean         -- 第10章 10.1: 定理 10.3, 複製実現補完
        │   ├── DoubleDescentData.lean        -- 第10章 10.2–10.3: 定義 10.4, 例 10.5, 定理 10.6
        │   ├── LocalConditionsDescent.lean   -- 第10章 10.4: 定義 10.7, 定理 10.8
        │   └── StrictMatching.lean           -- 第10章 10.5: 例 10.9, 命題 10.10
        ├── Ariadne/
        │   ├── CellTowerAndComplex.lean      -- 第11章 11.1: 設定 11.1, 構成 11.2, 補題 11.3
        │   ├── RelativeRepairs.lean          -- 第11章 11.2: 定義 11.4, 定理 11.5, 命題 11.5a
        │   ├── PatchingAndObstruction.lean   -- 第11章 11.3: 定理 11.6
        │   ├── LocalGenerationGluing.lean    -- 第11章 11.4: 定理 11.7
        │   ├── DualTransversals.lean         -- 第11章 11.5: 定理 11.8
        │   ├── SubstitutionEquivalence.lean  -- 第11章 11.6: 定理 11.9, 命題 11.10
        │   ├── SymbolicAndSubdivision.lean   -- 第11章 11.7–11.8: 定理 11.11, 定理 11.12
        │   ├── AffineTowerRealization.lean   -- 第11章 11.9: 定理 11.13
        │   ├── Chapter11Examples.lean        -- 第11章 11.9: 例 11.14–11.18
        │   ├── ComparisonHomotopyFiber.lean  -- 第11章 11.10: 構成 11.20, 定理 11.21, 定理 11.22
        │   ├── FrozenDualCycles.lean         -- 第11章 11.11: 定理 11.23
        │   └── PartialEvidenceReplace.lean   -- 第11章 11.12: 定理 11.24, 系 11.25
        ├── HomologicalFoundations/
        │   ├── CotangentComplex.lean         -- 付録 C.1: N_{A/k}, L_{A/k}, 標準比較, 補題 C.1
        │   ├── RegularSequenceSmooth.lean    -- 付録 C.2: 正則列, 補題 C.2
        │   ├── DerivedTensorKoszul.lean      -- 付録 C.3: 自由分解, Tor, 単体的代数分解, 補題 C.3
        │   ├── DerivedLimMittagLeffler.lean  -- 付録 C.4: 可算塔, Rlim, lim^1, Mittag–Leffler
        │   ├── IntersectionTorIncrement.lean -- 付録 C.8: 命題 C.10
        │   └── FittingAndHensel.lean         -- 付録 C.9: 補題 C.11, 補題 C.12
        ├── DeformationsObstructions/
        │   ├── LocalLiftingCotangent.lean    -- 第12章 12.1–12.2: 設定 12.1, 定理 12.2, 例 12.3
        │   ├── TangentJacobianSmooth.lean    -- 第12章 12.3: 定理 12.4
        │   ├── CechLiftingAndSaga.lean       -- 第12章 12.4前半: 定理 12.5, 定理 12.6, 巡回操作族
        │   ├── NonabelianAndAffineBridge.lean -- 第12章 12.4後半: 命題 12.7, 二重複体, アフィン比較, 例 12.8
        │   ├── DerivedIntersectionSupport.lean -- 第12章 12.5–12.6: 定理 12.9, 例 12.10, 定理 12.11
        │   ├── ConormalSectionLifting.lean   -- 第12章 12.7: 定理 12.13, 例 12.14
        │   ├── TripleObstruction.lean        -- 第12章 12.8: 設定 12.15, 定理 12.16, 例 12.17
        │   ├── NonabelianGluing.lean         -- 第12章 12.9: 命題 12.18, 例 12.19
        │   └── TargetRequirementsSmooth.lean -- 第12章 12.10: 命題 12.20, 定理 12.21, 例 12.22, 命題 12.23
        └── FragmentsGlobalization/
            ├── FragmentInverseLimit.lean     -- 第13章 13.1–13.2: 設定 13.1, 定理 13.2, 定理 13.3
            ├── ComplexTowerDerivedLim.lean   -- 第13章 13.3: 構成 13.4, 定理 13.5
            ├── ThreeObstructionComparison.lean -- 第13章 13.4: 例 13.6, 命題 13.7
            └── StabilityFiniteDet.lean       -- 第13章 13.5: 例 13.8, 命題 13.9
```

（1 ファイルが過大になる場合や elaboration 時間が 30 秒に近づく場合は責務ごと・例ごとにさらに細分化し、集約入口 `Formal/SHIGURE/Part4.lean` を通じて `Formal/SHIGURE.lean` から到達可能にする。）

---

## 4. 一次仕様（Target Statements）と受け入れ条件（Acceptance Criteria）

本節を本 PRD における **target statement の一次仕様**（[Lean 品質基準](../aat/lean_quality_standard.md) §5）とする。各 AC の数学的主張・仮定・結論は対応する数学本文の番号付き項目、付録 C の無番号証明事項、および節内の明示主張を基準とし、仮定の追加・結論の弱化・対象縮小（有限化・非空化・固定化・非零環や特定標数への無断限定等）を禁止する。

### AC-01: 第10章 10.1（設定 10.1・定義 10.2・定理 10.3・複製実現補完）

- **設定 10.1（原始実現と被覆）**：宣言被覆（[定義 3.3](../aat/algebraic_geometric_theory/part_1/chapter_3_contexts_and_local_models.md#33-被覆と局所整合データ)に加え各 Law・入力 sort・操作の定義域・量・指定 witness の参照全体、および理論解釈を含む変更では[構成 7.5](../aat/algebraic_geometric_theory/part_3/chapter_7_semantic_changes_and_composition.md#73-すべての変更からなる関手と比較表示)の翻訳・導出支持を一つの被覆元に保持する条件）と、係数方向の三つの実現方式（第 4 章のテンソル実現［Zariski/fppf、関係・部分操作の平坦引き戻し含む］、第 7 章の多項式実現［Zariski/fppf、基底忘却した有限局所自由実現］、層実現［係数スキーム上の集合の層、正の式の解釈、Zariski 被覆］）および native モデルの宣言制限を定義する。
- **定義 10.2（descent 圏）**：文脈被覆 $(U_i)$ および係数被覆 $(T_a\to T)$ 上の descent 圏 $\mathrm{Desc}$ を、局所実現 $A_i$・二重交差/ファイバー積上の同型 $\theta_{ij}$（$\theta_{ii}=1$, 三重コサイクル $\theta_{ij}\theta_{jk}=\theta_{ik}$）を対象とし、可逆性を課さない構造保存射の族 $h_i$（$h_i\theta^A_{ij}=\theta^B_{ij}h_j$）を射とする圏として構成する。
- **定理 10.3（対象とすべての射の descent）**：設定 10.1 の三方式（テンソル・多項式・層）について文脈方向・係数方向のそれぞれで制限関手 $\mathcal A(U,T)\to\mathrm{Desc}(\mathcal A)$ が圏同値であること、native モデルについて宣言方向で同じ結論が成り立つこと、および原始宣言の解釈保存・全 Law の保存と反映・全射 $\mathrm{Hom}$ の回復（ならびに局所可逆射の逆射の降下）を証明する（既存の Part 2 補題 B.4–B.5・Part 3 命題 7.9 へ接続）。
- **10.1 節末尾の補完主張**：Zariski 局所的に分裂する複製実現が Zariski 被覆に関する係数方向 descent を満たすこと、および有限宣言・有限担体の場合に宣言方向でも共通細分により同時分裂開被覆を構成して複製実現クラスへ戻せることを証明する。

### AC-02: 第10章 10.2–10.3（定義 10.4・例 10.5・定理 10.6）

- **定義 10.4（二重 descent データ）**：文脈被覆 $(U_i)$ と係数被覆 $(T_a\to T)$ に対する二重 descent データ（両方向のコサイクル条件と混合正方形の可換式 (10.1)：$\theta^a_{ij}\eta^j_{ab}=\eta^i_{ab}\theta^b_{ij}$［標準比較射の挿入を含む］、両方向同型と可換な全構造保存射、固定自明化の可換式）を定義する。
- **例 10.5（混合正方形）**：2 点集合を担体とする 2 文脈 × 2 開集合において、各方向単独ではコサイクル条件を満たすが交差上で $1=\mathrm{swap}$ となり式 (10.1) に反するため、4 つの同定を同時に誘導する大域対象が存在しないことを証明する。
- **定理 10.6（2 方向 descent と順序の交換）**：定理 10.3 の実現方式において、文脈先行の降下 $A^{UC}$ と係数先行の降下 $A^{CU}$ を構成し、局所データへの同定を保つ一意の同型 $\Xi:A^{UC}\cong A^{CU}$ の存在と全射・固定自明化に関する自然性を証明する。さらに、10.3 節末尾の有限個の多方向への帰納的拡張（単位・結合比較と交換同型の整合の下で、任意の降下順序間の比較同型の一意性と合成の順序独立性）を証明する。

### AC-03: 第10章 10.4–10.5（定義 10.7・定理 10.8・例 10.9・命題 10.10）

- **定義 10.7（条件の局所性）**：許容規則（定義 8.1）および評価側 $(E,V)$ の意味条件が被覆に関して局所的であることの定義、および原始宣言（担体・原始写像・同定・パラメータ・witness、等式・多項式保存式・単元条件・可換式）から局所性を直接証明できる具体的クラスを構成・証明する。あわせて、単射が一般の係数変更で保たれない反例（$2:\mathbb Z\to\mathbb Z$ の $\mathbb F_2$ への係数変更）および平坦係数射・普遍単射・左逆射付き単射の安定性を証明する。
- **定理 10.8（すべての補完・条件付き変更の descent）**：定理 10.3 の実現方式、小圏 $J$、固定部分圏 $K_{\mathrm{fix}}$、固定図式 $d$、端点 $a$、制限と整合する評価写像、および定義 10.7 の局所性を満たす $H,V$ に対し、第 8 章の図式補完 groupoid $\mathcal D_{J,K_{\mathrm{fix}},d}$ と条件付き変更族 $\mathcal F^\partial_{a,H,V}$ が対象およびすべての比較射の descent を満たし、固定自明化を保ち、定理 10.6 の交換同型 $\Xi$ と自然に可換であることを証明する。
- **例 10.9（観測の参照を保持する）**：加法群 $A$ 上の $o(x,y)=x+y$ と平行移動 $h_{a,b}$ に対し、観測保存が $a+b=0$（$(a,-a)$）と同値であること、および観測式を保持せず $\{X\},\{Y\}$ へ分割すると局所補正が $0$ に潰れて元の固定観測の制限と乖離することを証明する。
- **命題 10.10（厳密 matching）**：係数を固定した第 2 章の native モデルで、宣言・操作の実体と比較射の成分を固定し重なり上で対象・射が厳密に一致し、局所固定条件が宣言ごとに検査できるとき、合併が一意な大域対象・大域射を与えることを証明する。

### AC-04: 第11章 11.1–11.2（設定 11.1・構成 11.2・補題 11.3・定義 11.4・定理 11.5・命題 11.5a）

- **設定 11.1（型付き表示と実際の操作）**：0–3 セルからなる有限表示 $K$、圏の塔 $\mathcal E\xrightarrow p\mathcal B\xrightarrow q\mathcal D$、強い opcartesian 射、元の辺 $L_e^{\mathrm{orig}}$、core 再選択 $\kappa_e$・基準持ち上げ $\widetilde c_e$・基準辺 $\widetilde L_e$、指定比較射 $u_f$、可換な射影の核 $A_v$ と包含 $\iota_v$、式 (11.1) による核輸送 $\rho_e:A_s\to A_t$（準同型性と群同型仮定）、$u_f$ による $A_{t(f)}$ の中央化、および 3-セルの指定比較射の等式を定義・導出する。
- **構成 11.2（実際の欠陥と複体）**：式 (11.2) の面欠陥 $\delta_f\in A_{t(f)}$、輸送一致 $\rho_{\ell_f}=\rho_{r_f}$、コチェイン群 $C^0\text{–}C^3$、式 (11.3) の経路補正 $T_w(h)$ と微分 $d^0,d^1,d^2$、閉部分表示・閉被覆・有限閉被覆、固定部分 $P=K_{\mathrm{fix}}$（$\delta|_P=0$）、相対複体 $C_{\mathrm{fix}}^\bullet$、および $E_0/\mathsf E$ 分割を構成する。
- **補題 11.3（微分と操作の修正）**：$d^1d^0=0$、$d^2d^1=0$、$d^2\delta=0$、および修正辺 $L_e^h=\iota(h_e)\widetilde L_e$ に対する修正欠陥 $\delta^h=\delta+d^1h$ を証明する。
- **定義 11.4（独立な修復）**：許可範囲 $S\subseteq\mathsf E$ に対する修復 groupoid $\mathscr R_S(K)$（3 条件と再同定）および式 (11.4) の範囲付き相対複体 $C_S^\bullet$ を定義する。
- **定理 11.5（アリアドネ：修復の分類）**：すべての $S\subseteq\mathsf E$ に対する実際の修復・再同定と $d^1h=-\delta\ (h\in C_S^1)$・$b:h\to h+d^0b\ (b\in C_S^0)$ の相互復元、式 (11.5)（非空 $\iff [\delta]=0\in H^2(C_S^\bullet)$、非空時の $\pi_0\mathscr R_S(K)$ の $H^1(C_S^\bullet)$-torsor 性、$\mathrm{Aut}(h)=H^0(C_S^\bullet)=H^0(C_{\mathrm{fix}}^\bullet)$）、包含 $S\subseteq T$ との可換性、および基準辺変更 $\widetilde L^a$ による座標変換を証明する。
- **命題 11.5a（すべての補完と条件付き変更による回復）**：$\mathscr R_S(K)$ が (1) 第 8 章の固定同定付き図式補完 groupoid（厳密固定版および一般固定同定三つ組 $(L,B,\theta)$ と禁止辺記録 $B_e=\theta_t\widetilde L_e\theta_s^{-1}$ 版、ならびに $\mathbb F_3$ 上の成分共役注意例）、および (2) 空の能動担体を持つ初期対象 $a$ と外部群 $A_v$ 作用から構成される条件付き変更族 $\mathcal F_{a,H_S,V}$（$E=\mathbf 1, V=E$、一般固定同定記録付き含む）の双方と圏同値であることを証明する。

### AC-05: 第11章 11.3–11.5（定理 11.6・定理 11.7・定理 11.8）

- **定理 11.6（アリアドネ：射影の核による補正の貼り合わせ）**：全候補許可時の閉被覆 $K=U\cup V, W=U\cap V$ に対する式 (11.6) の複体短完全列とホモトピー引き戻し同値 $\mathscr R(K)\simeq\mathscr R(U)\times^h_{\mathscr R(W)}\mathscr R(V)$（一般の有限閉被覆での三重コサイクル厳密化を含む）、局所案の差 $z=h_V|_W-h_U|_W$ に対する再同定条件 $[z]=0\in H^1(W,P_W)$ と式 (11.7) の統合障害 $\omega=[z]\in\Omega$（局所案の選択独立性・大域存在同値）、接続準同型 $\partial[z]=[\delta]$、および同型 $\Omega\cong\ker(H^2(K,P)\to H^2(U,P_U)\oplus H^2(V,P_V))$ を証明する。
- **定理 11.7（アリアドネ：任意体での一度の生成と完全な復元）**：任意体 $k$ 上の有限次元ベクトル空間核・線形輸送・有限閉被覆 $(U_i)$ に対し、全 $S\subseteq\mathsf E$ に共用する局所表現 $\mathcal I_i$（式 (11.9)–(11.10) の公開関係 $R_i$［空許容］・内部核 $N_i$・切断 $s_i$・再同定作用）と厳密合成 $\mathrm{Glue}_S(\mathcal I_i)$ および相互逆関手（式 (11.8)）を構成し、候補辺名・値・実操作・全再同定・許可範囲包含の保存、切断/基底/参照辺/被覆変更の比較関手の復元との可換性、中間領域 $U_A$ の組立てと順序・括弧づけ・細分の可換性、ならびに実効体上の停止手順と有限体上の全列挙一致を証明する。
- **定理 11.8（アリアドネ：すべての許可範囲の双対分類）**：余核 $\mathsf O=\mathrm{coker}\,D$、要求類 $o=\pi_{\mathrm{ob}}(-\delta)$、$B_e=\pi_{\mathrm{ob}}E_e$、$\mathsf R_S=\sum_{e\in S}\mathrm{im}\,B_e$、および双対不能証拠族 $\mathcal H_o=\{E_\lambda:\lambda(o)\ne 0\}$ を構成し、全 $S\subseteq\mathsf E$ について $\mathscr R_S(K)\ne\varnothing\iff o\in\mathsf R_S\iff S$ が $\mathcal H_o$ の横断集合であること、極小修復可能範囲と $\mathcal H_o$ の極小横断集合の一致、特例（$o=0$ および $S=\mathsf E$ 不能）、ならびに同型 $\mathsf O/\mathsf R_{\mathsf E}\cong C_{\mathrm{fix}}^2/\mathrm{im}\,d^1$ と $\bar d^2$ の核による $H^2(C_{\mathrm{fix}}^\bullet)$ の同定を証明する。

### AC-06: 第11章 11.6–11.8（定理 11.9・命題 11.10・定理 11.11・定理 11.12）

- **定理 11.9（アリアドネ：外部と整合する置換）**：全補正許可時のホモトピー引き戻し同値保存（$\beta'F\cong\beta$ からの $\mathcal I\times^h_{\mathcal B}\mathcal J\simeq\mathcal I'\times^h_{\mathcal B}\mathcal J$）、および範囲付き厳密合成での厳密引き戻し同値保存（候補値保存・$\beta'F=\beta,\beta G=\beta'$・単位/余単位の $\mathcal B$ 像恒等からの $\mathcal I_S\times_{\mathcal B}\mathcal J_T\simeq\mathcal I'_S\times_{\mathcal B}\mathcal J_T$）、ならびに表示同型・対象同型 $j_v$ による原始的な比較構成族を証明する。
- **命題 11.10（任意体のアフィン族における文脈同値）**：共有表示 $W$ を持つアフィン操作の 2 領域 $U,U'$ と一点環境 $\mathrm{Pin}_S(t)$ を含む外部環境族 $\mathcal V_S$ に対し、各 $S$（および全 $S$ 量化）における共有関係一致 $C_U(S)=C_{U'}(S)$ と全外部環境での修復存在一致の同値を証明する。あわせて、空環境族の反例および $\mathbb F_3$ 上の $z=y$ と $z=2y$ の具体例を証明する。
- **定理 11.11（アリアドネ：値を得る前の生成）**：パラメータ集合 $\mathsf V\subseteq k^m$（空許容・原点選択不要）上のアフィン族 $D_ix_i+F_iz_i=r_{i,0}+B_i^{\mathrm{par}}v$ に対する記号的局所表現の構成、値代入と存在判定・全解・実操作復元の可換性、および具体的なアフィン操作族（$x\mapsto M_ex+t_e(v),\ \tau_{c_f(v)}$）での整合条件のアフィン方程式表現を証明する。
- **定理 11.12（アリアドネ：分割の不変性）**：共有部外の常時許容辺 $e$ の強い opcartesian 分解 $\widetilde L_e=L_2L_1$（新頂点 $w$ を固定せず共有部外に置く）に対する圏同値 $\mathscr R_S(K')\simeq\mathscr R_S(K)$、複体直和分解 $C_S^\bullet(K')\cong C_S^\bullet(K)\oplus[A_w\xrightarrow 1 A_w]_{0,1}$、groupoid 同型 $\mathscr R_S(K')\cong\mathscr R_S(K)\times\mathrm{Pair}(A_w)$、および共有対象・射・許可範囲包含・厳密合成・相対コホモロジー・指定障害・線形生成（$\mathsf O,o,B_e,\mathcal H_o,R_i$）・旧閉路 holonomy の不変性を証明する。

### AC-07: 第11章 11.9（定理 11.13・例 11.14–11.18）

- **定理 11.13（アリアドネ：アフィン操作に対する一連の構成）**：任意体 $k$ と有限次元 $k$-ベクトル空間 $A$ に対する可逆アフィン写像の塔 $B\mathrm{Aff}_k(A)\to B\mathrm{GL}_k(A)\to\mathbf 1$ が設定 11.1 の全仮定（射影の核 $=A$、核輸送 $=M_e$、中央化 $=$ 平行移動、式 (11.11)）を満たし、原始写像の評価と合成から定理 11.5–11.12 の全入力と復元を生成できることを証明する。
- **例 11.14（一貫した有限変換網）**：$\mathbb F_3$ 上 1 頂点 6 ループの入力に対する全 9 入力 × 4 許可範囲の解・対象数・同型類数・自明自己同型、2 領域 $U,V$ の公開関係と内部核 $N_V$、双対分類（$\mathsf O,o,B_b,B_c,\mathcal H_o$・極小範囲）と値更新 $(0,0)\mapsto(0,1)$、辺 $a$ の線形成分変更 $a_h(t)=t+h$ による $\mathsf O=0$ との対比、および $a$ の内部辺分割による $9,9,9,27$ / $0,9,9,27$ と同型類数不変をすべて証明する。
- **例 11.15（範囲付き descent）**：$\mathbb F_3$ 上 2 辺経路の全 4 許可範囲の表、および $S=\varnothing$ で通常のホモトピー引き戻し $*\times^h_{BA}*$ が 3 点となり大域の 1 点と乖離する一方、厳密合成が全表を回復することを証明する。
- **例 11.16（射を保持する必要性）**：$\mathbb F_3^2$ 上 2 辺閉路での剪断 $T(x,y)=(x+y,y)$ と恒等 $T=1$ の全 4 許可範囲の同型類数・自己同型群の表、および局所 $\pi_0$ 先取りと $S=\varnothing$ ホモトピー引き戻しの破綻を証明する。
- **例 11.17（分割と固定条件）**：$\mathbb F_3$ 上ループ分割における分割前・分割後・新頂点固定の 3 列の表（特に新頂点固定時の 9 同型類）を証明する。
- **例 11.18（相対障害と指定局所案）**：$\mathbb F_2$ 上 3 平行辺の全 4 入力 $(b_1,b_2)$ の局所/大域修復、相対コホモロジー $H^2(K,P)\cong A$・統合障害 $\Omega=A$ と指定障害類 $b_2-b_1$、および固定解除時の絶対コホモロジー $H^2(K)=0$ を証明する。

### AC-08: 第11章 11.10–11.12（構成 11.20・定理 11.21・定理 11.22・定理 11.23・定理 11.24・系 11.25）

- **構成 11.20（原始操作から範囲付き比較を生成する）**：設定 11.1 を満たす二つの塔の間の関手対 $(T_{\mathcal E},T_{\mathcal B},T_{\mathcal D})$ から、核準同型 $\phi_v:A_v\to A'_v$、$\phi_t\rho_e=\rho'_e\phi_s$、$F\delta=\delta'$、全許可範囲 $S$ に整合するコチェイン写像 $F_S:C_S\to C'_S$、および実操作・再同定の比較を構成・証明する。あわせて定理 11.12 の内部辺分割縮約が同様のコチェイン写像を与えることを証明する。
- **定理 11.21（指定修復上のホモトピーファイバー）**：非負次数アーベル群複体の写像 $F:C\to D$、$\delta\in Z^2(C)$、目標修復 $k\in D^1$（$d_Dk=-F^2\delta$）に対し、ホモトピーファイバー $\mathscr R_C(\delta)\times^h_{\mathscr R_D(F\delta)}\{k\}$ の非空性が $[(k,\delta)]=0\in H^1(\mathrm{Cone}(F))$ と同値であること、非空時の同型類集合が $H^0(\mathrm{Cone}(F))$-torsor であること、自己同型群が $H^{-1}(\mathrm{Cone}(F))$ であることを証明する。
- **定理 11.22（すべての修復とすべての再同定の比較）**：すべての $\delta\in Z^2(C)$ で $\mathscr R_C(\delta)\to\mathscr R_D(F\delta)$ が圏同値であることと、$H^0(F),H^1(F)$ が同型かつ $H^2(F)$ が単射であることの同値を証明し、構成 11.20 の $F_S$ への適用を接続する。
- **定理 11.23（範囲凍結と双対完全列）**：任意体 $k$ 上の有限次元空間（線形輸送）および共通正整数 $m$ で消える有限アーベル群（指標双対 $\mathrm{Hom}(-,\frac 1m\mathbb Z/\mathbb Z)$）の双方について、自然埋め込み $H_S\hookrightarrow H$、双対の短完全列保存・零化部分の二法則、および短完全列 $0\to (G^\perp\cap U^\perp)/(Z^\perp\cap U^\perp)\to H^\vee\to H_S^\vee\to 0$（および $G^\perp=\ker((d^0)^\vee),\ Z^\perp=\mathrm{im}((d^1)^\vee)$ の同定）を証明する。
- **定理 11.24（閉部分表示からの不能証拠の保存）**：有限閉部分表示 $K_C$ と有限経路・有限書換え列を持つ一般（無限許容）全体表示 $K_F$ に対し、制限 $r^2\delta_F=\delta_C,\ r^2d_F^1=d_C^1r^1,\ r^1(C^1_{F,S_F})\subseteq C^1_{C,S_C}$、不能性の保存、および局所有限次元線形時の双対汎関数 $\lambda r^2$ の構成を証明する。あわせて 11.12 節末尾の反例（局所禁止 $0\cdot h=1$ から全体許可 $y=1$ への違反、および実直線定数層の非全射制限 $k\to k^2$）を証明する。
- **系 11.25（共有宣言を通じた外部に依存しない置換）**：閉被覆 $K=U\cup V, W=U\cap V$ に対する全体修復 groupoid と共有部上の厳密引き戻しの同型を構成し、定理 11.9 による全外部 $V$・全許可範囲での同値保存、アフィン族での命題 11.10 による存在同値、および Law $x=y$ を空共有部で落とす反例を証明する。

### AC-09: 付録 C.1–C.3（余接複体・正則列と滑らかさ・導来テンソルと Koszul 複体）

- **付録 C.1（関係加群と余接複体）**：任意の可換環 $k$ と小さい添字集合 $\Lambda$ による多項式全射 $P=k[x_\lambda\mid\lambda\in\Lambda]\twoheadrightarrow A$（核 $I$）に対する二項複体 $N_{A/k}=[I/I^2\xrightarrow d \Omega_{P/k}\otimes_P A]$（式 (C.1)）、単体的自由多項式分解による全余接複体 $L_{A/k}$（各項の射影性・$\mathrm{Ext}^i_A(L_{A/k},M)$ の定義）、および C.1 の 3 つの標準比較（$N_{A/k}\simeq\tau_{\ge -1}L_{A/k}$、多項式代数 $L_{B/k}\simeq\Omega_{B/k}[0]$、環射合成 $k\to B\to A$ の推移三角）を構成・証明する。
- **補題 C.1（持ち上げに必要な 2 次数と表示比較）**：任意の $A$-加群 $M$ に対する $\mathrm{Ext}^0_A(L_{A/k},M)\cong\mathrm{Der}_k(A,M)$ および $\mathrm{Ext}^1_A(L_{A/k},M)\cong\mathrm{coker}(\mathrm{Hom}_A(\Omega_{P/k}\otimes_P A,M)\to\mathrm{Hom}_A(I/I^2,M))$、二つの多項式表示 $P\twoheadrightarrow A,\ Q\twoheadrightarrow A$ 間の導分による鎖ホモトピー同値、および平方零拡大での残差・指定障害類の一致を証明する。
- **補題 C.2（有理点での局所判定）**：正則列の定義、完全体 $k$ 上の有限型スキーム $X$ の有理点 $x$ における滑らかさと局所環 $\mathcal O_{X,x}$ の正則性（$\dim_k\mathfrak m/\mathfrak m^2=\dim\mathcal O_{X,x}$）の同値、および $n$ 変数多項式環の有理点局所環を長さ $r$ の正則列で割った商環の次元が $n-r$ であることを証明する（mathlib の正則列・次元・滑らかさ/微分加群 API へ接続）。
- **付録 C.3（導来テンソルと Tor）**：自由 $B$-加群分解の構成、比較写像の鎖ホモトピー同値と $\mathrm{Tor}_j^B(N,M)$ の分解独立性、短完全列からの長完全列、平坦加群での正次数 Tor 消滅、および二つの商代数に対する自由単体的 $B$-代数分解の正規化複体ホモロジーと自由加群分解 Tor の一致を証明する。
- **補題 C.3（正則列と Koszul 複体）**：環 $B$ の元列 $f_1,\ldots,f_r$ が $B$-加群 $M$ 上で順に非零因子であるとき、Koszul 複体 $K_\bullet(f_1,\ldots,f_r)\otimes_B M$ の正次数ホモロジーがすべて $0$、0 次ホモロジーが $M/(f_1,\ldots,f_r)M$ であることを証明する。

### AC-10: 付録 C.4, C.8, C.9（導来逆極限と Mittag–Leffler・交差の増分・Fitting イデアル・Hensel 局所環）

- **付録 C.4（可算塔と導来逆極限）**：可算加群塔 $(M_n,r_n)$ のシフト差写像 $\Phi:\prod M_n\to\prod M_n$ の核 $\lim M_n$ と余核 $\lim^1 M_n$、全射塔 $J_n=\prod_{i=0}^n M_i$ への単射埋め込み $M\hookrightarrow J$ と $\lim^1 J_n=0$ による導来関手の同定（$H^0=\lim,\ H^1=\lim^1,\ H^{\ge 2}=0$）、複体の可算塔に対する総複体モデル（式 (13.3)）、および Mittag–Leffler 塔における安定像部分塔 $(I_n)$ と商塔 $(Q_n)$ の有限和 $x_n=\sum_{m\ge n}r_{n,m}z_m$ を用いた $\lim^1 M_n=0$ を証明する。
- **命題 C.10（交差の増分と Tor の連結射）**：可換環射 $R\to S$、$R$-加群 $M$、部分加群 $U,V\subseteq M$ に対し、$B=M/U\oplus M/V,\ Q=M/(U+V)$ とおくとき、自然同型 $(U_S\cap V_S)/(U\cap V)_S\cong\mathrm{coker}(\mathrm{Tor}_1^R(S,B)\to\mathrm{Tor}_1^R(S,Q))$（部分加群を保つ射に関する自然性含む）を証明する。
- **補題 C.11（有限表示からの Fitting イデアル）**：可換環 $R$ 上の有限表示加群 $M$ の表示 $R^a\xrightarrow D R^b\to M\to 0$ に対する $\mathrm{Fitt}_i(M)$（次数 $\le 0$ で全環、行列サイズ超過で零イデアル）の表示独立性、および任意の環準同型 $R\to R'$ に対する $\mathrm{Fitt}_i(M\otimes_R R')=\mathrm{Fitt}_i(M)R'$ を証明する。
- **補題 C.12（単純根の一意性と完備局所環）**：局所環 $(R,\mathfrak m)$ 上の多変数正方多項式系 $F\in R[z_1,\ldots,z_r]^r$ に対する Hensel 局所環の定義、剰余単純根（$\det J_F(\bar a)\ne 0$）を持ち上げる根の高々一意性（差の行列 $F(a)-F(b)=H(a,b)(a-b)$）、および自然写像 $R\to\varprojlim_n R/\mathfrak m^n$ が同型である完備局所環の Newton 列による Hensel 性を証明する。

### AC-11: 第12章 12.1–12.3（設定 12.1・定理 12.2・例 12.3・定理 12.4）

- **設定 12.1（相対的な変形問題）**：代数設定（任意可換環 $k$、小さい変数集合 $\Lambda$、$P=k[x_\lambda]$、任意イデアル $I$、$A=P/I$）、有限意味チャート（定理 6.5・命題 7.9・定義 8.5・定理 8.6・系 8.9 との接続、単元条件の逆元変数表示）、平方零拡大 $0\to M\to R'\xrightarrow\pi R\to 0$、およびスキーム点の持ち上げ集合と基底忘却 groupoid の持ち上げの区別を定義する。
- **定理 12.2（局所的な持ち上げと指定障害）**：任意の商環 $A=P/I$ と還元点 $x:A\to R$ に対し、原始残差から周囲持ち上げの選択によらない指定障害類 $\mathrm{ob}(x,R')\in\mathrm{Ext}^1_A(L_{A/k},M)$（式 (12.1)–(12.2)）を構成し、$\mathrm{ob}(x,R')=0\iff$ スキーム点持ち上げの存在、非空時の $\mathrm{Der}_k(A,M)$-torsor 性、表示変更比較との整合（補題 C.1 接続）、および設定 12.1 の有限意味チャートにおける固定データを保つ意味の持ち上げとの自然一致を証明する。
- **例 12.3（二乗、三乗、冗長な残差）**：$R=k[\epsilon]/(\epsilon^2),\ R'=k[\epsilon]/(\epsilon^3),\ x(t)=\epsilon$ に対し、$t^2=0$ は持ち上げ不能、$t^3=0$ は全持ち上げで残差 $0$（両者の原点接空間はともに 1 次元）、および冗長生成元 $(t^2,t^3)$ における関係式 $t[t^2]-[t^3]=0$ を証明する。
- **定理 12.4（意味の一次変形とヤコビ行列）**：設定 12.1 の有限型意味チャート・完全体 $k$ 上の有理点 $x$・近傍で長さ $r$ の正則列生成イデアル $I$ に対し、固定データを保つ 1 次変形と $\ker J_x$ の自然な一対一対応、滑らかさ $\iff \mathrm{rank}\,J_x=r$（補題 C.2 接続）、および冗長 Law 追加・別生成族変更に対するヤコビ行空間と式 (12.1) 比較の不変性を証明する。あわせて 12.3 節末尾の $xy=0$ における $(1,0)$ の滑らかさと $(0,0)$ の特異点性を証明する。

### AC-12: 第12章 12.4（定理 12.5・定理 12.6・巡回操作族・命題 12.7・二重複体・アフィン比較・例 12.8）

- **定理 12.5（局所的な持ち上げの差）**：有限順序付き包含被覆 $\mathcal U=(U_i\subseteq W)$ 上の持ち上げ前層 $\mathscr P$ と可換群前層 $M$（各被覆元・非空交差上で非空 $M$-torsor、空交差で $M=0, \mathscr P=*$、厳密 matching 全単射）に対し、選択独立な指定類 $[r]\in\check H^1(\mathcal U,M)$ を構成し、$[r]=0\iff \mathscr P(W)\ne\varnothing$ を証明する。
- **定理 12.6（SAGA：生成商・修復語・指定類の比較）**：$\mathcal U_\cap$ 上の独立な意味側構成（$S, F, R_{\mathrm{rep}}, M_{\mathrm{sem}}=F/R_{\mathrm{rep}}$）と方程式側構成（$O_E, \nu_{i,a}, \epsilon_{A,i,a}, I_{\mathrm{Ob}}^E, Q_E$）、比較写像 $\widetilde\chi:F\to Q_E$、および 6 仮定の下で、$\mathcal U_\cap$ 上の自然同型 $\Phi:M_{\mathrm{sem}}\xrightarrow{\sim}Q_E$ の生成、両側 Čech 指定類の一致、および厳密 matching 下での大域状態存在同値を証明する。
- **12.4 節の原始巡回操作族**：整数 $m\ge 2$ と有限有向グラフ（各被覆元が木・各非空交差が連結）上の巡回置換 $t$ による原始操作から、定理 12.6 の 6 仮定（二つの完全性 $\ker\widetilde\chi\subseteq R_{\mathrm{rep}},\ \mathrm{im}\,\widetilde\chi=Q_E$ と実際の状態の層条件を含む）すべてを外部仮定なしで証明し、さらに 4 頂点有向閉路での非零指定障害類 $-1\in\check H^1\cong\mathbb Z/m\mathbb Z$ と大域状態不存在を証明する。
- **命題 12.7（可換自己同型と二重次数）**：有効 descent を満たす持ち上げ groupoid、全順序付き有限包含被覆、局所対象 $p_i$、二重交差同型 $g_{ij}$、共役整合する可換自己同型層 $A$ に対し、三重交差 $c_{ijk}=g_{ij}g_{jk}g_{ik}^{-1}$ が Čech 2-コサイクルを定め、そのコホモロジー類の零性と $p_i$ 固定のまま $g_{ij}$ を補正して大域対象を構成できることとの同値を証明する。
- **12.4 節の二重複体とアフィン操作比較**：(1) 第 11 章の射影の核による全修復の二重複体 $\check C^p(\mathcal U,C^q)$ と総微分 $d_{\mathrm{Tot}}$（式 (12.3)）に対する内部複体からの擬同型、および (2) 係数環 $k$ 上の有限自由アフィン操作の平方零持ち上げにおける相対セル複体 $C_M^\bullet$（次数シフト $D^\bullet$）と基礎環 $k_{\mathrm{fix}}$ 上の定理 12.2 余接複体指定障害類の一致を証明する。
- **例 12.8（局所的な持ち上げの非自明な torsor）**：交互列 $a_{2j}=1, a_{2j+1}=0$ における開被覆 $D(2), D(3)$ 上の局所解と非零差 $[-1/3]\in\mathbb Z[1/6]/\mathbb Z[1/2]$ を構成し、AC-17（命題 13.7）へ接続する。

### AC-13: 第12章 12.5–12.6（定理 12.9・例 12.10・定理 12.11）

- **定理 12.9（原始 Law の導来交差）**：第 5 章の共通周囲環 $B$ 上の二つの原始 Law 族の残差イデアル $I_1,I_2\subseteq B$ と $A_i=B/I_i$ に対し、導来テンソル積 $A_1\otimes_B^{\mathbf L}A_2$ の式 (12.4)（$H^0=B/(I_1+I_2),\ H^{-j}=\mathrm{Tor}_j^B(A_1,A_2),\ \mathrm{Tor}_1^B(A_1,A_2)\cong(I_1\cap I_2)/(I_1I_2)$）、正次数 Tor 消滅と古典的交差への擬同型の同値、$B$-平坦性および $B$・$B/I_2$ 双方での正則列生成による十分条件（補題 C.3 接続）、ならびに平坦環射 $B\to B'$ との可換性を証明する。
- **例 12.10（共通解と追加の交差構造）**：体 $k$ 上で $B=k[t], I_1=I_2=(t)$ における古典的交差の存在と非零 $\mathrm{Tor}_1^B\cong k$、および対照的な $B=k[x,y], I_1=(x), I_2=(y)$ における全正次数 Tor 消滅を証明する。
- **定理 12.11（部分変更での恒等的保存）**：任意可換環 $k$ 上の自由パラメータチャート $k[t_1,\ldots,t_m]$ 上の残差イデアル $J$ と $0\le r\le m$ に対し、高々 $r$ 個の変更パラメータだけを残した全部分チャートでの Law の恒等成立と式 (12.5) の squarefree 積イデアルへの包含（$r=m$ で零イデアル）との同値を証明する。あわせて 12.6 節末尾の台の大きさと消滅次数の区別例（$t^2, t^3, \mu\delta, \mu\delta(1-\rho)$ の基準点 $\rho=0$ vs $\rho=1$）を証明する。

### AC-14: 第12章 12.7–12.8（定理 12.13・例 12.14・設定 12.15・定理 12.16・例 12.17）

- **定理 12.13（Law 生成余法係数による一次持ち上げ）**：可換環の層 $\mathcal O$ を持つ site と有限ファイバー積を持つ有限順序付き被覆 $\mathcal U=(U_i\to W)$ 上で、Law の局所残差が生成するイデアル層 $\mathcal I$ から層の商による完全列 $0\to\mathcal N=\mathcal I/\mathcal I^2\xrightarrow\iota\mathcal E=\mathcal O/\mathcal I^2\xrightarrow\pi\mathcal Q=\mathcal O/\mathcal I\to 0$（式 (12.6)）を構成し、局所持ち上げ可能な指定切断 $s\in\mathcal Q(W)$ に対する選択独立な指定類 $\partial_{\mathcal U}(s)\in\check H^1(\mathcal U,\mathcal N)$（式 (12.7)）、その零性と大域一次持ち上げ存在の同値、非空時の $\mathcal N(W)=\check H^0(\mathcal U,\mathcal N)$-torsor 性、および $\partial_{\mathcal U}$ の準同型性を証明する。
- **例 12.14（同じ周囲環における余法係数の零と非零）**：6 点有限位相空間 $X$、3 開集合被覆 $U_0,U_1,U_2$、係数環 $R=\mathbb F_2\times\mathbb F_2[\epsilon]/(\epsilon^2)$ の局所定数層 $\mathcal O$、および $e=(1,0), \eta=(0,\epsilon)$ に対し、式 (12.8)（$\check H^1(\mathcal U,\mathcal I_e/\mathcal I_e^2)=0,\ \check H^1(\mathcal U,\mathcal I_\eta/\mathcal I_\eta^2)\cong\mathbb F_2$）、後者でも $\partial_{\mathcal U}$ の像全体が $0$ であること、および非空持ち上げ集合の $\mathbb F_2\eta$-torsor 性を証明する。
- **設定 12.15（多重パラメータと残差係数）**：任意体 $k$ 上の有限表示 $A=k[x_1,\ldots,x_n]/I$ と点 $a:A\to k$ に対する $V,E,J,T,O$ および単項式展開による対称双線形 $B_f$・対称三重線形 $C_f$（$2,6$ での除算なし）と $T$ 上の $\overline B(v,w)\in O$ を構成する。
- **定理 12.16（三重障害集合と不定性）**：3 方向 $v_1,v_2,v_3\in T$ に対し、項目 1（各ペアの $k[\epsilon_i,\epsilon_j]/(\epsilon_i^2,\epsilon_j^2)$-点存在 $\iff \overline B(v_i,v_j)=0$）、項目 2（ペア補正 $w_{ij}$ による残差 $r_w\in E$ と全選択の集合が剰余類 $\mathfrak o_3(v_1,v_2,v_3)=[r_w]+U_v$ であること）、項目 3（$R_3$-点存在 $\iff 0\in\mathfrak o_3(v_1,v_2,v_3)\iff [r_w]\bmod U_v=0\in O/U_v$）、項目 4（多項式表示変更の下での $\overline B(v_i,v_j), [r_w], \mathfrak o_3, U_v$ の対応；補題 C.1 接続）を任意標数で証明する。
- **例 12.17（全ペアが可能でも三者は持ち上がらない）**：原点における $x_1x_2x_3-y^2=0$ と一次方向 $(-\epsilon_1,\epsilon_2,\epsilon_3,0)$ に対し、全ペア可能だが任意体上で三者持ち上げ不能であること、離散変更 $(-1,1,1)$ の全ペア可能と $\mathbb Z,\mathbb R,\mathbb F_3$ 不能 vs $\mathbb C$ 可能の対比、および標数 2 の $x^2=0$ における混合係数 $B=0$ と $k[\epsilon]/(\epsilon^3)$ 持ち上げ不能の対比を証明する。

### AC-15: 第12章 12.9–12.10（命題 12.18・例 12.19・命題 12.20・定理 12.21・例 12.22・命題 12.23）

- **命題 12.18（周回・共役・補正からの貼り合わせ）**：有効 descent を満たす実現 groupoid 族と全順序付き有限包含被覆 $(U_i)$ 上の $(p_i,g_{ij})$ に対し、自己同型層 $A_i$、共役 $\psi_{ij}$、周回 $c_{ijk}=g_{ij}g_{jk}g_{ik}^{-1}$ の二恒等式（$\psi_{ij}\psi_{jk}=\mathrm{Ad}(c_{ijk})\psi_{ik}$ および $c_{ijk}c_{ikl}=\psi_{ij}(c_{jkl})c_{ijl}$）、補正 $g'_{ij}=a_{ij}g_{ij}$ に対する $c'_{ijk}=a_{ij}\psi_{ij}(a_{jk})c_{ijk}a_{ik}^{-1}$、昇順添字 $i<j<k$ の十分性と貼り合わせ必要十分条件、補正後整合族の groupoid と局所 $p_i$ 同型な大域対象の充満部分 groupoid の圏同値、および可換化による命題 12.7 の回復を証明する。
- **例 12.19（統合先の存在は別の条件である）**：7 対象の包含圏 $\{\varnothing,\{1\},\{2\},\{3\},\{1,2\},\{1,3\},\{2,3\}\}$ において、全自己同型が恒等かつ全 2 者組に共通上界が存在するが 3 者の図式補完が存在しないことを証明する。
- **命題 12.20（指定された一次要求の障害）**：任意体 $k$ 上の $F\in k[t,z]^r$ と解 $(t_0,z_0)$、指定要求 $t=t_0+\epsilon\tau$ に対し、$k[\epsilon]/(\epsilon^2)$ 上の内部係数持ち上げ存在 $\iff [J_t\tau]=0\in\mathrm{coker}\,J_z$、非空時の $\ker J_z$-torsor 性、および定理 12.2 の余接複体障害零判定との一致を証明する。
- **定理 12.21（標準的な滑らかなチャートでの要求実現）**：可換環 $B$ 上の標準的な滑らかなチャート $A=(B[u,z]/(F_1,\ldots,F_r))[\Delta^{-1}]$ に対し、(1) べき零イデアル $N\subset R$ に対する持ち上げ存在と自由係数 $u$ 指定時の $z$ の一意性（$s=0$ の標準 étale 特例含む）、(2) Hensel 局所環 $R$ と $N\subseteq\mathfrak m_R$ での同様の結論および完備局所環への適用（補題 C.12 接続）、(3) 局所化前の環 $A_0=B[u,z]/(F)$ における $\mathrm{Fitt}_s(\Omega_{A_0/B})$ の $r$ 次小行列式イデアル表示、開集合 $D(\mathrm{Fitt}_s(\Omega_{A_0/B}))$ の標準滑らかチャート被覆、および任意基底変更との可換性（補題 C.11 接続）を証明する。あわせて 12.10 節末尾の 2 反例（$B=k[t]/(t^2)$ での基礎要求 $t^2=0$ 違反、および $B=\mathbb Z, A=\mathbb F_p$ における $\mathrm{Fitt}_0(\Omega)=A$ かつ $\mathbb F_p\to\mathbb Z/p^2$ 不存在）を証明する。
- **例 12.22（同じ公開挙動と異なる将来要求）**：$xy=t$ の 2 修復点 $(1,0)$ と $(0,0)$ が全公開操作語で同一観測 $q+n$ を与えながら、要求 $t=\epsilon$ に対し前者は持ち上がり後者は持ち上がらないこと（$\mathrm{coker}\,J_z$ が $0$ vs $k$）、および任意標数での $x^3=0$ の $k[\epsilon]/(\epsilon^3)$ 延長可能・$k[\epsilon]/(\epsilon^4)$ 延長不能を証明する。
- **命題 12.23（理論を変えて取り除く障害と失う方向）**：$k[x,y]/(xy)\to k[x]$（$y=0$ の追加）の原点における接空間射 $u\mapsto(u,0)$（非全射）と一次持ち上げ障害空間 $0$ vs $k$ を計算し、この射が表示同値でないことを証明する。

### AC-16: 第13章 13.1–13.3（設定 13.1・定理 13.2・定理 13.3・構成 13.4・定理 13.5）

- **設定 13.1（すべての宣言を覆う部分理論）**：有限 arity の署名と有限長 Law からなる小さい理論 $\mathbb T$ の filtered 部分理論族 $(\mathbb T_i)_{i\in I}$、native モデル圏 $\mathcal A_i$ と制限関手 $r_{ji}:\mathcal A_j\to\mathcal A_i$（担体全体・全射・固定条件・許容規則の同時制限）を定義する。
- **定理 13.2（すべての対象・すべての射の復元）**：設定 13.1 の下での逆極限圏への比較関手 $\mathcal A_{\mathbb T}\to\varprojlim_i\mathcal A_i$（式 (13.1)）の圏同型、および固定データ・局所許容規則の保存を証明する。あわせて 13.1 節末尾の「値の問い合わせ断片」からの操作・Law・射の復元条件（および無限担体上の有限台プロファイル記録の補完）を証明する。
- **定理 13.3（非空有限解集合からの大域存在）**：小さい cofiltered 図式 $S:I\to\mathrm{Set}$ ですべての $S_i$ が非空有限集合なら $\varprojlim_i S_i$ が非空であること（Tychonoff / 有限離散積のコンパクト性と有限交差性による証明、および定理 13.2 との合成による大域解復元）、ならびに非空集合の可算全射塔の逆極限が非空であることを証明する。
- **構成 13.4（原始修正からの複体の塔）**：すべてのセルを覆う可算閉部分表示の増大列 $K_0\subseteq K_1\subseteq\cdots$（小さい無限表示、各経路・書換え列は有限長）に対し、式 (11.1)–(11.3)・補題 11.3・定理 11.5 の成分ごとの成立と大域複体 $D\cong\lim D_n$、および全射遷移写像条件を構成・証明する。
- **定理 13.5（追加整合障害の完全列）**：構成 13.4 で各次数遷移が全射のとき、自然な擬同型 $D\simeq R\!\lim D_n$（式 (13.3) の標準モデル）とすべての次数 $q$ での短完全列 $0\to\lim^1 H^{q-1}(D_n)\to H^q(D)\to\lim H^q(D_n)\to 0$（式 (13.2)）、および Mittag–Leffler 条件による $\lim^1 H^{q-1}(D_n)=0$（付録 C.4 接続）を証明する。

### AC-17: 第13章 13.4–13.5（例 13.6・命題 13.7・例 13.8・命題 13.9）

- **例 13.6（すべての操作からの変更の分類）**：[例 7.11](../aat/algebraic_geometric_theory/part_3/chapter_7_semantic_changes_and_composition.md#75-幾何的表現の条件と元の変更への回復) の protocol（Part 3 の実装へ接続）に対する $A^0\to A^a$ の全意味射と式 (13.4)（$c_n-2c_{n+1}=a_n$）の解の対応、アフィンスキーム $Y_a=\mathrm{Spec}\,R[c_0,c_1,\ldots]/(c_n-2c_{n+1}-a_n)$ による表現、および有限段のアフィン直線と遷移 $c_n=2c_{n+1}+a_n$ を証明する。
- **命題 13.7（同じ指定類の三つの表示）**：$R=\mathbb Z$、交互列 $a_{2j}=1, a_{2j+1}=0$ に対し、(1) 全有限段の整数解存在・$\mathbb Z$ 上大域解不存在・開被覆 $D(2),D(3)$ 上の大域解存在、(2) $G$-torsor $Y_a$ の Čech 類 $[c^V-c^U]=[-1/3]\in\check H^1(\{U,V\},G)=\mathbb Z[1/6]/\mathbb Z[1/2]$（式 (13.5)、位数 3 の非零類）、(3) 複体塔 $D_n$ と大域複体 $D$ における $H^1(D)\cong\lim^1(\mathbb Z,\times 2)\cong\mathbb Z_2/\mathbb Z$（式 (13.6)）での指定類 $[a]=[-1/3]$、単射準同型 $\mathbb Z[1/6]/\mathbb Z[1/2]\hookrightarrow\mathbb Z_2/\mathbb Z$ と短完全列の接続準同型による Čech 類との一致、(4) 原始拡大 $E_a$（$\mathrm{Ext}^1_{\mathbb Z}(\mathbb Z[1/2],\mathbb Z)$）と普遍変更族 $S\to A$・全余接複体 $L_{A/S}$ による平方零拡大 $\mathbb Z[\epsilon]/(\epsilon^2)\to\mathbb Z$ 持ち上げ障害との完全一致、の 4 部を証明する。
- **例 13.8（追加障害の消滅と有限決定）**：$D_n=\mathbb Z^n$（末尾射影）で $\lim^1 D_n=0$ かつ $\lim D_n=\mathbb Z^{\mathbb N}$ だが、任意の $N$ に対し第 $N$ 段まで一致して以後異なる 2 つの大域列が存在することを証明する。
- **命題 13.9（安定した塔での有限決定）**：ある段 $N$ 以後の遷移写像 $r_{n,n+1}$ がすべて全単射なら $\lim S_n\to S_N$ が全単射であり、定理 13.2 の原始復元と合わせて第 $N$ 段の解が一意な大域解を決定することを証明する。

### AC-18: 集約入口・監査登録・CI・全体性能確認

- `Formal/SHIGURE/Part4.lean` が `Formal/SHIGURE/Part4/**` の全公開モジュールを import し、`Formal/SHIGURE.lean` が `Formal.SHIGURE.Part4` を import して全宣言に到達可能であること。
- AC-01〜AC-17 の全主定理・命題・補題・系・具体例の定理が、`Formal/SHIGURE/AxiomAudit/Part4*.lean` に登録され、`Formal/SHIGURE/AxiomAudit.lean` から集約されていること（既存 Part 1–3 の監査ファイルは変更しない）。
- 固定 commit の `main` 上で `.github/workflows/lean.yml` の `SHIGURE build and kernel audit` ジョブが全項目（孤立 import 検査、`lake build +Formal.SHIGURE`、全宣言の構文・標準公理依存検査、異常系テスト、カーネル公理監査）に成功し、単体ファイルの elaboration + カーネル確認時間が 30 秒以内かつ既定 `maxHeartbeats` 原則を満たしていること。

---

## 5. Failure Contract（本作業での失敗判定条件）

次のいずれかに該当した場合、該当 PR または PRD 完了判定を **不合格（Reject / 未達）** とする。

1. `Formal/SHIGURE/**` または `Formal/SHIGURE.lean` に `Formal.AG`、`Formal.Util`、`ResearchLean` への import、または `axiom` / `admit` / `sorry` / `unsafe` / `native_decide` / `debug.skipKernelTC` が 1 件でも存在する。
2. AC-01〜AC-17 のいずれかの定義・構成・設定・証明付き主張・具体例（付録 C.1/C.3/C.4 の標準構成・無番号証明事項および節内の明示主張・無番号反例を含む）が未実装・未証明、または監査モジュールへ未登録である。
3. 数学本文（第10–13章・付録 C）にない material premise を追加したまま未解消で閉じる、結論を弱化する、対象を無断で縮小する（例：任意体を有限体や標数 0 へ限定、任意可換環を非零環・体へ限定、任意集合・filtered 圏・無限表示を有限化、非空性を無断仮定）、または wrapper / alias / repackage で通している。
4. 結論相当の性質を定義フィールドや構成選択に埋め込む definitional escape（例：設定 11.1 で $d^2\delta=0$ を直接仮定する、定理 12.6 で意味側商 $M_{\mathrm{sem}}$ を方程式側 $Q_E$ の引き戻しで定義する、補題 C.12 で Hensel 性を自明化する等）、または mathlib・既存 Part 1–3 の構成と接続しない閉じたラッパーで済ませている。
5. PRD 完了前に、本 PRD への参照がリポジトリ内の他文書・コードに残っている、または恒久規律の更新漏れがある。

---

## 6. 対象外（Non-Goals）

- 数学本文第IV部で将来の研究課題として明記された次の 4 問題：
  - **問題 10.11**（実現クラスと一般規則の局所性：一般実現方式の descent 決定、無限表示複製実現の同時分裂条件、一般 $H,V$ の witness descent と存在条件の分離）
  - **問題 11.19**（射影の核が可換でない修復：非可換核・非線形原始操作に対する修復 groupoid 生成と比較。なお、本文が関連構成として挙げる命題 12.18・例 12.22 は AC-15 に含む）
  - **問題 12.12**（一般の非線形・非可換な持ち上げ比較：一般の $\mathcal M,\mathcal C,\mathcal F$ での修復 groupoid と変形複体比較、巡回操作族を越える SAGA 完全性、非可換自己同型の単一可換 $H^2$ 帰着条件。なお、本文が先行構成として挙げる定理 12.16・命題 12.18 は AC-14・AC-15 に含む）
  - **問題 13.10**（相対再構成と検査規則：第 22–23 章側の再構成・有限決定、非可算共終塔に対する高次 $R^p\!\lim$、非全射制限の写像錐計算）
- 付録 C のうち第V部で用いる節（**C.5–C.7**：補題 C.4、定理 C.5、補題 C.6、定理 C.7、例 C.8、命題 C.9）。
- 第V部以降（第14–24章、付録 D–E）の形式化。
- 既存の `Formal/AG/`、`Formal/Util/`、`research/lean/`、ツール群（`tools/`）、公開面（`website/`）、および `.github/workflows/lean.yml` の改修。

---

## 7. 実装計画（依存順と並列トラック）

実装・査読・統合・完了処理の手順は `$lean-prd-loop` に従う。本 PRD 固有の AC 依存順は次のとおりとする。

- **Track A（第10章：2 方向 descent）**：**AC-01**（10.1）→ **AC-02**（10.2–10.3）→ **AC-03**（10.4–10.5）
- **Track B（第11章：アリアドネ — Track A と並行可）**：
  - **AC-04**（11.1–11.2）→ **AC-05**（11.3–11.5）→ **AC-06**（11.6–11.8：定理 11.12 の線形生成不変性で AC-05 へ接続）→ **AC-07**（11.9）・**AC-08**（11.10–11.12：構成 11.20・系 11.25 で AC-06 へ接続）を並列（AC-08 の定理 11.21–11.24 本体は AC-04 完了後から先行可）
- **Track C（付録 C 基礎 + 第12章 — 付録 C は Track A/B と並行先行可）**：
  - **AC-09**（付録 C.1–C.3）・**AC-10**（付録 C.4, C.8, C.9）を並列先行
  - **AC-11**（12.1–12.3）・**AC-13**（12.5–12.6）を並列
  - **AC-12**（12.4：AC-01, AC-04, AC-11 に接続）・**AC-14**（12.7–12.8：設定 12.15・定理 12.16 で AC-11 に接続）を並列
  - **AC-15**（12.9–12.10：AC-01, AC-10, AC-11, AC-12 に接続）
- **Track D（第13章：有限断片から大域へ）**：
  - **AC-16**（13.1–13.3：AC-04, AC-10 完了後）→ **AC-17**（13.4–13.5：AC-09, AC-11, AC-12, AC-16 完了後）
- **統合**：**AC-18**（`Part4.lean`・`SHIGURE.lean`・`AxiomAudit/Part4*.lean`・CI・全体性能確認）

---

## 8. 停止条件

`$lean-prd-loop` の停止条件および [Lean 品質基準](../aat/lean_quality_standard.md) §5.3 に従う。
