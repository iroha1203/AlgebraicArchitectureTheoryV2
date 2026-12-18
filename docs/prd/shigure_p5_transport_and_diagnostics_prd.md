# SHIGURE Lean 形式化 PRD（第V部：輸送・比較・診断 + 付録C（C.5–C.7）・付録D）

| 項目 | 内容 |
| --- | --- |
| 状態 | Draft |
| 対象配置 | `Formal/SHIGURE.lean`, `Formal/SHIGURE/Part5.lean`, `Formal/SHIGURE/Part5/**`, `Formal/SHIGURE/AxiomAudit/Part5*.lean`, `Formal/SHIGURE/AxiomAudit.lean` |
| 親計画 Issue | GitHub Issue `#6439` |
| 数学本文（Tier 1 参照先） | [第14章](../aat/algebraic_geometric_theory/part_5/chapter_14_transport_along_readings_and_coefficients.md), [第15章](../aat/algebraic_geometric_theory/part_5/chapter_15_generated_comparisons_and_normalization.md), [第16章](../aat/algebraic_geometric_theory/part_5/chapter_16_diagnostic_families_and_obstruction_comparison.md), [付録C](../aat/algebraic_geometric_theory/appendix_c_homological_constructions.md)（C.5–C.7）, [付録D](../aat/algebraic_geometric_theory/appendix_d_finite_roots_and_stalks.md)（D.1–D.6）, [共通記号](../aat/algebraic_geometric_theory/notation.md) |
| 適用ガイドライン | [AAT guideline](../aat/guideline.md), [Lean 品質基準](../aat/lean_quality_standard.md), [Workflow guideline](../workflow/guideline.md), [PRD guideline](guideline.md), [語彙ルール](../workflow/vocabulary.md) |
| 実行ループ | `$lean-prd-loop` |
| CI 変更要否 | 不要（既存の `.github/workflows/lean.yml` ジョブ `SHIGURE build and kernel audit` が `Formal/SHIGURE/**`、`Formal/SHIGURE.lean`、`Formal/SHIGURE/AxiomAudit/**` を自動対象とする） |

---

## 1. 問い

> 既存の `Formal/SHIGURE/Part1/**`〜`Part4/**` および現行の `Formal/SHIGURE` 独立 CI・分割公理監査基盤の上で、`Formal/AG/`・`Formal/Util/`・`research/lean/ResearchLean/` を一切 import せずに、数学本文の第V部（第14–16章）、付録 C（C.5–C.7）、および付録 D（D.1–D.6）のすべての定義・構成・設定（18 件）、番号付き証明付き主張（45 件、ならびに節内の明示構成・比較・適用主張）、および番号付き具体例（17 件、ならびに本文中の無番号具体例・反例）を、仮定の追加や結論の弱化なしに Lean カーネルで検証できるか。

---

## 2. 現状診断

- 数学本文 `docs/aat/algebraic_geometric_theory/` において、第V部（第14–16章、2,179 行）、付録 C（C.5–C.7、170 行）、および付録 D（D.1–D.6、261 行）は、第I–IV部の構造・モデル・宣言被覆・係数変更・モジュライ商スタック $[X_{\boldsymbol n}/G_{\boldsymbol n}]$・条件付き変更族 $\mathcal F^\partial_{a,H,V}$・アリアドネ相対複体・Tor と交差の増分（命題 C.10）・Čech 障害の上に、以下を構成する：
  - **第14章（reading と係数に沿う輸送）**：複製・テンソル・有限局所自由多項式の 3 方式での理論引き戻しと係数変更の自然同型 $\chi_{b,u,A}:B_bu^*A\xrightarrow{\sim}u^*B_bA$、完全な reading に対する強い opcartesian 輸送 $e_!\dashv e^*$ と図式・記録・合成整合、単一可変 sort 出力の多重線形等式理論に対するテンソル拡張・スカラー制限随伴 $B_b\dashv U_b$ および理論解釈左随伴 $L_u^R\dashv u_R^*$ と混合比較、条件付き解族 $\mathcal F^\partial_{a,H,V}$ の輸送と圏同値判定（完全 reading・protocol 辺忘却・多項式制約係数変更への適用）、ならびに線形定義域の交差増分（命題 C.10 接続）・部分操作値降下の Tor 判定・平坦変更での交換性。
  - **第15章（生成比較と正規化）**：第14章の随伴正方形から生成する Beck–Chevalley mate $\alpha:D\Rightarrow V$ と正方形合成・非可逆混合例、冪等射・Karoubi 圏 $\mathrm{Kar}(\mathcal E)$・正規化分解 $\beta=d\alpha$、冪等付き比較圏と正規化関手 $\mathcal N$、中心化群積から作る群準同型 $r:G\to Q$ による適合性反映と右 $L$-torsor 持ち上げ分類、群切断ずれと非可逆変更の矢印圏 core 2-ファイバー、同型比較の端点観測核分類 $\Psi:K/L\xrightarrow{\sim}K_Y$、および自然性の非自動性反例。
  - **第16章（診断の族と障害の比較）**：有限支持と Law 値診断複体 $D_q^\bullet$・原始セル比較からのコチェイン写像 $F_m$・宣言被覆細分構成、写像錐と 2 段階比較の 6 項完全列・相殺写像、順像係数複体 $P^\bullet$ と局所ファイバー適合空間 $\mathscr R$・連結射 $\tau$ の 5 項完全列、有限根スキーム上の小 étale 層複体 $\mathscr D_B^\bullet$ と値の合流 Mayer–Vietoris 列、原始生成元と関係から作る局所 $M$-torsor 不一致の可視閉路零性反映、双対完全ペアリング・有限 Hilbert 複体上の Hodge 分解と最小残差、写像錐による指定補正の持ち上げと残差、支持を保つ基本変形（三角形追加・辺分割再三角形化・両逆パターン復元）の明示的鎖ホモトピー同値、実セル交差による Mayer–Vietoris 列と大域一次比較の蛇の補題分類、Source 別全組複体の $H^1$ 消滅、構成可能な診断次元の実現と pseudo-coherent 導来ファイバーとの対比、整数修復行列と元比較を保持する有限素数冪零性反映、ならびに原始自己準同型のスペクトル根診断と商スタック降下・モノドロミーによる根の選択。
  - **付録 C（C.5–C.7）**：有限自由整数複体の整数多項式 $Q(t)$ による分母・ねじれ上界 $g_n=\det'(A^\top A)$ と有限素数冪整数修復判定、飽和部分格子と直交射影の体積積公式、ねじれと調和レギュレータの交互積公式、2 種の規格化確認例、および整数周期による非零調和ノルム下界 $L^{-1}$。
  - **付録 D（D.1–D.6）**：小 étale site 上の定数層・厳密局所環 $A^{\mathrm{sh}}$ を用いた分裂および一般モニック多項式の有限根スキームの茎同型・基底変更・閉埋込み制限、アフィンチャート間の貼り合わせ、局所閉集合指示関数と有限値診断次元の原始実現、pseudo-coherent 複体の一次 Betti 数上半連続性と実現不能性、原始自己準同型のスペクトル診断の商スタック $[X_{\boldsymbol n}/G_{\boldsymbol n}]$ への降下、ならびに有限 étale 閉部分スキームにおけるモノドロミー固定点と大域切断の一対一対応・2 根交換例。
- `Formal/SHIGURE/` 配下には第I部（`Part1/**`）、第II部（`Part2/**`）、第III部（`Part3/**` + `Part3.lean`）、第IV部（`Part4/**` + `Part4.lean`）、および分割済み公理監査構造（`AxiomAudit/**` + 薄い集約入口 `AxiomAudit.lean`）が完了・マージ済みであり、`.github/workflows/lean.yml` の `SHIGURE build and kernel audit` ジョブが孤立 import 検査、`lake build +Formal.SHIGURE`、全宣言の構文・標準公理依存検査、およびカーネル公理監査を自動実行する。
- Lean 環境は `leanprover/lean4:v4.28.0` / `mathlib v4.28.0` であり、`Formal/SHIGURE/Part5/` および `Formal/SHIGURE/Part5.lean` は未作成である。

---

## 3. 全体設計と不変条件

### 3.1 完全独立の不変条件（`Formal/AG` 等との非依存）

- `Formal/SHIGURE/**` および `Formal/SHIGURE.lean` が import できるのは `Mathlib.*`、`Std.*`、`Lean.*`、`Formal.SHIGURE.*`（`AssertStandardAxiomsTest` を除く）のみとする（既存の `check_shigure_imports.lean` による機械検査を維持する）。
- `Formal/SHIGURE/Part5/**` からは既存の `Formal/SHIGURE/Part1/**`〜`Part4/**`（定理 2.4、第 3 章有限被覆、第 4 章の複製・テンソル・係数変更・命題 4.10、第 5 章の Lawful locus、第 6 章の実現スキーム・生成元付き実現・商スタック $[X_{\boldsymbol n}/G_{\boldsymbol n}]$・式 (6.4) フレーム右作用、設定 7.1・多項式実現、定義 8.5・構成 8.8・例 8.7、定理 9.8・定理 9.20、定理 10.6、第 11 章のアリアドネ塔・設定 11.1・式 (11.1)–(11.3)・構成 11.20・定理 11.21–11.22、定理 12.5、補題 B.1、付録 C.3 の Tor・命題 C.10 等）を直接再利用して接続する。
- `Formal/SHIGURE/AxiomAudit/` の既存 Part 1–4 監査ファイルは編集せず、新規モジュール `Formal/SHIGURE/AxiomAudit/Part5*.lean` を追加し、`Formal/SHIGURE/AxiomAudit.lean` に import を追加する（[AAT guideline](../aat/guideline.md#shigure-の形式化) に従う）。
- `Formal.lean`、`Formal/AG/`、`Formal/Util/`、`research/lean/`、`.github/workflows/lean.yml` は本 PRD では変更しない。

### 3.2 数学本文との整合・mathlib 接続・Lean 品質・ビルド性能規律

- すべての新規宣言は [Lean 品質基準](../aat/lean_quality_standard.md) に従う：
  - **§1.1 material premise の三分類申告**：PR 本文で各定理の仮定を「本文由来（部・定理番号つき）」「解消済み（解消宣言名つき）」「未解消」に分類して申告する。未解消仮定を持つ定理は本 PRD の完了根拠としない。
  - **§1.2 premise 使用性**：未使用引数を残さない。
  - **§1.3–§2.3 API 接続義務と mathlib 重複実装の禁止**：
    - mathlib v4.28.0 に存在する概念（`CategoryTheory`, `CategoryTheory.Adjunction`, `CategoryTheory.Idempotents.Karoubi`, `CategoryTheory.Limits`, `CategoryTheory.Sites`, `CategoryTheory.Sheaf`, `HomologicalComplex`, `TensorProduct`, `TensorAlgebra`, `LinearMap`, `InnerProductSpace`, `Matrix`, `Matrix.det`, `Matrix.charpoly`, `Polynomial`, `AlgebraicGeometry.Scheme`, `AlgebraicGeometry.Etale`, `IsLocalRing`, `IsSeparablyClosed`, `IsAlgClosed`, `Subgroup`, `QuotientGroup`, `Equiv.Perm`, `ZMod`, `Ideal.Quotient.chineseRemainder` 等）はそのまま用いるか、やむを得ず別表現を選ぶ場合は `Implementation notes` に理由を明記し comparison 同値・関手・同型で直接接続する。
    - reading 底圏・強い opcartesian 輸送、多重線形等式理論の自由木加群と最小操作イデアル、Beck–Chevalley mate、冪等付き比較圏・非可逆変更 2-ファイバー、Law 値診断複体・順像係数複体・局所ファイバー空間 $\mathscr R$、有限 Hilbert 複体と調和レギュレータ、小 étale site 上の定数層・厳密局所環 $A^{\mathrm{sh}}$・有限根スキーム・スペクトル根診断と商スタック降下、およびモノドロミー torsor は `Formal/SHIGURE/Part5/` 内に小さく定義し、mathlib および `Part1`–`Part4` との明示的な同値・接続定理を備える。
  - **§1.4 instance ペア**：新規の `Prop` 述語・完全性・反映条件・可逆性・可視閉路条件・基本変形逆パターン・整数修復可解性・上半連続性・大域根切断存在に対し、肯定・否定の双方の witness を備える（本文の番号付き 17 例および無番号具体例・反例を直接形式化する）。
  - **§2.1–§2.5**：小さい定義、data と `Prop` の分離、definitional escape 禁止、API 設計規律（mathlib 準拠：公開の主要定義に `ext` / `@[simps]` / constructor / destructor / 特徴づけ補題を定義と合わせて提供）、自明でない表現選択への `Implementation notes` 記載。
  - **§4.1 標準公理検査**：許容するカーネル公理は `propext`, `Classical.choice`, `Quot.sound` のみ。`axiom`, `admit`, `sorry`, `unsafe`, `native_decide`, `debug.skipKernelTC` を禁止する。
- **基礎環・診断係数環・標数・スキームの規約**（[共通記号](../aat/algebraic_geometric_theory/notation.md)・第14–16章・付録 C.5–C.7・付録 D）：
  - 基礎環 $k$、実現係数環 $R, R', S$、および診断係数環 $\Lambda$ は明確に分離して扱う（特に第16章・付録 D の幾何標数と診断係数の可逆性・体条件を混同しない）。
  - 本文が任意可換環を置く主張（定理 14.2、補題 14.6a–命題 14.6c、定理 14.13–命題 14.16、定理 16.22、補題 16.26、補題 D.1、補題 D.2、補題 D.6、定理 D.8 等）では零環を含め任意可換環で証明し、体・$\mathbb Q$・$\mathbb R$・$\mathbb C$・$\mathbb Z$・標数 $\ne 2$ が必要な箇所でのみ本文どおり仮定する。
  - 空集合・空支持・空スキーム（$m=0$、$P=1$、$r=0$）・零次元格子（体積 $1$）・空積（$1$）・ループおよび平行辺・重複出現セルを除外しない。
- **Lean build 運用（hard rule）とビルド性能**：
  - [AAT guideline](../aat/guideline.md) の Lean build 運用に従い、サブエージェントの `lake build` は全面禁止とし、ローカル確認は単一ファイル `lake env lean <target-file>` および親による対象モジュール `lake build <module>` とする。フル `lake build` は CI（`lake build +Formal.SHIGURE`）で行う。
  - 広域 `import Mathlib` を禁止し、上流の共通定義ファイルを薄く保って下流へ横に広げる構成を採る。`set_option maxHeartbeats` の引き上げに頼らず既定値（`200000`）を原則とし、具体例・反例は本体モジュールと別ファイルへ分離する。単体ファイルの elaboration + カーネル確認が 30 秒を超える場合は抽象補題へ分解する。

### 3.3 推奨モジュール配置

```text
Formal/
├── SHIGURE.lean
└── SHIGURE/
    ├── AxiomAudit.lean
    ├── AxiomAudit/
    │   └── Part5*.lean                             -- 第V部トピック別の新規監査モジュール群
    ├── Part1/ ...
    ├── Part2/ ...
    ├── Part3/ ...
    ├── Part4/ ...
    ├── Part5.lean                                  -- 第V部 集約入口
    └── Part5/
        ├── Transport/
        │   ├── PullbackBaseChange.lean             -- 第14章 14.1: 設定 14.1, 定理 14.2, 例 14.3
        │   ├── ExactOpcartesian.lean               -- 第14章 14.2–14.3前半: 構成 14.4, 定理 14.5, 系 14.5a, 命題 14.6
        │   ├── MultilinearLeftAdjoints.lean        -- 第14章 14.3後半: 補題 14.6a, 構成 14.6b, 命題 14.6c
        │   ├── ConstrainedFamilyTransport.lean     -- 第14章 14.4–14.5: 例 14.7, 14.8, 設定 14.9, 定理 14.10, 系 14.10a, 構成 14.10b, 14.10c
        │   └── LinearDomainTor.lean                -- 第14章 14.6: 定理 14.13, 例 14.14, 命題 14.15, 命題 14.16
        ├── Normalization/
        │   ├── BeckChevalleyMate.lean              -- 第15章 15.1: 設定 15.1, 定理 15.2, 例 15.2a
        │   ├── IdempotentKaroubi.lean              -- 第15章 15.2: 定義 15.3, 定理 15.4, 例 15.5
        │   ├── ComparisonReflectionLifts.lean      -- 第15章 15.3–15.4: 構成 15.6, 定義 15.7, 定理 15.8, 例 15.9
        │   └── ArrowFiberAndEndpointKernel.lean    -- 第15章 15.5–15.7: 群切断ずれ, 2-ファイバー, 定理 15.12, 例 15.13
        ├── IntegerRegulator/
        │   ├── IntegerHarmonicArithmetic.lean      -- 付録 C.5: 補題 C.4, 定理 C.5
        │   ├── LatticeVolumeRegulator.lean         -- 付録 C.6: 補題 C.6, 定理 C.7, 例 C.8
        │   └── IntegerPeriodBound.lean             -- 付録 C.7: 命題 C.9
        ├── DiagnosticComplexes/
        │   ├── LawDiagnosticComplex.lean           -- 第16章 16.1–16.2: 定義 16.1, 命題 16.2, 構成 16.2a, 定理 16.3, 例 16.4
        │   ├── PushforwardFiberDecomp.lean         -- 第16章 16.3: 構成 16.5, 定理 16.6, 例 16.7
        │   ├── ActualObstructionReflection.lean    -- 第16章 16.5: 構成 16.12, 定理 16.13, 例 16.14
        │   ├── PairingAndHodge.lean                -- 第16章 16.6: 定理 16.15, 定理 16.16, 系 16.16a
        │   ├── SpecifiedCorrectionLift.lean        -- 第16章 16.7: 定理 16.20, 例 16.21
        │   ├── SupportElementaryMoves.lean         -- 第16章 16.8: 定理 16.22, 例 16.23
        │   ├── RealCellMayerVietoris.lean          -- 第16章 16.9–16.10: 定理 16.24, 定理 16.25, 補題 16.26
        │   └── IntegerObstructionComparison.lean   -- 第16章 16.12: 構成 16.28, 定理 16.29, 例 16.30
        ├── FiniteRootSchemes/
        │   ├── EtaleConstantSheafStalk.lean        -- 付録 D.1–D.2: 小 étale site, A^{sh}, 補題 D.1, チャート貼り合わせ
        │   ├── DiagnosticFamilyConfluence.lean     -- 第16章 16.4: 構成 16.8, 定理 16.9, 命題 16.10, 例 16.11
        │   ├── DiagnosticDimensionRealize.lean     -- 付録 D.3: 補題 D.2, 定理 D.3
        │   └── PseudoCoherentComparison.lean       -- 付録 D.4 + 第16章 16.11: 補題 D.4, 命題 D.5, 定理 16.27
        └── SpectralDiagnostics/
            ├── GeneralMonicRootScheme.lean         -- 付録 D.5前半: 補題 D.6
            ├── SpectralStackDescent.lean           -- 付録 D.5後半 + 第16章 16.13前半: 構成 D.7, 構成 16.31, 定理 D.8, 定理 16.32前半
            └── MonodromyRootSelection.lean         -- 付録 D.6 + 第16章 16.13後半: 命題 D.9, 定理 16.32後半, 例 D.10
```

（1 ファイルが過大になる場合や elaboration 時間が 30 秒に近づく場合は責務ごと・例ごとにさらに細分化し、集約入口 `Formal/SHIGURE/Part5.lean` を通じて `Formal/SHIGURE.lean` から到達可能にする。）

---

## 4. 一次仕様（Target Statements）と受け入れ条件（Acceptance Criteria）

本節を本 PRD における **target statement の一次仕様**（[Lean 品質基準](../aat/lean_quality_standard.md) §5）とする。各 AC の数学的主張・仮定・結論は対応する数学本文の番号付き項目、および節内の明示構成・比較・適用主張・無番号具体例・反例を基準とし、仮定の追加・結論の弱化・対象縮小（不要な有限化・非空化・非零環や特定標数への無断限定・診断係数環と幾何基礎環の混同等）を禁止する。

### AC-01: 第14章 14.1（設定 14.1・定理 14.2・例 14.3）

- **設定 14.1（比較する入力）**：理論解釈 $u:\mathbb T\to\mathbb T'$、翻訳支持を含む文脈対、実現方式 $\sigma$、可換環射 $b:R\to R'$、reading データ（読み取る宣言・入力組族、観測写像 $o_A:X_s(A)\to O$、Law 値指定）、観測値域変更 $v:O\to O'$、閉文脈制限、一般 reading 射（$o'_{FA}h_A=vo_A$）、および観測された Atom 事実（翻訳項の値グラフと内部原始操作出現の区別、存在式 witness の保持）を定義する（`Part1` 定理 2.4・`Part2` 第 4 章 $B_b$・`Part3` 設定 7.1 接続）。
- **定理 14.2（理論引き戻しと実現・観測の整合）**：(1) 複製方式（局所分裂実現・正の式解釈・貼り合わせ同型 $\phi_{ij}$ 整合）、(2) テンソル方式（テンソル式翻訳・部分加群包含の単射性保持と交差/核の係数変更交換性［分裂定義域の名前対応による自動充足を含む］・生成元表示 $R^{m_s}/K_s$ の明示比較・有限局所自由担体の貼り合わせ）、(3) 有限局所自由多項式方式（全域操作の多項式項翻訳・翻訳後の次数を許容する対象クラス・全係数代数上の多項式恒等式・基底変更降下）の 3 方式で、原始担体から自然同型 $\chi_{b,u,A}:B_bu^*A\xrightarrow{\sim}u^*B_bA$ を構成し、全域操作・量・指定定義域と部分操作・Law 評価・環値残差・Atom 観測の保存（可逆対応での反映含む）、恒等および 2/3 段階合成整合、ならびに native からの実現関手に対する自然同型 $\mathrm{Real}_{\sigma,R}(u^*A)\cong u^*\mathrm{Real}_{\sigma,R}(A)$（テンソル方式は命題 4.10 の普遍入力条件）を証明する。
- **例 14.3（定義域と情報の変化）**：$2\mathbb Z\hookrightarrow\mathbb Z$ に $\mathbb Z\to\mathbb F_2$ をテンソルすると零写像になり単射性も核交換性も破れること、および $2:\mathbb Z\to\mathbb Z$ が $\mathbb Q$ への係数拡張で同型になることにより係数拡張関手が一般に圏同値でないことを証明する。

### AC-02: 第14章 14.2–14.3 前半（構成 14.4・定理 14.5・系 14.5a・命題 14.6）

- **構成 14.4（可逆な原始対応による輸送）**：実現方式と係数環を固定した reading の底圏 $\mathcal B$（対象、値対象写像 $w_{u,j}$ と Law 導出可能性条件を持つ射、合成）、完全底射 $e:b\to b'$（外部多重報告の付随データ分離を含む）、全体圏 $\mathcal E$ と射影関手 $p:\mathcal E\to\mathcal B$、および標準再添字づけ表示と座標選び直し同型 $t_{A,s}:X_s(A)\xrightarrow{\sim}Y_{A,e(s)}$ による順逆関手 $e_!, e^*$・標準射 $\iota_{e,A}:A\to e_!A$ を構成する。
- **定理 14.5（完全な輸送の強い opcartesian 性）**：構成 14.4 の $e_!A$ がすべての必須 Law を満たすこと、$\iota_{e,A}:A\to e_!A$ が射影 $p:\mathcal E\to\mathcal B$ に関して強い opcartesian 射であること（任意の $v:b'\to c, Z/c$ に対する前合成全単射）、および随伴同値 $e_!\dashv e^*$ を証明する。
- **系 14.5a（図式と操作記録の輸送）**：有限個の実現・射・witness・可換式からなる記録の圏において、全成分を完全対応 $e$ で輸送した標準射が強い opcartesian 射であること、固定部分図式の同定、および忘却射影との整合（第 11 章の塔への接続）を証明する。
- **命題 14.6（標準比較の整合）**：合成可能な完全底射に対する自然同型 $c_{f,e}:f_!e_!\xRightarrow{\sim}(fe)_!$ と $\epsilon:(1_b)_!\xRightarrow{\sim}\mathrm{Id}$ の一意性（持ち上げ固定条件）、自然性、3 段階結合律と単位整合、および記録から実現・変更・観測を取り出す射影関手との可換性を証明し、係数変更 $B_cB_b\cong B_{cb}$・宣言制限・定理 10.6 の比較と接続する。

### AC-03: 第14章 14.3 後半（補題 14.6a・構成 14.6b・命題 14.6c）

- **補題 14.6a（テンソル拡張とスカラー制限の随伴）**：可換環 $k$ 上の単一可変 sort 出力多重線形等式理論 $\mathbb T$（全 sort が任意加群可変 sort、定数操作許容、固定係数 sort 量・関係・定義域・階数条件なし）のモデル圏 $\mathrm{Alg}_{\mathbb T}(R)$ において、任意の $k$-代数射 $b:R\to R'$ に対する随伴 $B_b\dashv U_b$ を構成・証明する。あわせて節中の 2 反例（$\mathbb R\to\mathbb C$ の Law $\mathrm{swap}_{E,E}=1_{E\otimes E}$ で $E=\mathbb C$ が実数上で破れること、および $\mathbb Q$ 値量をスカラー制限で $\mathbb Z$ 値へ戻せないこと）を証明する。
- **構成 14.6b（等式理論の解釈に沿う左随伴）**：補題 14.6a クラスの理論間のテンソル式解釈 $u:\mathbb T\to\mathbb T'$ に対し、有限型付き木を基底とする自由 $R$-加群と最小操作イデアル $J$（目標 Law・線形性・翻訳関係）の商 $L_u^R A$ によって引き戻し $u_R^*$ の左随伴 $L_u^R\dashv u_R^*$ を構成・証明する。あわせて集合値多 sort 等式理論での同型構成、および正の存在式 $\exists x\,\top$ の忘却関手（非空集合圏 $\to$ 集合圏）に左随伴が存在しない反例を証明する。
- **命題 14.6c（解釈と係数の混合比較）**：自然同型 $c_{v,u}:L_v^RL_u^R\xrightarrow{\sim}L_{vu}^R$ と $\delta_{b,u}:B_bL_u^R\xrightarrow{\sim}L_u^{R'}B_b$ の構成、単位および 3 段階の合成整合、混合底圏 $(\mathbb T,R)$ 上の随伴 $L_{(u,b)}=B_bL_u^R\dashv u_R^*U_b=R_{(u,b)}$ と合成同型 $L_{(v,c)}L_{(u,b)}\cong L_{(vu,cb)}$、ならびに完全名前対応 $e$ の座標選び直しに対する混合正方形比較 $t^{R'}_{B_bA}(t_A^R\otimes 1)^{-1}$ を証明する。

### AC-04: 第14章 14.4–14.5（例 14.7・例 14.8・設定 14.9・定理 14.10・系 14.10a・構成 14.10b・構成 14.10c）

- **例 14.7（名前・view・生成辺）**：(1) Atom 名全単射による完全輸送と合成、(2) lens の view 制限関手（GetPut・PutGet・PutPut の保存、および $V=\{0,1\}, W=\{0\}$ で取り除かれた view に対応する状態が関手の値に含まれないこと）、(3) protocol 生成グラフ制限と 2 点交換操作の辺忘却で定数写像が構造保存射となる非反映反例を証明する。
- **例 14.8（台帳の公開量と係数）**：分割台帳 $R^2$ の $q(x,y)=x+y$・$\mathrm{apply}$・冪等射 $h(x,y)=(x+y,0)$（read と apply 保存）・$\mathrm{compact}$ の空語翻訳・環射 $b:R\to R'$ の可換正方形を証明する。
- **設定 14.9（原始制約を運ぶデータ）**：意味圏関手 $F:\mathcal A\to\mathcal A'$・$a'=F(a)$・許容規則 $H,H'$ の間の 4 項目（(1) 記録と規則の輸送 $F_H:\mathcal B_H\to\mathcal B_{H'}$、(2) 端点比較 $\kappa_c^\partial:\partial'F_Hc\xrightarrow{\sim}F(\partial c)$ と固定図式輸送、(3) 比較不変な原始読み取りと有限演算による評価と $j(V)\subseteq V'$、(4) 宣言制限・係数変更可換式）を定義する。
- **定理 14.10（reading と条件付き解族の輸送）**：設定 14.9 から $\partial=s,t$ 双方の関手 $F^\partial_{a,H,V}:\mathcal F^\partial_{a,H,V}\to\mathcal F^\partial_{Fa,H',V'}$ を構成し、評価輸送式 $\widetilde v'(F_Hc,F(\alpha)\kappa_c^\partial)=j\widetilde v(c,\alpha)$、固定図式・宣言制限・係数変更との整合、記録合成の自然同型 $F_H\mu_H\cong\mu_{H'}(F_H\times F_H)$、および $F_H,F$ 圏同値 + $Q_*,V$ 保存反映下での圏同値性（値写像 $j$ の単射性不要）を証明する。
- **系 14.10a（完全な reading での制約付き解族）**：構成 14.4 の完全対応から、複製・テンソル・多項式の 3 方式すべてで定理 14.10 の圏同値を得ることを証明する。
- **構成 14.10b（protocol の辺を忘れる解族関手）**：有限グラフ自由実行圏の包含 $C_0\to C$ に対し、印 $(x_v)$ 付き生記録・許容記録 $Q_*$・比較射・恒等/合成規則・評価 $E,V$ が native・複製・テンソル・多項式の各方式で設定 14.9 を満たし非可逆 reading に沿う解族関手を与えることを証明する。
- **構成 14.10c（多項式制約と台帳の係数変更）**：定義 8.5 の $H_{\mathrm{poly}}(R)\to H_{\mathrm{poly}}(R')$（および有限自由テンソル記録版）が設定 14.9 を満たすことを証明し、例 8.7 台帳の具体計算（評価 $(\lambda,\mu)$ と $V(R)=\{(0,\mu)\}$ の輸送）を証明する。

### AC-05: 第14章 14.6（定理 14.13・例 14.14・命題 14.15・命題 14.16）

- **定理 14.13（線形定義域の交差増分）**：任意の可換環射 $R\to S$、$R$-加群 $M$、部分加群 $U,V\subseteq M$ に対する自然同型 $(U_S\cap V_S)/(U\cap V)_S\cong\operatorname{coker}(\operatorname{Tor}_1^R(S,M/U\oplus M/V)\to\operatorname{Tor}_1^R(S,M/(U+V)))$、および両定義域交差の係数変更交換性とこの射の全射性との同値を証明する（既存の `Part4` 命題 C.10 へ直接接続）。
- **例 14.14（交差の増大と非零 Tor の区別）**：$M=\mathbb Z^2, U=\mathbb Z(1,0), V=\mathbb Z(1,2), S=\mathbb F_2$ での 1 次元交差増分と、$M=\mathbb Z/2, U=V=0, S=\mathbb F_2$ での非零 $\operatorname{Tor}_1^{\mathbb Z}(S,M/(U+V))\cong\mathbb F_2$ かつ余核・交差増分 $0$ の対比を証明する。
- **命題 14.15（部分操作の値が降りる条件）**：線形部分操作 $f:U\to N$・包含 $i:U\hookrightarrow M$ に対し、$U_S=\operatorname{im}(1\otimes i)$ への可換値写像 $\overline f:U_S\to N_S$ の存在 $\iff (1\otimes f)(\operatorname{im}\partial_U)=0$ と一意性を証明する。あわせて節末の 2 例（$U=2\mathbb Z\subseteq\mathbb Z, f(2n)=n, S=\mathbb F_2$ での不能 vs $f=i$ での一意降下）を証明する。
- **命題 14.16（平坦変更と線形な定義域の構成）**：$R$-平坦な $S$ における線形写像の核・像・有限交差の係数変更交換性と命題 14.15 の無条件成立、線形等式・有限連言・線形存在量化から構成した定義域のテンソル係数変更交換性、および原始線形制限・合成による値写像の保存を証明する。

### AC-06: 第15章 15.1–15.2（設定 15.1・定理 15.2・例 15.2a・定義 15.3・定理 15.4・例 15.5）

- **設定 15.1（随伴を持つ可換正方形）**：完全 reading 底圏または混合底圏 $(\mathbb T,R)$ の可換正方形 $s_1p_1=s_2p_2$、4 供給源（定理 14.5・補題 14.6a・構成 14.6b・命題 14.6c）の随伴 $L_u\dashv R_u$、$\Sigma=c_{s_1,p_1}^{-1}c_{s_2,p_2}$、および 2 経路 $D=L_{p_2}R_{p_1}, V=R_{s_2}L_{s_1}$ を定義する。
- **定理 15.2（生成された Beck–Chevalley 比較）**：設定 15.1 から mate $\alpha:D\Rightarrow V$ を構成し、$\Sigma$ との Hom 全単射対応による一意性、標準同型変更との整合、全辺完全輸送時の自然同型性、および 15.1 節「正方形の合成」（2 正方形貼り合わせ・恒等正方形での mate 一致、任意意味射 $h$ に対する自然性 $V(h)\alpha_X=\alpha_{X'}D(h)$）を証明する。
- **例 15.2a（非可逆な解釈と係数を混ぜた正方形）**：$\mathbb T_{\mathrm{mod}}\to\mathbb T_{\mathrm{alg}}$ の左随伴 $L_u^R(M)=T_R(M)$（テンソル代数、mathlib `TensorAlgebra` 接続）、環射 $b:R\to R'$ との混合正方形の mate $\alpha_X:T_R(U_bX)\to U_bT_{R'}(X)$、および $R=\mathbb Z, R'=\mathbb Q, X=0$ で $\alpha_0$ が非同型包含 $\mathbb Z\to\mathbb Q$ となることを証明する。
- **定義 15.3（冪等射と Karoubi 圏）**：任意圏 $\mathcal E$ での冪等射・分裂・Karoubi 圏 $\mathrm{Kar}(\mathcal E)$（mathlib `CategoryTheory.Idempotents.Karoubi` 接続）、元の圏の分裂が $\mathrm{Kar}(\mathcal E)$ で $(Y,d)\cong(Q,1_Q)$ を与えること、および $\mathrm{Kar}(\mathcal E)$ 内の任意の冪等射が分裂することを定義・証明する。
- **定理 15.4（正規化分解と像の同型）**：同型 $\alpha:X\xrightarrow{\sim}Y$ と冪等射 $d:Y\to Y$ に対する $\beta=d\alpha,\ e=\alpha^{-1}d\alpha,\ \gamma=\alpha^{-1}d$ の 3 主張（(1) $e^2=e$、(2) $\beta$ の $\mathcal E$ 可逆性 $\iff d=1_Y$、(3) $\mathrm{Kar}(\mathcal E)$ での逆射対 $\beta:(X,e)\xrightarrow{\sim}(Y,d)$ と $\gamma$）、および第 9 章 定理 9.8 保存切断との接続を証明する。
- **例 15.5（四点と二点）**：4 点集合の表で $\alpha,d,e,\beta$ の性質（全体非単射かつ像制限全単射）を証明し、15.2 節末尾「台帳への適用」（分割台帳 $q,s,d$ の単一台帳同型と $\mathrm{compact}$ が $d$ の像から出る事実）を証明する。

### AC-07: 第15章 15.3–15.4（構成 15.6・定義 15.7・定理 15.8・例 15.9）

- **構成 15.6（比較を保つ変更の圏）**：比較圏 $(X,Y,c)$、冪等付き比較圏 $(X,Y,c,e,d)$（$dc=ce$、射は $bc=c'a, ae=e'a, bd=d'b$）、正規化関手 $\mathcal N$、および自然同型 $\alpha:D\Rightarrow V$ と自然冪等 $d:V\Rightarrow V$ からの Karoubi 値自然同型を構成・証明する。
- **定義 15.7（具体的な比較から作る群）**：構成 15.6 の対象 $(X,Y,c,e,d)$ から中心化群積 $G=C_{\mathrm{Aut}(X)}(e)\times C_{\mathrm{Aut}(Y)}(d)$、適合部分群 $\Gamma$、Karoubi 側 $Q,\Delta$、および $r(\Gamma)\subseteq\Delta$ を満たす群準同型 $r:G\to Q,\ r(a,b)=(eae,dbd)$ を構成・証明する。
- **定理 15.8（反映とすべての持ち上げ）**：任意の群準同型 $r:G\to Q$ と $r(\Gamma)\subseteq\Delta$ に対し、$r^{-1}(\Delta)=\Gamma\iff(\ker r\subseteq\Gamma\land r(\Gamma)=\Delta\cap\operatorname{im}r)$、適合持ち上げ存在 $\iff\delta\in r(\Gamma)$、および $L=\ker(r|_\Gamma)$ に対する右 $L$-torsor 性 $(r|_\Gamma)^{-1}(\delta)=\gamma_0L$ を証明する。
- **例 15.9（観測では見えない不適合変更）**：3 点集合上の 2 例（(1) 定値冪等での反映失敗 $(\tau,1)\in\ker r\setminus\Gamma$ と 2 持ち上げ $(1,1),(\tau,\tau)$、(2) $e(0)=0, e(1)=e(2)=1$ での反映成立 $G=\Gamma=1, \Delta\cong\mathbb Z/2$ かつ持ち上げ不能）を証明する。

### AC-08: 第15章 15.5–15.7（群切断ずれ・非可逆変更 2-ファイバー・定理 15.12・例 15.13）

- **15.5 節の明示構成・主張**：(1) 全射 $r|_\Gamma:\Gamma\twoheadrightarrow\Delta$ に対する $s(1)=1$ な持ち上げ選択 $s:\Delta\to\Gamma$ のずれ $a(\delta_2,\delta_1)=s(\delta_2)s(\delta_1)s(\delta_2\delta_1)^{-1}\in L$ の全恒等性と群準同型性の同値、および $\mathbb Z/4\twoheadrightarrow\mathbb Z/2$ に群切断が存在しない反例、(2) 矢印圏 $\mathrm{Ar}(\mathcal K)$ の core 関手 $\mathcal N^\to:\mathrm{Ar}(\mathcal K)^\simeq\to\mathrm{Ar}(\mathcal K')^\simeq$ と指定射 $\delta$ の全持ち上げ 2-ファイバー groupoid の構成（非可逆な 2 点冪等写像を含む具体例）を証明する。
- **定理 15.12（端点観測核による分類）**：観測関手 $O:\mathcal E\to\mathcal B$ と同型 $c:X\xrightarrow{\sim}Y$ に対し、$T:K_X\xrightarrow{\sim}K_Y$、$K=K_X\times K_Y$、$L=\{(a,T(a)):a\in K_X\}$、基点を保つ全単射 $\Psi:K/L\xrightarrow{\sim}K_Y$、および $K/L$ が 1 点 $\iff K_Y=1$ を証明する。あわせて 3 点モデルでの非正規 $L\le S_3\times S_3$ 具体例、および定義 15.7 の冪等対象圏への適用接続を証明する。
- **例 15.13（端点に依存するタグ交換）**：2 sort $V,A$・$s,t:A\to V$ の有限モデル $X$ における意味射 $d^2=d,\ h^2=1$ が $a=(1,1,0)$ で $(h_Ad_A)(a)=(0,0,0)\ne(0,0,1)=(d_Ah_A)(a)$ となり、関手 $F$ に対する自然変換をなさないことを証明する。

### AC-09: 第16章 16.1–16.2（定義 16.1・命題 16.2・構成 16.2a・定理 16.3・例 16.4）

- **定義 16.1（有限支持と Law 値複体）**：有限 Source $S$、有限添字 $L$、評価 $\lambda_\ell:S\to W_\ell$、十分全射 reading $q:S\twoheadrightarrow T$、有限セル系 $K=(K_0,K_1,K_2)$（ループ・平行辺・重複出現許容、$\partial_1\partial_2=0$）、交差生成および一般 face 単調支持 $T_\sigma\subseteq T_\tau$、ラベル $a=(\ell,w)$、可視部分セル系 $K_a$、Law 値診断複体 $D_q^\bullet$ と $H^n(D_q)$、および第 3 章有限被覆との接続を定義・証明する。
- **命題 16.2（原始比較からのコチェイン写像）**：粗視化 $q_c=\rho q_f$ とセル対応 $m$（辺整合・面整合・支持整合、交差生成時の頂点支持からの自動導出含む）からの自然なコチェイン写像 $F_m:D_{q_c}\to D_{q_f}$、恒等・合成保存 $F_{mn}=F_nF_m$、およびラベル・支持部分集合制限との可換性を証明する。
- **構成 16.2a（宣言被覆と reading からの具体的なセル比較）**：有限宣言被覆細分・弱単調添字写像 $a:J\to I$・昇順 2/3 添字セル系・所属指示関数を含む $q_c,q_f$ が命題 16.2 の全条件を満たすこと、3 段階細分・完全名前替え整合、および節末の面なし三角形での必須残差 $0$ かつ $H^1(D_q)\cong\Lambda$ 具体例を証明する。
- **定理 16.3（欠損の合成）**：写像錐 $\mathrm{Cone}(F)$ と短完全列 $0\to D'\to\mathrm{Cone}(F)\to D[1]\to 0$・低次数 2 本の短完全列を構成し、有理係数での 2 比較 $f,g$ に対する直接比較一致 $gf$、自然な 6 項完全列・相殺写像 $\delta$・次元等式（$\dim\ker(gf)+r=\dim\ker f+\dim\ker g$ および余核版）、およびラベル別・支持部分集合別成立を証明する。
- **例 16.4（相殺と 2 段階の比較）**：$0\xrightarrow f\mathbb Q\xrightarrow g 0$ における $J(f)=(0,1), J(g)=(1,0), J(gf)=(0,0), \delta=\mathrm{id}$、および 2-out-of-3 の性質と合成零からの非逆性を証明する。

### AC-10: 第16章 16.3（構成 16.5・定理 16.6・例 16.7）

- **構成 16.5（順像係数と局所ファイバー）**：細セルの $E_v,E_h,F_v,F_m,F_h$ 分類（退化面三辺の 3 パターン導出）、各粗セル上のファイバー $\Phi_c,\Gamma_e,\Psi_F$、順像係数系 $G(c),G(e),G(F)$ と係数射の整合性、順像係数複体 $P^\bullet$、および $\eta:C\to P$ と各次数単射 $\varepsilon:P\to C'$ による分解 $u=\varepsilon\eta$ を構成・証明する。
- **定理 16.6（係数差と局所ファイバーの分解）**：退化部分複体 $L_\bullet$（$H_0(L)=0$）と双対短完全列 $0\to P\xrightarrow\varepsilon C'\to Q\to 0$、ブロック行列表示 $\partial_1=(A\ B_0),\ \partial_2=\begin{pmatrix}V&D&0\\0&B&H\end{pmatrix}$ による $\kappa:\ker B\to\bigoplus_c H_1(\Phi_c)$ と自然同型 $H^1(Q)\cong\mathscr R=\ker\kappa^\vee$、連結射 $\tau(r)=[\lambda H]\in H^2(P)$ の明示式と代表独立性、5 項完全列、核等号 $\ker T=\ker a$ と余核短完全列 $0\to\operatorname{coker}a\to\operatorname{coker}T\to\ker\tau\to 0$、次元公式、同型必要十分条件、および全 $\Phi_c,\Gamma_e$ が非空かつ連結・全 $\Psi_F$ が 1 点・全 $H^1(\Phi_c)=0$ の十分条件を証明する。
- **例 16.7（局所ファイバーだけが増える場合）**：粗側 1 点・細側無面三角形・全退化辺における $\Phi_c, P, \mathscr R=\mathbb Q, \tau=0$ と余核一致を証明する。

### AC-11: 第16章 16.5（構成 16.12・定理 16.13・例 16.14）

- **構成 16.12（実際の操作、関係、不一致）**：面なし有限単純グラフ $G$、原始生成元 $P=L\times S$ とラベル保存関係 $\mathcal R$ による自由商群 $M$ の連結成分基底同定、局所 $M$-torsor 層とアフィン遷移 $\xi_e$・不一致 $g_e=\xi_e+p_{s(e)}-p_{t(e)}$・指定障害 $[g]\in H^1(G;M)$（定理 12.5 の符号反転比較接続）、および独立診断複体 $D_q$ への写像 $F:C^\bullet(G;M)\to D_q^\bullet$ と診断類 $\mathrm{diag}(g)=H^1(F)[g]$ を構成・証明する。
- **定理 16.13（可視閉路による実際の障害の零性反映）**：関係完全性および各ラベル可視部分グラフ $G_a$ が $G$ の全非橋辺を含む下での 3 条件同値（$\mathrm{diag}(g)=0\iff[g]=0\iff\exists n\in C^0(G;M), dn=g$）、全域木による整数補正 $n$ と原始整数生成操作の復元、および非橋辺可視性の必要性（非可視非橋辺での反例構成）を証明する。
- **例 16.14（反映条件を原始データで調べる）**：三角形の 3 辺での遷移 $(1,0,0)$・$(1,1,-2)$（補正 $(0,1,2)$）・1 辺非可視化、および関係完全性欠如 $M=\mathbb Z^2$ での $[p]-[p']$ 反例を証明する。

### AC-12: 第16章 16.6（定理 16.15・定理 16.16・系 16.16a）

- **定理 16.15（完全ペアリングと比較）**：任意体 $\Lambda$ 上の各次数有限次元コチェイン複体 $D$ と双対チェイン複体 $D^\vee$ の完全ペアリング $H^n(D)\times H_n(D^\vee)\to\Lambda$、同型 $H_n(D^\vee)\cong\mathrm{Hom}_\Lambda(H^n(D),\Lambda)$、比較随伴式 $\langle H^n(f)x,z'\rangle=\langle x,H_n(f^\vee)z'\rangle$、全双対サイクル評価零と類零の同値、および $H^1=\Lambda^2$ の第 1 座標のみ読取り反例を証明する。
- **定理 16.16（Hodge 分解・調和代表・最小残差）**：$\Lambda=\mathbb R,\mathbb C$ 上の各次数有限次元コチェイン複体と正定値/エルミート内積に対し、$\Delta_n=d^{n-1}(d^{n-1})^*+(d^n)^*d^n$、$\mathcal H^n=\ker\Delta_n=\ker d^n\cap\ker(d^{n-1})^*$、直交分解 $D^n=\operatorname{im}d^{n-1}\perp\mathcal H^n\perp\operatorname{im}(d^n)^*$、同型 $\mathcal H^n\xrightarrow{\sim}H^n(D)$、および最小残差等式 $\min_{c\in D^{n-1}}\|g-dc\|=\|h(g)\|$ を証明する。
- **系 16.16a（生成診断・実際の比較・実際の補正への適用）**：$D_{q,\Lambda}$ と $F_m$ への定理 16.15・16.16 の適用、構成 16.12 の $g$ に対する下界 $\|h(F_\Lambda g)\|\le\|F_\Lambda(g-dn)\|$、定理 16.13 仮定下での 5 条件同値、節末の「同じ三角形の読み取り」計算（$z=(1,1,1)$、$h(g)$、$\|h(g)\|$、$g=(1,0,0)$ vs $(1,1,-2)$）、およびユニタリ複体同型の調和保存と非ユニタリ反例 $F^1(x,y)=(x+y,y)$ を証明する。

### AC-13: 第16章 16.7–16.8（定理 16.20・例 16.21・定理 16.22・例 16.23）

- **定理 16.20（指定補正、全解、残差）**：非負次数のアーベル群複体射 $F:C\to D$・$z\in Z^1(C)$・$b\in D^0$（$d_Db=F^1z$）に対し、$\{a\in C^0:d_Ca=z, F^0a=b\}\ne\varnothing\iff[(b,-z)]=0\in H^0(\mathrm{Cone}(F))$、非空時の $\ker H^0(F)$-torsor 性、通常解 $a_0$ からの残差 $r(b,z)=[b-F^0a_0]\in\operatorname{coker}H^0(F)$ の選択独立性・零性同値・単射像一致、および構成 16.12 への適用を証明する。
- **例 16.21（半整数の指定値とねじれ）**：1 辺 $\mathbb Z\hookrightarrow\mathbb Q$ の $b=(1/2,1/2)$ と残差 $[1/2]\in\mathbb Q/\mathbb Z$、および $\mathbb Z/4$ 上 $F(x)=2x$ での $b=(2,2)$（2 解・$\mathbb Z/2$-torsor）vs $b=(1,1)$（不能・非零残差）を証明する。
- **定理 16.22（支持を保つ基本変形）**：一般 face 単調支持セル系に対する三角形追加、辺分割と再三角形化（ループ・同一面内の辺重複出現・$O_e=\varnothing$ 含む）、および両逆パターン復元（元 $K$ と展開同型の構成）を定義し、任意可換環 $\Lambda$・任意 $A\subseteq T$ で自然な強変形収縮式 (16.22a) $rs=1,\ 1-sr=\partial h+h\partial$ による明示的鎖ホモトピー同値、有限列合成、および十分 reading 細分 $T_\sigma^f=\rho^{-1}T_\sigma^c$ との有限合成不変性を証明する。
- **例 16.23（面の複製は二次コホモロジーを増やす）**：面複製 $\widehat F$ の直和分解 $C_\bullet(K')\cong C_\bullet(K)\oplus\Lambda[2]$、$H^0,H^1$ 同型かつ $H^2$ 余核 $\Lambda$ の読み取り $z(\widehat F)-z(F)$、および全支持三角形の具体例を証明する。

### AC-14: 第16章 16.9–16.10（定理 16.24・定理 16.25・補題 16.26）

- **定理 16.24（Mayer–Vietoris 列と比較）**：体 $\Lambda$ 上の実セル交差 $K_{s,U}=K_{s,A}\cup K_{s,B},\ K_{s,I}=K_{s,A}\cap K_{s,B}$ による短完全列式 (16.24a)（$K_{s,I}$ と $A\cap B$ 選択セル系の相違を含む）、比較 $u$ と可換な長完全列式 (16.24b)、および比較錐 $\mathrm{Cone}(u_X)$ の短完全列・長完全列を証明する。
- **定理 16.25（大域一次比較の必要十分条件）**：$T_A,T_B$ 同型の下で、$Q_s=\operatorname{coker}r_s^0,\ P_s=\ker r_s^1,\ q:Q_c\to Q_f,\ Z=\operatorname{im}r_c^1\cap\ker H^1(u_I)$ を定め、蛇の補題により式 (16.25a)（$\ker T_U\cong\ker q$ および $0\to\operatorname{coker}q\to\operatorname{coker}T_U\to Z\to 0$、包含・射影の明示式含む）、$T_U$ 同型 $\iff(q$ 同型 $\land Z=0)$、有限次元欠損 $J(T_U)$、および Law 値成分別適用を証明する。
- **補題 16.26（Source を保持した全組生成の消滅）**：任意可換環 $\Lambda$ 上で、各 Source $s$ の有限頂点集合 $V_s$（空許容・反復頂点許容）の順序付き 2 つ組・3 つ組から生成される複体 $B^\bullet$ の $H^1(B^\bullet)=0$ を根からの明示的原始元で構成・証明する。

### AC-15: 付録 C.5–C.7（補題 C.4・定理 C.5・補題 C.6・定理 C.7・例 C.8・命題 C.9）

- **補題 C.4（整数多項式による分母とねじれの上界）**：整数基底付き有限自由有界複体 $C^\bullet$ に対し、$h_n(z)=0\iff z\in\operatorname{im}d^{n-1}_{\mathbb R}\iff[z]\in\operatorname{Tor}H^n(C)$ を証明し、$g_n=\det'(A^\top A)\in\mathbb Z_{>0}$（空積 $1$）と整数多項式 $Q(t)$ から $u=A^\top Q(P)z$ を構成して $Au=g_nz$、既約分母の $g_n$ 整除、$g_n\operatorname{Tor}H^n(C)=0$、および標準内積での最小ノルム解性を証明する。
- **定理 C.5（有限個の素数冪による整数修復判定）**：任意の整数コサイクル $z\in Z^n$ に対する整数修復存在と「$h_n(z)=0$ かつ $\forall p^\alpha\parallel g_n,\ [z\bmod p^\alpha]=0\in H^n(C\otimes\mathbb Z/p^\alpha\mathbb Z)$」（$g_n=1$ の空条件含む）との同値、中国剰余定理による合同解からの実整数解復元、および節末の $A=(1,1)^\top$ 例（$g_n=2$ かつ無ねじれ）を証明する。
- **補題 C.6（直交射影と格子体積）**：正定値内積空間の全格子 $L$ と飽和部分格子 $M$（整数基底延長含む）に対し、直交射影像 $\pi L$ の全格子性、積公式 $\operatorname{vol}(L)=\operatorname{vol}(M)\operatorname{vol}(\pi L)$（零次元体積 $1$）、および有限指数部分格子 $M'\subseteq M$ の $\operatorname{vol}(M')=[M:M']\operatorname{vol}(M)$ を証明する。
- **定理 C.7（ねじれと調和レギュレータの積公式）**：$C^n=0\ (n<0,\ n>m)$ と任意正定値内積の下で $\det'(\Delta_n)=\eta_{n-1}\eta_n$、交互積公式 $\prod_{n=0}^m\det'(\Delta_n)^{(-1)^{n+1}n}=\prod_{n=0}^m R_n^{2(-1)^n}\prod_{n=1}^m t_n^{2(-1)^{n-1}}\prod_{n=0}^m\nu_n^{2(-1)^{n+1}}$（範囲外 $1$・一般有界複体の次数シフト適用含む）、正規直交基底時の $\nu_n=1$・正整数性、および標準内積での $g_n=t_n^2\operatorname{vol}(B^n_{\mathrm{sat}})^2\operatorname{vol}(Z^{n-1})^2$ と $t_n^2\mid g_n,\ |T^n|\le\sqrt{g_n}$ を証明する。
- **例 C.8（規格化の二つの確認）**：(1) 2 項複体 $[\mathbb Z\xrightarrow m\mathbb Z]$（$m\ne 0$）での両辺 $=m^2$、(2) 無面向き付き三角形での $\eta_0=9, R_0=\sqrt 3, R_1=1/\sqrt 3, g_1=9$ と既約分母 $3$ を証明する。
- **命題 C.9（周期が与える量的な分離）**：双対整数チェイン複体 $C_n^\vee$ と $H_n(C^\vee)/\operatorname{Tor}$ 基底 $c_1,\ldots,c_\beta$・$L=\max_i\|c_i\|_*$ に対し、$\beta>0$ で全整数コサイクル $z$ が $h_n(z)=0$ または $\|h_n(z)\|\ge L^{-1}$ を満たし、$\beta=0$ で全 $h_n(z)=0$ であることを証明する。

### AC-16: 第16章 16.12（構成 16.28・定理 16.29・例 16.30）

- **構成 16.28（原始操作からの整数修復行列）**：第 11 章の有限セル表示・固定閉部分表示 $P$・許可範囲 $S$・整数基底付き有限自由核 $A_v$・整数可逆輸送 $\rho_e$ から有限自由整数複体 $C_S^\bullet$（$C_S^0$ の整数核基底含む）を構成し、補題 C.4・定理 C.5 の $g_2$ 有限算術判定と実操作復元・次数 1 の整数再同定判定へ接続する。あわせて定義 16.1・命題 16.2・構成 16.12 の整数複体および比較への接続を証明する。
- **定理 16.29（元の比較を保持する零性反映の有限条件）**：有限自由整数複体比較 $F:C^\bullet\to D^\bullet$ と行列 $M_F^n$ の整数核基底 $(z_j,b_j)$ に対する 3 条件同値（(1) 全整数コサイクルの零性反映、(2) $\forall j, z_j\in\operatorname{im}d_C^{n-1}$、(3) $\forall j, h_C(z_j)=0\land\forall p^\alpha\parallel g_n(C), [z_j\bmod p^\alpha]=0$）、写像錐 $H^{n-1}(\mathrm{Cone}(F))\to H^n(C)$ 解釈、および第 11 章原始操作比較 $F_S:C_S\to C'_S$ の $n=2$ への接続を証明する。
- **例 16.30（面と非自明輸送が残すねじれ）**：$\mathbb Z\rtimes\{1,-1\}$ 塔の 1 頂点ループ $a,r,e$・Law $a\circ e\circ a=r\circ e$ での $d^1=-2, \delta=-1$、実修復 $-1/2$ 存在かつ整数修復不存在・$g_2=4$ による $\mathbb Z/4\mathbb Z$ 検出、準同型 $(v,\varepsilon)\mapsto(2v,\varepsilon)$ での $F^1=F^2=2, \delta'=-2, h'=-1$ と $(z,b)=(1,-1)$ の定理 16.29 検出、および三角形の整数周期下界 $1/\sqrt 3$（命題 C.9 適用）を証明する。

### AC-17: 付録 D.1–D.2 + 第16章 16.4（補題 D.1・D.2 貼り合わせ・構成 16.8・定理 16.9・命題 16.10・例 16.11）

- **補題 D.1（有限根スキームの茎と基底変更）**：小 étale site 上の定数層 $\underline\Lambda$・幾何点茎・厳密局所環 $A^{\mathrm{sh}}$ を構成し、アフィン $B=\mathrm{Spec}\,A$ と $f_1,\ldots,f_m\in A$ に対する $Z=\mathrm{Spec}\,A[z]/\prod_{i=1}^m(z-f_i)$（$m=0$ で空スキーム）について、任意の診断係数環 $\Lambda$・任意の幾何点 $\bar b:\mathrm{Spec}\,\Omega\to B$ での自然同型 $(p_*\underline\Lambda)_{\bar b}\cong\Lambda^{\{f_1(\bar b),\ldots,f_m(\bar b)\}}$、任意射 $g:B'\to B$ の基底変更同型 $g^{-1}p_*\underline\Lambda\cong p'_*\underline\Lambda$、部分族閉埋込みと値集合制限の可換性、および $A=k[\epsilon]/(\epsilon^2)$ の $0,\epsilon$ による重複・冪零厚み除去を証明する。
- **付録 D.2（チャートの比較）**：同じ読み出しを持つアフィンチャートの重なり上の基底変更同型の三重コサイクル整合と根の層・診断複体の大域貼り合わせを証明する。
- **構成 16.8（原始的な正則読み出しと根スキーム）**：第 6 章実現族アフィンチャート $B=\mathrm{Spec}\,A$・有限支持 $S_\sigma$・正則スカラー読み出し $f_{\ell,s}\in A$（トレース基底変更不変性含む）から $Z_{\sigma,\ell}, p_{\sigma,\ell}$ と小 étale 層複体 $\mathscr D_B^\bullet$（$d^2=0$）を構成する。
- **定理 16.9（実現族上の診断と茎）**：任意幾何点での茎 $(\mathscr D_B)_{\bar b}$ と定義 16.1 の Law 値診断複体の自然同型、任意基底変更 $g^{-1}\mathscr D_B\cong\mathscr D_{B'}$ の微分・比較整合、固定ラベルでの平坦診断係数変更 $H^n(D)\otimes_\Lambda\Lambda'\cong H^n(D\otimes_\Lambda\Lambda')$、およびアフィン空間からの引き戻し・同値分割局所閉部分スキーム上の体係数一定次元性を証明する。
- **命題 16.10（値の合流による完全列）**：合流ブロック $U=K_a\cup K_b,\ I=K_a\cap K_b$ の短完全列 $0\to C^\bullet(U;\Lambda)\xrightarrow r C^\bullet(K_a;\Lambda)\oplus C^\bullet(K_b;\Lambda)\xrightarrow\rho C^\bullet(I;\Lambda)\to 0$、$H^1(r)$ 同型 $\iff(H^0(\rho)$ 全射 $\land H^1(\rho)=0)$、および 3 値以上同時合流の有限 Mayer–Vietoris 交代複体と順序独立性を証明する。
- **例 16.11（台帳の意味保存族と診断の跳躍）**：$B=\mathrm{Spec}\,k[t]$ 上の分割台帳意味同型族 $h_t(x,y)=(x,y+tx)$ における (1) $t\ne 0\ (H^1=0)$ から $t=0\ (H^1\cong\Lambda)$ への増加跳躍と $H^0(\rho)$ 余核、(2) $t\ne 0\ (\dim=2)$ から $t=0\ (\dim=1)$ への減少跳躍と対角 $H^1(r)$・非零 $H^1(\rho)$ を証明する。

### AC-18: 付録 D.3–D.4 + 第16章 16.11（補題 D.2・定理 D.3・補題 D.4・命題 D.5・定理 16.27）

- **補題 D.2（局所閉集合の指示関数）**：任意可換環 $k$・有限表示 $A=k[x_1,\ldots,x_m]/(F_1,\ldots,F_q)$・$g_1,\ldots,g_r,h\in A$（$r=0$ 空条件列・空スキーム含む）に対し、$n=\max(3,r+1)$ 頂点単体 2 骨格と閉路辺 Source $s_i$・全支持 Source $s_*$ から、任意の診断係数環 $\Lambda$ で $H^1(\mathscr D_{\bar b})\cong\Lambda$（$g_1(b)=\cdots=g_r(b)=0,\ h(b)\ne 0$）/ $0$（それ以外）となる診断複体を構成・証明する。
- **定理 D.3（有限値の診断次元の実現）**：有限個の元 $a_1,\ldots,a_N\in A$ の零・非零分割上一定な $\beta:|B|\to\mathbb N$（零関数含む）に対し、階数 1 sort $E$・指定生成元 $e$・単項線形演算 $u_1,\ldots,u_m$・原始多項式 Law $F_j$ から第 6 章生成元付き実現スキーム $\mathrm{Spec}\,A$ と正則読み出し・有限支持セル系を構成し、任意の診断係数体 $\Lambda$ で全幾何点 $\dim_\Lambda H^1(\mathscr D_{\bar b,\Lambda})=\beta(b)$ を証明する。
- **補題 D.4（一次 Betti 数の上半連続性）**：pseudo-coherent $\mathcal O_B$-加群複体 $E$（局所的に上に有界な有限階数自由複体）に対する $b\mapsto\dim_{\kappa(b)}H^1(E\otimes^{\mathbf L}_{\mathcal O_B}\kappa(b))$ の上半連続性を 3 項 $P^0\xrightarrow A P^1\xrightarrow B P^2$ とブロック対角行列小行列式から証明する。
- **命題 D.5（全ファイバーでの pseudo-coherent 実現不能性）**：$B=\mathrm{Spec}\,\mathbb Q[\lambda,\mu]$・$\beta=\mathbf 1_{V(\lambda)\cap D(\mu)}$ をすべての点で導来ファイバーの一次 Betti 数とする pseudo-coherent（特に perfect）$\mathcal O_B$-複体が存在しないことを証明する。
- **定理 16.27（構成可能な診断次元の実現）**：定理 D.3 と命題 D.5 を構成 16.8 の枠組みで統合し、実現スキームと診断 étale 層複体の同一原始入力生成および導来ファイバーとの対比を証明する。

### AC-19: 付録 D.5–D.6 + 第16章 16.13（補題 D.6・構成 D.7・定理 D.8・命題 D.9・例 D.10・構成 16.31・定理 16.32）

- **補題 D.6（一般の有限根スキーム）**：任意スキーム $B$ 上のモニック多項式 $P(z)\in\Gamma(B,\mathcal O_B)[z]$（$P=1$ 許容）と $Z=\mathrm{Spec}_B(\mathcal O_B[z]/(P))$ に対し、厳密局所環 $A^{\mathrm{sh}}$ 上の有限自由代数 $E=A^{\mathrm{sh}}[z]/(P)$ での冪等元一意持ち上げ（$e^2-e=0$ の Jacobian $(2e-1)^2=1$）による茎同型 $(p_*\underline\Lambda)_{\bar b}\cong\Lambda^{\{a\in\Omega\mid P_{\bar b}(a)=0\}}$、任意基底変更可換性、および $Q\mid P$ 閉埋込み制限可換性を証明する。
- **構成 D.7（原始自己準同型のスペクトル診断）・構成 16.31（原始操作からのスペクトル根診断）**：第 6 章有限局所自由実現族上で、原始単項線形演算および多重線形演算の 1 引数以外を 0 項生成切断に固定した単項線形写像の合成・和・スカラー倍から得る原始自己準同型 $A_{\ell,s}$ に対し、$P_{\sigma,\ell}(z)=\prod_{s\in S_\sigma}\det(z1-A_{\ell,s})$（階数 0・空支持で $1$）・$Z_{\sigma,\ell}$ と小 étale 層複体 $\mathscr D_{\mathrm{sp}}^\bullet$ を構成する。
- **定理 D.8（スペクトル診断の茎・基底変更・降下）・定理 16.32 前半（茎・基底変更・商スタックへの降下）**：各幾何点での相異なる固有値和集合上の関数複体復元、任意基底変更 $g^{-1}\mathscr D_{\mathrm{sp},B}\cong\mathscr D_{\mathrm{sp},B'}$、式 (6.4) 右作用の共役不変性による商スタック $[X_{\boldsymbol n}/G_{\boldsymbol n}]$（滑らかな試験スキームと étale 被覆の site）上の層複体への降下と引き戻し一致（不変スカラー読み出しの構成 16.8 を $1\times 1$ 自己準同型として降下させる場合を含む）、および D.5 末尾の非不変成分 $A_{11}$ 反例 vs 不変量 $\varphi(Av)$ を証明する。
- **命題 D.9・定理 16.32 後半（大域的な根の選択）**：幾何基点付き連結基底 $U$ 上の有限 étale $R\to U$ と冪零イデアル定義の閉埋込み $R\hookrightarrow Z_U$（$Z_U$ 有限 étale なら $R=Z_U$）に対し、番号付け $\mathfrak S_r$-torsor $W\to U$・モノドロミー作用・大域切断 $U\to R$ と固定点の一対一対応・置換加群局所系 $\Lambda^E$、および D.6 末尾の反例（$U=\mathrm{Spec}\,k[\epsilon]/(\epsilon^2)$ 上の $z^2-\epsilon$ は全幾何点で 1 根だが大域切断・有限 étale $R$ 不存在）を証明する。
- **例 D.10（分裂する二根と交換される二根）**：$\operatorname{char}k\ne 2$・$U=\mathrm{Spec}\,k[t,t^{-1}]$ での $z(z-t)$（大域 2 切断・自明モノドロミー）vs $z^2-t$（連結有限 étale 2 重被覆・交換モノドロミー・付値矛盾による大域切断不存在）、$\mathbb A_k^1$ 延長の $t=0$ 単一根、および診断係数で $2$ 可逆時の不変/反対称直和分解・不変部分完全性 vs $\Lambda=\mathbb F_2$ での和写像非完全性、ならびに幾何標数 $2$ との区別を証明する。

### AC-20: 集約入口・監査登録・CI・全体性能確認

- `Formal/SHIGURE/Part5.lean` が `Formal/SHIGURE/Part5/**` の全公開モジュールを import し、`Formal/SHIGURE.lean` が `Formal.SHIGURE.Part5` を import して全宣言に到達可能であること。
- AC-01〜AC-19 の全主定理・命題・補題・系・具体例の定理が、`Formal/SHIGURE/AxiomAudit/Part5*.lean` に登録され、`Formal/SHIGURE/AxiomAudit.lean` から集約されていること（既存 Part 1–4 の監査ファイルは変更しない）。
- 固定 commit の `main` 上で `.github/workflows/lean.yml` の `SHIGURE build and kernel audit` ジョブが全項目（孤立 import 検査、`lake build +Formal.SHIGURE`、全宣言の構文・標準公理依存検査、異常系テスト、カーネル公理監査）に成功し、単体ファイルの elaboration + カーネル確認時間が 30 秒以内かつ既定 `maxHeartbeats` 原則を満たしていること。

---

## 5. Failure Contract（本作業での失敗判定条件）

次のいずれかに該当した場合、該当 PR または PRD 完了判定を **不合格（Reject / 未達）** とする。

1. `Formal/SHIGURE/**` または `Formal/SHIGURE.lean` に `Formal.AG`、`Formal.Util`、`ResearchLean` への import、または `axiom` / `admit` / `sorry` / `unsafe` / `native_decide` / `debug.skipKernelTC` が 1 件でも存在する。
2. AC-01〜AC-19 のいずれかの定義・構成・設定・証明付き主張・具体例（節内の明示構成・比較・無番号反例を含む）が未実装・未証明、または監査モジュールへ未登録である。
3. 数学本文（第14–16章・付録 C.5–C.7・付録 D）にない material premise を追加したまま未解消で閉じる、結論を弱化する、対象を無断で縮小する（例：任意可換環を体や非零環に限定、診断係数環 $\Lambda$ を基礎環 $k$ や $\mathbb Q$ に固定、一般モニック多項式を分裂済みに限定、任意正定値内積を標準内積のみに限定、非可逆変更 2-ファイバーを可逆群のみに縮小、空支持・空スキーム・ループ・平行辺を除外）、または wrapper / alias / repackage で通している。
4. 結論相当の性質を定義フィールドや構成選択に埋め込む definitional escape（例：定理 14.5 で随伴同値を直接仮定する、定理 16.6 で $\tau$ の連結射一致を仮定する、補題 D.1 / D.6 で茎同型を層の定義に埋め込む、命題 D.9 でモノドロミー固定点対応を仮定する等）、または mathlib・既存 `Part1`–`Part4` の構成と接続しない閉じたラッパーで済ませている。
5. PRD 完了前に、本 PRD への参照がリポジトリ内の他文書・コードに残っている、または恒久規律の更新漏れがある。

---

## 6. 対象外（Non-Goals）

- 数学本文第V部で将来の研究課題として明記された次の 7 問題：
  - **問題 14.11**（一般の正の式の選言や非線形存在量化を含むテンソル方式定義域の非平坦係数変更交換条件）
  - **問題 14.12**（非可逆 view 変更・protocol 辺忘却に対する解族関手の充満性・忠実性・本質的全射性の原始パラメータ判定）
  - **問題 15.10**（非可逆変更のファイバーの原始操作式からの表示・比較射持ち上げ判定）
  - **問題 15.11**（完全でない等式理論解釈に対する mate 可逆性の Law・翻訳からの判定、部分操作定義域左随伴、条件付き解族制限での mate 可逆性）
  - **問題 16.17**（一般の関係係数や無限セル系への面・非自明輸送付き零性反映判定の拡張）
  - **問題 16.18**（診断の比較から第 11 章修復 groupoid の全対象・全再同定を回復する Law 値診断複体比較の構成条件）
  - **問題 16.19**（値域も輸送する一般読み出しに対する実現商スタック上の診断降下条件）
- 付録 C のうち第IV部で完了済みの節（C.1–C.4, C.8–C.9）。
- 第VI部・第VII部・付録 E の形式化。
- 既存の `Formal/AG/`、`Formal/Util/`、`research/lean/`、ツール群（`tools/`）、公開面（`website/`）、および `.github/workflows/lean.yml` の改修。

---

## 7. 停止条件

`$lean-prd-loop` の停止条件および [Lean 品質基準](../aat/lean_quality_standard.md) §5.3 に従う。
