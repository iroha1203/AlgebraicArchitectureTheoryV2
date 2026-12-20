# SHIGURE Lean 形式化 PRD（第VI部後半：観測の十分性と選択・修復と観測）

| 項目 | 内容 |
| --- | --- |
| 状態 | Draft |
| 対象配置 | `Formal/SHIGURE.lean`, `Formal/SHIGURE/Part6.lean`, `Formal/SHIGURE/Part6/ObservationSufficiency/**`, `Formal/SHIGURE/Part6/LocalVisibilityGluing/**`, `Formal/SHIGURE/Part6/RepairObservation/**`, `Formal/SHIGURE/Part6/IntegerAffineRepair/**`, `Formal/SHIGURE/Part6/OverwritePareto/**`, `Formal/SHIGURE/AxiomAudit/Part6*.lean`, `Formal/SHIGURE/AxiomAudit.lean` |
| 親計画 Issue | GitHub Issue `#6439` |
| 数学本文（Tier 1 参照先） | [第20章](../aat/algebraic_geometric_theory/part_6/chapter_20_observation_sufficiency_and_selection.md)（20.1–20.7, 20.9–20.11節）, [第21章](../aat/algebraic_geometric_theory/part_6/chapter_21_repair_and_observation.md)（21.1–21.14節、補題 21.24 を除く）, [共通記号](../aat/algebraic_geometric_theory/notation.md) |
| 適用ガイドライン | [AAT guideline](../aat/guideline.md), [Lean 品質基準](../aat/lean_quality_standard.md), [Workflow guideline](../workflow/guideline.md), [PRD guideline](guideline.md), [語彙ルール](../workflow/vocabulary.md) |
| 実行ループ | `$lean-prd-loop` |
| CI 変更要否 | 不要（既存の `.github/workflows/lean.yml` ジョブ `SHIGURE build and kernel audit` が `Formal/SHIGURE/**`、`Formal/SHIGURE.lean`、`Formal/SHIGURE/AxiomAudit/**` を自動対象とする） |

---

## 1. 問い

> 既存の `Formal/SHIGURE/Part1/**`〜`Part5/**`、第VI部前半モジュール（`IntegerSmithNormalForm/**`, `OccurrenceIdentity/**`, `PartialPresentations/**`, `ObservationRevision/**`）、および現行の独立 CI・分割公理監査基盤の上で、`Formal/AG/`・`Formal/Util/`・`research/lean/ResearchLean/` を一切 import せずに、数学本文の第VI部後半を仮定の追加や結論の弱化なしに Lean カーネルで検証できるか。

対象は第20章（20.1–20.7, 20.9–20.11 節）と第21章（補題 21.24 を除く全節）の計 57 必須項目（定義・構成・設定 12 件、番号付き証明付き主張 30 件、番号付き具体例 15 件）および節内の明示補足主張・アルゴリズム構成・無番号反例である。

---

## 2. 現状診断

- 数学本文 `docs/aat/algebraic_geometric_theory/` の第VI部後半は、第20章（719 行）と第21章（1,077 行）の計 1,796 行からなる（20.8 節の系 20.17 は第VII部依存のため対象外、21.12 節の補題 21.24 は先行形式化済み）。
  - **第20章（観測の十分性と選択：20.1–20.7, 20.9–20.11 節）**：状態観測・Law 読み出しから実現族の観測と解の族を構成し、出力の因子化、共通候補、群作用の最適問い合わせ数、安全な粗視化と自然な選択、有限幅観測の分離、端点観測核、許容変更軌道上の局所可視性、共有照合の忠実性、および最小公開補完を扱う。
  - **第21章（修復と観測：補題 21.24 を除く全節）**：第11章アリアドネ設定から線形補正方程式と修復 groupoid の比較を構成し、可否判定と数値補正の二核条件・最適問い合わせ数、有限座標求解、アフィンスキーム上の構成可能分割と小行列式チャート求解、範囲拡大、非線形適応判定、凍結範囲の三項保存則、重み付き静的・適応決定木、整数アフィン修復と単因子による剰余障害分解、上書き置換、および範囲・観測費用のパレート最適化を扱う。
- `Formal/SHIGURE/` 配下には第I部（`Part1/**`）、第II部（`Part2/**`）、第III部（`Part3/**` + `Part3.lean`）、第IV部（`Part4/**` + `Part4.lean`）、第V部（`Part5/**` + `Part5.lean`）、第VI部前半（`Part6/{IntegerSmithNormalForm,OccurrenceIdentity,PartialPresentations,ObservationRevision}/**` + `Part6.lean`）、および分割済み公理監査構造（`AxiomAudit/**` + 薄い集約入口 `AxiomAudit.lean`）が完了・マージ済みである。
- `.github/workflows/lean.yml` の `SHIGURE build and kernel audit` ジョブが孤立 import 検査、`lake build +Formal.SHIGURE`、全宣言の構文・標準公理依存検査、およびカーネル公理監査を自動実行する。
- Lean 環境は `leanprover/lean4:v4.28.0` / `mathlib v4.28.0` であり、第VI部後半に対応する `Formal/SHIGURE/Part6/` 配下のモジュール群は未作成である。

---

## 3. 全体設計と不変条件

### 3.1 完全独立の不変条件（`Formal/AG` 等との非依存）

- `Formal/SHIGURE/**` および `Formal/SHIGURE.lean` が import できるのは `Mathlib.*`、`Std.*`、`Lean.*`、`Formal.SHIGURE.*`（`AssertStandardAxiomsTest` を除く）のみとする（既存の `check_shigure_imports.lean` による機械検査を維持する）。
- `Formal/SHIGURE/Part6/**` の新規モジュールからは、既存の `Part1`（定理 1.8・定理 2.6）、`Part3`（第8章 構成 8.8・例 8.7）、`Part4`（第10章 定義 10.7・定理 10.8、第11章 設定 11.1・補題 11.3・命題 11.5a・例 11.14–11.16・定理 11.23）、`Part5`（第15章 保存反映持ち上げ・定理 15.12、第16章 定義 16.1・命題 16.2・定理 16.15・定理 16.22・定理 16.25）、および第VI部前半の `Part6/IntegerSmithNormalForm/**`（補題 21.24 と整数核・像・格子求解 API）を直接再利用して接続する。
- `Formal/SHIGURE/AxiomAudit/` の既存 Part 1–5 および第VI部前半の監査ファイルは編集せず、新規モジュール `Formal/SHIGURE/AxiomAudit/Part6*.lean` を追加し、`Formal/SHIGURE/AxiomAudit.lean` に import を追加する（[AAT guideline](../aat/guideline.md#shigure-の形式化) に従う）。
- `Formal.lean`、`Formal/AG/`、`Formal/Util/`、`research/lean/`、`.github/workflows/lean.yml` は本 PRD では変更しない。

### 3.2 数学本文との整合・mathlib 接続・Lean 品質・ビルド性能規律

- すべての新規宣言は [Lean 品質基準](../aat/lean_quality_standard.md) に従う：
  - **§1.1 material premise の三分類申告**：PR 本文で各定理の仮定を「本文由来（部・定理番号つき）」「解消済み（解消宣言名つき）」「未解消」に分類して申告する。未解消仮定を持つ定理は本 PRD の完了根拠としない。
  - **§1.2 premise 使用性**：未使用引数を残さない。
  - **§1.3–§2.3 API 接続義務と mathlib 重複実装の禁止**：
    - mathlib v4.28.0 に存在する概念（`CategoryTheory.Groupoid`, `CategoryTheory.Equivalence`, `MulAction`, `MulAction.stabilizer`, `Subgroup`, `MonoidHom`, `LinearMap`, `Module.Dual`, `Submodule`, `Submodule.Quotient`, `Matrix`, `Matrix.trace`, `Matrix.rank`, `Matrix.submatrix`, `Matrix.det`, `PrimeSpectrum`, `IsConstructible`, `LaurentPolynomial`, `Rat`, `ENat`, `EReal`, `Fintype`, `Finset`, `ZMod` 等）はそのまま用いるか、やむを得ず別表現を選ぶ場合は `Implementation notes` に理由を明記し comparison map による同値・同型で直接接続する。
    - 問い合わせ・Law 読み出し・解の族、安全な粗視化と自己同型輸送、有限幅診断比較、局所可視性・共有照合・最小公開補完、線形補正方程式・適応決定的手続き、正則行列族の構成可能分割・小行列式チャート求解、凍結範囲三項保存則、重み付き静的/適応決定木、整数アフィン修復・剰余障害分解、上書き置換・パレート最適化は `Formal/SHIGURE/Part6/` 内に小さく定義し、mathlib および既存 `Part1`–`Part6`（特に `Part3`・`Part4`・`Part5`・`Part6/IntegerSmithNormalForm`）との明示的な接続定理を備える。
  - **§1.4 instance ペア**：新規の `Prop` 述語・出力十分性・共通候補存在・粗視化安全性・自然な選択・局所可視性・共有照合忠実性・判定/数値補正十分性・上書き有効性・パレート極小性に対し、肯定・否定の双方の witness を備える（本文の番号付き 15 例および無番号具体例・反例を直接形式化する）。
  - **§2.1–§2.5**：小さい定義、data と `Prop` の分離、definitional escape 禁止、API 設計規律（mathlib 準拠：公開の主要定義に `ext` / `@[simps]` / constructor / destructor / 特徴づけ補題を定義と合わせて提供）、自明でない表現選択への `Implementation notes` 記載。
  - **§4.1 標準公理検査**：許容するカーネル公理は `propext`, `Classical.choice`, `Quot.sound` のみ。`axiom`, `admit`, `sorry`, `unsafe`, `native_decide`, `debug.skipKernelTC` を禁止する。
- **一般性・基礎環・有限計算の規約**（[共通記号](../aat/algebraic_geometric_theory/notation.md)・第20–21章）：
  - 本文で有限と明記された箇所を除き、勝手な有限次元化・有限集合化・非空化・単射化を行わない。具体的には、任意集合・任意群（定理 20.4、定理 20.7(1)–(2)）、任意可換環と非単射写像 $A$（定理 20.19、定理 20.22）、任意体・任意次元線形空間（定理 21.3、定理 21.4、系 21.5［有限 $J$］、定理 21.6、定理 21.21［有限 $J_0$］）、任意部分群 $N\le\mathbb Z^n$ とアーベル群準同型観測（定理 21.23）、任意入力族 $U$（定理 21.32）の一般性を保つ。
  - 適応的な決定的手続きを扱う定理（定理 20.7(2)、定理 21.6、命題 21.16、定理 21.20、定理 21.21、定理 21.23、定理 21.32）では、静的な部分集合の最小値と同一視せず、返答履歴から次の問い合わせまたは最終出力を返す決定的手続き（決定木・履歴関数）を明示的に定義し、重複問い合わせを含む実行長・最悪費用に対して下限と上限の双方を証明する。
  - 有限計算・アルゴリズムを主張する定理・命題（定理 20.7(3)、構成 20.8、定理 20.9、定理 20.25、命題 20.26、命題 21.9、定理 21.20、定理 21.25、定理 21.34）では、存在証明だけで済ませず、本文の前提（有限表・決定可能等号・実効体演算・非負有理数費用・有限生成格子等）の下で計算可能な構成・判定関数（および不存在時の反証データ生成）とその停止性・健全性・完全性を証明する。
  - 補題 21.24 は既存の `Formal/SHIGURE/Part6/IntegerSmithNormalForm/**` を直接再利用し、整数消去の再実装を行わない。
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
    │   └── Part6*.lean                            -- 第VI部後半トピック別の新規監査モジュール群
    ├── Part1/ ... Part5/ ...
    ├── Part6.lean                                 -- 第VI部 集約入口（前半＋後半を集約）
    └── Part6/
        ├── IntegerSmithNormalForm/                -- （既存）補題 21.24・整数核/像/格子求解
        ├── OccurrenceIdentity/                    -- （既存）第17章
        ├── PartialPresentations/                  -- （既存）第18章
        ├── ObservationRevision/                   -- （既存）第19章 19.1–19.5
        ├── ObservationSufficiency/
        │   ├── QueriesAndReadouts.lean            -- 20.1: 構成 20.1, 命題 20.2, トレース不変性
        │   ├── FactorizationAndFamilies.lean      -- 20.2–20.3: 定理 20.4, 構成 20.5, 共通候補・輸送
        │   ├── GroupActionQueries.lean            -- 20.4: 定理 20.7（適応手続き・有限表算法）
        │   ├── SafeCoarsenings.lean               -- 20.5: 構成 20.8, 定理 20.9, Part 4/5 接続
        │   ├── FiniteWidthSeparation.lean         -- 20.6–20.7: 定理 20.13, 定理 20.14, 系 20.16
        │   └── Chapter20Examples.lean             -- 20.1–20.6: 例 20.3, 20.6, 20.10, 20.11, 20.15 等
        ├── LocalVisibilityGluing/
        │   ├── LocalVisibility.lean               -- 20.9: 設定 20.18, 定理 20.19
        │   ├── SharedValueGluing.lean             -- 20.10: 構成 20.21, 定理 20.22
        │   ├── MinimalPublicCompletion.lean       -- 20.11: 設定 20.24, 定理 20.25, 命題 20.26
        │   └── VisibilityGluingExamples.lean      -- 20.9–20.11: 例 20.20, 20.23, 20.27
        ├── RepairObservation/
        │   ├── LinearCorrectionProblem.lean       -- 21.1: 構成 21.1, 命題 21.2, アフィン網生成
        │   ├── ResidualDualEvidence.lean          -- 21.2: 定理 21.3, 周期観測対応
        │   ├── KernelSufficiency.lean             -- 21.3–21.4: 定理 21.4, 系 21.5, 定理 21.6
        │   ├── EffectiveRepairRestoration.lean    -- 21.5: 命題 21.9, 有限体列挙法
        │   ├── ConstructibleStratification.lean   -- 21.6: 設定 21.11, 定理 21.12, 命題 21.13
        │   ├── ScopeExpansionAndAdaptive.lean     -- 21.7–21.8: 定理 21.15, 命題 21.16
        │   ├── ThreeTermConservation.lean         -- 21.9: 定理 21.17
        │   ├── WeightedQueries.lean               -- 21.10: 設定 21.19, 定理 21.20, 定理 21.21
        │   └── RepairObservationExamples.lean     -- 21.4–21.9: 例 21.7, 21.8, 21.14, 21.18 等
        ├── IntegerAffineRepair/
        │   ├── IntegerKernelConditions.lean       -- 21.11: 設定 21.22, 定理 21.23
        │   ├── InvariantFactorObstruction.lean    -- 21.12: 定理 21.25（IntegerSmithNormalForm 接続）
        │   └── IntegerRepairExamples.lean         -- 21.12: 例 21.26
        └── OverwritePareto/
            ├── OverwriteMatrices.lean             -- 21.13: 構成 21.27, 定理 21.28, 命題 21.30
            ├── ScopeSelectionMonotonicity.lean    -- 21.14: 定義 21.31, 定理 21.32
            ├── ParetoOptimization.lean            -- 21.14: 定理 21.34
            └── OverwriteParetoExamples.lean       -- 21.13–21.14: 例 21.29, 21.33, 非凸パレート例
```

（1 ファイルが過大になる場合や elaboration 時間が 30 秒に近づく場合は責務ごと・例ごとにさらに細分化し、集約入口 `Formal/SHIGURE/Part6.lean` を通じて `Formal/SHIGURE.lean` から到達可能にする。）

### 3.4 実装計画（依存順と並列トラック）

`$lean-prd-loop` の Phase 1 で各トラックの公開型・インターフェースを先行固定し、Phase 2 は次の依存順で並列に進める（個別の Issue / PR 分割はループ側で判断する）。

1. **第20章基礎・診断トラック**：AC-01（20.1–20.3）を起点に、AC-02（20.4–20.5）および AC-03（20.6–20.7、`Part5` 接続）を並行展開する。
2. **第20章局所可視性・公開補完トラック**：AC-04（20.9–20.10、定理 20.4 に依存）→ AC-05（20.11、AC-04 と既存 `Part6/IntegerSmithNormalForm` に依存）。
3. **第21章線形修復・観測トラック**：AC-06（21.1–21.2、`Part4` 接続）→ AC-07（21.3–21.5、定理 20.4・AC-06 に依存）→ AC-08（21.6）・AC-09（21.7–21.9）・AC-10（21.10）を並行展開する。
4. **第21章整数修復・上書き・パレートトラック**：AC-11（21.11–21.12、既存 `Part6/IntegerSmithNormalForm` に依存）と AC-06/07 を合流させ、AC-12（21.13–21.14）を実装する。
5. **統合・監査**：AC-01〜AC-12 完了後に AC-13（`Part6.lean` 集約・`AxiomAudit/Part6*.lean` 登録・CI 確認）を閉じる。

---

## 4. 一次仕様（Target Statements）と受け入れ条件（Acceptance Criteria）

本節を本 PRD における **target statement の一次仕様**（[Lean 品質基準](../aat/lean_quality_standard.md) §5）とする。各 AC の数学的主張・仮定・結論は対応する数学本文の番号付き項目および節内の明示主張・具体例・反例を基準とし、仮定の追加・結論の弱化・対象縮小（不要な有限次元化・有限集合化・非空化・単射化・適応手続きの静的置換等）を禁止する。

### AC-01: 第20章 20.1–20.3（構成 20.1・命題 20.2・例 20.3・定理 20.4・構成 20.5・例 20.6）

- **構成 20.1（評価状態を指定した問い合わせ）**：実現とその同型からなる族 $\mathcal U$、状態集合 $X_s(A)$、同型可換な状態観測 $o_A:X_t(A)\to O$、状態付き族 $\mathcal X_s\to\mathcal U$ を与える。自然な評価状態切断 $s_j(A)\in X_s(A)$ を持つ型付き有限操作語 $w_j:s\to t$ について問い合わせ式 (20.1) $q_j(A)=o_A(w_{j,A}(s_j(A)))$（複数入力の有限積含む）を定義する。
  - Law の読み出しでは、両辺・残差・指定量の評価値 $v_\ell(A)\in Y_\ell(A)$、同型輸送 $T_\phi$、固定値域読み出し $r_A:Y_\ell(A)\to O_\ell$、値保持の自然な切断、および必須 Law 残差が全モデルで $0$ であることを扱う。
  - 自然な切断を持たない場合は、許された印の集合 $M_j(A)\subseteq\mathrm{dom}(w_{j,A})$ による印付き問い合わせと印忘却条件（非空性＋全印恒常性との同値、空状態集合・空値域での非存在注意含む）を定義する。
- **命題 20.2（生成した観測の自然性）**：構成 20.1 の問い合わせと固定値域への不変な Law 読み出し（印忘却成分の非空・恒常仮定下）が同型不変な観測関手 $q:\mathcal U\to B$（$B$ は積または像の離散 groupoid）を誘導すること（`Part1` 定理 1.8・定理 2.6 接続）、係数変更との可換仮定下で $q$ が係数変更に関して自然であること、および値保持の Law 評価が $Y_\ell$ 上の自然な切断になることを証明する。あわせて 20.1 節末尾の補足（有限自由加群の線形自己準同型 $M$ のトレースの基底変更不変性 $\mathrm{tr}(gMg^{-1})=\mathrm{tr}(M)$ と、特定行列成分の基底変更非不変性）を証明する。
- **例 20.3（台帳の状態と未知係数）**：[例 8.7](../aat/algebraic_geometric_theory/part_3/chapter_8_constrained_changes_and_completions.md)（`Part3` 接続）の台帳モデル $p(B,C)=B+C$, $\mathrm{apply}_u$, $\mathrm{compact}_t$ において、公開値読み出しが $B+C+u, B+C$ となり $\lambda,\mu$ に依存しないことと、基底・零状態固定での入力 $1$ 第一座標読み出しが $\lambda,\mu$ を返すことを証明する。
- **定理 20.4（出力の因子化）**：任意集合 $U_s,Z$・観測 $q:U_s\to B$・出力 $f:U_s\to Z$ に対する「一意な $\bar f:q(U_s)\to Z$ による $f=\bar f q$」とファイバー恒常性の同値（述語 $Z=\{0,1\}$ 含む）、および任意群準同型 $O:G\to Q$・部分群 $\Gamma\le G$ に対する「$g\in\Gamma$ 判定の十分性 $\iff \ker O\subseteq\Gamma$」を証明する。
- **構成 20.5（変更元を動かすすべての解からなる族）**：`Part3` 構成 8.8 の許容規則 $H$・固定部分 $K_{\mathrm{fix}}$・入力関手 $a:\mathcal U\to\mathcal M$・評価関手 $V\hookrightarrow E$ と輸送条件式 (20.2a) から、四つ組 $(u,c,\alpha,e)$（式 (20.2)）と射影関手 $p:\mathcal F\to\mathcal U$ を構成し、厳密ファイバーが第8章の条件付き変更族 $\mathcal F^\partial_{a(u),H,V}$ と一致すること、および 2-ファイバーと厳密ファイバーの圏同値を証明する（固定規則の場合と、入力とともに動く許容規則 $T_\tau,\beta_{\tau,c}$ の場合の両方を構成・証明する）。
- **20.3 節の共通候補と例 20.6（各実現の解と共通候補）**：非空観測ファイバー $U_{s,b}$ における式 (20.3) の三つの量化順序、係数変更 $R\to S$ による有効候補の前向き保存、観測値だけから有効な候補を返す関数の存在と「全 $b\in q(U_s)$ で共通候補集合 $\bigcap_{u\in U_{s,b}}\{c:\mathrm{Valid}(u,c)\}\ne\varnothing$」との同値、実現同型 $\phi:u\to u'$ による共通候補集合の全単射輸送、および例 20.6（$U=C=\{0,1\}$、定数観測での各実現解存在 vs 共通候補空、恒等問い合わせ追加での共通候補回復）を証明する。

### AC-02: 第20章 20.4–20.5（定理 20.7・構成 20.8・定理 20.9・例 20.10・例 20.11）

- **定理 20.7（作用の観測と最適問い合わせ数）**：任意群 $G$ の任意集合 $X$ への左作用と部分群 $\Gamma\le G$ に対し、(1) $J\subseteq X$ 上の観測の十分性 $\iff G_{(J)}\subseteq\Gamma$、(2) 適応的な決定的手続き（重複問い合わせも計上）の最悪時問い合わせ数の最小値が $\min\{|J|:J\subseteq X\text{ 有限}, G_{(J)}\subseteq\Gamma\}$（存在しなければ $\infty$ かつ正答手続き不存在）であること、(3) 有限表での十分集合存在判定・最小十分集合と正答手続きの生成・不存在時の証拠データ $g\in G_{(X)}\setminus\Gamma$ 生成の有限計算（2元群の1点集合自明作用・自明 $\Gamma$ の具体例含む）を証明する。
- **構成 20.8（有限原始表からの安全な粗視化の生成）**：非空有限集合 $S_0,T_0,V_0$・全射 reading $r:S_0\to T_0$・無ループ有向単純辺表・非空頂点支持 $T_v\subseteq T_0$・係数 $\mathbb Q$ に対し、同値関係対 $R=(R_T,R_V)$ による商グラフ・商支持、任意の $A\subseteq T_0/R_T$ でのコチェイン複体比較射式 (20.4) $F_{R,A}$（`Part5` 命題 16.2 接続）、全 $A$ での $H^1(F_{R,A})$ 同型としての安全性、安全な候補・極大安全元（恒等分割による非空性と存在）の有理掃き出し法による有限計算、および原始入力の自己同型群の有限列挙と輸送が安全性・包含順序を保つことを構成・証明する。
- **定理 20.9（自然な極大安全元と固定元）**：構成 20.8 の入力 $M$ と同型な入力からなる groupoid 上で、すべての同型に関して自然な極大安全元を一つずつ選べることと、$\mathrm{Aut}(M)$ の全元で固定される極大安全元の存在との同値、および有限表からの判定・生成アルゴリズムを証明する。
- **例 20.10（極大元はあっても自然に選べない）**：3頂点サイクル $0\to 1\to 2\to 0$（$S_0=T_0=\{*\}$）において、3通りの2頂点併合が極大安全元であり全併合は非安全、回転自己同型が3極大元を巡回置換するため自然な選択が存在しないこと、および対照例（2頂点1辺）で全併合が唯一の自己同型固定極大安全元になることを証明する。
- **例 20.11（幾何ファイバーの解と正則な切断）**：標数 $\ne 2$ の代数閉体 $k$ 上の $p:\mathbb G_m\to\mathbb G_m\ (z\mapsto z^2=t)$ において、全幾何ファイバーに 2 解が存在し、自身による引き戻し上で切断を持つ全射 étale 被覆である一方、Laurent 多項式環 $k[t,t^{-1}]$ の単元構造から大域的正則切断が存在せず、さらに関数体 $k(t)$ における $t=0$ 付値の奇偶から Zariski 局所切断も存在しないことを証明する。
- **20.5 節末尾の既存部接続**：`Part4` 定理 10.8・定義 10.7 による局所解・コサイクルの大域解貼り合わせ圏同値、`Part5` 第15章準同型 $r:G\to Q$ の適合持ち上げファイバーの右 $L$-torsor 構造と合成整合切断（群準同型切断）、および `Part5` 定理 16.15 の双対サイクル周期観測 $\langle x,[z_j]\rangle$ による障害零性判定・比較射引き戻し互換を証明する。

### AC-03: 第20章 20.6–20.7（定理 20.13・定理 20.14・例 20.15・系 20.16）

- **定理 20.13（全十分 Law 族と支持安全性）**：`Part5` 定義 16.1・命題 16.2 の有限 Source・reading $q_c=\rho q_f$・支持セル系・体 $\Lambda$ 上の比較 $u_A$ に対し、「全 $A\subseteq T_c$ で $H^1(u_A)$ 同型（安全性）」と「$q_c$ に十分な任意の有限 Law 評価族（$T_c\to\{0,1\}$ 指示関数を含む）で生成された Law 値診断の一次比較が同型」との同値を証明する（直和分解 $D_{q_c}^\bullet=\bigoplus_a C_\bullet(K_c[A_a];\Lambda)^\vee$ 接続）。あわせて 20.6 節の帰結として、`Part5` 定理 16.22 の基本変形が任意の十分 Law 族に対して安全であることを証明する。
- **定理 20.14（任意の有限幅に対する分離）**：各 $k\ge 0$（$k=0$ 含む）に対し、$n=\max(2,k+1)$, $C=\mathbb Z/n\mathbb Z$, $S=C\times\{0,1\}$ 上の閉路側・道側の2原始比較を構成し、$|A|\le k$ のすべての $H^1(u_A)$ 比較および支持包含制限射が一致し幅 $k$ 以下の任意の十分 Law 族の一次診断比較も一致する一方、全支持 $A=C$ では道側が安全（$H^1=0$）・閉路側が非安全（周期写像 $\mathrm{per}$ により $H^1\cong\Lambda$、定数 Law の診断欠損 $(0,0)$ vs $(0,1)$）であることを証明する。あわせて $n=2, A=\{0\}$ での $H^0$ 比較の相違（閉路側 $\Lambda$ vs 道側 $\Lambda^2$）を証明する。
- **例 20.15（有限幅で見えない類を交差の零次で読む）**：定理 20.14 の閉路側を $A=\{0\}, B=C\setminus\{0\}$ に分割したとき、$A\cap B=\varnothing$ だが実セル交差が $\{w_{-1},w_0\}$ となり、差制限 $r_c^0, r_f^0$ から $Q_c=0, Q_f\cong\Lambda, q:0\to\Lambda, Z=0$、定理 16.25（`Part5` 接続）の余核が $\mathrm{coker}\,q$ に一致し、交差零次類 $z=(0,1)$ の連結射像が $a_0$ で値 $1$（周期 $1$）の非零 $H^1$ 類を生成することを証明する。
- **系 20.16（同型比較の適合性を観測から判定する条件）**：`Part5` 定理 15.12 の観測関手 $O$ と同型比較 $c:X\to Y$ において、未知入力 $(a,b)\in G_X\times G_Y$・観測 $r(a,b)=(O(a),O(b))$ に対する $bc=ca$ の判定十分性が終点観測準同型 $r_Y$ の単射性（$K_Y=1$）と同値であること、成立時は $O(b)O(c)=O(c)O(a)$ で判定でき、さらに $K_X=K_Y=1$ より $r$ 自体が単射で端点変更が一意に回復されることを証明する。

### AC-04: 第20章 20.9–20.10（設定 20.18・定理 20.19・例 20.20・構成 20.21・定理 20.22・例 20.23）

- **設定 20.18（変更候補と公開読取り）**：許容変更候補集合 $\Omega_H$、局所評価 $e_i:\Omega_H\to Z_i$（部分評価の定義可能性含む）、公開読取り $r_i:\Omega_H\to O_i$、局所的可視性（実像 $r_i(\Omega_H)$ 上の因子化）、および任意可換環 $R$ 上のアフィン変更族式 (20.5) $\Omega_H=x_0+\mathrm{im}\,A$, $r_i(x)=R_ix$, $e_i(x)=L_ix-c_i$（$A$ 非単射許容）を定義する。
- **定理 20.19（変更軌道上の可視性の核条件）**：任意可換環 $R$ 上の式 (20.5) で局所的可視性が式 (20.6) $\ker(R_iA)\subseteq\ker(L_iA)$ と同値であること、成立時の一意な $R$-線形写像 $\phi_i:\mathrm{im}(R_iA)\to Z_i$ による実像上のアフィン因子化 $\bar e_i(R_ix_0+y)=L_ix_0-c_i+\phi_i(y)$、および体上での行空間包含・有限掃き出し法判定を証明する。
- **例 20.20（固定点・許容方向・整数上の延長）**：(1) $k^2$ 上 $r(x,y)=x, e(x,y)=y$ で基準点 $(0,0)$・全体 $k^2$・対角線 $\{(t,t)\}$ の可視性の違い、(2) $R=\mathbb Z, r(t)=2t, e(t)=t$ で実像 $2\mathbb Z$ 上の因子化 $\bar e(2t)=t$ は存在するが周囲の $\mathbb Z$ 全体への線形延長が存在しないことを証明する。
- **構成 20.21（原始条件からの局所候補と共有照合）**：有限座標集合 $V$ の有限被覆 $(V_i)_{i\in I}$、パッチ割当て付き原始条件 $H_\alpha$・Law 評価 $e_i$・許容評価値 $Z_i^{\mathrm{ok}}$ からの局所候補 $X_i$・局所解 $F_i$・大域解 $F$、共有読取り $u_{ij}$ と公開整合 $u_{ij}s_{ij}^i=\alpha_{ij}^i r_i$、および式 (20.7) の $M_{\mathrm{pub}}, M_{\mathrm{eq}}$ と公開照合の忠実性（$M_{\mathrm{pub}}=M_{\mathrm{eq}}$）を定義する。
- **定理 20.22（共有照合の忠実性とアフィン核条件）**：制限による全単射 $F\to M_{\mathrm{eq}}$ とその逆の構成、公開照合からの大域解一意貼り合わせ条件、および可換環 $R$ 上のアフィン表示 $\prod_i F_i=a+\mathrm{im}\,T$（大域基準点 $Ha=0$ あり）での忠実性 $\iff$ 式 (20.8) $\ker(QHT)\subseteq\ker(HT)$（ならびに全 $u_{ij}$ 単射の十分性と非必要性の注意）を証明する。
- **例 20.23（合計による評価と成分による照合）**：体 $k$ 上の2パッチ共有座標 $(x,y)$・局所 Law $x+y=0$・初期公開 $r_i(x,y)=x+y$ において、Law 評価には十分だが $(0,0),(1,-1)$ が非忠実反例を与え、第一成分または第二成分の1追加公開で忠実になることを証明する。

### AC-05: 第20章 20.11（設定 20.24・定理 20.25・命題 20.26・例 20.27）

- **設定 20.24（追加できる読取り）**：追加読取りの有限候補集合 $\Pi_0$（局所読取り・共有読取り）、非負費用 $c_j\ge 0$、選択 $J\subseteq\Pi_0$ による公開写像 $r_i^J, u_{ij}^J$、および十分な公開補完（全 $e_i$ の因子化かつ公開照合の忠実性）を定義する。
- **定理 20.25（分離集合による最小公開補完）**：有限表と決定可能評価・等号・所属の下で、2種の不成立例（(1) 局所評価不一致・初期公開一致対、(2) $M_{\mathrm{pub}}\setminus M_{\mathrm{eq}}$ 族）と分離集合 $E_b\subseteq\Pi_0$ を構成し、式 (20.9)（$J$ が十分 $\iff \forall b,\, J\cap E_b\ne\varnothing$）、十分補完存在 $\iff \forall b,\, E_b\ne\varnothing$、包含極小補完の反復削除構成、非負有理数費用での重み最小かつ包含極小な補完の有限構成（不成立例なし時の空集合・費用 $0$ 含む）、および不存在時の残存不成立例返却を証明する。
- **命題 20.26（有限アフィン表示からの補完算法）**：体上の有限行列（実効体演算・零判定）または整数行列＋有限生成格子（既存 `Part6/IntegerSmithNormalForm` の補題 21.24 接続）の入力に対し、大域解存在を事前仮定せずに、局所可視性検査（定理 20.19）・局所解 $F_i$ 求解（空 $F_i$ 分岐含む）・公開照合方程式 $Q_JHTt=-Q_JHa$ の求解と $H(a+Tt_0)=0\land HTG=0$ 検査による各 $J$ の十分性判定・最小化・反例抽出（$J$ 拡大での単調性を含む）を有限計算で構成・証明する。
- **例 20.27（候補をすべて公開しても不足する場合）**：$k^2$ 上 $e(x,y)=y$、初期公開・全追加候補が第一成分読取りのみのとき、$(0,0)$ と $(0,1)$ の分離集合が空であり十分補完が存在しないことを証明する。

### AC-06: 第21章 21.1–21.2（構成 21.1・命題 21.2・定理 21.3）

- **構成 21.1（実際の入力族と線形な補正問題）**：`Part4` 第11章の型付きセル表示 $K$・固定部分 $P=K_{\mathrm{fix}}$・常時許容辺 $E_0$・候補辺 $\mathsf E$・許可範囲 $S\subseteq\mathsf E$・体 $k$ 上線形空間の射影核 $A_v$・線形同型核輸送 $\rho_e$ に対し、アフィン欠陥依存性 $\delta(v)=\delta_0+C_{\mathrm{in}}v$ を持つ入力族 $P_{\mathrm{in}}$ から式 (21.1) $D_Sh=b_0+B_{\mathrm{in}}v,\ \pi_S:Y\to Y/\mathrm{im}\,D_S$ と再同定空間 $C_S^0=\{b\in C_{\mathrm{fix}}^0:d^0b\in P_S\}$ を構成する。あわせて具体的なアフィン網式 (21.2) $\widetilde L_e(v)(x)=M_ex+t_e^0+T_ev,\ u_f(v)=\tau_{c_f^0+C_fv}$ から経路平行移動の再帰式、欠陥 $\delta_f(v)$、微分 $d^1$、固定部分・3-セル比較条件の共通核 $P_{\mathrm{in}}$、および原始評価による線形問い合わせ $\lambda_j(v)$ を直接導出する。
- **命題 21.2（方程式とすべての実際の修復との比較）**：構成 21.1 の各入力 $v\in P_{\mathrm{in}}$ について、式 (21.1) の解集合への $C_S^0$ の作用 groupoid が実際の修復 groupoid $\mathscr R_S(K;v)$ と圏同値であり、許可範囲の包含関係と宣言の閉部分表示への制限を保つこと（`Part4` 補題 11.3・式 (11.1) 接続）、および `Part4` 命題 11.5a（第8章条件付き変更族）への接続を証明する。
- **定理 21.3（可解性・入力方向・不能証拠）**：任意体 $k$・任意次元線形空間上の $D_S:P_S\to Y,\ B_{\mathrm{in}}:P_{\mathrm{in}}\to Y,\ b_0\in Y$ に対し、$r(v)=b_0+B_{\mathrm{in}}v,\ o_S(v)=\pi_Sr(v),\ A_S=\pi_SB_{\mathrm{in}}$ について、可解性 $\iff o_S(v)=0$、可解点 $v_*$ での式 (21.3) $o_S(v_*+n)=A_Sn$ および同型 $P_{\mathrm{in}}/\ker A_S\xrightarrow{\sim}\mathrm{im}\,A_S$、ならびに不能性 $\iff \exists\psi\in Y^*,\, \psi D_S=0\land \psi(r(v))\ne 0$ を証明する。あわせて有限次元での二項複体 $P_S\xrightarrow{D_S}Y$ の $H^1\cong Y/\mathrm{im}\,D_S$ と `Part5` 定理 16.15 の双対サイクル・周期観測 $\langle o_S(v),[\psi]\rangle=\psi b_0+\psi B_{\mathrm{in}}v$ の対応を証明する。

### AC-07: 第21章 21.3–21.5（定理 21.4・系 21.5・定理 21.6・例 21.7・例 21.8・命題 21.9）

- **定理 21.4（判定と数値補正の二つの核条件）**：任意体 $k$・任意次元での既知情報 $L:P_{\mathrm{in}}\to I_{\mathrm{known}}$・非空ファイバー $F_s=L^{-1}(s)$・$N=\ker L$・問い合わせ族 $(\lambda_j)_{j\in J_0}$・数値出力有効性式 (21.4) に対し、$F_s$ に可解な基準点 $v_*$ が存在するとき、任意の $J\subseteq J_0$（無限許容）について式 (21.5)（判定十分 $\iff N\cap\ker O_J\subseteq\ker(\pi_SB_{\mathrm{in}})$、数値補正十分 $\iff N\cap\ker O_J\subseteq\ker B_{\mathrm{in}}$）を証明する。あわせて全不能ファイバーでの $0$ 回定数出力 $\bot$ と空ファイバーの区別を明示・証明する。
- **系 21.5（有限観測の双対表示）**：有限集合 $J\subseteq J_0$ と任意の線形写像 $C:P_{\mathrm{in}}\to W$ に対する式 (21.6) $N\cap\ker O_J\subseteq\ker C \iff \{\phi C|_N:\phi\in W^*\}\subseteq\mathrm{span}\{\lambda_j|_N:j\in J\}$、および有限次元座標表示での行空間包含 $\mathrm{row}(C)\subseteq\mathrm{row}(L)+\mathrm{span}\{\lambda_j:j\in J\}$（$C=\pi_SB_{\mathrm{in}}, B_{\mathrm{in}}$ への適用含む）を証明する。
- **定理 21.6（出力別の最適追加問い合わせ数）**：非空ファイバー $F_s$ 上の適応的な決定的手続き（有限停止・全入力正答・重複問い合わせ計上）について、可解入力が存在する場合は可否判定・数値補正それぞれの最適最悪時追加問い合わせ数が式 (21.7) $m_C=\min\{|J|:J\subseteq J_0\text{ 有限}, N\cap\ker O_J\subseteq\ker C\}$（候補空なら $\infty$ かつ正答手続き不存在）に等しく、全入力不能の場合はともに $0$ であることを証明する。
- **例 21.7（同じ有限アフィン網で二つの情報量を計算する）**：`Part4` 例 11.14 の $\mathbb F_3$ アフィン網（式 (21.8)）において、問い合わせ候補 $\{x,y,d=y-x\}$ に対し、$S=\varnothing$ で判定 $1$・数値補正 $2$、$S=\{c\}$ で判定 $0$・数値補正 $2$、既知情報 $x=s$ 追加で数値補正 $1$ になること、および各局所面での可否と数値の区別を証明する。
- **例 21.8（台帳の数値補正と操作参照式）**：分割台帳 $c_v(B,C)=(B+v,C)$, $c_v^h(B,C)=(B+v,C+h)$ において、可否判定は $0$ 回、評価済み数値補正 $h=-v$ は $c_v(0,0)$ 第一座標の $1$ 回が必要十分であることを証明し、操作参照式（評価後に同じ実際修復を与える別種出力）と区別して示す。
- **命題 21.9（有限座標での求解と実際の修復への復元）**：有限次元・有限 $J_0$・実効体演算（四則と零判定）の下で、(1) $F_s$ 非空性・可解基準点有無・十分集合存在可否の判定、(2) 最小十分集合と正答手続きの生成（代表入力 $v_y$ と特解 $h$ の掃き出し計算・不整合行からの双対不能証拠 $\psi$ 構成含む）、(3) 十分集合不存在時の証拠対 $(v_*,n)$ 生成（具体例 $D_S=B_{\mathrm{in}}=1_k, b_0=0$ 含む）、(4) 実効作用による実際の修復 $L_e^{v,h}$ への復元、および (5) 有限体 $k$ での直接列挙法とその最適値一致を有限計算で構成・証明する。

### AC-08: 第21章 21.6（設定 21.11・定理 21.12・命題 21.13・例 21.14）

- **設定 21.11（原始操作から生成される正則な行列族）**：体 $k$ 上の有限型アフィンスキーム $T=\mathrm{Spec}\,A$ と有限セル表示・有限自由 $A$-加群座標・$A$ 上の原始データ（$M_e$ と逆、平行移動・入力係数・面の線形成分一致・3-セル等式・既知情報 $Lv=s$・有限問い合わせ $J_0$）から、各点 $t\in|T|$ の剰余体 $K_t=\kappa(t)$ 上の式 (21.9) の正則行列族（係数変更と可換）を構成する。
- **定理 21.12（十分集合と最適問い合わせ数の構成可能分割）**：設定 21.11 において、式 (21.10) のブロック行列 $Q_J, M_S, c, K_{S,J}$ と式 (21.11) の階数等式（および $r=0$ 規約を含む小行列式の零/非零条件）により、$|T|$ を有限個の構成可能集合へ分割し、各部分上で全 $S,J$ に対し (1) $F_t$ の三区分（空／非空全不能／可解点あり）、(2) 判定・数値補正の十分性、(3) 最適問い合わせ数 $m_{\mathrm{dec}}(S,t), m_{\mathrm{num}}(S,t)\in\{0,\ldots,|J_0|\}\cup\{\infty\}$ が一定であることを証明する。
- **命題 21.13（小行列式のチャート上の求解と修復）**：階数 $r$ のチャート（全 $(r+1)$ 次小行列式 $=0$・指定 $r$ 次小行列式可逆の部分スキーム構造）上で、式 (21.12) のブロック変形 $S-RP^{-1}Q=0$ により、可解基準入力・観測整合代表入力 $v_y$・可解右辺への数値補正 $h_y$ を $(\det P)^{-1}$ を用いた正則式で構成し、数値補正十分時の $B=U_JQ_J$ による全観測ファイバー共通有効性と実際の修復 $L_e^{v,h_y}$ の復元（命題 21.2 接続）を証明する。あわせて節末の非還元基底反例（$A=k[\varepsilon]/(\varepsilon^2)$ 上の $0h=\varepsilon$ で剰余体可解だが $A$ 上解なし、チャート方程式は $\varepsilon=0$）を証明する。
- **例 21.14（構造の特殊化と無限値）**：$T=\mathrm{Spec}\,k[t,(1-t)^{-1}]$ 上の 1 頂点アフィン網（固定ループ $a(x)=(1-t)x$、対象ループ $\widetilde e(x)=x$、比較 $u_v(x)=x+v$）が面の Law $th=v$ を与え、問い合わせ $\lambda_t(v)=tv$ に対し $t\ne 0$ で $m_{\mathrm{dec}}=0, m_{\mathrm{num}}=1$、$t=0$ で $m_{\mathrm{dec}}=m_{\mathrm{num}}=\infty$ となることを証明する。

### AC-09: 第21章 21.7–21.9（定理 21.15・命題 21.16・定理 21.17・例 21.18）

- **定理 21.15（範囲拡大と自由な線形問い合わせ）**：体上有限次元で $S\subseteq S'$ かつ $F_s$ に $S$-可解入力があるとき、$\mathcal J_{\mathrm{dec}}(S)\subseteq\mathcal J_{\mathrm{dec}}(S')$・$m_{\mathrm{dec}}(S')\le m_{\mathrm{dec}}(S)$・$\mathcal J_{\mathrm{num}}(S)=\mathcal J_{\mathrm{num}}(S')$・$m_{\mathrm{num}}(S)=m_{\mathrm{num}}(S')$ を証明し、さらに問い合わせ候補を全線形汎関数 $P_{\mathrm{in}}^*$（単位費用 $1$）とするとき式 (21.13) の階数等式を証明する。あわせて 21.7 節末尾の 2 反例（(a) $\mathbb F_2^3$ 座標評価のみ・右辺 $v_1+v_2+v_3$ で 1 次元補正追加により判定が $3\to 0$・数値補正は $3$ のまま、(b) 右辺 $(1,v)\in k^2$ で零補正の全不能 $0$ 回から全空間補正の $1$ 回へ増える例）を証明する。
- **命題 21.16（選択されたビットの判定）**：任意の整数 $m\ge 2$ に対し、sort $\mathbf 1, I=\{1,\ldots,m\}, B=\mathbb F_2$ と原始単項操作 $\sigma:\mathbf 1\to I, \beta:I\to B$ および単一 Law $\beta\sigma=0$ から判定対象 $b_s=0$ を原始構成し、最悪時最適問い合わせ数が適応的には $2$、非適応的には $m+1$ であることを証明する。
- **定理 21.17（三項保存則）**：第11章の範囲付き複体（$V=C_{\mathsf E}^1, U=C_S^1, G=\mathrm{im}\,d^0, Z=\ker d^1$）の三段部分群列 $0\subseteq(G+U)/U\subseteq(Z+U)/U\subseteq V/U$ から、次の 2 等式を証明する（`Part4` 定理 11.23 の双対接続注記を含む）。
  1. 体上有限次元で未知欠陥 $\delta\in\mathrm{im}\,d_{\mathsf E}^1$・全線形汎関数問い合わせの下で、$m_{\mathrm{dec}}(S)=\dim(\mathrm{im}\,d_{\mathsf E}^1/\mathrm{im}\,d_S^1)$ および $\dim(C_{\mathsf E}^0/C_S^0)+(\dim H^1(C_{\mathsf E})-\dim H^1(C_S))+m_{\mathrm{dec}}(S)=\sum_{e\in\mathsf E\setminus S}\dim A_{t(e)}$。
  2. 共通指数 $m$ の有限アーベル群での位数積等式 $|C_{\mathsf E}^0/C_S^0|\cdot(|H^1(C_{\mathsf E})|/|H^1(C_S)|)\cdot|\mathrm{im}\,d_{\mathsf E}^1/\mathrm{im}\,d_S^1|=\prod_{e\in\mathsf E\setminus S}|A_{t(e)}|$。
- **例 21.18（有限変換網での保存量）**：`Part4` の例 11.14（$\mathbb F_3^4$、4 範囲の表と有限群積 $1\cdot 3\cdot 3=9, 1\cdot 3\cdot 1=3, 1=1$、座標問い合わせ $x,y$ のみとの比較）、例 11.15（二辺経路の三項 $(1,1,0),(1,0,0),(0,0,0)$ と積 $9,3$）、および例 11.16（剪断の三項 $(3,1,0),(2,0,0)$ と $H^0\simeq\mathbb F_3$ 不変）をすべて証明する。

### AC-10: 第21章 21.10（設定 21.19・定理 21.20・定理 21.21）

- **設定 21.19（候補・出力・問い合わせ費用）**：有限候補集合 $U$・有限問い合わせ集合 $J_0$・出力 $p:U\to P$・正確な問い合わせ $q_j:U\to Y_j$・非負実数（有限計算では非負有理数）費用 $c_j\ge 0$、静的十分性、および適応的決定的手続き（反復問い合わせも都度加算、空候補の最悪費用 $0$）を定義する。
- **定理 21.20（静的な横断集合と適応的な最適値）**：不一致対の分離集合 $E_{u,v}=\{j\in J_0:q_j(u)\ne q_j(v)\}$ に対し、静的十分性 $\iff$ 全 $E_{u,v}$ との交わり・静的最小費用等式（候補なしは $\infty$）、および適応的最悪費用の最適値 $V(A)$ の再帰式（$A=\varnothing$ または $p|_A$ 定数で $0$、それ以外は $|q_j(A)|\ge 2$ 上の $\min_j(c_j+\max_{y\in q_j(A)}V(A\cap q_j^{-1}(y)))$、空最小値は $\infty$）の停止性・最適決定木構成・下限と上限の一致・非負有理数費用での有限計算を証明する。
- **定理 21.21（アフィン族の重み付き核条件）**：定理 21.6 の非空ファイバー $F_s$ と有限 $J_0$・非負費用 $c_j\ge 0$ に対し、可解入力があるときの適応手続きを含む最適最悪費用が $\min_{J\subseteq J_0,\ N\cap\ker O_J\subseteq\ker C}\sum_{j\in J}c_j$（$C=\pi_SB_{\mathrm{in}}$ または $B_{\mathrm{in}}$、十分集合なしで $\infty$、全不能で $0$）に一致することを証明する。あわせて 21.10 節末尾の命題 21.16 重み付き版（静的費用 $c_s+\sum_i c_i$ vs 適応最悪費用 $c_s+\max_i c_i$）を証明する。

### AC-11: 第21章 21.11–21.12（設定 21.22・定理 21.23・定理 21.25・例 21.26）

- **設定 21.22（整数入力族と具体的な出力）**：整数行列 $D:\mathbb Z^p\to\mathbb Z^q,\ B:\mathbb Z^n\to\mathbb Z^q,\ b_0\in\mathbb Z^q$ とアフィン整数入力族 $F_s=v_0+N\ (N\le\mathbb Z^n)$ に対する式 (21.14) $Dh=b_0+Bv$、具体的な整数ベクトル $h$ または $\bot$ の出力有効性、およびアーベル群への準同型観測 $O_J:\mathbb Z^n\to G_J$（整数線形読取りおよび正整数法による剰余読取りを含む）を定義する（構成 21.1 の整数自由加群版への接続を含む）。
- **定理 21.23（整数修復の二つの核条件）**：$F_s$ に可解入力 $v_*$ が存在するとき、式 (21.15)（可否判定十分 $\iff B(N\cap\ker O_J)\subseteq\mathrm{im}_{\mathbb Z}D$、具体的整数出力十分 $\iff N\cap\ker O_J\subseteq\ker_{\mathbb Z}B$）と、有限候補・非負費用における適応手続きを含む最適最悪費用の静的最小費用一致（十分集合なしで $\infty$、可解入力なしで $0$）を証明する。
- **定理 21.25（障害の分解・剰余観測・反証対）**：既存 `Formal/SHIGURE/Part6/IntegerSmithNormalForm/**` の補題 21.24（式 (21.16) $UDV=\operatorname{diag}(d_1,\ldots,d_r,0,\ldots,0)$）を用い、式 (21.17) の $\Gamma_D=\bigoplus_{i=1}^r\mathbb Z/d_i\mathbb Z\oplus\mathbb Z^{q-r}$ と $\omega_D(b)$ が余核 $\mathbb Z^q/\mathrm{im}\,D\xrightarrow{\sim}\Gamma_D$ を誘導することを証明する。
  - 可否判定核条件の $(UBM_J)_i\subseteq d_i\mathbb Z\ (i\le r)$ と $(UBM_J)_i=0\ (i>r)$ への分解、および自由成分零時の有限剰余読取り十分性を証明する。
  - 有限生成格子 $N=\mathrm{im}\,T$ と整数線形/剰余問い合わせに対し、可解入力存在判定・二十分性判定・失敗時の 2 点反証対 $(v_*,v_*+n)$ 生成・実行時代表入力求解を有限計算で構成・証明する。
- **例 21.26（偶奇・数値出力・自由障害）**：(1) $2h=v\ (v\in\mathbb Z)$ で可否は $v\bmod 2$ で決まるが $v=0,2$ に共通整数解がなく数値出力には整数値 $v$ が必要であること、(2) $D=\binom{2}{0}, b_0+Bv=\binom{v}{0}$ で余核は $\mathbb Z/2\mathbb Z\oplus\mathbb Z$ だが自由成分障害が常に零であり剰余のみで足りること、(3) $0h=v\ (v\in\mathbb Z)$ で任意の有限個の固定剰余読取りでも法公倍数 $m>0$ による $v=0,m$ の一致から可否を決定不能であることを証明する。

### AC-12: 第21章 21.13–21.14（構成 21.27・定理 21.28・例 21.29・命題 21.30・定義 21.31・定理 21.32・例 21.33・定理 21.34）

- **構成 21.27（上書き後の実効入力行列）**：構成 21.1 の有限アフィン網（共通核 $R^d$、可逆線形成分 $M_e\in\mathrm{GL}_d(R)$、固定辺を除く上書き集合 $K\subseteq S$）に対し、上書き置換式 (21.18) $L_e^{K,a}(v)$、経路平行移動和 $t_w=\sum_{j=1}^m M_{e_m}\cdots M_{e_{j+1}}t_{e_j}$、および実効行列式 (21.19) $D_K, b_K, B^{(K)}$ を構成する。
- **定理 21.28（具体的な置換と必要観測）**：構成 21.27 の上書きが全面の Law を満たすことと式 (21.20) $D_Ka=b_K+B^{(K)}v$ の同値および全置換と全解の全単射、さらに $R$ が体または整数環で非空アフィン入力族 $F_s=v_0+N$ に可解入力があるとき具体的上書き出力の十分性が式 (21.21) $N\cap\ker O_J\subseteq\ker B^{(K)}$（無観測共通上書き $\iff B^{(K)}N=0$、全不能時は $\bot$）に一致することを証明する。
- **例 21.29（未知成分の残存と相殺の消失）**：(1) $f_v(x)=x+v, g_a(x)=x+a, g_a\circ f_v=\mathrm{id}$ での後段のみ上書き（$a=-v$ 残存）と両辺上書き（$B^{(K)}N=0$）、(2) $\mathbb F_2$ 上平行 2 辺 $f_v=g_v=x+v$・Law $f=g$ での指定上書き集合 $\varnothing\to\{f\}\to\{f,g\}$ に対する最適観測費用 $0\to 1\to 0$ と平行移動補正（費用 $0$）との対比を証明する。
- **命題 21.30（指定上書き集合間の観測比較）**：体または整数環上の共通入力族 $F_s=v_0+N$ で可解入力を持つ二集合 $K,K'$ に対し、$\ker(B^{(K)}|_N)\subseteq\ker(B^{(K')}|_N)$ なら $K$-十分集合がすべて $K'$-十分であり最適観測費用も非増加であること、逆に全有限線形問い合わせ候補族で十分集合包含が成り立てば核包含が従うこと、および体上全線形汎関数（費用 $1$）での最適問い合わせ数 $=\mathrm{rank}(B^{(K)}|_N)$ を証明する。
- **定義 21.31（範囲内で選べる置換）**：入力族 $U$・問い合わせ候補と費用・許可範囲 $S$ に対する修復出力 $(K,a)\ (K\subseteq S)$ および不能出力 $\bot$ の有効性、ならびに可解入力集合 $\operatorname{Solv}_S\subseteq U$ を定義する。
- **定理 21.32（正答戦略の保存による単調性）**：$S\subseteq S'$ で有効出力 $(K,a)$ が保存されるとき $\operatorname{Solv}_S\subseteq\operatorname{Solv}_{S'}$ であり、$\operatorname{Solv}_S=\operatorname{Solv}_{S'}$（特に全入力 $S$-可解）なら $S$ の任意の正答手続きがそのまま $S'$ の正答手続きとなり静的・適応的いずれの最適観測費用も増加しないことを証明する。
- **例 21.33（不能出力の再検査）**：$\mathbb F_2$ 上入力 $t$・二独立面の修復条件 $a=1, 0=t$ において、空範囲では全不能で観測費用 $0$ だが、第一面辺を許可すると $t=0$ で $a=1$, $t=1$ で $\bot$ となり最適観測費用が $1$ へ増えることを証明する。
- **定理 21.34（範囲・観測費用のパレート最適化）**：有限範囲族 $\mathcal S$・有限問い合わせ集合 $J_0$・非負有理数費用 $w(S), c_j$ と各 $(S,J)$ の十分性判定/構成を前提とする。パレート極小対が有限 $m(S)$（式 (21.22)）を持つ非支配対 $(w(S),m(S))$ と一致すること、および全パレート極小対・任意の正有理重み $(\alpha,\beta)$ での $\alpha w(S)+\beta c(J)$ 最小解・十分組不存在判定の有限計算を証明する。
  - さらに、2 つの入力クラス（(1) 指定集合全上書きの体/整数有限アフィン表示、(2) 範囲内上書き集合選択の有限入力表＋各辺集合の体/整数有限アフィン修復方程式）で仮定を満たすことを構成・証明する。
  - あわせて節末の非凸パレート極小例（費用対 $(0,3),(2,2),(3,0)$ で $(2,2)$ はパレート極小だが任意の正重み $\alpha,\beta>0$ の最小解にならないこと）を証明する。

### AC-13: 集約入口・監査登録・CI・全体性能確認

- `Formal/SHIGURE/Part6.lean` が第VI部前半および本 PRD の全公開モジュールを import し、`Formal/SHIGURE.lean` が `Formal.SHIGURE.Part6` を import して全宣言に到達可能であること。
- AC-01〜AC-12 の全主定理・命題・補題・系・具体例の定理が、新規の `Formal/SHIGURE/AxiomAudit/Part6*.lean` に登録され、`Formal/SHIGURE/AxiomAudit.lean` から集約されていること（既存の Part 1–5 および第VI部前半の監査ファイルは変更しない）。
- 固定 commit の `main` 上で `.github/workflows/lean.yml` の `SHIGURE build and kernel audit` ジョブが全項目（孤立 import 検査、`lake build +Formal.SHIGURE`、全宣言の構文・標準公理依存検査、異常系テスト、カーネル公理監査）に成功し、単体ファイルの elaboration + カーネル確認時間が 30 秒以内かつ既定 `maxHeartbeats` 原則を満たしていること。

---

## 5. Failure Contract（本作業での失敗判定条件）

次のいずれかに該当した場合、該当 PR または PRD 完了判定を **不合格（Reject / 未達）** とする。

1. `Formal/SHIGURE/**` または `Formal/SHIGURE.lean` に `Formal.AG`、`Formal.Util`、`ResearchLean` への import、または `axiom` / `admit` / `sorry` / `unsafe` / `native_decide` / `debug.skipKernelTC` が 1 件でも存在する。
2. AC-01〜AC-12 のいずれかの定義・構成・設定・証明付き主張・具体例（節内の明示補足主張・無番号反例を含む）が未実装・未証明、または監査モジュールへ未登録である。
3. 数学本文（第20章［20.1–20.7, 20.9–20.11節］・第21章［補題 21.24 除く］）にない material premise を追加したまま未解消で閉じる、結論を弱化する、対象を無断で縮小する、または wrapper / alias / repackage で通している。
   - 対象縮小・弱化の典型例：一般集合・任意群・任意可換環・任意体・任意次元線形空間の有限化、適応的決定的手続きの静的集合最小値による代替、命題 20.26 への大域解存在の事前仮定、定理 20.14 での $k=0$ 除外、定理 21.17 での有限アーベル群位数積等式の省略、有限計算アルゴリズムの古典的存在証明による代替。
4. 結論相当の性質を定義フィールドや構成選択に埋め込む definitional escape、または mathlib・既存 `Part1`–`Part6` と接続しない閉じたラッパーで済ませている。
   - definitional escape の典型例：構成 20.8 での安全性自己同型不変性の仮定フィールド化、定理 20.13 での支持安全性の直接仮定、定理 21.3 での不能双対証拠存在の仮定、定理 21.12 での構成可能分割や階数等式の前提化、命題 21.13 での $B=U_JQ_J$ の入力フィールド化、定理 21.25 での単因子分解済み行列のみの入力（既存 `IntegerSmithNormalForm` 補題 21.24 との未接続）。
5. PRD 完了前に、本 PRD への参照がリポジトリ内の他文書・コードに残っている、または恒久規律の更新漏れがある。

---

## 6. 対象外（Non-Goals）

- 第20章 20.8 節の **系 20.17（最小線形実現を決定する有限問い合わせ）**：第23章 23.4 節の定理 23.9–23.10 に依存するため、第VII部の形式化に含める（依存関係は GitHub Issue `#6439` で管理する）。
- 第20章 **問題 20.12（解の族における選択）** および第21章 **問題 21.10（一般の解の族における必要情報）**：数学本文で将来の課題として明記された問題であり、形式化対象外とする。
- 第21章 21.12 節の **補題 21.24（整数消去と全解の構成）**：既に `Formal/SHIGURE/Part6/IntegerSmithNormalForm/**` として形式化済みのため再実装せず、既存 API を再利用する。
- 第VII部（第22–24章・付録 E・命題 19.14・系 20.17）の形式化。
- 既存の `Formal/AG/`、`Formal/Util/`、`research/lean/`、ツール群（`tools/`）、公開面（`website/`）、および `.github/workflows/lean.yml` の改修。

---

## 7. 停止条件

`$lean-prd-loop` の停止条件および [Lean 品質基準](../aat/lean_quality_standard.md) §5.3 に従う。
