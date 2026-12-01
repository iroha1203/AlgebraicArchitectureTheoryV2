# SHIGURE Lean 形式化 PRD（第III部：意味を保つ変更の全体・条件付き変更・商と持ち上げ）

| 項目 | 内容 |
| --- | --- |
| 状態 | Draft |
| 対象配置 | `Formal/SHIGURE.lean`, `Formal/SHIGURE/AxiomAudit.lean`（#6682 による分割後は Part 3 監査モジュール）, `Formal/SHIGURE/Part3/**` |
| 親計画 Issue | GitHub Issue `#6439` |
| 数学本文（Tier 1 参照先） | [第7章](../aat/algebraic_geometric_theory/part_3/chapter_7_semantic_changes_and_composition.md), [第8章](../aat/algebraic_geometric_theory/part_3/chapter_8_constrained_changes_and_completions.md), [第9章](../aat/algebraic_geometric_theory/part_3/chapter_9_quotients_symmetry_and_lifts.md), [共通記号](../aat/algebraic_geometric_theory/notation.md) |
| 適用ガイドライン | [AAT guideline](../aat/guideline.md), [Lean 品質基準](../aat/lean_quality_standard.md), [Workflow guideline](../workflow/guideline.md), [PRD guideline](guideline.md), [語彙ルール](../workflow/vocabulary.md) |
| 実行ループ | `$lean-prd-loop`（全体スケルトン先行 → 依存順の分散並列証明 → 独立 4-lane 最終完了レビュー） |
| CI 変更要否 | 不要（既存の `.github/workflows/lean.yml` ジョブ `SHIGURE build and kernel audit` が `Formal/SHIGURE/**` と `Formal/SHIGURE.lean` を自動対象とする） |

---

## 1. 問い

> 既存の `Formal/SHIGURE/Part1/**`・`Formal/SHIGURE/Part2/**` および現行の `Formal/SHIGURE` 独立 CI・公理監査基盤の上で、`Formal/AG/`・`Formal/Util/`・`research/lean/ResearchLean/` を一切 import せずに、数学本文の第III部（第7–9章）のすべての定義・構成・設定（14 件）、番号付き証明付き主張（25 件、ならびに節内の明示構成・比較・適用主張）、および番号付き具体例（14 件、ならびに本文中の無番号具体例・反例）を、仮定の追加や結論の弱化なしに Lean カーネルで検証できるか。

---

## 2. 現状診断

- 数学本文 `docs/aat/algebraic_geometric_theory/`（全 7 部 24 章 + 付録 A–E）において、第III部（第7–9章、1,981 行）は第I部の構造・モデル・理論解釈・宣言文脈および第II部の係数変更・複製方式・テンソル方式・忠実平坦 descent・アフィン表示・最小実現の語加群設定の上に、以下を構成する：
  - **第7章**：意味保存変更と理論解釈を伴う変更の意味圏、操作語翻訳と定義域反射、変更 groupoid と比較表示の混合解釈、nerve と 2-ファイバー積、線形状態射のアフィン表示および多項式実現方式のチャート・基底変更・fppf descent。
  - **第8章**：許容規則の構文 groupoid と独立な意味側 groupoid の評価関手、有限自由/局所自由多項式族における候補生成の完全性、固定同定付き条件付き変更族 $\mathcal F^\partial_{a,H,V}$ と厳密固定表示、固定図式補完 $\mathcal D_{J,K_{\mathrm{fix}},d}$、一段階許容変更の経路 groupoid $\mathrm{Path}_{H,n}$、および状態移送のファイバーと自然性。
  - **第9章**：操作合同関係と全語観測同値、商修復の区間分類と要求族の合成・有限表判定、保存切断と保存冪等射の圏同値、可逆 protocol の holonomy 群・中心化群・可視変更の持ち上げ torsor と群切断コサイクル、単項部分操作の全域化による商・分裂分類、可換核を持つ群拡大の原始経路 Law 修復と $H^2(H,A)$、および終行動対象・到達最小実現・線形観測商。
- `Formal/SHIGURE/` 配下には第I部（`Formal/SHIGURE/Part1/**`）および第II部（`Formal/SHIGURE/Part2/**`、第23章 23.4 節先行前提の設定 23.7・補題 23.8 を含む）が完了・マージ済みであり、`.github/workflows/lean.yml` の `SHIGURE build and kernel audit` ジョブが孤立 import 検査、`lake build +Formal.SHIGURE`、全宣言の構文/標準公理依存検査、およびカーネル公理監査を自動実行する。
- Lean 環境は `leanprover/lean4:v4.28.0` / `mathlib v4.28.0` であり、`Formal/SHIGURE/Part3/` は未作成である。
- なお、`Formal/SHIGURE/AxiomAudit.lean` は現在単一集約ファイル（10,744 行）であり、並列 PR の競合軽減のため Part・章別分割を別 Issue `#6682` で追跡している（本 PRD の実装中に `#6682` が完了した場合は分割後の監査規約に従う）。

---

## 3. 全体設計と不変条件

### 3.1 完全独立の不変条件（`Formal/AG` 等との非依存）

- `Formal/SHIGURE/**` および `Formal/SHIGURE.lean` が import できるのは `Mathlib.*`、`Std.*`、`Lean.*`、`Formal.SHIGURE.*`（`AssertStandardAxiomsTest` を除く）のみとする（既存の `check_shigure_imports.lean` による機械検査を維持する）。
- `Formal/SHIGURE/Part3/**` からは既存の `Formal/SHIGURE/Part1/**` および `Formal/SHIGURE/Part2/**`（定義 1.9・定理 1.8・定理 2.4・構成 2.5・定義 4.1・定理 4.3・構成 4.8・命題 4.10・定理 4.12・補題 B.2・補題 B.4–B.5・第 6 章の多項式 Law と右作用・設定 23.7 等）を直接再利用して接続する。
- `Formal.lean`、`Formal/AG/`、`Formal/Util/`、`research/lean/`、`.github/workflows/lean.yml` は本 PRD では変更しない。

### 3.2 数学本文との整合・mathlib 接続・Lean 品質・ビルド性能規律

- すべての新規宣言は [Lean 品質基準](../aat/lean_quality_standard.md) に従う：
  - **§1.1 material premise の三分類申告**：PR 本文で各定理の仮定を「本文由来（部・定理番号つき）」「解消済み（解消宣言名つき）」「未解消」に分類して申告する。未解消仮定を持つ定理は本 PRD の完了根拠としない。
  - **§1.2 premise 使用性**：未使用引数を残さない。
  - **§1.3–§2.3 API 接続義務と mathlib 重複実装の禁止**：
    - mathlib v4.28.0 に存在する概念（`CategoryTheory`, `CategoryTheory.Core`, `CategoryTheory.Functor`, `CategoryTheory.Equivalence`, `CategoryTheory.Groupoid`, `SimplicialObject` / `Fin` 単体圏, `CompleteLattice`, `Setoid` / `Quotient`, `Equiv.Perm`, `Subgroup`, `Subgroup.centralizer`, `MulAction`, `MvPolynomial`, `Matrix`, `Matrix.GeneralLinearGroup`, `SymmetricAlgebra`, `Module.Dual`, `Module.Finite`, `Module.Projective`, `AlgebraicGeometry.Scheme`, `Scheme.Spec` 等）はそのまま用いるか、やむを得ず別表現を選ぶ場合は `Implementation notes` に理由を明記し comparison 同値・関手で直接接続する。
    - 2-ファイバー積、自由 groupoid と関係による商 groupoid、経路 groupoid、混合解釈などの上位構成は `Formal/SHIGURE/Part3/` 内に小さく定義し、mathlib の圏・groupoid・群・加群・スキームとの明示的な同値・接続定理を備える。
  - **§1.4 instance ペア**：新規の `Prop` 述語・構造・許容条件・持ち上げ条件に対し、肯定・否定の双方の witness を備える（本文の番号付き 14 例および無番号具体例・反例を直接形式化する）。
  - **§2.1–§2.5**：小さい定義、data と `Prop` の分離、definitional escape 禁止、API 設計規律（mathlib 準拠：公開の主要定義に `ext` / `@[simps]` / constructor / destructor / 特徴づけ補題を定義と合わせて提供）、自明でない表現選択への `Implementation notes` 記載。
  - **§4.1 標準公理検査**：許容するカーネル公理は `propext`, `Classical.choice`, `Quot.sound` のみ。`axiom`, `admit`, `sorry`, `unsafe`, `native_decide`, `debug.skipKernelTC` を禁止する。
- **基礎環・集合論・宇宙の規約**（[共通記号](../aat/algebraic_geometric_theory/notation.md)・第7–9章）：
  - 基礎環 $k$ および係数環 $R$ は単位元を持つ任意の可換環とし、零環を含める（非零環が必要な例・主張では本文どおり明示的に仮定する）。環射は単位元を保つ。
  - 状態集合 $S$・操作名集合 $E$・観測値集合 $O$・添字集合 $I$・グラフの頂点/辺/ファイバー・小圏 $J, K_{\mathrm{fix}}$・図式の頂点/辺・理論の圏 $\mathbf T_\sigma$ 等は、本文で有限と明記された箇所（定理 7.8、命題 7.9、補題 8.4、定義 8.5、定理 8.6、9.2 節の有限表判定など）を除き、任意の小さい集合（空集合許容を含む）として扱い、勝手な有限化・非空化・固定化を行わない。
- **Lean build 運用（hard rule）とビルド性能**：
  - [AAT guideline](../aat/guideline.md) の Lean build 運用に従い、サブエージェントの `lake build` は全面禁止とし、ローカル確認は単一ファイル `lake env lean <target-file>` および親による対象モジュール `lake build <module>` とする。フル `lake build` は CI（`lake build +Formal.SHIGURE`）で行う。
  - ビルド性能を守るため、広域 `import Mathlib` を禁止し、上流の共通定義ファイルを薄く保って下流へ横に広げる構成を採る。`set_option maxHeartbeats` の引き上げに頼らず既定値（`200000`）を原則とし、具体例・反例は本体モジュールと別ファイルへ分離する。

### 3.3 推奨モジュール配置

```text
Formal/
├── SHIGURE.lean
└── SHIGURE/
    ├── AxiomAudit.lean (+ 分割済みなら AxiomAudit/Part3*.lean)
    ├── Part1/ ...
    ├── Part2/ ...
    └── Part3/
        ├── SemanticChanges/
        │   ├── ChangeCategory.lean          -- 第7章 7.1: 設定 7.1, 補助状態射影例, 4方式の検証
        │   ├── OperationWordTranslation.lean -- 第7章 7.2: 定理 7.2, 例 7.3
        │   ├── ComparisonPresentation.lean  -- 第7章 7.3: 構成 7.4, 構成 7.5, 定理 7.6
        │   ├── ChangeNerve.lean             -- 第7章 7.4: 定理 7.7
        │   ├── AffineLinearMorphisms.lean   -- 第7章 7.5前半: 定理 7.8
        │   ├── PolynomialChangeFamily.lean  -- 第7章 7.5後半: 命題 7.9
        │   └── Chapter7Examples.lean        -- 例 7.10, 例 7.11, 例 7.12
        ├── ConstrainedChanges/
        │   ├── AdmissibleRules.lean         -- 第8章 8.1: 定義 8.1, 命題 8.2, 例 8.3
        │   ├── PolynomialCandidates.lean    -- 第8章 8.2前半: 補題 8.4, 定義 8.5, 定理 8.6, 例 8.7
        │   ├── ConstrainedFamily.lean       -- 第8章 8.2後半: 構成 8.8, 系 8.9, 多項式評価表示・V→E対比
        │   ├── DiagramCompletions.lean      -- 第8章 8.3: 定義 8.11, 定理 8.12, 許容/評価付き厳密化, 例 8.13
        │   ├── ChangePaths.lean             -- 第8章 8.4: Path_{H,n}, 例 8.14, 例 8.15
        │   └── StateTransport.lean          -- 第8章 8.5: 定理 8.16, 構成 8.17, 命題 8.18
        ├── QuotientsSymmetry/
        │   ├── Congruences.lean             -- 第9章 9.1: 定義 9.1, 命題 9.2, 例 9.3
        │   ├── QuotientRepairs.lean         -- 第9章 9.2: 定義 9.4, 定理 9.5, 命題 9.6, 2段階商, 有限表判定, 構成 8.8 比較
        │   ├── SplittingIdempotents.lean    -- 第9章 9.3: 定義 9.7, 定理 9.8, 例 9.9, J_split 比較, 充満忠実関手切断回復
        │   ├── HolonomyLifts.lean           -- 第9章 9.4–9.5: 定義 9.10, 補題 9.11, 定理 9.12, 系 9.13, 追加観測, 命題 9.14, 命題 9.15, 例 9.16, コサイクル条件
        │   ├── PartialQuotients.lean        -- 第9章 9.6: 構成 9.19, 定理 9.20, 定理 9.21, 例 9.22
        │   ├── AbelianKernelLifts.lean      -- 第9章 9.7: 定理 9.23, 例 9.24, 元 protocol の可換核群切断と H^2(H,A)
        │   └── FinalBehavior.lean           -- 第9章 9.8: 構成 9.25, 命題 9.26, 線形観測商同型
        ├── SemanticChanges.lean             -- 第7章 集約入口
        ├── ConstrainedChanges.lean          -- 第8章 集約入口
        └── QuotientsSymmetryLifts.lean      -- 第9章 集約入口
```

（1 ファイルが過大になる場合は責務ごと・例ごとにさらに細分化し、集約入口を通じて `Formal/SHIGURE.lean` から到達可能にする。）

---

## 4. 一次仕様（Target Statements）と受け入れ条件（Acceptance Criteria）

本節を本 PRD における **target statement の一次仕様**（[Lean 品質基準](../aat/lean_quality_standard.md) §5）とする。各 AC の数学的主張・仮定・結論は対応する数学本文の番号付き項目および節内の明示主張を基準とし、仮定の追加・結論の弱化・対象縮小（有限化・非空化・固定化・非零環への無断限定等）を禁止する。

### AC-01: 第7章 7.1–7.2（設定 7.1・補助状態射影例・定理 7.2・例 7.3）

- **設定 7.1（変更を取る意味圏）**：
  - 固定理論の意味圏 $\mathcal A_{\mathbb T,\sigma}(U,R)$ と係数変更関手 $B_b$（単位比較 $B_{\mathrm{id}}\cong\mathrm{Id}$・合成比較 $B_c B_b\cong B_{cb}$ と単位律・結合律の整合）、理論変更を許す小圏 $\mathbf T_\sigma$・引戻し関手 $u^*$・整合自然同型 $\eta_{\mathbb T},\ \kappa_{u,v},\ \chi_{b,u}$（三角形・五角形および単位/合成比較との可換性）、担体と原始構造の評価条件、文脈族 $\mathrm{Ctx}(\mathbf T_\sigma)$ と固定代表/導出木に基づく宣言制限、および全体圏 $\mathcal A_{\mathrm{tot}}(\boldsymbol U,R)$（対象 $(\mathbb T,A)$、射 $(u,h)$、恒等射 $(\mathrm{id},\eta_A)$、合成 $(v,k)(u,h)=(vu,\kappa_{u,v,C}\circ u^*k\circ h)$）を定義・証明する（`CategoryTheory.Category` 接続）。
  - 主要な 4 実現方式（集合方式、複製方式、テンソル方式、および AC-03 で構成する多項式方式）が設定 7.1 の条件を満たすことを、それぞれ Part 1 / Part 2 の構成（定理 2.4・構成 2.5・定理 4.12・構成 4.8・命題 4.10 等）へ接続して証明する（多項式方式の確認は AC-03 で閉じる）。
  - 7.1 節末尾の具体例：状態空間 $X\times Z$ 上の操作 $(x,z)\mapsto(T_e(x),L_e(x,z))$ と観測 $o(x,z)=o_X(x)$ に対する第 1 射影 $h(x,z)=x$ が意味保存射であり、$X$ 非空かつ $Z$ に相異なる 2 元があるとき非単射であることを証明する。
- **定理 7.2（翻訳された操作語全体の保存）**：型付き名前付き単項操作（全域・部分）と観測を持つ実現 $A,B$、sort 対応 $u$、空語翻訳を許す有限語翻訳 $\tau$ に対し、式 (7.1) から任意の型付き有限語 $w:s\rightsquigarrow t$ と $x\in\mathrm{Dom}_A(w)$ における前向き定義域保存・値の可換・観測一致を証明し、さらに全生成操作で定義域反射 $D_e^A = h_s^{-1}\mathrm{Dom}_B(\tau(e))$ が成り立つならば任意有限語 $w$ でも $\mathrm{Dom}_A(w)=h_s^{-1}\mathrm{Dom}_B(\tau(w))$ となることを証明する（前向き保存と反射を異なる仮定として区別する）。
- **例 7.3（台帳、空語、途中の read）**：任意の可換環 $R$ 上の単一台帳 $D=R$ と分割台帳 $R^2$（$p(B,C)=B+C$, $\mathrm{apply}_u$, $\mathrm{compact}_t$、パラメータ sort 固定、`compact` の空語翻訳）について、式 (7.1) と定理 7.2 の適用および零環以外の任意環での非単射性（核に $(1,-1)$ を含む）を証明する。あわせて、`apply` を `writeB`・`writeC` へ分割した言語において $R=\mathbb Q,\ \lambda=1/2,\ u=2$ で途中 `read` が $x+1$ を返し不可分 `apply` の前後観測 $\{x,x+2\}$ の語翻訳に対応しないことを証明する。

### AC-02: 第7章 7.3–7.4（構成 7.4・構成 7.5・定理 7.6・定理 7.7）

- **構成 7.4（すべての変更とその比較）**：最大部分 groupoid $\mathcal M(U,R)=\mathcal A(U,R)^{\simeq}$（`CategoryTheory.Core` 接続）、変更 groupoid $\mathcal C(U,R)=\mathrm{Fun}([1],\mathcal A(U,R))^{\simeq}$、始域・終域関手 $s,t:\mathcal C\to\mathcal M$、および係数変更・文脈制限による擬関手構造を構成・証明する。
- **構成 7.5（原始宣言からの比較表示）**：共有固定 sort を複製せずに可変 sort 写像記号 $H_s:s_0\to u(s)_1$ と 6 種類の保存式（部分量含む）を課した比較表示 $\mathcal P_{01,u}$、両端独立対象条件＋許容写像＋保存式による混合解釈 groupoid $\mathrm{Cmp}_\sigma(\mathcal P_0,\mathcal P_1;u)$、および翻訳支持・導出木・共有固定条件を保つ文脈対 $(U_0,U_1)$ による制限を構成する。
- **定理 7.6（射集合全体の表示と回復）**：固定解釈 $u$ に対する $\mathrm{Cmp}_\sigma(\mathcal P_0,\mathcal P_1;u)$ と独立モデル $A,B$・全意味射 $h:A\to u^*B$ の groupoid との同値、両端厳密固定時のファイバーが射集合全体 $\mathrm{Hom}(A,u^*B)$ に一致すること、翻訳添字と理論同型比較（$\beta u=u'\alpha$ と $\kappa$ を含む可換式。特定の導出木の選択は対象の追加データに含めない）を含めた混合解釈が全体圏の変更 groupoid $\mathcal C$ に同値であること、ならびに構成 7.5 の文脈制限と設定 7.1 の係数変更に対する擬自然性を証明する。
- **定理 7.7（合成可能な変更の全体と nerve）**：各 $n\ge 0$ の $N_n=\mathrm{Fun}([n],\mathcal A)^{\simeq}$ に対し $N_0=\mathcal M$・$N_1=\mathcal C$、任意の $n\ge 2$ での式 (7.2) の 2-ファイバー積との自然な同値、面写像（隣接合成・端忘却）と退化写像（恒等挿入）の単体的関係式（単位律・結合律・離れた頂点操作の可換性）、比較表示側の合成 $H'_s=K_{u(s)}H_s$ との一致、および係数変更・文脈族制限に対する擬自然性を証明する（非可逆辺を許すことを例 7.3 等で確認）。

### AC-03: 第7章 7.5（定理 7.8・命題 7.9・例 7.10・例 7.11・例 7.12）

- **定理 7.8（線形状態射のアフィン表示）**：可換環 $R$・有限 sort・固定翻訳 $u$・有限自由担体 $R^{m_s}, R^{n_t}$・固定観測/パラメータ sort（共有固定 sort の行列 $Z_s$ は恒等行列）・多項式全域操作/量/観測・線形自然状態射（関係と部分操作を含まない実現方式）の枠組みで、すべての意味射の関手がアフィンスキーム $\mathrm{Spec}\,R[z_{s,ij}]/I_{A,B,u}$（$I_{A,B,u}$ は $Z_t f_A(\boldsymbol x)-\tau_f{}_B(Z_{\boldsymbol s}\boldsymbol x)$ および $o_B(Z_s x)-o_A(x)$ の全出力成分・全単項式係数が生成するイデアル）で表現されること（$S$ についての自然性、定理 7.6 の射集合全体の回復）、および原始操作・観測・保存式が有限族のとき有限表示であることを証明する（補題 B.2・mathlib `MvPolynomial` / `Scheme.Spec` 接続）。
- **命題 7.9（多項式族のチャート・基底変更・係数 descent）**：有限 sort・有限全域操作/量/観測・有限多項式 Law・型を保つ翻訳 $u$・指定階数の有限局所自由担体・総次数上限 $d_f$ に対し、(1) 基底付き変更全体の有限表示アフィンスキーム表示、(2) 両端基底変更 $G_s, F_t$ の右作用（$H'_s=F_{u(s)}^{-1}H_s G_s$）と作用 groupoid による全比較保持、(3) 係数加群層 $F\otimes\bigoplus_{i=0}^{d}\mathrm{Sym}^i(E^\vee)$ と補題 B.4–B.5 を用いた Zariski / fppf 有効 descent による全変更・全比較の回復、(4) 係数変更・構成 7.5 の文脈制限・次数上限を保つ多項式項代入の整合（多項式実現方式が設定 7.1 を満たすこと）、の 4 点を証明する。
- **例 7.10（射のクラスと局所表示）**：(a) $\mathbb Z$ の非線形自己写像 $x\mapsto x^2$ と線形自己射 $x\mapsto ax$ の違い、(b) $\mathbb F_p$ 上の $x^p-x$ が基礎体の全点で $0$ だが $\mathbb F_p[t]$ の $t$ で非零であること、(c) $R=\prod_{n\in\mathbb N}\mathbb F_2,\ A=\underline{\mathbb N}_R,\ B=\underline{\{0,1\}}_R$ 上の係数 $a_{n,1}=e_n,\ a_{n,0}=1-e_n$ が定める層の射 $h:A\to B$（構成 7.5 の混合解釈）について、有限台イデアルを含む極大イデアル $\mathfrak p$ のファイバー像は 1 点だが任意の基本開近傍 $D(f)\ni\mathfrak p$ 内に像が 2 点のファイバーが存在し、$\mathfrak p$ のどの開近傍上でも三つ組 $(A,B,h)$ が単一の元構造の定数実現にならないこと、の 3 点を証明する。
- **例 7.11（無限 protocol の射集合全体と係数列）**：任意の可換環 $R$ と係数列 $a=(a_n)_{n\ge 0}$ に対する無限 protocol $A^a$（$T_{n,u}(x)=x+u,\ d_n^a(x)=2x+a_n$）が Law を満たすこと、$A^a\to A^b$ の全意味射（および全代数上の自然射）が方程式 $c_n - 2c_{n+1}=b_n - a_n$ の全解と全単射に対応すること（恒等は零列、合成は成分加法、環射の自然性）、および有限断片 $X_0,\ldots,X_N$ の解が $c_N$ の任意選択と後退代入で得られることを証明する。
- **例 7.12（lens のすべての変更と非可逆な忘却）**：非空固定ビュー $V$ を持つ積 lens $V\times C \to V\times C'$ の全意味射が写像 $r:C\to C'$ と合成込みで全単射に対応すること、$C=\{0,1\}, C'=\{*\}$ での非単射な忘却、および構成 7.4 の全比較射が $br=r'a$ を満たす全単射対 $(a,b)$ として回復されることを証明する。

### AC-04: 第8章 8.1（定義 8.1・命題 8.2・例 8.3）

- **定義 8.1（許容規則の型と意味条件）**：型集合 $I$・データ集合 $X_i$・独立な許容部分集合 $Q_i\subseteq X_i$（$Q_*$ は比較射不変で生成規則の像で定義しない）・生成規則 $(P_r,\Delta_r,F_r)$（0 引数許容）・記録の比較 groupoid $\mathcal B_H$ と充満部分 groupoid $\mathrm{Adm}_H$・型付き式の帰納的評価と閉式（候補）・自由 groupoid $\mathcal E_H$ と指定関係による商 groupoid $\mathrm{Syn}_H$、ならびに係数変更・宣言制限の輸送条件と擬関手構造を定義する。
- **命題 8.2（生成規則の健全性と評価関手）**：各生成規則（0 引数含む）の局所健全性 $F_r(\Delta_r\cap(P_r\times\prod_\nu Q_{i_\nu}))\subseteq Q_j$ および指定比較関係の両辺の同値評価の下で、評価関手 $\mathrm{ev}_H:\mathrm{Syn}_H\to\mathrm{Adm}_H$ が定まること、および定義 8.1 の輸送条件の下で係数変更と文脈制限に擬自然であることを証明する。
- **例 8.3（構文の証人を忘れるとき）**：同一恒等変更を生成する 2 規則名 $r_0,r_1$ と恒等のみの比較生成元において、意味側で規則名を忘却すると $\mathrm{ev}_H$ が充満にならないこと、比較生成元と一意性関係の追加（あるいは意味側での規則名保持）によって忠実充満性が回復することを証明する。

### AC-05: 第8章 8.2 前半（補題 8.4・定義 8.5・定理 8.6・例 8.7）

- **補題 8.4（一般元による係数と行列の抽出）**：任意の可換環 $R$ と有限非負整数 $m,n$ に対し、全 $R$-代数 $S$ 上の自然写像 $F_S:S^m\to S^n$ と $n$ 個の多項式 $p_i\in R[x_1,\ldots,x_m]$ との全単射対応、および各 $F_S$ が $S$-線形な場合の行列 $M\in\mathrm{Mat}_{n\times m}(R)$ との全単射対応を証明する。
- **定義 8.5（多項式候補と独立な意味の族）**：有限図式形・各頂点各 sort の階数 $n_{v,s}$・次数上限・多項式 Law・固定データ・比較不変な追加多項式条件 $f_i=0$ と単元条件 $g_j\in R^\times$ に対し、独立な意味側の groupoid $\mathrm{Adm}_{\mathrm{poly}}(R)$ と構文候補の groupoid $\mathrm{Syn}_{\mathrm{poly}}(R)$（許容規則 $H_{\mathrm{poly}}$ の正規形候補 groupoid との一致、複数翻訳の添字 groupoid と理論同型比較を含む）を定義する。
- **定理 8.6（有限自由多項式族の候補生成の完全性）**：すべての可換 $k$-代数 $R$ に対する groupoid 同値 $\mathrm{ev}_{\mathrm{poly}}:\mathrm{Syn}_{\mathrm{poly}}(R)\xrightarrow{\sim}\mathrm{Adm}_{\mathrm{poly}}(R)$、平坦性を仮定しない任意係数変更および支持を残す文脈制限に対する自然性、複数翻訳添字への拡張、ならびに命題 7.9 の descent と不変単元条件・逆元変数のコサイクル降下を通じた有限局所自由族での同値を証明する。
- **例 8.7（台帳のすべての線形比較）**：単一台帳 $D=R$ と分割台帳 $R^2$ の間の自然な線形写像 $p,i,j$ の全候補がアフィンスキーム $\mathrm{Spec}\,R[a,b,c,d,r,s]/(ac+bd-1, ar+bs)$ と全比較可逆行列で復元されること、および基底と $p=(1,1)$ を固定すると係数環 $R[\lambda,\mu]$ を得て例 7.3 の全語保存に帰着することを証明する。

### AC-06: 第8章 8.2 後半（構成 8.8・系 8.9・多項式評価表示・一般写像対比）

- **構成 8.8（固定同定を持つ条件付き変更族）**：$\mathcal C_H=\mathrm{Adm}_H$、$\partial\in\{s,t\}$、係数環 $R$、実現 $a\in\mathcal M(R)$ に対する端点固定 2-ファイバー積 $\mathcal B^\partial_{a,H}$、比較不変かつ自然な評価 $\widetilde v:\mathcal B^\partial_{a,H}\to E_R$ と部分関手 $V\hookrightarrow E$ による式 (8.1) の条件付き変更族 $\mathcal F^\partial_{a,H,V}$（係数族なし 1 点版・固定同定非依存評価の特例含む）、および忘却関手 $\Phi_H:\mathcal C_H\to\mathcal C$ を用いた同型付き補助表示 $\widehat{\mathcal C}_H$・引き戻し評価 $\widehat v$ を構成する。あわせて、元の $\mathcal C_H$ 内部だけで厳密固定できない具体例（唯一の記録 $\mathrm{id}_{\{0\}}$ と $a=\{1\}$）を証明する。
- **系 8.9（独立なすべての解と候補からの回復）**：式 (8.1) の対象・射が独立なすべての解の groupoid を与えること、定理 8.6 の多項式族における構文候補側との自然な同値、および $\widehat{\mathcal C}_H$ 上で $\partial b=a_S,\ \alpha=\mathrm{id}$ と厳密固定した条件付き groupoid との同値（2 段階構成）と係数変更・文脈制限への擬自然性を証明する。
- **8.2 節末尾の補完主張**：(a) $\widetilde v$ が多項式評価、$V$ が有限等式 $f_i=0$ と単元条件 $g_j\in S^\times$ のときのアフィンチャートによるスキーム/groupoid 表示、(b) 部分関手 $V\hookrightarrow E$ を一般写像 $V\to E$（具体例 $E=\{*\},\ V=\{0,1\}$）に替えると 1 候補に 2 つの持ち上げが生じること、を証明する。

### AC-07: 第8章 8.3（定義 8.11・定理 8.12・許容/評価付き厳密化・例 8.13）

- **定義 8.11（固定図式の補完）**：小圏 $J$、部分圏 $K_{\mathrm{fix}}\hookrightarrow J$、図式 $d:K_{\mathrm{fix}}\to\mathcal A$ に対する補完 $(D,\alpha)$（非可逆辺許容）と式 (8.2)（$\alpha'\circ\beta|_{K_{\mathrm{fix}}}=\alpha$）を満たす比較射からなる groupoid $\mathcal D_{J,K_{\mathrm{fix}},d}$ を定義する。
- **定理 8.12（原始表示からのすべての補完と自然性）**：固定理論および全体圏（射影 $\pi:\mathcal A_{\mathrm{tot}}\to\mathbf T_\sigma$・添字 $(\vartheta,\gamma)$・$\kappa$ 付き自然性式を含む）の双方について、(1) 原始宣言の混合解釈による補完表示の評価が $\mathcal D_{J,K_{\mathrm{fix}},d}$ への同値を与えること、(2) 2-ファイバー積 $\mathrm{Fun}(J,\mathcal A)^{\simeq}\times^{(2)}_{\mathrm{Fun}(K_{\mathrm{fix}},\mathcal A)^{\simeq}}\{d\}$ との同値、(3) 厳密固定部分 groupoid（$D|_{K_{\mathrm{fix}}}=d,\ \alpha=\mathrm{id}$、比較射は $K_{\mathrm{fix}}$ 上恒等）との同値、(4) 係数変更・文脈制限・図式形制限に対する擬自然性、(5) 意味圏同値を与える表示変更 $F:\mathcal A\simeq\mathcal A'$ が固定図式を運んだ補完 groupoid の同値を誘導し制限と合成を保つこと、を証明する。
- **8.3 節末尾の許容・評価付き補完の厳密化**：補完 groupoid $\mathcal D_{J,K_{\mathrm{fix}},d}$ に許容条件 $H$・評価条件 $V$ を課した場合に、構成 8.8 の忘却先を補完 groupoid へ置き換えることで元の witness データを保持した厳密補完との同値が得られることを証明する。
- **例 8.13（固定された 2 本の辺を持つ正方形）**：可換正方形 $J$ と 2 辺 $f:A\to B,\ g:A\to C$ からなる $K_{\mathrm{fix}}$ の厳密固定補完（$uf=vg$ と可換同型 $z$）および非厳密表示の復元、ならびに裸の集合圏での $A=B=C=\{*\},\ f=g=\mathrm{id}$ における基点付き集合 $(Z,z_0)$ と基点保存全単射の回復を証明する。

### AC-08: 第8章 8.4–8.5（経路 groupoid $\mathrm{Path}_{H,n}$・例 8.14・例 8.15・定理 8.16・構成 8.17・命題 8.18）

- **8.4 節の経路 groupoid $\mathrm{Path}_{H,n}$**：一段階許容規則 $\mathcal E\to\mathcal C$ に対する長さ $n$ 経路の 2-ファイバー積 $\mathrm{Path}_{H,n}$（$\mathrm{Path}_{H,0}=\mathcal M$）、定理 7.7 による合成写像 $\mathrm{Path}_{H,n}\to\mathcal C$、経路の連結と単位律・結合律の整合を構成・証明する。
- **例 8.14（係数点の合法性とフェーズの状態 Law）**：係数 Law $\mu\delta=0$・`Idle`/`Busy` 状態 Law $\mu(z-C)=0$・操作 `begin`/`apply`/`finish`・観測 `read` に対する定理 7.2 の全許可経路保存、および $R=\mathbb Q$ の係数経路 $(1,0)\to(0,0)\to(0,1)$ において $(B,C,z)=(0,1,0)$ をそのまま保持すると最終点で $\mu(z-C)=-1\ne 0$ となり状態 Law を破ることを証明する。
- **例 8.15（許容規則と評価条件から修正式を回復する）**：任意可換環 $k$ 上のパラメータ $(\delta,\mu,\rho)$ 付き $\mathrm{finish}_\rho$ と連動状態 Law $g_\rho=\mu(1-\rho)(z-C)=0$ について、(1) 閉性と全語保存の必要十分条件が $\mu\delta(1-\rho)=0$ であること、(2) 全候補のアフィンスキーム表示 $Z=\mathrm{Spec}\,k[\delta,\mu,\rho]/(\mu\delta(1-\rho))$、(3) 評価 $v=(\delta,\mu)$・部分関手 $V=\mathbb G_m^2$ での座標環同型 $k[\delta^{\pm 1},\mu^{\pm 1},\rho]/(\mu\delta(1-\rho))\cong k[\delta^{\pm 1},\mu^{\pm 1}]$（$\rho=1$、$\mathrm{finish}_1$、`Busy` 担体 $R^3$ 全体への拡張、係数変更への自然性）、(4) 旧 `Busy` Law 固定時に $\delta,\mu$ 可逆で解スキームが空になること、および旧係数 Law $\mu\delta=0$ を満たす係数上で旧 `Busy` $\hookrightarrow R^3$ が旧 `finish` と $\mathrm{finish}_1$ を一致させること、をすべて証明する。
- **定理 8.16（移送後のすべての操作語と合成）**：多 sort 記法を含む意味射 $h:X_1\to X_0$・部分集合 $\iota_D:D\hookrightarrow X_0$・移送 $m:D\to X_1$（式 (8.3) $h\circ m=\iota_D$）について、$x\in D$ かつ $w_1(m(x))$ 定義時の $\tau(w)_0(x)$ の定義可能性と観測一致 $o_1(w_1(m(x)))=o_0(\tau(w)_0(x))$、定義域反射時の自動実行可能性、および 2 段階移送（$m_{01}(D_0)\subseteq D_1$）の合成 $m_{12}\circ m_{01}$ が合成意味射・合成翻訳に沿う移送であることを証明する。
- **構成 8.17（すべての移送のファイバーと自然性）**：固定 $(h,D)$ のファイバー $\mathrm{Tr}(h,D)=\mathrm{Map}(D,X_1)\times_{\mathrm{Map}(D,X_0)}\{\iota_D\}$（定理 8.12 の可換三角形補完との接続）、および固定データも動かす比較射 $(a_0,a_1,b)$ による移送 groupoid を構成する。
- **命題 8.18（すべての移送の族と比較の自然性）**：可換 $k$-代数上の状態関手 $X_0,X_1,D$・部分関手 $\iota_D$・自然写像 $h$ に対し、全移送と構成 8.17 の自然比較射が係数変更に沿う groupoid 族をなすこと、定理 8.16 の操作語保存と 2 段階合成が係数変更および宣言制限と可換すること、および状態写像圏の同値を与える表示変更がすべての移送と比較射を回復することを証明する。

### AC-09: 第9章 9.1–9.2（定義 9.1・命題 9.2・例 9.3・定義 9.4・定理 9.5・命題 9.6・2段階商・有限表判定・構成 8.8 比較）

- **定義 9.1（操作系と合同関係）**：小さい集合 $S,E,O$（$S,E$ 空許容）・全域操作 $T_e:S\to S$・観測 $o:S\to O$・語作用 $T_w$・操作合同関係の完備束 $\mathrm{Con}(S,T)$（`CompleteLattice` インスタンス）・任意関係 $\mathscr R\subseteq S\times S$ の生成合同関係 $\equiv_{\mathscr R}$・全語観測同値 $\approx_o$（式 (9.1)）を定義する。
- **命題 9.2（生成合同関係と最大の観測保存合同関係）**：任意の $\theta\in\mathrm{Con}(S,T)$ に対する $\equiv_{\mathscr R}\subseteq\theta\iff \mathscr R\subseteq\theta$ および $\theta\subseteq\approx_o\iff\theta\subseteq\ker o$、特に $\approx_o$ が $\ker o$ に含まれる最大の操作合同関係であることを証明する。
- **例 9.3（現在の観測と 1 操作後の観測）**：$S=\{0,1,2\},\ O=\{0,1\},\ T_e(0)=0, T_e(1)=2, T_e(2)=2,\ o(0)=0, o(1)=0, o(2)=1$ について、$\ker o$ が操作合同関係でないこと、$\approx_o$ が等号のみであること、および $\mathscr R=\{(0,1)\}$ の生成合同関係が全関係 $S\times S$ になり商修復が存在しないことを証明する。
- **定義 9.4（商修復とその比較）**：式 (9.2) を満たす商修復 $(Q,\overline T,\overline o,q)$ と非可逆因子射を含む比較射 $f$（$fq=q'$）の圏を定義する。
- **定理 9.5（すべての商修復の分類）**：商修復の圏と包含順序圏 $\{\theta\in\mathrm{Con}(S,T)\mid \equiv_{\mathscr R}\subseteq\theta\subseteq\approx_o\}$（式 (9.3)）の圏同値（$q\mapsto\ker q$ と $\theta\mapsto(S\twoheadrightarrow S/\theta)$）、存在の必要十分条件 $\equiv_{\mathscr R}\subseteq\approx_o$、同型類分類、降下操作・観測の一意性、および $S=\varnothing$ での成立を証明する。
- **命題 9.6（要求族の合成）**：任意の小さい添字集合 $I$ に対する式 (9.4)（$\equiv_{\bigcup_i\mathscr R_i}=\bigvee_i\equiv_{\mathscr R_i}$ および $\equiv_{\bigcup_i\mathscr R_i}\subseteq\approx_o\iff\forall i,\ \equiv_{\mathscr R_i}\subseteq\approx_o$）と空要求族が等号を生成することを証明する。
- **9.2 節の 3 つの補完主張**：(a) 2 段階商（$S/\theta$ に追加要求 $\mathscr R'$）の最小核が $\theta\vee\equiv_{\mathscr R'}$ であり 1 段階商と $S$ 上同型であること、(b) 有限 $S,E$・決定可能等号 $O$ における生成合同閉包と降鎖 $\theta_{n+1}$ の有限停止および $\equiv_{\mathscr R},\ \approx_o$ との一致による判定手続き、(c) 構成 8.8 の全射許容族・始域固定ファイバー・評価 $\widetilde v$・厳密化が式 (9.3) の区間を離散 groupoid と見なしたものに同値であること、を証明する。

### AC-10: 第9章 9.3（定義 9.7・定理 9.8・例 9.9・$J_{\mathrm{split}}$ 比較・充満忠実関手切断回復）

- **定義 9.7（保存切断と保存冪等射）**：保存切断 $s$（$qs=\mathrm{id}_Q$）、保存冪等射 $N$（$N^2=N$）、分裂の圏（比較射は非可逆許容・式 (9.5) $gq=q'f,\ fs=s'g$）、および保存冪等射の圏（$fN=N'f$）を定義する。
- **定理 9.8（代表選択と冪等射の分裂）**：分裂の圏と保存冪等射の圏の圏同値（式 (9.6) $(S,Q,q,s)\mapsto(S,sq)$ と逆関手 $Q_N=\mathrm{im}\,N$）、核の等号 $\ker(sq)=\ker q$、および固定 $(S,\mathscr R)$ での要求充足分裂と $\mathscr R\subseteq\ker N$ を満たす保存冪等射との対応を証明する。
- **例 9.9（商は存在するが保存切断はない）**：$S=\{0,1\},\ T(0)=1, T(1)=0$、定数観測において、1 点商修復は存在するが保存切断が存在せず、全関係を核に持つ保存冪等射も存在しないことを証明する。
- **9.3 節末尾の 2 つの補完主張**：(a) 小圏 $J_{\mathrm{split}}$（$qs=\mathrm{id}_1$）を用いた 8.3 節補完表示において、頂点 $0$ 固定補完が全分裂（厳密固定分裂 groupoid は保存冪等射の離散集合と同値）、頂点 $0,1$ と射 $q$ 固定補完が固定商 $q$ の全保存切断に一致すること、(b) 任意関手 $F$ による分裂の保存、および $F$ が充満忠実なときの固定商 $q$ の全切断回復、を証明する。

### AC-11: 第9章 9.4–9.5（定義 9.10・補題 9.11・定理 9.12・系 9.13・追加観測保持・命題 9.14・命題 9.15・例 9.16・選択の合成条件）

- **定義 9.10（可逆 protocol と可視変更）**：小さい有向グラフ $G=(V_G,E_G)$、頂点ファイバー $X_v$、全単射辺作用 $T_e:X_v\xrightarrow{\sim} X_w$、経路等式 Law と経路 groupoid $\mathcal E_G$（関手 $X:\mathcal E_G\to\mathbf{Set}$ を定めること）、全体状態 $S_X=\coprod_v X_v$ と頂点観測 $o(v,x)=v$、可視変更群 $G_{\mathrm{vis}}$、持ち上げ $\mathrm{Lift}(g)$（式 (9.7) および $S_X$ 上の $oA=g\,o$ を満たす全単射との一対一対応）、垂直変更 $\mathrm{Lift}(1)$、連結成分ごとの根 $r_j$ と経路選択 $p_v:r_j\rightsquigarrow v$（$p_{r_j}$ 空経路、頂点/辺/ファイバーの有限性不要）、根ループ作用 $L_e=P_w^{-1}T_eP_v$（式 (9.8)）、および holonomy 群 $\mathrm{Hol}_j\le\mathrm{Sym}(X_{r_j})$ を定義する。
- **補題 9.11（名前付き辺による holonomy の生成）**：各連結成分 $j$ の holonomy 群 $\mathrm{Hol}_j$ が成分内の全辺 $e$ の $L_e$ で生成されること（経路 Law 商上でも成立すること）を証明する。
- **定理 9.12（すべての持ち上げの根での復元）**：任意の $g\in G_{\mathrm{vis}}$ に対する $\mathrm{Lift}(g)$ と、式 (9.9)（$b_j L_e = L_e^g b_j$）を満たす全単射族 $(b_j:X_{r_j}\xrightarrow{\sim} X_{g r_j})$ との全単射対応（制限 $b_j=a_{r_j}$ と式 (9.10) の復元 $a_v=T_{g p_v}b_j P_v^{-1}$）を証明する。
- **系 9.13（垂直変更群）**：垂直変更群 $K=\mathrm{Lift}(1)$ と中心化群直積 $\prod_j C_{\mathrm{Sym}(X_{r_j})}(\mathrm{Hol}_j)$ の群同型（式 (9.11)、mathlib `Subgroup.centralizer`・`MulEquiv` 接続）を証明する。
- **9.4 節末尾の追加観測保持**：各頂点の追加観測 $\omega_v:X_v\to O_v$、辺全単射 $U_e$、可視変更成分 $\eta_v$ に対する全頂点保存式 $\omega_{gv}a_v=\eta_v\omega_v$ が根での条件 $\omega_{g r_j}b_j=\eta_{r_j}\omega_{r_j}$ と同値であること、および $g=1,\ \eta=\mathrm{id}$ での垂直変更群への反映を証明する。
- **命題 9.14（変更全体の群と持ち上げの torsor）**：対 $(g,a)$ のなす群 $G_{\mathrm{chg}}$（式 (9.12)）、射影 $\pi:G_{\mathrm{chg}}\to G_{\mathrm{vis}}$ の核が $K$・像が $G_{\mathrm{lift}}$ であること、および各 $g\in G_{\mathrm{lift}}$ に対するファイバー $\pi^{-1}(g)=\mathrm{Lift}(g)$ の右 $K$-torsor 性（推移的かつ自由な右作用）を証明する。
- **命題 9.15（根と経路の選択への整合）**：同じ成分の根変更 $r_j\mapsto r'_j$ と経路 $q_j:r_j\rightsquigarrow r'_j$ に対する式 (9.13) の比較 $b'_j=T_{g q_j}b_j T_{q_j}^{-1}$、任意の新経路選択での復元の一致、垂直変更群の共役同型 $b_j\mapsto T_{q_j}b_j T_{q_j}^{-1}$、および群積・射影・$K$-torsor 作用の保存を証明する。
- **例 9.16（各可視変更の持ち上げと群切断の非存在）**：2 頂点 $\{0,1\}$・2 辺 $e,f$・ファイバー $\{0,1\}$・$T_e=\mathrm{id}, T_f=\kappa$・対合 $g\in G_{\mathrm{vis}}$ について、$K$ が 2 元群、$\mathrm{Lift}(g)$ がちょうど 2 元 $\{(\mathrm{id},\kappa),(\kappa,\mathrm{id})\}$ でいずれも 2 乗が $k\ne 1$（4 乗で恒等）、$G_{\mathrm{chg}}\cong C_4,\ G_{\mathrm{vis}}\cong C_2$、および群準同型切断 $s:G_{\mathrm{vis}}\to G_{\mathrm{chg}}$ が存在しないことを証明する。
- **9.5 節末尾の選択の合成条件**：正規化集合切断 $g\mapsto a_g$（$a_1=1$）のずれ $c(g,h)=a_g a_h a_{gh}^{-1}\in K$ と共役 $\alpha_g(k)=a_g k a_g^{-1}$ がコサイクル条件 $c(g,h)c(gh,\ell)=\alpha_g(c(h,\ell))c(g,h\ell)$ を満たすこと、切断変更 $a'_g=b_g a_g$ での変換公式 $c'(g,h)=b_g\alpha_g(b_h)c(g,h)b_{gh}^{-1}$、および群切断の存在が同時方程式 $c'(g,h)=1$ の可解性と同値であることを証明する。

### AC-12: 第9章 9.6（構成 9.19・定理 9.20・定理 9.21・例 9.22）

- **構成 9.19（未定義を分離する全域化）**：名前付き単項部分操作 $T_e:D_e\to S$ と定義域保存・反射射の圏に対し、$\widehat S=S\amalg\{\bot\},\ \widehat O=O\amalg\{*\}$ 上の全域化 $(\widehat T_e,\widehat o)$ を構成し、任意の有限語 $w$ での $\widehat T_w(x)\ne\bot$ と実行可能性の同値および値一致、ならびに $\bot$ 保存全域化射の圏との圏同型を証明する。
- **定理 9.20（定義域を保つ商の区間と全因子射）**：定義域を保存・反射し要求 $\mathscr R$ と観測を保つ全射商の圏と区間順序圏 $[\widehat{\equiv}_{\mathscr R},\widehat\approx_o]\subseteq\mathrm{Con}(\widehat S,\widehat T)$ の圏同値（因子射の一意性・反射性、非空条件 $\widehat{\equiv}_{\mathscr R}\subseteq\widehat\approx_o$、具体商 $Q=S/\theta,\ \overline D_e=q(D_e)$ の構成）を証明する。
- **定理 9.21（部分操作を保つ分裂と冪等射）**：部分操作系の圏における保存切断付き商 $(q,s)$ の圏と保存冪等射 $N$ の圏の圏同値（$N=sq$、$Q_N=\mathrm{im}\,N$、定義域 $D_e\cap Q_N$、要求 $\mathscr R\subseteq\ker N$ との対応）を証明する。
- **例 9.22（定義域と矛盾する要求）**：$S=\{x,y\},\ D_e=\{x\},\ T_e(x)=x$・定値観測・要求 $x\mathrel{\mathscr R}y$ について、全域化閉包で $\widehat T_e(x)=x$ と $\widehat T_e(y)=\bot$ が同一視され $\widehat o(x)\ne\widehat o(\bot)$ により定理 9.20 の区間が空であることを証明する。

### AC-13: 第9章 9.7–9.8（定理 9.23・例 9.24・元 protocol への $H^2(H,A)$ 適用・構成 9.25・命題 9.26・線形観測商同型）

- **定理 9.23（原始経路 Law からの可換核修復）**：可換核 $A$ を持つ全射群準同型 $\pi:E\twoheadrightarrow H$、有向グラフ、平行有限経路等式 Law $w_f=v_f$（空経路許容）、Law を満たす辺値 $h_e\in H$、基準持ち上げ $a_e\in E$ に対し、共役作用 $\alpha_e$ の選択独立性、語への作用 $\Phi_w(b)$、複体 $C^0\xrightarrow{d^0}C^1\xrightarrow{d^1}C^2$ の $d^1 d^0=0$、全持ち上げと $d^1 b=-\delta$ の解との一対一対応、存在条件 $[\delta]=0\in C^2/\mathrm{im}\,d^1$、非空時の全持ち上げの $Z^1=\ker d^1$ torsor 性・頂点核再同定類の $H^1=Z^1/\mathrm{im}\,d^0$ torsor 性・自己同型群 $H^0=\ker d^0$、および基準 $a_e$ の変更からの独立性を証明する。
- **例 9.24（$C_4\to C_2$ と $S_3\to C_2$）**：1 頂点 1 辺 $e$・Law $e^2=1$・可視非単位元について、(a) $C_4\to C_2$ で $A=C_2,\ \delta=2\bmod 4\ne 0,\ d^1=0$ となり持ち上げが存在しないこと（例 9.16 との整合）、(b) $S_3\to C_2$ で $A=A_3\cong C_3,\ \delta=0,\ d^1=0$ により 3 つの互換持ち上げが得られ $d^0=2\cdot\mathrm{id}$ が自己同型のため $H^1=0,\ H^0=0$ となり単一の自由な再同定軌道をなすこと、を証明する。
- **9.7 節末尾の元 protocol 群切断への適用**：定義 9.10 の protocol と可視部分群 $H\le G_{\mathrm{vis}}$ について、$H\not\subseteq G_{\mathrm{lift}}$ なら群切断非存在、$H\subseteq G_{\mathrm{lift}}$ かつ垂直変更群 $K$ が可換なら $E=\pi^{-1}(H)\twoheadrightarrow H$ への定理 9.23 の適用（$d^2 d^1=0$）により群切断存在が $[c]=0\in H^2(H,A)$ と同値であり、全切断・核共役再同定類・安定化群が基準持ち上げによらず $Z^1, H^1, H^0$ で回復されることを証明する。
- **構成 9.25（単項操作の終行動対象）**：小圏 $\mathcal E$ と各 sort の観測集合 $O_s$ に対し、(1) 全域版の終行動対象 $\Omega_s=\prod_t O_t^{\mathrm{Hom}_{\mathcal E}(s,t)}$ と一意保存射 $\mathrm{beh}$ の終対象性（$\ker\mathrm{beh}$ が全語観測同値、1 sort で式 (9.1) を回復）、(2) 部分操作版（経路 Law を定義域込み部分写像等号で課す）の終行動対象 $\Omega_s^{\mathrm{par}}$（前置閉 $D$ と $f$・残余データ $(D_u, f_u)$）と保存・反射射 $\mathrm{beh}$ の終対象性（核が構成 9.19 の全域化観測同値と一致）、を証明する。
- **命題 9.26（到達モデルの像と最小実現）**：全域・部分操作版の双方で、初期状態集合 $I_s$ と初期行動 $h_a$ から語モデル $\mathcal I_h$・評価 $\mathrm{reach}$・像 $M_h$ を構成し、同じ初期行動を持つ任意の実現の到達部分を全語観測同値で割ると $M_h$ を得ること、$M_h$ が到達可能かつ行動写像単射であること、およびその 2 条件を満たす実現が $M_h$ と一意に同型になることを証明する。
- **9.8 節末尾の線形観測商同型**：可換環 $R$ 上の全域単項線形操作・経路圏 $\mathcal E$・線形 Law・入力 $i_s:R^{p_s}\to E_s$・観測 $o_s:E_s\to R^{q_s}$（Part 2 の設定 23.7 と接続）に対し、到達部分加群 $V_s$ と全語線形観測 $B_s$ の線形観測商が再び線形実現（元の線形 Law 継承）となり、$V_s/(V_s\cap\ker B_s)\cong\mathrm{im}(B_s|_{V_s})=\langle(M_h)_s\rangle_R$ が成り立つことを証明する。

### AC-14: 統合エントリポイント・最終公理監査・孤立検査・性能確認

- AC-01〜AC-13 の全モジュールを `Formal/SHIGURE.lean` から到達可能にし、すべての主定理・命題・補題・系・具体例定理を `Formal/SHIGURE/AxiomAudit.lean`（または `#6682` 完了後の Part 3 監査モジュール）に登録する。
- CI ジョブ `SHIGURE build and kernel audit`（`.github/workflows/lean.yml`）において、孤立 import 検査（0 件）、`lake build +Formal.SHIGURE`、全宣言の構文・カーネル依存検査、および `AssertStandardAxiomsTest.lean` / `AxiomAudit`（標準公理のみ）がすべて合格していること。
- 新規追加モジュールに広域 `import Mathlib` が 0 件であり、`set_option maxHeartbeats` / `maxRecDepth` の既定超過が最小限（原則 0 件、残存時は理由コメント付きで PR に列挙）で CI 所要時間の異常悪化がないこと。

---

## 5. Failure Contract（失敗判定条件）

次のいずれかに該当した場合、本 PRD は**未達（Reject）**とする。

1. `Formal/SHIGURE/` または `Formal/SHIGURE.lean` が `Formal.AG`・`Formal.Util`・`ResearchLean` のいずれかを import している。
2. `Formal/SHIGURE/` 配下に `sorry`・`admit`・`axiom`・`unsafe`・`native_decide`・`debug.skipKernelTC`（異常系テスト専用の分離箇所を除く）が残存している、または `check_shigure_declarations.lean` / `#shigure_assert_standard_axioms_only` が通らない。
3. 数学本文第III部（第7–9章）の定義・構成・設定 14 件、番号付き証明付き主張 25 件、AC-01〜AC-13 に列挙した節内主張（7.1 の 4 方式確認と射影例、8.2 の厳密固定不能例・多項式評価表示・一般写像対比、8.3 の許容/評価付き厳密化、8.4 の経路 groupoid $\mathrm{Path}_{H,n}$、9.2 の 2 段階商・有限表判定・構成 8.8 比較、9.3 の $J_{\mathrm{split}}$ 比較・充満忠実関手切断回復、9.4 の追加観測保持、9.5 のコサイクル条件、9.7 の元 protocol 群切断への $H^2(H,A)$ 適用、9.8 の線形観測商同型）、または番号付き具体例 14 件および本文中の無番号具体例・反例のいずれかに未証明・省略・仮定追加（未解消仮定）・結論弱化・対象縮小（有限化・非空化・固定化・非零環への無断限定等）がある。
4. 定義側に結論を埋め込む definitional escape（例：定義 8.1 で $Q_*$ を生成規則の像で定義する、定義 8.5 で $\mathrm{Adm}_{\mathrm{poly}}$ を構文候補の像で定義するなど）、または mathlib の圏・groupoid・束・群・中心化群・多項式環・行列・スキーム・Part 1/2 構成と接続しない閉じたラッパーで済ませている。
5. PRD 完了前に、本 PRD への参照がリポジトリ内の他文書・コードに残っている、または恒久規律の更新漏れがある。

---

## 6. 対象外（Non-Goals）

- 数学本文第III部で将来の研究課題として明記された次の 5 問題：
  - **問題 7.13**（一般の実現方式の表現）
  - **問題 8.10**（一般の許容規則の完全性）
  - **問題 8.19**（修復作用との比較）
  - **問題 9.17**（多項部分操作を含む商と代表選択）
  - **問題 9.18**（持ち上げの整合する選択のうち非可換核およびグラフ・経路 Law の表示変更比較。なお、固定 protocol・可換核の場合の 9.7 節末尾の適用は AC-13 に含む）
- 第IV部以降（第10–24章、付録 C–E）の形式化。
- 既存の `Formal/AG/`、`Formal/Util/`、`research/lean/`、ツール群（`tools/`）、公開面（`website/`）、および `.github/workflows/lean.yml` の改修（`AxiomAudit.lean` の分割は `#6682` で独立に扱う）。

---

## 7. 実装計画（`$lean-prd-loop` による 3 段階・並列トラック構成）

本 PRD は `$lean-prd-loop` に従って進める。Phase 1 で第III部全体のスケルトン（公開 `def`/`structure`/基本 API と全主要 theorem/具体例の statement）をローカル設計ブランチ上で通して設計チェックを行い、Phase 2 で次の依存 DAG に沿って Wave / 並列トラックで `sorry` ゼロの PR を順次マージする。

- **Phase 1（全体スケルトン＋設計チェック）**：`Part3/` 配下の公開型・API・Part 1/2 接続・全 AC-01〜AC-13 の statement をローカル設計ブランチで一括型チェックし、独立 1 lane の設計チェックで手戻りを潰す。
- **Phase 2（依存順の分散並列証明）**：
  - **Track A（第7–8章ライン）**:
    - Wave A1: **AC-01**（7.1–7.2）→ **AC-02**（7.3–7.4）
    - Wave A2: **AC-03**（7.5：定理 7.8・命題 7.9・例 7.10–7.12）と **AC-04**（8.1）を並列進行
    - Wave A3: **AC-05**（8.2 前半）、**AC-06**（8.2 後半）、**AC-07**（8.3）を依存順に並列進行
    - Wave A4: **AC-08**（8.4–8.5）
  - **Track B（第9章 商・分裂・終行動ライン — Track A と並行稼働可能）**:
    - Wave B1: **AC-09**（9.1–9.2 本体；構成 8.8 比較は AC-06 完了後に接続）
    - Wave B2: **AC-10**（9.3；$J_{\mathrm{split}}$ 比較は AC-07 完了後に接続）、**AC-12**（9.6）、および **AC-13 後半**（9.8：終行動対象・最小実現・線形観測商）を並列進行
  - **Track C（第9章 holonomy・可換核群拡大ライン — Track A/B と並行稼働可能）**:
    - Wave C1: **AC-11**（9.4–9.5）
    - Wave C2: **AC-13 前半**（9.7：定理 9.23・例 9.24・元 protocol への $H^2(H,A)$ 適用）
  - **統合**: **AC-14**（`Formal/SHIGURE.lean`・監査登録・全体性能確認）
- **Phase 3（最終完了レビューと PRD 削除）**：全 AC 完了後に `$prd-completion-review`（独立 4 lane）を実施し、`達成済み` 後に PRD を削除する。

（実際の Issue / PR の分割・統合単位は `$lean-prd-loop` の Phase 1–2 で到達点とレビュー可能性から確定する。）

各 PR は [Workflow guideline](../workflow/guideline.md) の PR 前チェックおよび `$review-pr`（`$math-lean-review` 独立 4 lane）を通過してマージする。

---

## 8. 停止条件

次のいずれかに該当した時点で実装ループを停止し、状況を報告して人間の判断を求める。

1. 数学本文（第7–9章）の記述に Lean 形式化上の曖昧さ・不整合・欠落が見つかり、Tier 1 文書の判断または PRD の改訂が必要になった場合（ループ内で PRD や数学本文を編集しない）。
2. [Lean 品質基準](../aat/lean_quality_standard.md) §5.3 に該当する target statement の変更（仮定の追加・結論の弱化・対象縮小）が必要と判明した場合。
3. ビルド性能・`elaboration` / `type checking` 時間・`maxHeartbeats` / `maxRecDepth`・CI 所要時間の悪化が局所修正で解消しない場合（`性能予算超過`）。
4. 同一 Wave / マイルストーンが 5 周連続でマージに至らない（`stall`）場合。
5. 独立レビューゲート（`$review-pr` / `$math-lean-review` / `$prd-completion-review`）が実行不能または `Blocked` となった場合。
