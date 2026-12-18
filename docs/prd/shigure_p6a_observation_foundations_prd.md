# SHIGURE Lean 形式化 PRD（第VI部前半：出現の同定・部分提示・改訂と多源統合 + 補題21.24）

| 項目 | 内容 |
| --- | --- |
| 状態 | Draft |
| 対象配置 | `Formal/SHIGURE.lean`, `Formal/SHIGURE/Part6.lean`, `Formal/SHIGURE/Part6/IntegerSmithNormalForm/**`, `Formal/SHIGURE/Part6/OccurrenceIdentity/**`, `Formal/SHIGURE/Part6/PartialPresentations/**`, `Formal/SHIGURE/Part6/ObservationRevision/**`, `Formal/SHIGURE/AxiomAudit/Part6*.lean`, `Formal/SHIGURE/AxiomAudit.lean` |
| 親計画 Issue | GitHub Issue `#6439` |
| 数学本文（Tier 1 参照先） | [第17章](../aat/algebraic_geometric_theory/part_6/chapter_17_occurrence_identity_and_observation_vocabulary.md), [第18章](../aat/algebraic_geometric_theory/part_6/chapter_18_partial_presentations_and_open_domains.md), [第19章](../aat/algebraic_geometric_theory/part_6/chapter_19_observation_revision_and_source_integration.md)（19.1–19.5節）, [第21章](../aat/algebraic_geometric_theory/part_6/chapter_21_repair_and_observation.md)（21.12節 補題21.24）, [共通記号](../aat/algebraic_geometric_theory/notation.md) |
| 適用ガイドライン | [AAT guideline](../aat/guideline.md), [Lean 品質基準](../aat/lean_quality_standard.md), [Workflow guideline](../workflow/guideline.md), [PRD guideline](guideline.md), [語彙ルール](../workflow/vocabulary.md) |
| 実行ループ | `$lean-prd-loop` |
| CI 変更要否 | 不要（既存の `.github/workflows/lean.yml` ジョブ `SHIGURE build and kernel audit` が `Formal/SHIGURE/**`、`Formal/SHIGURE.lean`、`Formal/SHIGURE/AxiomAudit/**` を自動対象とする） |

---

## 1. 問い

> 既存の `Formal/SHIGURE/Part1/**`〜`Part4/**` および現行の `Formal/SHIGURE` 独立 CI・分割公理監査基盤の上で、`Formal/AG/`・`Formal/Util/`・`research/lean/ResearchLean/` を一切 import せずに、数学本文の第VI部前半（第17–18章および第19章 19.1–19.5節）と第21章 21.12節の先行前提（補題 21.24）に含まれるすべての定義・構成・設定（13 件）、番号付き証明付き主張（24 件、ならびに節内の明示補足主張・アルゴリズム構成）、および番号付き具体例（8 件、ならびに本文中の無番号具体例・反例）を、仮定の追加や結論の弱化なしに Lean カーネルで検証できるか。

---

## 2. 現状診断

- 数学本文 `docs/aat/algebraic_geometric_theory/` において、第VI部前半（第17–19章［19.1–19.5節］、計 594 行）および先行前提の補題 21.24（第21章 21.12節）は、第I部の署名・構造・モデル・正の論理・式 (1.1) のグラフ構造公理を土台とし、第II–V部には依存せずに以下を構成する：
  - **第21章 21.12節 先行前提（補題 21.24）**：有限整数行列 $D$ に対する整数基本変形による単因子分解 $UDV=\operatorname{diag}(d_1,\ldots,d_r,0,\ldots,0)$（式 (21.16)）、$Dh=b$ の可解判定と全解表示、および核の整数基底・像所属判定・像の整数基底・有限生成格子上の整数線形条件求解（第18.1・18.2・18.5・19.3節および後続の第20–21章の計算基盤）。
  - **第17章（出現の同定と観測語彙）**：原始出現系と機能的同値関係族、最小機能閉包 $\theta^{\min}(\mathcal E)$ と固定値・正負記録衝突判定および有限導出列、使用文脈同値 $\approx_{\mathcal V}$ と健全な同定、定義域を含む文脈閉性からの最大商（第9章 定理 9.5 への特殊化を含む）、最粗商が存在しない部分記録・部分グラフ不在の反例、反復細分による分離文脈構成、初期読み出し $p_s$ に補助属性 $a_s$ を加える評価分離最小濃度式 (17.5) と健全同定の同時最適化式 (17.6)、ならびに評価 2 値・操作保存 3 値・別名/変換/解釈タグの具体例。
  - **第18章（部分提示・欠測と開領域の確定評価）**：名前付き未観測スロット $\Xi$ を持つ部分提示 $P$ と補完ファイバー $\operatorname{Comp}(P)$（評価対象必須 Law の分離）、有限表および体・整数環上の有限アフィン系（式 (18.1)）での整合性判定と包含極小不整合部分提示の抽出、超評価 $\operatorname{Val}_P(\varphi)$（式 (18.2)）と条件付き Law 適用、原子式からの強 Kleene 三値評価とその健全性、相関喪失の 3 例、独立スロット上の read-once 完全性、アフィン正規化による確定評価、補完ごとの解・共通解の一意性階層 $E,U,G,Q$（式 (18.3)）、確定出力に必要なスロットの不一致横断集合分類（式 (18.4)）、充満部分構造埋め込みとファイバーの局所網羅（式 (18.5)）による正の式・反例・Law 評価の保存、ならびに外部制約・自由パラメータ・制限写像の像と一意修復（式 (18.6)）。
  - **第19章 19.1–19.5節（観測の改訂・無効化範囲と多源統合）**：追記包含（式 (19.1)）での確定値保存と改訂スパン、原始座標積と制約支持から構成する意味的無効化錐 $\operatorname{Cone}(\Delta)$（式 (19.2)）および錐外の射影像・局所評価・許容関係表の不変性（式 (19.3)）、PID 上の単因子表示（式 (19.4)）と作用素固定・右辺改訂時の全解ファイバー・核・余核復元（式 (19.5)–(19.6)）、共通項目上の多源提示と極小衝突集合の全列挙（$n$ 源極小衝突例含む）、ならびに信頼済み提示と未確認候補に対する最小由来支持（式 (19.7)）の横断集合特徴づけ・検証後安定性・有限/最小費用計算と 2 通り最小支持の具体例。
- `Formal/SHIGURE/` 配下には第I部（`Part1/**`）、第II部（`Part2/**`）、第III部（`Part3/**` + `Part3.lean`）、第IV部（`Part4/**` + `Part4.lean`）、および分割済み公理監査構造（`AxiomAudit/**` + 薄い集約入口 `AxiomAudit.lean`）が完了・マージ済みであり、`.github/workflows/lean.yml` の `SHIGURE build and kernel audit` ジョブが孤立 import 検査、`lake build +Formal.SHIGURE`、全宣言の構文・標準公理依存検査、およびカーネル公理監査を自動実行する。
- Lean 環境は `leanprover/lean4:v4.28.0` / `mathlib v4.28.0` であり、`Formal/SHIGURE/Part6/` および `Formal/SHIGURE/Part6.lean` は未作成である。

---

## 3. 全体設計と不変条件

### 3.1 完全独立の不変条件（`Formal/AG` 等との非依存）

- `Formal/SHIGURE/**` および `Formal/SHIGURE.lean` が import できるのは `Mathlib.*`、`Std.*`、`Lean.*`、`Formal.SHIGURE.*`（`AssertStandardAxiomsTest` を除く）のみとする（既存の `check_shigure_imports.lean` による機械検査を維持する）。
- `Formal/SHIGURE/Part6/**` からは既存の `Formal/SHIGURE/Part1/**`（署名、構造、モデル、式 (1.1) のグラフ構造公理、正の論理・項評価、Law）および必要に応じて `Formal/SHIGURE/Part3/**`（17.2 節の定理 9.5 特殊化接続）を直接再利用して接続する。
- `Formal/SHIGURE/AxiomAudit/` の既存 Part 1–4 監査ファイルは編集せず、新規モジュール `Formal/SHIGURE/AxiomAudit/Part6*.lean` を追加し、`Formal/SHIGURE/AxiomAudit.lean` に import を追加する（[AAT guideline](../aat/guideline.md#shigure-の形式化) に従う）。
- `Formal.lean`、`Formal/AG/`、`Formal/Util/`、`research/lean/`、`.github/workflows/lean.yml` は本 PRD では変更しない。

### 3.2 数学本文との整合・mathlib 接続・Lean 品質・ビルド性能規律

- すべての新規宣言は [Lean 品質基準](../aat/lean_quality_standard.md) に従う：
  - **§1.1 material premise の三分類申告**：PR 本文で各定理の仮定を「本文由来（部・定理番号つき）」「解消済み（解消宣言名つき）」「未解消」に分類して申告する。未解消仮定を持つ定理は本 PRD の完了根拠としない。
  - **§1.2 premise 使用性**：未使用引数を残さない。
  - **§1.3–§2.3 API 接続義務と mathlib 重複実装の禁止**：
    - mathlib v4.28.0 に存在する概念（`Equivalence`, `Setoid`, `Quotient`, `Cardinal`, `Fintype`, `Finset`, `Matrix`, `Matrix.GeneralLinearGroup`, `LinearMap`, `Submodule`, `IsPrincipalIdealRing`, `IsDomain`, `EuclideanDomain`, `Ideal`, `DirectSum`, `Pi` 等）はそのまま用いるか、やむを得ず別表現を選ぶ場合は `Implementation notes` に理由を明記し comparison 同値・同型で直接接続する。
    - 原始出現系・機能閉包・使用文脈同値・健全な同定、部分提示・補完ファイバー・超評価・強 Kleene 評価、充満部分構造埋め込み・局所網羅、改訂スパン・意味的無効化錐、多源提示・最小由来支持、ならびに整数・PID 上の単因子分解（Smith normal form）と全解復元 API は `Formal/SHIGURE/Part6/` 内に小さく定義し、mathlib および `Part1`（ならびに 17.2 節の `Part3` 定理 9.5）との明示的な接続定理を備える。
  - **§1.4 instance ペア**：新規の `Prop` 述語・機能性・健全性・整合性・超評価・read-once 独立性・局所網羅・無効化錐・最小由来支持・可解性に対し、肯定・否定の双方の witness を備える（本文の番号付き 8 例および無番号具体例・反例を直接形式化する）。
  - **§2.1–§2.5**：小さい定義、data と `Prop` の分離、definitional escape 禁止、API 設計規律（mathlib 準拠：公開の主要定義に `ext` / `@[simps]` / constructor / destructor / 特徴づけ補題を定義と合わせて提供）、自明でない表現選択への `Implementation notes` 記載。
  - **§4.1 標準公理検査**：許容するカーネル公理は `propext`, `Classical.choice`, `Quot.sound` のみ。`axiom`, `admit`, `sorry`, `unsafe`, `native_decide`, `debug.skipKernelTC` を禁止する。
- **集合論・有限性・基礎環・計算可能性の規約**（[共通記号](../aat/algebraic_geometric_theory/notation.md)・第17–19章・補題 21.24）：
  - 定理 17.2、定理 17.6、定理 17.10–17.11 の一般濃度主張（`Cardinal` を用いる式 (17.5)–(17.6)、空像の $\sup\varnothing=0$、空集合属性許容）、定義 18.1・構成 18.5・定理 18.6・定理 18.8・命題 18.11・定理 18.12・定義 18.13–定理 18.16・命題 18.17・定理 18.18 の一般主張、設定 19.3・定理 19.4（無限担体・無限支持許容）では、本文で有限と明記された箇所を除き任意の小さい集合・担体（空担体・空集合許容）として扱い、勝手な有限化・非空化を行わない。
  - 補題 19.6・定理 19.7 は任意の単項イデアル整域（`IsPrincipalIdealRing` かつ `IsDomain`）上で証明し、体（掃き出し）および整数環 $\mathbb Z$（補題 21.24）へ明示的に接続する。空行・空列・零行列・$r=0$ を除外しない。
  - 有限計算・アルゴリズムを主張する命題・定理（命題 17.3、命題 17.8、定理 17.11 後半、定理 18.3、命題 18.9、定理 18.12 有限版、定理 18.18 有限アフィン版、定理 19.9、命題 19.12、補題 21.24）では、存在証明だけで済ませず、本文の前提（有限性・決定可能等号・実効環演算等）の下で計算可能な構成・判定関数とその健全性・完全性（停止性含む）を証明する。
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
    │   └── Part6*.lean                            -- 第VI部前半トピック別の新規監査モジュール群
    ├── Part1/ ...
    ├── Part2/ ...
    ├── Part3/ ...
    ├── Part4/ ...
    ├── Part6.lean                                 -- 第VI部 集約入口（後続の後半章もここから集約）
    └── Part6/
        ├── IntegerSmithNormalForm/
        │   ├── ElementaryOps.lean                 -- 第21章 21.12: 整数基本変形と GL_n(Z)
        │   ├── SmithNormalForm.lean               -- 補題 21.24: 単因子分解と全解構成
        │   ├── LatticeKernelImage.lean            -- 補題 21.24 API: 核基底・像判定・像基底・格子求解
        │   └── Examples.lean                      -- 補題 21.24 具体例・不能例
        ├── OccurrenceIdentity/
        │   ├── PrimitiveOccurrences.lean          -- 第17章 17.1: 定義 17.1, 定理 17.2
        │   ├── FiniteClosureDerivation.lean       -- 第17章 17.1: 命題 17.3, 延長不能注意例
        │   ├── ContextEquivalence.lean            -- 第17章 17.2: 定義 17.4, 設定 17.5, 定理 17.6
        │   ├── FiniteRefinement.lean              -- 第17章 17.2: 命題 17.8
        │   ├── AuxiliaryAttributes.lean           -- 第17章 17.3: 設定 17.9, 定理 17.10, 定理 17.11
        │   └── Chapter17Examples.lean             -- 第17章 17.2–17.4: 例 17.7, 17.12, 17.13 と無番号例
        ├── PartialPresentations/
        │   ├── PresentationCompletion.lean        -- 第18章 18.1: 定義 18.1, 例 18.2
        │   ├── ConsistencyMinimalUnsat.lean       -- 第18章 18.1: 定理 18.3（有限表・体/整数アフィン・極小化）
        │   ├── SupervaluationKleene.lean          -- 第18章 18.2: 定義 18.4, 構成 18.5, 定理 18.6
        │   ├── ReadOnceAffineEval.lean            -- 第18章 18.2: 定理 18.8, 命題 18.9, 例 18.7
        │   ├── SolutionQuantification.lean        -- 第18章 18.3: 定義 18.10, 命題 18.11, 定理 18.12
        │   ├── FullSubstructureCoverage.lean      -- 第18章 18.4: 定義 18.13, 命題 18.14, 例 18.15, 定理 18.16
        │   └── RestrictionRepairFiber.lean        -- 第18章 18.5: 命題 18.17, 定理 18.18
        └── ObservationRevision/
            ├── RevisionAndCone.lean               -- 第19章 19.1–19.2: 定義 19.1, 命題 19.2, 設定 19.3, 定理 19.4, 例 19.5
            ├── PidSmithAndRhsRevision.lean        -- 第19章 19.3: 補題 19.6, 定理 19.7, 2p=b 具体例
            ├── MultiSourceConflicts.lean          -- 第19章 19.4: 定義 19.8, 定理 19.9, n 源衝突例
            └── MinimalProvenanceSupport.lean      -- 第19章 19.5: 設定 19.10, 定理 19.11, 命題 19.12, 例 19.13
```

（1 ファイルが過大になる場合や elaboration 時間が 30 秒に近づく場合は責務ごと・例ごとにさらに細分化し、集約入口 `Formal/SHIGURE/Part6.lean` を通じて `Formal/SHIGURE.lean` から到達可能にする。）

---

## 4. 一次仕様（Target Statements）と受け入れ条件（Acceptance Criteria）

本節を本 PRD における **target statement の一次仕様**（[Lean 品質基準](../aat/lean_quality_standard.md) §5）とする。各 AC の数学的主張・仮定・結論は対応する数学本文の番号付き項目および節内の明示主張・具体例・反例を基準とし、仮定の追加・結論の弱化・対象縮小（不要な有限化・非空化・固定化・非零行列限定等）を禁止する。

### AC-01: 先行前提 第21章 21.12（補題 21.24：整数消去と全解の構成）

- **補題 21.24（整数消去と全解の構成）**：任意の有限整数行列 $D\in\mathbb Z^{q\times p}$（零行列・空行・空列を含む）に対し、整数基本変形（行・列交換、符号変更、他行・列の整数倍加算、整数除法による正ピボット減少）の有限計算によって整数可逆行列 $U\in\mathrm{GL}_q(\mathbb Z),\ V\in\mathrm{GL}_p(\mathbb Z)$ と正整数 $d_1\mid d_2\mid\cdots\mid d_r$ を構成し、式 (21.16) の $UDV=\operatorname{diag}(d_1,\ldots,d_r,0,\ldots,0)$ が成り立つことを証明する。さらに、$Dh=b$ が整数解を持つことと「すべての $i\le r$ で $d_i\mid(Ub)_i$ かつすべての $i>r$ で $(Ub)_i=0$」との同値、および可解時の全解表示 $h=Vy$（$y_i=(Ub)_i/d_i\ (i\le r)$、$y_{r+1},\ldots,y_p\in\mathbb Z$）を証明する。
- **21.12 節の補題直後の構成 API**：上の有限計算から、整数行列の核 $\ker_{\mathbb Z} D$ の整数基底、像 $\operatorname{im}_{\mathbb Z} D$ への所属判定と像の整数基底（生成行列の単因子分解を逆に戻す構成）、および有限生成格子上の整数線形条件求解（AC-05・AC-06・AC-08・AC-10 へ直接接続する API）を構成・証明する。
- **具体例・反例**：非自明な単因子と自由列を持つ可解例、剰余障害（$d_i\nmid(Ub)_i$）による不能例、自由行障害（$(Ub)_i\ne 0,\ i>r$）による不能例、および零行列・空次元例を証明する。

### AC-02: 第17章 17.1（定義 17.1・定理 17.2・命題 17.3）

- **定義 17.1（原始出現系）**：第1章の署名 $\Sigma$（`Part1` 接続）を固定し、各 sort の小さい出現集合 $E_s$、同一視要求 $\mathscr R_s\subseteq E_s^2$、および型付き記録（出力記録 $G_e^+$、関係成立・不在 $r^+,r^-$、部分操作定義域成立・不在 $D_p^+,D_p^-$、出力組不在 $G_e^-$、固定値 sort $E_v=V_v$、出力記録入力の $D_p^+$ 含有規約、未記録入力と全域操作の非強制、未記録関係の許容）からなる原始出現系 $\mathcal E$ と、式 (17.1) の機能的同値関係族を定義する。
- **定理 17.2（最小機能閉包と記録の衝突）**：$\mathscr R$ を含む最小の機能的同値関係族 $\theta^{\min}(\mathcal E)$ の存在、商出現集合上での正記録像の一価性、商記録が固定値を区別し正負記録を混同しないことの必要十分条件（(1) 固定値 sort 上 $\theta^{\min}_v=(=)$、(2) 各関係・定義域・操作グラフで正負記録が成分ごとに $\theta^{\min}$ 同値にならない）、およびいずれかの失敗時は要求を含むどの機能的同一視でも衝突を解消できないことを証明する。あわせて 17.1 節末尾の注意（非空入力担体から空出力担体への全域操作宣言で出力記録空なら二条件は成立するが全構造への延長が存在しないこと）を具体例として証明する。
- **命題 17.3（有限閉包と破綻の導出列）**：有限 sort・操作名・記録、固定値 sort を含む各出現集合の有限性と決定可能等号の下で、最小機能閉包と定理 17.2 の二条件を有限計算で判定し、衝突時には要求・反射/対称/推移律・出力記録から衝突（異なる固定値または正負記録組）へ至る有限導出列を返してその健全性を証明する。

### AC-03: 第17章 17.2（定義 17.4・設定 17.5・定理 17.6・例 17.7・命題 17.8）

- **定義 17.4（使用文脈同値と健全な同定）**：許容評価文脈族 $\mathcal V_s$（$D_c\subseteq E_s,\ c:D_c\to Z_c$）と未定義値 $\bot_c$ を加えた $\widehat c:E_s\to Z_c\amalg\{\bot_c\}$ による式 (17.2) の使用文脈同値 $\approx_{\mathcal V,s}$、健全な同定の 3 条件（(1) 要求・式 (17.1)・固定値区別・正負無矛盾、(2) 指定部分集合族 $Q=q^{-1}(\bar Q)$ による保存・反映、(3) 各使用文脈の商評価可能性と $D_c=q_s^{-1}(D_{\bar c}),\ c=\bar c q_s$）、および任意の健全な同定が式 (17.3) $\theta^{\min}(\mathcal E)\subseteq\theta\subseteq\approx_{\mathcal V}$ を満たすことを定義・証明する。
- **設定 17.5（定義域を含む文脈閉性）**：実際の部分写像 $e:D_e\to E_t$、全入力での定義域・関係真偽表（正負記録との一致、第 2 項での全体保存・反映）、$G_e^+=\mathrm{Graph}(e)$、$G_e^-=\varnothing$、全域操作の $D_e=\prod_i E_{s_i}$、基本使用文脈（1 座標変動の定義域・関係真偽読取り、他引数固定の量読取り、固定値 sort 恒等読取り、保持評価読取り）からの有限回代入閉包 $\mathcal V$（代入未定義時の未定義伝播含む）、および評価対象項・量化なし式・全射覆い付き量化の規約を定義する。
- **定理 17.6（文脈閉性からの最大商）**：設定 17.5 の $\approx_{\mathcal V}$ が操作出力・定義域・関係・固定値を保つ合同関係族であり指定文脈評価を商へ保存・反映すること、健全な同定の存在と式 (17.4) $\theta^{\min}(\mathcal E)\subseteq\approx_{\mathcal V}$ の同値、成立時の $\approx_{\mathcal V}$ の最粗性、および健全な同定の全体が式 (17.3) を満たす操作合同関係族であること（出現等号や操作グラフ所属真偽を保つ場合の読取り追加条件と量化範囲全射性を含む）を証明する。あわせて 17.2 節の 3 つの補足命題・具体例を証明する：(a) 1 sort・全域単項操作 $T$・観測 $o$ への特殊化による定理 9.5（`Part3` 接続）の回復と $E=\{a,b\}, T(a)=T(b)=a, o\equiv 0$ の一点商、(b) $E=\{a,b\}, T=\mathrm{id}_E, G_T^-=\{(a,b),(b,a)\}, \mathscr R=\{(a,b)\}$ での式 (17.4) 成立かつグラフ衝突（設定 17.5 外）、(c) 正グラフの全補集合を $G_e^-$ とすると像の各出現が単独同値類に強制されること。
- **例 17.7（最粗商がない部分記録）**：$E=\{a,b,c\}$ において、(1) 部分操作 $p(a)=a$, $b$ 明示未定義, $c$ 未記録、定数文脈、空要求での 2 商 $\{a,c\}\mid\{b\}$ と $\{a\}\mid\{b,c\}$ の存在と最粗健全同定の不存在、(2) 全域操作 $T=\mathrm{id}_E$ と部分グラフ不在 $G_T^-=\{(a,b)\}$ での最粗健全同定の不存在を証明する。
- **命題 17.8（有限文脈の判定と分離文脈）**：命題 17.3 の有限性・決定可能等号と構造条件・文脈評価保存反映の判定可能性の下での、健全な同定の全体・存在・最粗存在の有限計算（除外候補ごとの具体的な違反理由の記録と不存在根拠を含む）、および設定 17.5 で有限基本読取り・読取り評価可能・値域 $Z_c$ 決定可能等号の下での反復細分手続きによる $\approx_{\mathcal V}$ と分離文脈の構成・停止性・完全性を証明する。あわせて節末の具体例（$E=\{a,b,c\}, T(a)=a, T(b)=T(c)=c, o(a)=o(b)=0, o(c)=1$ の 1 回細分と分離文脈 $o\circ T$）を証明する。

### AC-04: 第17章 17.3–17.4（設定 17.9・定理 17.10・定理 17.11・例 17.12・例 17.13）

- **設定 17.9（初期読み出しと二つの補完問題）**：初期読み出し $p_s:E_s\to W_s$ と補助属性 $a_s:E_s\to U_s$ に対する、評価分離問題（積読取りの同一視を $\approx_{\mathcal V,s}$ に制限・要求保存・$p_s$ 保持）と健全な個体同定問題（加えて定義 17.4 の全構造条件）を定義する。
- **定理 17.10（評価分離の最小属性値域）**：$\mathscr R_s\subseteq\ker p_s\cap\approx_{\mathcal V,s}$ の下で、評価分離だけを満たす補助属性の最小値域濃度が式 (17.5) $\kappa_s=\sup_{w\in\operatorname{im}p_s}|p_s^{-1}(w)/\!\approx_{\mathcal V,s}|$（空像で $\sup\varnothing=0$、空集合属性許容、一般集合上の濃度 `Cardinal`）であることと、その濃度を達成し $\ker(p_s,a_s)=\ker p_s\cap\approx_{\mathcal V,s}$ となる補助属性の存在を証明する。
- **定理 17.11（健全な同定の実現と同時最適化）**：式 (17.6) $\theta^{\min}(\mathcal E)\subseteq\theta\subseteq\ker p\cap\approx_{\mathcal V}$ を満たす健全な $\theta$ に対する $\ker(p_s,a_s)=\theta_s$ の最小値域濃度 $\kappa_s(\theta)=\sup_{w\in\operatorname{im}p_s}|p_s^{-1}(w)/\theta_s|$、すべての健全な積読取りがこの形であること、および命題 17.8 の有限判定条件 + $p_s$ 評価・$W_s$ 決定可能等号の下での成分順序極小組および指定比較可能費用最小組と実現属性の有限計算（異なる sort の独立最小値を 1 族で同時達成できない注意、不存在時の初期読み出し不一致を含む検査結果）を証明する。
- **例 17.12（評価には二値、操作保存には三値）**：$E=\{a,b,c,d\}$ の表において、(1) 文脈同値類 $\{a,b,c\},\{d\}$ と評価分離最小値 $2$、(2) 健全な同定には $p=0$ で $3$ 値が必要であり $a\mapsto 0,b\mapsto 1,c\mapsto 0,d\mapsto 2$ が達成すること、(3) 要求 $\mathscr R=\{(a,b)\}$ を加えると $\mathscr R\subseteq\ker p\cap\approx_{\mathcal V}$ だが最小機能閉包が $a\sim c$ を強制し健全同定が存在しないことをすべて証明する。
- **例 17.13（受渡しの別名と変換後の値）**：(1) 同量 $0$ の出現 $x,x'$ と $T(x)=y, T(x')=y'$ での要求 $x\sim x'\implies y\sim y'$、(2) 変換前 $u$（量 $0$）と変換後 $T(u)$（量 $1$）が量保存同定で分離必須であること、(3) 同一記号 $x$ の 2 解釈 $(0,x),(1,x)$ で記号名単独は分離不能でありタグ補助属性により分離できることを証明する。

### AC-05: 第18章 18.1（定義 18.1・例 18.2・定理 18.3）

- **定義 18.1（部分提示と構造的補完）**：第1章の署名・各 sort 担体・固定値 sort の上で、原始項目（操作・量の値、関係・定義域所属、操作グラフ所属）、既知値・明示不在・型付き未観測スロット集合 $\Xi$（値域 $V_\xi$、名前共有、未記録項目と明示不在の区別、部分操作出力記録の定義域要求と未定義の非値表現）からなる部分提示 $P$、および全記録・共有条件・型と参照条件・式 (1.1) のグラフ構造公理を満たす構造とスロット割当ての組からなる補完ファイバー $\operatorname{Comp}(P)$（評価対象の必須 Law を補完条件から分離し、構造クラス指定の背景公理と区別）を定義する。
- **例 18.2（不適合と入力不整合）**：担体 $\{0,1\}$ の全域操作について、(1) $f(0)=1$ 記録時に Law $f(0)=0$ は全補完で偽だが補完自体は存在し、Law を補完条件へ入れると空になり入力不整合と区別不能になること、(2) $f(0)$ 未観測時に Law が成立補完と反証補完の双方を持ち、Law を補完条件へ入れると未決が確定成立へ誤分類されることを証明する。
- **定理 18.3（有限表示の整合性判定と極小不整合提示）**：(1) 有限署名・有限担体・有限値域・有限スロット・判定可能構造制約における有限列挙による補完非空性判定と補完構成（全域操作出力候補空の不成立含む）、(2) 原始座標と構造の対応付き有限アフィン系式 (18.1) $x=x_0+Tt,\ Cx=d$ の体（実効演算・等号判定、掃き出し法）および整数環（有限行列と方向格子生成行列 $T$、補題 21.24 接続）における非空性判定と補完構成、ならびに (3) 固定背景条件の下での有限不整合提示に対する反復 1 記録削除による包含極小不整合部分提示（背景自体不整合なら空部分提示）の抽出・停止性・極小性を証明する。

### AC-06: 第18章 18.2（定義 18.4・構成 18.5・定理 18.6・例 18.7・定理 18.8・命題 18.9）

- **定義 18.4（確定評価と条件付き適用）**：$\operatorname{Comp}(P)\ne\varnothing$ における式 (18.2) の超評価 $\operatorname{Val}_P(\varphi)\in\{\mathsf T,\mathsf F,?\}$（空補完の不整合分離）、および Law $\ell=(\iota\vdash\chi)$・固定適用入力 $\gamma$ に対する前件の三区分（適用確定・不適用確定・適用混在）と適用補完非空部分族上での結論評価・違反条件を定義する。
- **構成 18.5（原子式からの強 Kleene 評価）**：固定入力での項評価（既知値・確定未定義・未確定；操作適用、正格 $\mathrm{let}\,z=t\,\mathrm{in}\,s$）、原子式評価（等式、関係・グラフ、未定義引数のグラフ展開による $\mathsf F$、定義可能性）、$\neg,\wedge,\vee$、および存在・全称量化（空担体含む、第1章正の式の古典論理拡張）を構成する。
- **定理 18.6（三値評価の健全性）**：非空補完族において、構成 18.5 が $\mathsf T$ または $\mathsf F$ を返せば超評価もそれぞれ $\mathsf T,\mathsf F$ であることを項と式の構文帰納法で証明する。
- **例 18.7（相関を失う三つの場合）**：非空補完族で構成 18.5 は $?$ だが超評価は $\mathsf T$ となる 3 例（(1) 未観測 $\xi\in\{0,1\}$ の $\xi-\xi=0$、(2) $\{0,1\}$ 上の $\exists x\,(x=\xi)$、(3) 1 入力・出力担体 $\{0,1\}$ の全域操作 $f$ での $G_f(*,0)\vee G_f(*,1)$）を証明する。
- **定理 18.8（独立スロット上の read-once 完全性）**：非空補完族上で、量化なし式（$\neg,\wedge,\vee$）、各スロット高々 1 回出現、各原子式の真偽が担当スロットのみで決まり原子式三値＝超評価、異なる原子式のスロット集合が互いに素、かつ実現可能割当ての直積が補完へ延長可能であるとき、式全体で三値評価と超評価が一致することを証明する（例 18.7(1) による原子式完全性仮定の必要性の確認含む）。
- **命題 18.9（アフィン正規化による確定評価）**：定理 18.3 の非空アフィン補完 $x=x_*+Kt$（体での基底行列・整数での方向格子生成行列、補題 21.24 接続）におけるアフィン等式系 $Bx=e$ の超評価三値判定（$Bx_*=e\land BK=0$ で確定成立、$BKt=e-Bx_*$ 不能で確定反証、それ以外未決）と有限計算（例 18.7 の $\xi-\xi=0$ 正規化を含む）を証明する。

### AC-07: 第18章 18.3（定義 18.10・命題 18.11・定理 18.12）

- **定義 18.10（補完ごとの解と共通解）**：非空補完族 $\mathcal A=\operatorname{Comp}(P)$、共通候補集合 $C$、有効性関係 $\mathrm{Valid}(A,c)$ に対する各補完の解集合 $C_A$ と式 (18.3) の 4 性質 $E,U,G,Q$ を定義する。
- **命題 18.11（一意性の階層と比較不能）**：$G\Rightarrow U\Rightarrow E$、$G\Leftrightarrow(U\wedge Q)$、および 3 つの反例（$C_0=C_1=\{0,1\}$ で $E\land\neg U$、$C_0=\{0\},C_1=\{1\}$ で $U\land\neg G\land\neg Q$、$C_0=\{0,1\},C_1=\{0,2\}$ で $Q\land\neg U$）による両逆向きの不成立および $U,Q$ の比較不能性を証明する。
- **定理 18.12（確定出力に必要なスロット）**：非空補完族上の出力 $p:\mathcal A\to Z$ に対する式 (18.4) の不一致集合族 $E_{A,A'}$、スロット集合 $J\subseteq\Xi$ の値から $p$ が決まることと $J$ が全 $E_{A,A'}$ と交わることの同値、包含極小十分集合と極小横断集合の一致、出力一定時の唯一の極小十分集合 $\varnothing$、空不一致集合がある場合の全スロット不足、および有限 $\Xi$・判定可能十分性（特に定理 18.3 の有限表）での最小集合または不存在の有限列挙を証明する。

### AC-08: 第18章 18.4–18.5（定義 18.13・命題 18.14・例 18.15・定理 18.16・命題 18.17・定理 18.18）

- **定義 18.13（充満部分構造とファイバー閉包）**：充満部分構造埋め込み $\iota:A_0\hookrightarrow A$（担体包含、全域操作制限、部分操作定義域引き戻し・値制限、関係引き戻し、既知入力での定義値の $A_0$ 閉性、固定値 sort 共有）および参照操作 $p:s\to r$・$B\subseteq X_r(A_0)$ に対する式 (18.5) の局所網羅 $p_A^{-1}(B)\subseteq X_s(A_0)$ を定義する。
- **命題 18.14（正の式と具体的反例の保存）**：充満部分構造埋め込みに沿う正の存在式の前向き保存、量化なし式の真偽一致、および固定した $A_0$ 入力での Law 反例（前件成立・量化なし結論偽）の $A$ への保存を証明する。
- **例 18.15（外部の存在量化による反例の解消）**：Law $\forall x\,\exists y\,R(x,y)$ に対し、$X(A_0)=\{a\}, R_{A_0}=\varnothing$ と $X(A)=\{a,b\}, R_A=\{(a,b),(b,a)\}$ が充満部分構造埋め込みを与え、Law が $A_0$ で偽・$A$ で真となることを証明する。
- **定理 18.16（局所網羅による Law 評価の一致）**：充満部分構造埋め込みにおいて、式 (18.5) を満たす参照操作ファイバーの有限合併・非空有限交差（空合併＝空集合含む）から作られる変数範囲・直積入力範囲・制限存在量化のもとで、正の式の評価と Law の成立が $A_0$ と $A$ で一致することを証明する。
- **命題 18.17（制約追加と自由パラメータ）**：外部条件 $B\subseteq C$ 追加 $S'=S\cap B$ による存在の非増加・高々一解性の保存・一意存在の非保存（反例 $S=\{0\}, B=\{1\}$）、および非空自由パラメータ集合 $T$ の直積 $S\times T$ による非空性同値と（$S$ 非空かつ $|T|\ge 2$ で）高々一解性の破綻を証明する。
- **定理 18.18（制限の像と一意修復）**：制限写像 $r:S_F\to S_C$ について大域修復が一意存在することと「$\operatorname{im}r=\{c\}$ かつ $r^{-1}(c)$ が一元集合」の同値（局所修復一意でも持ち上げ存在とファイバー一意性が独立であることの具体例含む）、および有限アフィン表示 $S_F=\{p\mid Mp=b\}$・線形制限 $R$・特解 $p_*$ での式 (18.6) $\operatorname{im}r=Rp_*+R(\ker M)$・ファイバー方向 $\ker M\cap\ker R$ ならびに体・整数環（補題 21.24 接続）での有限検査アルゴリズムを証明する。

### AC-09: 第19章 19.1–19.2（定義 19.1・命題 19.2・設定 19.3・定理 19.4・例 19.5）

- **定義 19.1（追記と改訂）**：共通の担体・署名・スロット名と値域を固定した上での追記包含 $P_1\hookrightarrow P_2$ と式 (19.1) $\operatorname{Comp}(P_2)\subseteq\operatorname{Comp}(P_1)$、および共通保持記録 $P_0$ を介する改訂スパン $P_1\hookleftarrow P_0\hookrightarrow P_2$ を定義する。
- **命題 19.2（非空な追記での確定値保存）**：$\operatorname{Comp}(P_2)\ne\varnothing$ の下で、追記前に確定した式の真偽・出力値、および条件付き Law の適用確定・不適用確定・適用確定時結論の確定値が追記後も保たれることを証明する。
- **設定 19.3（原始座標と制約の支持）**：座標積 $X=\prod_{\lambda\in\Lambda}X_\lambda$ 上で支持 $S_c\subseteq\Lambda$ への制限のみで決まる制約述語 $c$（無限担体での無限支持許容；一価性・全域性・部分操作定義域・共有スロット・動的参照先の支持構成）、両端の差集合 $\Delta$、および式 (19.2) を満たす最小座標集合としての意味的無効化錐 $C=\operatorname{Cone}(\Delta)$（交差による存在証明と有限座標・有限制約での高々 $|\Lambda|$ 回停止構成）を定義・証明する。
- **定理 19.4（錐外の射影像と評価の不変性）**：設定 19.3 で両端の補完が非空のとき、補完の積分解 $\operatorname{Comp}(P_i)=B_i\times U$ から任意の $W\subseteq\Lambda\setminus C$ に対する式 (19.3) $\operatorname{pr}_W\operatorname{Comp}(P_1)=\operatorname{pr}_W\operatorname{Comp}(P_2)$、ならびに $W$ の座標のみで計算する局所評価の可能値・確定値および局所許容関係表の可能集合の不変性を証明する。
- **例 19.5（構文だけでは見つからない依存）**：固定制約 $\xi=\eta$ と改訂 $\xi=0\mapsto\xi=1$ による $\eta=0$ の確定成立 $\to$ 確定反証（錐が $\{\xi,\eta\}$ を含むこと）、独立スロット $\zeta$ の射影像不変、および $\xi=0$ に $\xi=1$ を追記した空補完では $\zeta$ の射影も空になり非空性仮定が落とせないことを証明する。

### AC-10: 第19章 19.3（補題 19.6・定理 19.7）

- **補題 19.6（単項イデアル整域上の単因子表示）**：任意の単項イデアル整域 $R$ 上の有限行列 $M\in R^{m\times n}$（零行列・空行・空列を含む）に対し、可逆行列 $U\in\mathrm{GL}_m(R),\ V\in\mathrm{GL}_n(R)$ と非零元 $d_1\mid\cdots\mid d_r$ が存在して式 (19.4) $UMV=D=\operatorname{diag}(d_1,\ldots,d_r,0,\ldots,0)$ を満たすことを証明する（体での掃き出し法、整数での補題 21.24 との接続、および実効 PID 演算・等号/整除判定・商・Bézout 係数指定時の有限構成を含む）。
- **定理 19.7（右辺改訂による全解ファイバーの復元）**：単項イデアル整域 $R$ 上の有限自由加群間修復系 $Mp=b$ で、作用素側部分提示 $P_{\mathrm{op}}\subseteq P_0$ が $M$ を一意に定め改訂が右辺 $P_{\mathrm{rhs}}$ または由来ラベルのみを変えるとき、式 (19.4) の単因子表示・同次核・余核が不変であること、新右辺 $b^{(2)}$ に対する $u=Ub^{(2)}$ と式 (19.5) の整除・零行条件による可解判定と全解 $p=Vy$ の復元、式 (19.6) の $\ker_R M=\bigoplus_{j>r}RVe_j$ および $\operatorname{coker}M\simeq\bigoplus_{i=1}^rR/(d_i)\oplus R^{m-r}$ の同型、由来ラベルのみの改訂での全解不変性を証明する。あわせて節末の具体例 $2p=b$（$\operatorname{coker}\cong\mathbb Z/2\mathbb Z$、$b=2\mapsto 4$ で解 $1\mapsto 2$、$b=3$ で不能）を証明する。

### AC-11: 第19章 19.4–19.5（定義 19.8・定理 19.9・設定 19.10・定理 19.11・命題 19.12・例 19.13）

- **定義 19.8（共通項目上の多源提示）**：共通担体・署名・スロット名・背景条件の上の有限添字提示族 $(P_\alpha)_{\alpha\in\mathcal I}$ と項目同一視対応、および上書きせず全記録を課す合併 $P_J$（$J\subseteq\mathcal I$）を定義する。
- **定理 19.9（極小衝突集合の有限列挙）**：各 $P_J$ の補完非空性判定可能性（定理 18.3 の各有限表示クラスへ接続）の下で、$\operatorname{Comp}(P_J)=\varnothing$ となる包含極小な源集合 $J$ をすべて有限列挙する手続きとその正当性を証明する。さらに二源整合が全源整合を保証しないことの証明として、出力値域 $\{0,1,2\}$ の 3 源衝突例および一般の $\{0,\ldots,n-1\}$ の $n$ 源極小衝突例（全域操作グラフ公理由来）を証明する。
- **設定 19.10（信頼済み提示と未確認候補）**：信頼済み提示 $T$、有限集合 $I$ 添字の未確認候補 $(h_i)_{i\in I}$、$T_S=T\cup\{h_i\mid i\in S\}$、$\operatorname{Comp}(T_I)\ne\varnothing$、式 $\varphi$ と確定値 $v\in\{\mathsf T,\mathsf F\}$、悪い補完族 $\mathcal B_v$、および式 (19.7) の不一致集合 $E_A$ を定義する。
- **定理 19.11（最小由来支持と検証後の安定性）**：設定 19.10 で $\operatorname{Val}_{T_S}(\varphi)=v$ と「$S$ がすべての $E_A\ (A\in\mathcal B_v)$ と交わる」ことの同値、包含極小な追加項目集合（最小由来支持）と極小横断集合の一致、および $S$ の検証採用後に残り候補の真偽判明・撤回があっても $T_S$ 保持かつ補完非空なら結論 $v$ が保たれることを証明する。あわせて候補全体整合仮定を外す場合の $\operatorname{Comp}(T_S)\ne\varnothing$ 個別検査条件と、空の $E_A$ が存在すると全候補でも不十分であることの特徴づけを証明する。
- **命題 19.12（有限判定と異なる検証結果）**：各 $S\subseteq I$ の補完非空性と確定評価判定可能性の下で全最小由来支持を有限列挙できること、非負費用 $c_i$ に対し最小費用かつ包含極小な支持（零費用含む）を求められること、および有限補完表・アフィン表示クラス（定理 18.3・命題 18.9 接続）での実行を証明する。
- **例 19.13（二通りの最小支持）**：整数差制約 $\omega=\xi-\eta$、未確認候補 $\{\xi=0,\eta=0,\omega=0\}$、結論 $\xi=\eta$ において、候補全体が整合し、最小由来支持がちょうど $\{\omega=0\}$ と $\{\xi=0,\eta=0\}$ の 2 つであること、および差の構造条件を無効化錐から落とすとこの依存を見失うことを証明する。

### AC-12: 集約入口・監査登録・CI・全体性能確認

- `Formal/SHIGURE/Part6.lean` が本 PRD の全公開モジュールを import し、`Formal/SHIGURE.lean` が `Formal.SHIGURE.Part6` を import して全宣言に到達可能であること。
- AC-01〜AC-11 の全主定理・命題・補題・系・具体例の定理が、`Formal/SHIGURE/AxiomAudit/Part6*.lean` に登録され、`Formal/SHIGURE/AxiomAudit.lean` から集約されていること（既存 Part 1–4 の監査ファイルは変更しない）。
- 固定 commit の `main` 上で `.github/workflows/lean.yml` の `SHIGURE build and kernel audit` ジョブが全項目（孤立 import 検査、`lake build +Formal.SHIGURE`、全宣言の構文・標準公理依存検査、異常系テスト、カーネル公理監査）に成功し、単体ファイルの elaboration + カーネル確認時間が 30 秒以内かつ既定 `maxHeartbeats` 原則を満たしていること。

---

## 5. Failure Contract（本作業での失敗判定条件）

次のいずれかに該当した場合、該当 PR または PRD 完了判定を **不合格（Reject / 未達）** とする。

1. `Formal/SHIGURE/**` または `Formal/SHIGURE.lean` に `Formal.AG`、`Formal.Util`、`ResearchLean` への import、または `axiom` / `admit` / `sorry` / `unsafe` / `native_decide` / `debug.skipKernelTC` が 1 件でも存在する。
2. AC-01〜AC-11 のいずれかの定義・構成・設定・証明付き主張・具体例（節内の明示補足主張・無番号反例を含む）が未実装・未証明、または監査モジュールへ未登録である。
3. 数学本文（第17–19章［19.1–19.5節］・補題 21.24）にない material premise を追加したまま未解消で閉じる、結論を弱化する、対象を無断で縮小する（例：一般集合・無限担体・無限支持を有限化、空集合・空担体・零行列を除外、任意 PID を体や $\mathbb Z$ のみに限定、有限計算の構成を単なる古典的存在証明で代替）、または wrapper / alias / repackage で通している。
4. 結論相当の性質を定義フィールドや構成選択に埋め込む definitional escape（例：定理 17.6 で $\approx_{\mathcal V}$ に合同性を直接仮定する、定理 18.8 で三値＝超評価を仮定する、定理 19.4 で補完の積分解 $\operatorname{Comp}(P_i)=B_i\times U$ を仮定として受け取る、補題 19.6 / 21.24 で単因子分解済み行列を入力にする等）、または mathlib・既存 `Part1`（および `Part3`）の構成と接続しない閉じたラッパーで済ませている。
5. PRD 完了前に、本 PRD への参照がリポジトリ内の他文書・コードに残っている、または恒久規律の更新漏れがある。

---

## 6. 対象外（Non-Goals）

- 第19章 19.6 節の **命題 19.14（完全な整合記録への到達）**：第22章の構成 22.1・定理 22.2 に依存するため、第VII部の形式化に含める（依存関係は GitHub Issue `#6439` で管理する）。
- 第VI部後半（第20章、および第21章の補題 21.24 を除く全項目）および第VII部・付録 E の形式化。
- 第V部（第14–16章、付録 C.5–C.7、付録 D）の形式化。
- 既存の `Formal/AG/`、`Formal/Util/`、`research/lean/`、ツール群（`tools/`）、公開面（`website/`）、および `.github/workflows/lean.yml` の改修。

---

## 7. 停止条件

`$lean-prd-loop` の停止条件および [Lean 品質基準](../aat/lean_quality_standard.md) §5.3 に従う。
