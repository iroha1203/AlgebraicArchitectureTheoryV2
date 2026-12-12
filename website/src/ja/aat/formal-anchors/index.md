---
layout: research.njk
lang: ja
navSection: status
monographLayout: false
katex: true
title: "Formal Anchors 監査索引 — AAT"
heading: "Formal Anchors 監査索引"
eyebrow: "AAT // FORMAL ANCHORS"
abstract: "SHIGURE モノグラフの各部・各構成と、Formal/SHIGURE/ 配下の Lean 4 モジュール・公理監査エントリ・代表宣言との直接対応表。"
description: "代数的アーキテクチャ論（SHIGURE）の定理・構成と Formal/SHIGURE/ の Lean 4 検証済み宣言を結ぶ Formal Anchors 監査索引。"
order: 199
llmsLabel: "AAT Formal Anchors Audit Index (JA)"
---

この索引は、SHIGURE モノグラフの各部・各数学構成を、`Formal/SHIGURE/` 配下の Lean 4 ソースモジュールおよび公理監査エントリへ直接対応づける監査表である。以下に掲載するすべてのモジュールパスと宣言名はリポジトリのソースツリー（全 2,583 `.lean` ファイル・17,987 定理/補題・`sorry` 0 件・独自 `axiom` 0 件）と直接突合している。

集計サマリと主張区分については [Lean 4 証明状況](../status/) を参照。

## カーネル公理監査基盤

| 役割 | Lean 4 モジュール | 主な宣言・コマンド |
| --- | --- | --- |
| 標準公理チェッカ | `Formal/SHIGURE/AssertStandardAxioms.lean` | `SHIGURE.isStandardAxiom`, `#shigure_assert_standard_axioms_only` |
| 統合公理監査エントリ | `Formal/SHIGURE/AxiomAudit.lean` | `SHIGURE.AxiomAudit`（全 56 本の `AxiomAudit/*` モジュールを統合） |
| 監査コマンド回帰テスト | `Formal/SHIGURE/AssertStandardAxiomsTest.lean` | 非標準公理拒絶および標準公理受理の単体テスト |

## 第I部 · Lawと意味の基礎（第1–3章、付録A）

**ディレクトリ：** `Formal/SHIGURE/Part1/`（114 ファイル · 1,874 定理 · 1,542 定義）

| モノグラフ主題 | Lean 4 モジュール（`Formal/SHIGURE/Part1/`） | 公理監査モジュール | 代表的な検証済み宣言 |
| --- | --- | --- | --- |
| Atom 語彙・Law・基本例 | `BoundArguments.lean`, `Chapter1Examples.lean`, `Chapter2Examples.lean` | `AxiomAudit/Part1.lean` | `SHIGURE.Chapter1.AdditionalCoefficientInputs.extra_keeps_original_sharing`, `SHIGURE.Chapter1.CoefficientTransport.cannot_discard_coefficient_sort` |
| 名前のみの解釈と固定 reduct | `NameOnlyBasicExamples`, `NameOnlyFullExamples` | `AxiomAudit/Part1NameInterpretations.lean` | `SHIGURE.NameOnlyBasicExamples.positive_pullback`, `SHIGURE.NameOnlyBasicExamples.negative_reduct`, `SHIGURE.NameOnlyFullExamples.actualPullback` |
| 文脈・制限・局所モデル・貼り合わせ | `ContextModels.lean`, `ContextMorphisms.lean`, `ContextGluing.lean`, `ContextGluingMaps.lean`, `ContextBaseChange.lean`, `ContextOrdinaryDescent.lean`, `ContextPresentation.lean` | `AxiomAudit/Part1.lean` | 宣言文脈に沿う制限・整合族・通常 descent の構成と保存定理群 |

## 第II部 · 実現の族とLawの幾何（第4–6章、付録B）

**ディレクトリ：** `Formal/SHIGURE/Part2/`（17 サブディレクトリ・710 ファイル · 5,985 定理 · 4,699 定義）

| モノグラフ主題 | Lean 4 モジュール（`Formal/SHIGURE/Part2/`） | 公理監査モジュール | 代表的な検証済み宣言 |
| --- | --- | --- | --- |
| 係数実現と意味の回復 | `AffineFoundations.lean`, `AffineBaseChange.lean`, `CopyingCoalgebra.lean`, `TensorRealizations.lean`, `RealizationRecovery.lean`, `Realizations/` | `AxiomAudit/Part2Foundations.lean` | `SHIGURE.Part2.AffineFoundations`, `SHIGURE.Part2.CopyingCoalgebra`, `SHIGURE.Part2.RealizationRecovery`, `SHIGURE.Part2.Realizations.PolynomialCoefficientChange` |
| 量・Law の相対幾何・支持プロファイル | `QuantityModels.lean`, `QuantityTransport.lean`, `RealizationSchemes.lean`, `SupportProfiles.lean`, `Quantities/`, `QuantityTransport/`, `Profiles/`, `Schemes/` | `AxiomAudit/Part2Foundations.lean` | `SHIGURE.Part2.QuantityModels`, `SHIGURE.Part2.QuantityTransport`, `SHIGURE.Part2.RealizationSchemes`, `SHIGURE.Part2.CoefficientDescent` |
| 族・擬関手・最小/標付き実現 | `Families/`, `Minimal/`, `MinimalRing/`, `MinimalScheme/`, `Marked/` | `AxiomAudit/Part2MinimalAndMarked.lean` | `SHIGURE.Part2.Families.AffinePseudofunctor`, `SHIGURE.Minimal.InputWord`, `SHIGURE.Minimal.OutputWord`, `SHIGURE.Minimal.SharpnessExample.bound_is_sharp` |
| 商・torsor・安定化群・スタック | `Quotient/`, `Stack/`, `StackQuantities/`, `Copying/`, `Descent/` | `AxiomAudit/Part2QuotientAndStack.lean` | `SHIGURE.Copying.RelativeRepresentation.pointEquiv`, `SHIGURE.Part2.Quotient.AffineTorsors`, `SHIGURE.Part2.Quotient.AutomorphismStabilizer`, `SHIGURE.Part2.Quotient.AllBaseRealizationIsoScheme` |

## 第III部 · 意味を保つ変更の全体（第7–9章）

**ディレクトリ：** `Formal/SHIGURE/Part3/` + `Formal/SHIGURE/Part3.lean`（1,699 ファイル · 10,065 定理 · 9,201 定義）

| モノグラフ主題 | Lean 4 モジュール（`Formal/SHIGURE/Part3/`） | 公理監査モジュール | 代表的な検証済み宣言 |
| --- | --- | --- | --- |
| 意味保存変更・合成・変更神経 | `SemanticChanges.lean`, `SemanticChanges/` | `AxiomAudit/Part3SemanticChanges.lean`, `AxiomAudit/Part3ChangeNerve.lean`, `AxiomAudit/Part3NaturalLinearChanges.lean`, `AxiomAudit/Part3LinearHomScheme.lean` | `SHIGURE.Part3.SemanticChanges.ChangeCategory`, `SHIGURE.Part3.SemanticChanges.ChangeNerveComparisonLaws`, `SHIGURE.Part3.SemanticChanges.CatPseudofunctorOfIsomorphismComparisons` |
| 条件付き変更と図式補完 | `ConstrainedChanges.lean`, `ConstrainedChanges/`, `SemanticChanges/CompletionCandidates/`, `SemanticChanges/CompletionExamples/` | `AxiomAudit/Part3ConstrainedChanges.lean`, `AxiomAudit/Part3GeneralDiagramCompletions.lean`, `AxiomAudit/Part3FixedSourceCompletions.lean`, `AxiomAudit/Part3FixedQuotientCompletions.lean`, `AxiomAudit/Part3FiniteDiagramCandidates.lean` | `SHIGURE.ConstrainedChanges.AdmissibleGroupoid`, `SHIGURE.ConstrainedChanges.ConditionalFiber`, `SHIGURE.ConstrainedChanges.BasedCompletionSelectorResult`, `SHIGURE.ConstrainedChanges.AlgebraTransportGroupoid` |
| 商・対称性・持ち上げ・条件付き修復 | `QuotientsSymmetry.lean`, `QuotientsSymmetry/` | `AxiomAudit/Part3QuotientsSymmetry.lean`, `AxiomAudit/Part3ConditionalRepairs.lean`, `AxiomAudit/Part3PrimitiveChangeQuotients.lean` | `SHIGURE.AbelianKernelLifts.CyclicFour.cyclicFour_obstruction`, `SHIGURE.AbelianKernelLifts.CyclicFour.cyclic_four_no_two_cycle_section_of_obstruction`, `SHIGURE.Part3.QuotientsSymmetry.ConditionalQuotientRepairs` |
| 多項式実現・有効 descent・比較同値 | `SemanticChanges/PolynomialRealizations/` | `AxiomAudit/Part3PolynomialEffectiveDescent.lean`, `AxiomAudit/Part3SheafPolynomialModels.lean`, `AxiomAudit/Part3LiteralMixedComparisonEquivalence.lean`, `AxiomAudit/Part3PrimitiveComparisons.lean` | `SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialEffectiveDescent`, `SheafPolynomialCarrierDescent`, `SheafPolynomialChangeDescent`, `SheafPolynomialDescendedModels` |

## 第IV部〜第VII部 · Lean 形式化待ちの領域

以下の各部は数学正典（`docs/aat/algebraic_geometric_theory/`）で完全な数学証明が完了しており、`Formal/SHIGURE/` への専用モジュール移植は今後の形式化課題として管理されている（なお条件付き修復、多項式実現の有効 descent、原始比較、最小語の鋭さなどの基礎部分は上記の `Part2/`・`Part3/` にすでに形式化済みである）。

- **第IV部（第10–13章、付録C）：** 文脈・係数の二方向 descent、アリアドネ相対修復、変形・交差・整数障害、有限断片からの大域復元。
- **第V部（第14–16章、付録D）：** reading と係数に沿う輸送、生成比較と正規化、診断の族と障害の比較。
- **第VI部（第17–21章）：** 出現同定、部分提示・三値評価、観測改訂・無効化錐・多源統合、観測十分性、修復と観測の最適化。
- **第VII部（第22–24章、付録E）：** 局所モデルからの再構成、有限ハンケル表による最小実現復元、全域多項式操作の一様有限性、移行幅と最適経路。
