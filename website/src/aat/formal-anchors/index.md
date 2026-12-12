---
layout: research.njk
lang: en
navSection: status
monographLayout: false
katex: true
title: "Formal Anchors Audit Index — AAT"
heading: "Formal Anchors Audit Index"
eyebrow: "AAT // FORMAL ANCHORS"
abstract: "Direct theorem-to-Lean-declaration audit index mapping SHIGURE monograph sections to verified modules and axiom-audit entry points in Formal/SHIGURE/."
description: "Formal Anchors audit index linking Algebraic Architecture Theory (SHIGURE) monograph constructions to verified Lean 4 modules in Formal/SHIGURE/."
order: 149
llmsLabel: "AAT Formal Anchors Audit Index (EN)"
---

This index maps SHIGURE monograph parts and mathematical constructions directly to their verified Lean 4 source modules and axiom-audit entry points under `Formal/SHIGURE/`. Every module path and declaration name listed below is verified directly against the repository source tree (2,583 `.lean` files, 17,987 theorems/lemmas, 0 `sorry`, 0 custom `axiom`).

For aggregate counts and claim taxonomy, see [Lean 4 Verification Status](../status/).

## Kernel Axiom Audit Infrastructure

| Role | Lean 4 Module | Key Declaration / Command |
| --- | --- | --- |
| Standard-axiom verifier | `Formal/SHIGURE/AssertStandardAxioms.lean` | `SHIGURE.isStandardAxiom`, `#shigure_assert_standard_axioms_only` |
| Aggregated audit entry point | `Formal/SHIGURE/AxiomAudit.lean` | `SHIGURE.AxiomAudit` (imports all 56 `AxiomAudit/*` modules) |
| Self-test suite | `Formal/SHIGURE/AssertStandardAxiomsTest.lean` | Regression tests for axiom-audit rejection and acceptance |

## Part I · Foundations of Laws and Meaning (Chapters 1–3, Appendix A)

**Directory:** `Formal/SHIGURE/Part1/` (114 files · 1,874 theorems · 1,542 definitions)

| Monograph Topic | Lean 4 Modules (`Formal/SHIGURE/Part1/`) | Axiom Audit Module | Representative Verified Declarations |
| --- | --- | --- | --- |
| Atom vocabularies, Laws, & basic examples | `BoundArguments.lean`, `Chapter1Examples.lean`, `Chapter2Examples.lean` | `AxiomAudit/Part1.lean` | `SHIGURE.Chapter1.AdditionalCoefficientInputs.extra_keeps_original_sharing`, `SHIGURE.Chapter1.CoefficientTransport.cannot_discard_coefficient_sort` |
| Name-only interpretations & fixed reducts | `NameOnlyBasicExamples`, `NameOnlyFullExamples` | `AxiomAudit/Part1NameInterpretations.lean` | `SHIGURE.NameOnlyBasicExamples.positive_pullback`, `SHIGURE.NameOnlyBasicExamples.negative_reduct`, `SHIGURE.NameOnlyFullExamples.actualPullback` |
| Contexts, restriction, local models, & gluing | `ContextModels.lean`, `ContextMorphisms.lean`, `ContextGluing.lean`, `ContextGluingMaps.lean`, `ContextBaseChange.lean`, `ContextOrdinaryDescent.lean`, `ContextPresentation.lean` | `AxiomAudit/Part1.lean` | Context restriction, matching families, and ordinary descent on declaration contexts |

## Part II · Families of Realizations and Law Geometry (Chapters 4–6, Appendix B)

**Directory:** `Formal/SHIGURE/Part2/` (710 files across 17 subdirectories · 5,985 theorems · 4,699 definitions)

| Monograph Topic | Lean 4 Modules (`Formal/SHIGURE/Part2/`) | Axiom Audit Module | Representative Verified Declarations |
| --- | --- | --- | --- |
| Coefficient realizations & semantic recovery | `AffineFoundations.lean`, `AffineBaseChange.lean`, `CopyingCoalgebra.lean`, `TensorRealizations.lean`, `RealizationRecovery.lean`, `Realizations/` | `AxiomAudit/Part2Foundations.lean` | `SHIGURE.Part2.AffineFoundations`, `SHIGURE.Part2.CopyingCoalgebra`, `SHIGURE.Part2.RealizationRecovery`, `SHIGURE.Part2.Realizations.PolynomialCoefficientChange` |
| Quantities, Law geometry, & support profiles | `QuantityModels.lean`, `QuantityTransport.lean`, `RealizationSchemes.lean`, `SupportProfiles.lean`, `Quantities/`, `QuantityTransport/`, `Profiles/`, `Schemes/` | `AxiomAudit/Part2Foundations.lean` | `SHIGURE.Part2.QuantityModels`, `SHIGURE.Part2.QuantityTransport`, `SHIGURE.Part2.RealizationSchemes`, `SHIGURE.Part2.CoefficientDescent` |
| Families, pseudofunctors, & minimal/marked realizations | `Families/`, `Minimal/`, `MinimalRing/`, `MinimalScheme/`, `Marked/` | `AxiomAudit/Part2MinimalAndMarked.lean` | `SHIGURE.Part2.Families.AffinePseudofunctor`, `SHIGURE.Minimal.InputWord`, `SHIGURE.Minimal.OutputWord`, `SHIGURE.Minimal.SharpnessExample.bound_is_sharp` |
| Quotients, torsors, stabilizers, & stacks | `Quotient/`, `Stack/`, `StackQuantities/`, `Copying/`, `Descent/` | `AxiomAudit/Part2QuotientAndStack.lean` | `SHIGURE.Copying.RelativeRepresentation.pointEquiv`, `SHIGURE.Part2.Quotient.AffineTorsors`, `SHIGURE.Part2.Quotient.AutomorphismStabilizer`, `SHIGURE.Part2.Quotient.AllBaseRealizationIsoScheme` |

## Part III · Semantic-Preserving Changes (Chapters 7–9)

**Directory:** `Formal/SHIGURE/Part3/` + `Formal/SHIGURE/Part3.lean` (1,699 files · 10,065 theorems · 9,201 definitions)

| Monograph Topic | Lean 4 Modules (`Formal/SHIGURE/Part3/`) | Axiom Audit Modules | Representative Verified Declarations |
| --- | --- | --- | --- |
| Semantic changes, composition, & change nerve | `SemanticChanges.lean`, `SemanticChanges/` | `AxiomAudit/Part3SemanticChanges.lean`, `AxiomAudit/Part3ChangeNerve.lean`, `AxiomAudit/Part3NaturalLinearChanges.lean`, `AxiomAudit/Part3LinearHomScheme.lean` | `SHIGURE.Part3.SemanticChanges.ChangeCategory`, `SHIGURE.Part3.SemanticChanges.ChangeNerveComparisonLaws`, `SHIGURE.Part3.SemanticChanges.CatPseudofunctorOfIsomorphismComparisons` |
| Constrained changes & diagram completions | `ConstrainedChanges.lean`, `ConstrainedChanges/`, `SemanticChanges/CompletionCandidates/`, `SemanticChanges/CompletionExamples/` | `AxiomAudit/Part3ConstrainedChanges.lean`, `AxiomAudit/Part3GeneralDiagramCompletions.lean`, `AxiomAudit/Part3FixedSourceCompletions.lean`, `AxiomAudit/Part3FixedQuotientCompletions.lean`, `AxiomAudit/Part3FiniteDiagramCandidates.lean` | `SHIGURE.ConstrainedChanges.AdmissibleGroupoid`, `SHIGURE.ConstrainedChanges.ConditionalFiber`, `SHIGURE.ConstrainedChanges.BasedCompletionSelectorResult`, `SHIGURE.ConstrainedChanges.AlgebraTransportGroupoid` |
| Quotients, symmetry, lifts, & conditional repairs | `QuotientsSymmetry.lean`, `QuotientsSymmetry/` | `AxiomAudit/Part3QuotientsSymmetry.lean`, `AxiomAudit/Part3ConditionalRepairs.lean`, `AxiomAudit/Part3PrimitiveChangeQuotients.lean` | `SHIGURE.AbelianKernelLifts.CyclicFour.cyclicFour_obstruction`, `SHIGURE.AbelianKernelLifts.CyclicFour.cyclic_four_no_two_cycle_section_of_obstruction`, `SHIGURE.Part3.QuotientsSymmetry.ConditionalQuotientRepairs` |
| Polynomial realizations, effective descent, & literal/mixed comparisons | `SemanticChanges/PolynomialRealizations/` | `AxiomAudit/Part3PolynomialEffectiveDescent.lean`, `AxiomAudit/Part3SheafPolynomialModels.lean`, `AxiomAudit/Part3LiteralMixedComparisonEquivalence.lean`, `AxiomAudit/Part3PrimitiveComparisons.lean` | `SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialEffectiveDescent`, `SheafPolynomialCarrierDescent`, `SheafPolynomialChangeDescent`, `SheafPolynomialDescendedModels` |

## Parts IV–VII · Queued Formalization Obligations

The following monograph parts are completely proved in the mathematical canon (`docs/aat/algebraic_geometric_theory/`), with dedicated Lean 4 modules tracked as future proof obligations (several foundational bridges—conditional repairs, effective descent of polynomial realizations, primitive comparisons, and minimal-word sharpness—are already formalized under `Part2/` and `Part3/` above):

- **Part IV (Ch. 10–13, Appendix C):** Two-way descent, Ariadne relative repairs, deformation/intersection/integer obstructions, globalization from finite fragments.
- **Part V (Ch. 14–16, Appendix D):** Transport along readings and coefficients, generated comparisons and normalization, diagnostic families and obstruction comparison.
- **Part VI (Ch. 17–21):** Occurrence identity, partial presentations and three-valued evaluation, observation revision and invalidation cones, observation sufficiency, repair and observation optimization.
- **Part VII (Ch. 22–24, Appendix E):** Reconstruction from local models, finite Hankel determination, uniform finiteness of global polynomial operations, migration width and optimal change paths.
