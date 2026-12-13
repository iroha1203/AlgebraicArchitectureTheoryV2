import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalQuadraticOne

/-! # Keeping the marked record while changing only the unit test

## Implementation notes

The chart over the integers is evaluated at one on all components.
Require the same equation X − 1 = 0 throughout. First require X
to be a unit and then require X − 1 to be a unit.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open FullOriginalExamples FullOriginalExamples.MarkedEndpoint

open CategoryTheory CategoryTheory.Limits MvPolynomial PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates GeneralQuadraticExamples PolynomialTotalTerminals
  PolynomialIndexedOriginalDiagrams PolynomialSupportedTerminals FinitePolynomialDiagramComparisonExamples
  ActualModelExamples FinitePolynomialCandidateBaseChange FinitePolynomialEndpointAbsolute
  FinitePolynomialEndpointAffine FinitePolynomialEndpointEvaluation

/-- The original quadratic family indexed by its singleton translation. -/
private abbrev family := fun _ : Discrete PUnit.{1} => quadraticSpec
/-- Shape for the scheme test of Corollary 8.9. Using one quadratic presentation keeps the record
and equation fixed when the unit polynomial changes. -/
private abbrev shape := quadraticSpec.shape
/-- Each translation has the same original diagram shape. -/
private abbrev same := fun _ : Discrete PUnit.{1} => (rfl : quadraticSpec.shape = shape)
/-- The original singleton diagram index and its shared data. -/
private abbrev index := constantOriginalDiagramIndex quadraticSpec (Discrete PUnit.{1})

local notation "G" => indexedSemanticGroupoid (R := ℤ) family shape same index
local notation "F" => FinitePolynomialConditional.endpoint (R := ℤ) family shape same index homEdge
  EndpointChoice.source
local notation "B" => fixedAtTest (S := ℤ) fixed
local notation "read" => chartEndpointObjectEquiv (S := ℤ) family shape same index homEdge
  EndpointChoice.source fixed

local notation "recover" => schemeSolutionEquiv (S := ℤ) family shape same index homEdge
  EndpointChoice.source fixed quadraticOne parameterEquation
local notation "pts" => FiniteConditionalSchemePoint (S := ℤ) family shape same homEdge
  EndpointChoice.source fixed quadraticOne parameterEquation

/-- Corollary 8.9. The original quadratic target has a unique
point for the first predicate. The second chart has no point. -/
theorem quadraticScheme_unit :
    letI := G
    let ev : EndpointFiber F B ⥤ Discrete (Fin 1 → ℤ) :=
      (Functor.const _).obj (Discrete.mk (fun _ => 1))
    (∃! p : pts parameterUnit,
      (recover parameterUnit ev quadraticOne_formula p).fst = read (markedChartPoint targetEndpoint)) ∧
      ¬ Nonempty (pts parameterEquation) := by
  letI := G
  intro ev
  constructor
  · exact (schemeSolution_existsUnique (S := ℤ) family shape same index homEdge .source fixed
      quadraticOne parameterEquation parameterUnit ev quadraticOne_formula _).mpr marked_target_value_locus
  · rintro ⟨p⟩
    let y := recover parameterEquation ev quadraticOne_formula p
    have h := y.snd.as.property
    have hu := h.2 0
    rw [h.1 0] at hu
    exact not_isUnit_zero hu

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
