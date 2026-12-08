import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalStrictConditionalExistence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentUnitGate

/-! # The same two signed conditional records in the strict expanded presentation -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory
open PolynomialCandidateIndexedExecution PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

attribute [local instance] chartNativeGroupoid

private abbrev chartUnitValues (i : Fin 2) : Set (Γ(localCover.X i, ⊤) : Type) :=
  {a | IsUnit a}

private abbrev chartStrictEndpoints (i : Fin 2) :=
  strictEndpointPresentation (chartGatedEdgeMap i) .source (chartFixedTarget i)

private abbrev chartStrictUnitSolutions (i : Fin 2) :=
  EvaluatedFiber ((chartStrictEndpoints i).functor ⋙ chartGatedObservation i) (chartUnitValues i)

private abbrev chartStrictUnitPresentation (i : Fin 2) :=
  evaluatedPresentation (chartStrictEndpoints i) (chartGatedObservation i) (chartUnitValues i)

private abbrev strictAtOriginal (i : Fin 2) :=
  ∃ x : chartStrictUnitSolutions i, ((chartStrictUnitPresentation i).functor.obj x).fst =
    chartGatedEndpoint i

private theorem strictAtOriginal_iff (i : Fin 2) :
    strictAtOriginal i ↔
      ∃ x : EvaluatedFiber (chartGatedObservation i) (chartUnitValues i), x.fst = chartGatedEndpoint i :=
  strictEvaluatedPresentation_exists_over (chartGatedEdgeMap i) .source
    (chartFixedTarget i) (chartGatedObservation i) (chartUnitValues i) (chartGatedEndpoint i)

/-- Strictification admits the actual D(2) solution and cannot give a
solution over the actual D(3) fixed record. Collapsing the strict object
recovers the entire original fixed record, including its signed α. -/
theorem twoThreeIndependentStrictUnitGate_members :
    strictAtOriginal 0 ∧ ¬ strictAtOriginal 1 :=
  ⟨(strictAtOriginal_iff 0).mpr twoThreeIndependentUnitGate_members.1,
    fun h => twoThreeIndependentUnitGate_members.2 ((strictAtOriginal_iff 1).mp h)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
