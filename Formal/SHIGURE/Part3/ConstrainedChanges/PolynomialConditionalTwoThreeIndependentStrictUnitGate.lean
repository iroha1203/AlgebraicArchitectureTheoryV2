import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalStrictConditionalExistence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentUnitGate

/-! # The same two signed conditional records in the strict expanded presentation -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory
open PolynomialCandidateIndexedExecution PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

attribute [local instance] chartNativeGroupoid

/-- Use invertible chart sections as the common value condition in the two presentations of
Corollary 8.9. -/
private abbrev chartUnitValues (i : Fin 2) : Set (Γ(localCover.X i, ⊤) : Type) :=
  {a | IsUnit a}

/-- Strictify the admitted collapse at its prescribed source to test the expanded presentation of
Corollary 8.9. -/
private abbrev chartStrictEndpoints (i : Fin 2) :=
  strictEndpointPresentation (chartGatedEdgeMap i) .source (chartFixedTarget i)

/-- Pull the unit condition back through strict endpoint readout to form the strict solution
groupoid of Corollary 8.9. -/
private abbrev chartStrictUnitSolutions (i : Fin 2) :=
  EvaluatedFiber ((chartStrictEndpoints i).functor ⋙ chartGatedObservation i) (chartUnitValues i)

/-- Lift the strict endpoint equivalence through the same observation and unit subset to compare
solutions in Corollary 8.9. -/
private abbrev chartStrictUnitPresentation (i : Fin 2) :=
  evaluatedPresentation (chartStrictEndpoints i) (chartGatedObservation i) (chartUnitValues i)

/-- Require a strict solution to recover the specified admitted endpoint exactly in the Corollary
8.9 example. -/
private abbrev strictAtOriginal (i : Fin 2) :=
  ∃ x : chartStrictUnitSolutions i, ((chartStrictUnitPresentation i).functor.obj x).fst =
    chartGatedEndpoint i

/-- Apply strict recovery over a fixed record to transfer the original unit test to the strict
presentation of Corollary 8.9. -/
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
