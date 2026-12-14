import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentRingLocus
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentUnitGate

/-! # The same native conditional solutions and the authored affine point outcomes -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory
open PolynomialCandidateIndexedExecution PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples

attribute [local instance] chartNativeGroupoid

/-- Select invertible local sections as the subset in Equation (8.1) for comparison with
coordinate-ring points. -/
private abbrev unitValues (i : Fin 2) : Set (Γ(localCover.X i, ⊤) : Type) :=
  {v | IsUnit v}

/-- A point of the authored coordinate ring over the actual transported
original pin corresponds to the existence of a conditional object over
that same gated endpoint record. -/
theorem chartRingPointOverOriginal_iff_conditional (i : Fin 2) :
    chartRingPointOverOriginal i ↔
      ∃ x : EvaluatedFiber (chartGatedObservation i) (unitValues i), x.fst = chartGatedEndpoint i := by
  refine (chartRingPointOverOriginal_iff_unit i).trans ?_
  constructor
  · intro unit
    refine ⟨(includeGoodEvaluation (chartGatedObservation i) (unitValues i)).obj
      ⟨chartGatedEndpoint i, unit⟩, rfl⟩
  · rintro ⟨x, same⟩
    have unit := ((forgetEvaluationWitness (chartGatedObservation i) (unitValues i)).obj x).property
    change IsUnit ((chartGatedObservation i).obj x.fst).as at unit
    exact same ▸ unit

/-- The actual D(2) conditional solution produces an affine coordinate-ring
point over its full pin. On D(3) no coordinate-ring point lies over that
same original signed native endpoint. -/
theorem twoThreeIndependentRingSolutions_members :
    chartRingPointOverOriginal 0 ∧ ¬ chartRingPointOverOriginal 1 :=
  ⟨(chartRingPointOverOriginal_iff_conditional 0).mpr twoThreeIndependentUnitGate_members.1,
    fun h => twoThreeIndependentUnitGate_members.2 ((chartRingPointOverOriginal_iff_conditional 1).mp h)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
