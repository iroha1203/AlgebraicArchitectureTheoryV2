import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeIndependentProbeValue
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalTwoThreeAuthoredUnitLocus

/-! # One authored unit condition on the original independent signed changes -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateIndexedExecution SheafPolynomialTwoThreeDescentExamples

attribute [local instance] chartNativeGroupoid

/-- Take units in each original section ring as the allowed subset for the admitted records in
Equation (8.1). -/
private abbrev unitValues (i : Fin 2) : Set (Γ(localCover.X i, ⊤) : Type) :=
  {a | IsUnit a}

/-- Identify both admitted observations with the signed member values to transfer their opposite
unit outcomes to Equation (8.1). -/
private theorem chartObservation_unit :
    IsUnit ((chartGatedObservation 0).obj (chartGatedEndpoint 0)).as ∧
      ¬ IsUnit ((chartGatedObservation 1).obj (chartGatedEndpoint 1)).as := by
  rw [chartGatedObservation_value 0, chartGatedObservation_value 1]
  exact twoThreeOriginalMemberProbe_unit

/-- The original fixed identification on D(2) gives an actual conditional
object. The D(3) identification admits no object under the same unit
condition on the same forward-and-inverse polynomial probe. -/
theorem twoThreeIndependentUnitGate_members :
    (∃ x : EvaluatedFiber (chartGatedObservation 0) (unitValues 0), x.fst = chartGatedEndpoint 0) ∧
      ¬ ∃ x : EvaluatedFiber (chartGatedObservation 1) (unitValues 1), x.fst = chartGatedEndpoint 1 := by
  constructor
  · let value : unitValues 0 :=
      ⟨((chartGatedObservation 0).obj (chartGatedEndpoint 0)).as, chartObservation_unit.1⟩
    exact ⟨⟨chartGatedEndpoint 0, Discrete.mk value, Iso.refl _⟩, rfl⟩
  · rintro ⟨x, identification⟩
    have value := Discrete.eq_of_hom x.iso.hom
    rw [identification] at value
    exact chartObservation_unit.2 (value.symm ▸ x.snd.as.property)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.StateProbeExample
