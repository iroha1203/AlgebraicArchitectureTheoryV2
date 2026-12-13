import Formal.SHIGURE.Part3.ConstrainedChanges.NativeDecoratedCoefficientTransport
import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveMapExamples

/-! # A noninjective copying state and an identity rejected by the original domain -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open CategoryTheory SHIGURE.SemanticChanges

namespace CopyingPrimitiveGate

open SHIGURE.SemanticChanges.CopyingPrimitiveExamples
open SHIGURE.SemanticChanges.PrimitiveComparisonExamples

/-- Independently lawful sheaf endpoints and their original noninjective state form a native total change. -/
def positiveState := copyingPrimitiveState (Interpretation.identity theory)
  (endpoint true true) (endpoint false false) positive

/-- The constructed whole state retains the fixed value-sort identity of the original primitive test. -/
theorem positiveState_fixes_value : positiveState.fiber.hom.onSort true = 𝟙 _ :=
  positive_fixes_value

/-- The same actual state remains noninjective on the original native state sections. -/
theorem positiveState_not_injective :
    ¬ Function.Injective ((positiveState.fiber.hom.onSort false).val.app
      (Opposite.op (CategoryTheory.Over.mk (𝟙 base)))) := positive_state_not_injective

/-- Actual coefficient transport acts on that entire original change, including its native interchange. -/
def coefficientPositive {Y : AlgebraicGeometry.Scheme} (f : Y ⟶ base) :=
  (totalCoefficientMap copyingCoefficientTheory f.op).map positiveState

/-- The original positive state reads through the completely abstract native-family state formula. -/
theorem coefficientPositive_read {Y : AlgebraicGeometry.Scheme} (f : Y ⟶ base) :
    (coefficientPositive f).fiber =
      (CoefficientTheoryFamily.coefficientChange copyingCoefficientTheory f.op theory).map
        positiveState.fiber ≫
      (CoefficientTheoryFamily.interchange copyingCoefficientTheory f.op positiveState.base).hom.app
        (endpoint false false) :=
  totalCoefficientMap_state copyingCoefficientTheory f.op positiveState

/-- The original independently lawful negative endpoints still reject the identity sheaf state. -/
theorem identity_rejected :
    ¬ CopyingTheory.TranslatedPreserves (Interpretation.identity theory)
      (endpoint false true) (endpoint false false)
      (fun _s => SHIGURE.Copying.constantCarrierMap base (id : Bool → Bool)) :=
  identity_domain_fails

/-- No primitive record with the rejected carrier family can enter the total-state constructor. -/
theorem no_identity_primitive_state
    (H : CopyingTheory.PrimitiveModelMap (Interpretation.identity theory)
      (endpoint false true) (endpoint false false)) :
    H.val ≠ (fun _s => SHIGURE.Copying.constantCarrierMap base (id : Bool → Bool)) := by
  intro same
  apply identity_rejected
  exact same ▸ H.property

end CopyingPrimitiveGate

end SHIGURE.ConstrainedChanges.NativeDecoratedTransport
