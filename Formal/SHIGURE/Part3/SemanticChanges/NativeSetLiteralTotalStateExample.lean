import Formal.SHIGURE.Part3.SemanticChanges.NativeSetLiteralTotalStates
import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryEmptyExamples

/-! # An actual state map that fails the Set fixed-carrier condition -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetLiteralTotalStateExample

open CategoryTheory ClosedFixedTheoryEmptyExamples NativeSetTotalConsumers

/-- The original Boolean model, with its single sort fixed by the declaration. -/
private def fixedBool : emptyCarrierTheory.fixedModels boolStructure :=
  ⟨boolModel, SignatureNames.restrict_identity boolStructure⟩

/-- Over the literal identity theory, the target forgets to the original Boolean model. -/
private theorem pulledBool :
    ((ClosedFixedTheory.pullback boolStructure (𝟙 emptyCarrierTheory)).obj fixedBool).model = boolModel := by
  rw [ClosedFixedTheory.pullback_obj_model, ClosedFixedTheory.Hom.theoryHom_id,
    Theory.modelPullback_id]
  rfl

/-- The original Boolean collapse is an actual state morphism over the prescribed theory identity. -/
def collapseTotal :
    TotalModel.ofModel emptyCarrierTheory.theory fixedBool.model ⟶
      TotalModel.ofModel emptyCarrierTheory.theory fixedBool.model :=
  TotalModel.homMk (ClosedFixedTheory.Hom.theoryHom (𝟙 emptyCarrierTheory))
    (boolConstant ≫ eqToHom pulledBool.symm)

/-- The actual state morphism collapses two distinct original values and so cannot fix the shared carrier. -/
theorem collapseTotal_not_fixed :
    ¬ IsLiteralFixedState (𝟙 emptyCarrierTheory) boolStructure fixedBool fixedBool collapseTotal := by
  rintro ⟨over, fixed⟩
  let read := literalTotalStateAt (𝟙 emptyCarrierTheory) boolStructure fixedBool fixedBool collapseTotal over
  have same : read.hom.onSort () true = read.hom.onSort () false := by
    change ((boolConstant ≫ eqToHom pulledBool.symm) ≫ eqToHom _).hom.onSort () true =
      ((boolConstant ≫ eqToHom pulledBool.symm) ≫ eqToHom _).hom.onSort () false
    rfl
  have impossible := (fixed () true).symm.trans (same.trans (fixed () false))
  have cast_cancel {X Y : Type} (equalTypes : X = Y) {x y : X}
      (equalValues : cast equalTypes x = cast equalTypes y) : x = y := by
    cases equalTypes
    exact equalValues
  exact Bool.noConfusion (cast_cancel _ impossible)

end SHIGURE.SemanticChanges.NativeSetLiteralTotalStateExample
