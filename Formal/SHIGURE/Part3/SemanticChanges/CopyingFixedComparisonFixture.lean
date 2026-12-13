import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedStateIsoEquivalence
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonExamples
import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedPrimitiveMapsExamples

/-! # The existing copying change with two different endpoint comparisons -/

noncomputable section

namespace SHIGURE.SemanticChanges.CopyingFixedComparisonFixture

open AlgebraicGeometry CategoryTheory CopyingTheory
open PrimitiveComparisonExamples CopyingPrimitiveExamples
open CopyingTheory.FixedExamples

/-- Invert the value while preserving the variable state and its relation and domain. -/
private def valueFlipHom (r d : Bool) : model r d ⟶ model r d :=
  ObjectProperty.homMk {
    onSort := fun s : Bool => match s with
      | false => id
      | true => Bool.not
    total_comm _ _ := rfl
    relation_mem _ _ h := h
    partial_mem _ _ h := h
    partial_comm _ _ := rfl
    quantity_comm _ _ := rfl }

/-- The same value flip is its actual inverse on every original endpoint. -/
def valueFlip (r d : Bool) : model r d ≅ model r d where
  hom := valueFlipHom r d
  inv := valueFlipHom r d
  hom_inv_id := by
    apply Model.hom_ext
    intro s x
    cases s <;> cases x <;> rfl
  inv_hom_id := by
    apply Model.hom_ext
    intro s x
    cases s <;> cases x <;> rfl

/-- Cancel the value flip in the original simultaneous Boolean swap. -/
def stateFlip : model true true ≅ model true true :=
  PrimitiveGroupoidExamples.swap ≪≫ valueFlip true true

/-- The original noninjective state collapse prior to its identity-pullback transport. -/
def originalMap : model true true ⟶ model false false :=
  ObjectProperty.homMk nativeCollapse

/-- The state-only flip commutes with the existing noninjective change. -/
theorem stateFlip_commutes : stateFlip.hom ≫ originalMap = originalMap := by
  apply Model.hom_ext
  intro s x
  cases s <;> cases x <;> rfl

/-- The same original change admits the simultaneous swap as a comparison
when its target comparison also flips the shared value. -/
theorem valueFlip_commutes :
    PrimitiveGroupoidExamples.swap.hom ≫ originalMap = originalMap ≫ (valueFlip false false).hom := by
  apply Model.hom_ext
  intro s x
  cases s <;> cases x <;> rfl

/-- The state-only flip is realized on the existing fixed copying source. -/
def copiedStateFlip : fixedSource.model ≅ fixedSource.model :=
  (Copying.constantCopyingModelFunctor theory ℤ).mapIso stateFlip

/-- On the prescribed native shared value sheaf, the state-only flip is identity. -/
theorem copiedStateFlip_fixes : FixedCopyingModel.FixesCarriers fixedSource fixedSource copiedStateFlip.hom := by
  intro s
  cases s
  change Copying.constantCarrierMap base (fun x : Bool => Bool.not (Bool.not x)) = eqToHom _
  have h : (fun x : Bool => Bool.not (Bool.not x)) = id := funext fun x => by cases x <;> rfl
  rw [h]; rfl

/-- The original copying source comparison lifts to its native fixed category. -/
def fixedStateFlip : fixedSource ≅ fixedSource :=
  (FixedCopyingModel.fixedIsoEquiv fixedSource fixedSource).symm
    ⟨copiedStateFlip, copiedStateFlip_fixes⟩

/-- The fixed-state readback restores the entire original native isomorphism. -/
theorem fixedStateFlip_whole :
    (FixedCopyingModel.forget (S := theory) (X := base)
      (names := valueNames) (data := valueData)).mapIso
        (X := fixedSource) (Y := fixedSource) fixedStateFlip = copiedStateFlip :=
  congrArg Subtype.val ((FixedCopyingModel.fixedIsoEquiv fixedSource fixedSource).apply_symm_apply
    ⟨copiedStateFlip, copiedStateFlip_fixes⟩)

end SHIGURE.SemanticChanges.CopyingFixedComparisonFixture
