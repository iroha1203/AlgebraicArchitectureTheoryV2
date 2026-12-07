import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingTotalTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingTotalCellReadout

/-! # The original coefficient units and compositors on total Copying models -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory NativeCopyingTotalCellReadout
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)

/-- Read the actual assembled native unit through the same total unit comparison. -/
theorem coefficientUnit_transport (U : D.ClosedContextFamily) (R : Scheme.{u}ᵒᵖ) :
    isoHomTransport (coefficientUnit D U R) := by
  have native := assembledUnit_transport (D.copyingContextRows U)
    (CopyingTheory.copyingRows.reindex_unitNatural
      (D.restrictedTheoryFunctor U.val U.property).op CopyingTheory.copyingUnitNatural)
    (CopyingTheory.copyingRows.reindex_compNatural
      (D.restrictedTheoryFunctor U.val U.property).op @CopyingTheory.copyingCompNatural)
    R (fun i => strictNativeUnit_transport
      (Copying.copyingCoefficients (DeclarationContext.Selected.theory (U.val i))) R)
  exact isoHomTransport_trans
    (totalModification_transport ((D.copyingContextFamily U).mapId ⟨R⟩) native)
    (totalMapId_transport (D.copyingModels U R).toPseudoFunctor')

/-- Read the actual assembled native compositor through the same total composition comparison. -/
theorem coefficientComposition_transport (U : D.ClosedContextFamily)
    {R S T : Scheme.{u}ᵒᵖ} (b : R ⟶ S) (c : S ⟶ T) :
    isoHomTransport (coefficientComposition D U b c) := by
  have native := assembledComposition_transport (D.copyingContextRows U)
    (CopyingTheory.copyingRows.reindex_unitNatural
      (D.restrictedTheoryFunctor U.val U.property).op CopyingTheory.copyingUnitNatural)
    (CopyingTheory.copyingRows.reindex_compNatural
      (D.restrictedTheoryFunctor U.val U.property).op @CopyingTheory.copyingCompNatural)
    b c (fun i => strictNativeComposition_transport
      (Copying.copyingCoefficients (DeclarationContext.Selected.theory (U.val i))) b c)
  exact isoHomTransport_trans
    (totalMapComp_inv_transport ((D.copyingContextFamily U).map b.toLoc) ((D.copyingContextFamily U).map c.toLoc))
    (totalModification_transport ((D.copyingContextFamily U).mapComp b.toLoc c.toLoc).symm native)

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
