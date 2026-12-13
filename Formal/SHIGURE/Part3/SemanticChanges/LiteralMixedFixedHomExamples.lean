import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedHomConstruction
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedComparisonModelExamples

/-! # The original noninjective projection as an actual FixedHom

Theorem 7.6 includes the existing proper-domain partial-quantity example and
its independently supplied target observation. Its raw first projection
becomes an arrow into the original quotient pullback, retaining every value
and the noninjectivity that rules out an isomorphism-only construction.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedFixedHomExamples

open CategoryTheory LiteralMixed LiteralMixedLawExamples

/-- Theorem 7.6 fixed Hom fixture. Use the prescribed Bool data at both ends to test the projection
with a proper partial domain. -/
private abbrev D := NameOnlyBasicExamples.fixedData
/-- The independent source model with proper partial domain. -/
private abbrev A := LiteralMixedPartialExamples.source
/-- The independent target with full domain and original observation. -/
private abbrev B := LiteralMixedPartialExamples.target true false id

/-- An actual original FixedHom generated from the independent raw first projection and its proved primitive conditions. -/
def projectionHom : FixedModel.Hom A ((ClosedFixedTheory.pullback D arrow).obj B) :=
  toFixedHom arrow D A B (LiteralMixedPartialExamples.rawH true false id)
    LiteralMixedComparisonModelExamples.canonical_preserves

/-- Every original quotient-valued arrow component reads the original first projection. -/
theorem projection_readout (x : Bool × Bool) :
    cast (ClosedFixedTheory.pullbackObj_carrier D arrow B LiteralMixedPartialExamples.stateSort.val)
      (projectionHom.modelHom.hom.onSort LiteralMixedPartialExamples.stateSort.val x) = x.1 :=
  toFixedHom_variable arrow D A B (LiteralMixedPartialExamples.rawH true false id)
    LiteralMixedComparisonModelExamples.canonical_preserves LiteralMixedPartialExamples.stateSort x

/-- This actual FixedHom is noninjective on its original source carrier, so the construction retains noninvertible changes. -/
theorem projection_not_injective :
    ¬ Function.Injective (projectionHom.modelHom.hom.onSort LiteralMixedPartialExamples.stateSort.val) := by
  intro injective
  have values :
      projectionHom.modelHom.hom.onSort LiteralMixedPartialExamples.stateSort.val (false, false) =
        projectionHom.modelHom.hom.onSort LiteralMixedPartialExamples.stateSort.val (false, true) := by
    apply (Equiv.cast (ClosedFixedTheory.pullbackObj_carrier D arrow B LiteralMixedPartialExamples.stateSort.val)).injective
    simp only [Equiv.cast_apply]
    rw [projection_readout, projection_readout]
  exact Bool.noConfusion (congrArg Prod.snd (injective values))

/-- The original actual FixedHom is not an isomorphism, as witnessed by its original noninjective carrier component. -/
theorem projection_not_isIso : ¬ IsIso projectionHom := by
  intro iso
  letI : IsIso projectionHom := iso
  let e := asIso projectionHom
  apply projection_not_injective
  have left : Function.LeftInverse
      ((FixedModel.Hom.modelHom e.inv).hom.onSort LiteralMixedPartialExamples.stateSort.val)
      (projectionHom.modelHom.hom.onSort LiteralMixedPartialExamples.stateSort.val) := by
    intro x
    have point := congrArg
      (fun t : FixedModel.Hom A A => t.modelHom.hom.onSort LiteralMixedPartialExamples.stateSort.val x)
      e.hom_inv_id
    simpa only [FixedModel.Hom.modelHom_comp, Model.comp_apply,
      FixedModel.Hom.modelHom_id, Model.id_apply] using point
  exact left.injective

end SHIGURE.SemanticChanges.LiteralMixedFixedHomExamples
