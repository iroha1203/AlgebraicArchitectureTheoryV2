import Formal.SHIGURE.Part4.DoubleDescent.InclusionRead
import Formal.SHIGURE.Part1.ContextExamples

/-! # A noninvertible arrow on both patches of the Chapter 3 example -/

noncomputable section
namespace SHIGURE.Inclusion.Example
open CategoryTheory DeclarationContext Chapter3.OmittedLaw

/-- The two unary symbols cover the primitive context. -/
abbrev restrictGlobal := comparison (modelPresheaf presentation)
  (U := primitiveCover.piece) (X := withoutLaw) primitiveCover.subset

/-- The collapse passes every overlap test, yet is not invertible. -/
theorem contrast :
    IsIso (restrictGlobal.map (𝟙 primitiveModel)) ∧ ¬ IsIso (restrictGlobal.map collapse) := by
  refine ⟨by rw [Functor.map_id]; infer_instance, fun h => ?_⟩
  have e : collapse ≫ collapse = collapse := by
    apply Models.hom_ext
    intro s hs x
    rfl
  have he : restrictGlobal.map collapse = 𝟙 _ := by
    apply (cancel_mono (restrictGlobal.map collapse)).mp
    rw [Category.id_comp, ← Functor.map_comp, e]
  apply collapse_ne_id
  apply arrow_eq_from_piece false
  rw [Functor.map_id]
  exact congrArg (fun f => (Data.project (F := modelPresheaf presentation)
    (U := primitiveCover.piece) false).map f) he

end SHIGURE.Inclusion.Example
