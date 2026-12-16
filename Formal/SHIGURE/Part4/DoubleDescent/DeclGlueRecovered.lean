import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueExample
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueRestricted
import Formal.SHIGURE.Part4.DoubleDescent.DeclGlueMaps

/-! # The two unary equations on the recovered sheaf -/

noncomputable section
namespace SHIGURE.DeclFields.Example
open CategoryTheory AlgebraicGeometry Copying Chapter3.OmittedLaw

variable (S : Scheme.{0})

/-- The supported equality survives conjugation, and so does its failure. -/
theorem glued_contrast [Nonempty S] :
    accepts (fixes S) withoutLaw (global (rules S) primitiveCover
      ((comparison (rules S) primitiveCover).obj (two S (𝟙 _))) (conjugation S)) ∧
    ¬ accepts (fixes S) withoutLaw (global (rules S) primitiveCover
      ((comparison (rules S) primitiveCover).obj (two S (collapse S))) (conjugation S)) :=
  ⟨(global_iff (fixes S) primitiveCover (conjugation S) _ (together S)).mpr (local_contrast S).1,
    fun h => (local_contrast S).2
      ((global_iff (fixes S) primitiveCover (conjugation S) _ (together S)).mp h)⟩

/-- The same local endomorphisms give a noninvertible map on the chosen carriers. -/
theorem glued_not_isIso [Nonempty S] :
    ¬ IsIso (globalMap primitiveCover (conjugation S) (restricted S)) := by
  intro h
  exact not_isIso S ((Inclusion.Data.isIso_iff_isIso_app (restricted S)).mpr
    ((globalMap_isIso_iff (K := primitiveCover) (conjugation S) (restricted S)).mp h))

end SHIGURE.DeclFields.Example
