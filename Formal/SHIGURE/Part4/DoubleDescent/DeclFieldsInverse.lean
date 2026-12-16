import Formal.SHIGURE.Part4.DoubleDescent.DeclFieldsFull
import Formal.SHIGURE.Part4.DoubleDescent.InclusionIso

/-! # Local inverses of primitive structure maps along declaration covers -/

noncomputable section
namespace SHIGURE.DeclFields
open CategoryTheory DeclarationContext
universe u v w t
variable {P : PrimitivePresentation.{u}} {C : Type v} [Category.{w} C]
variable (R : Rules.{u,v,w,t} P C) {U : DeclarationContext P} (K : DeclarationCover U)
  {A B : Model R U}

/-- Invertibility of a structure map is detected on all its restrictions. -/
theorem isIso_iff (m : A ⟶ B) :
    IsIso m ↔ ∀ i, IsIso ((res R (K.subset i)).map m) := by
  refine ⟨fun h i => (res R (K.subset i)).map_isIso m, fun h => ?_⟩
  haveI : IsIso ((comparison R K).map m) :=
    (Inclusion.Data.isIso_iff_isIso_app ((comparison R K).map m)).mpr h
  exact (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (comparison R K)).isIso_of_isIso_map m

/-- The inverse lifted through the comparison recovers the given local inverses. -/
theorem inverse_app (m : (comparison R K).obj A ⟶ (comparison R K).obj B)
    (h : ∀ i, IsIso (m.app i)) (i : K.Index) :
    letI := (Inclusion.Data.isIso_iff_isIso_app m).mpr h
    letI := h i
    (res R (K.subset i)).map ((comparison R K).preimage (inv m)) = inv (m.app i) := by
  letI := (Inclusion.Data.isIso_iff_isIso_app m).mpr h
  letI := h i
  let p := Inclusion.Data.project (F := presheaf R) (U := K.piece) i
  exact (congrArg p.map ((comparison R K).map_preimage (inv m))).trans (p.map_inv m)

end SHIGURE.DeclFields
