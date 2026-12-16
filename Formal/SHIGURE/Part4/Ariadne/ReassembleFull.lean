import Formal.SHIGURE.Part4.Ariadne.RecodeData
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.EqToHom

/-! # Strict coordinate maps on full subcategories for Theorem 11.7

## Implementation notes

Restrictions to the allowed objects must still retain all arrows between
them. Use the full subcategory on each side and descend the two exact
functor identities with no choice of representatives.
-/

namespace SHIGURE.Ariadne.Reassemble
open CategoryTheory Recode
variable {A B : Type*} [Category A] [Category B]

/-- The inclusion of the permitted points detects equality of comparisons
in step 4, including the transports between equal endpoints. -/
theorem detect_scoped {M N : Type*} [Category M] [Category N]
    (P : ObjectProperty N) {F G : M ⥤ P.FullSubcategory} (h : F ⋙ P.ι = G ⋙ P.ι) :
    F = G := by
  refine CategoryTheory.Functor.ext (fun a =>
    ObjectProperty.FullSubcategory.ext (CategoryTheory.Functor.congr_obj h a)) ?_
  intro a b f
  apply P.ι.map_injective
  rw [P.ι.map_comp, P.ι.map_comp, eqToHom_map, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom h f

/-- Keep exactly the permitted objects of a strict coordinate system. -/
def full (D : Coding A B) (P : ObjectProperty A) (Q : ObjectProperty B)
    (p : ∀ a, P a → Q (D.put.obj a)) (q : ∀ b, Q b → P (D.get.obj b)) :
    Coding P.FullSubcategory Q.FullSubcategory where
  put := Q.lift (P.ι ⋙ D.put) fun a => p a.obj a.property
  get := P.lift (Q.ι ⋙ D.get) fun b => q b.obj b.property
  put_get := by
    apply detect_scoped
    change P.ι ⋙ (D.put ⋙ D.get) = _
    rw [D.put_get]
    rfl
  get_put := by
    apply detect_scoped
    change Q.ι ⋙ (D.get ⋙ D.put) = _
    rw [D.get_put]
    rfl

end SHIGURE.Ariadne.Reassemble
