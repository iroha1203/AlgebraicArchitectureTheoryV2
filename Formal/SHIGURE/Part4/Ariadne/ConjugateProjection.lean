import Formal.SHIGURE.Part4.Ariadne.ConjugateVertical

/-! # Compatibility with both levels of the tower in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Conjugate
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {X Y : E}

/-- Projecting a conjugated lift uses the image of the same object
isomorphism to conjugate the core reselection. -/
theorem project (p : E ⥤ B) (q : B ⥤ D) (e : X ≅ Y) (a : Vertical (p ⋙ q) X) :
    projection p q Y (vertical (p ⋙ q) e a) =
      vertical q (p.mapIso e) (projection p q X a) := by
  apply arrow_injective
  rw [projection_arrow, arrow_vertical, arrow_vertical, projection_arrow,
    p.map_comp, p.map_comp]
  rfl

/-- Conjugation commutes with the inclusion used in (11.1). -/
theorem include_kernel (p : E ⥤ B) (q : B ⥤ D) (e : X ≅ Y) (a : Vertical p X) :
    inclusion p q Y (vertical p e a) = vertical (p ⋙ q) e (inclusion p q X a) := by
  apply arrow_injective
  rw [inclusion_arrow, arrow_vertical, arrow_vertical, inclusion_arrow]

/-- The full kernel of the projection in the tower is transported
by the vertical group isomorphism at the first level. -/
def projectionKernel (p : E ⥤ B) (q : B ⥤ D) (e : X ≅ Y) :
    (projection p q X).ker ≃* (projection p q Y).ker :=
  (verticalEquivKer p q X).symm.trans ((vertical p e).trans (verticalEquivKer p q Y))

/-- On actual automorphisms the kernel comparison is conjugation. -/
theorem projectionKernel_val (p : E ⥤ B) (q : B ⥤ D) (e : X ≅ Y)
    (a : (projection p q X).ker) :
    (projectionKernel p q e a).val = vertical (p ⋙ q) e a.val := by
  obtain ⟨b, rfl⟩ := (verticalEquivKer p q X).surjective a
  rw [projectionKernel, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.trans_apply,
    verticalEquivKer_apply_val, verticalEquivKer_apply_val, include_kernel]

end SHIGURE.Ariadne.Conjugate
