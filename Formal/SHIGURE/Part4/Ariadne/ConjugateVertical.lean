import Formal.SHIGURE.Part4.Ariadne.StrongLiftKernel

/-! # Conjugation in the vertical subgroups of Theorem 11.9

## Implementation notes

Restrict the automorphism group equivalence of mathlib. The
conjugating isomorphism need not itself be vertical. Its two
images cancel after projection of a vertical automorphism.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conjugate
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {X Y : E}

/-- Verticality is preserved by conjugation along an actual
isomorphism of the objects in the tower. -/
theorem mem (e : X ≅ Y) (a : Vertical p X) :
    Aut.autMulEquivOfIso e a.val ∈ Vertical p Y := by
  apply MonoidHom.mem_ker.mpr
  apply Aut.ext
  change p.map (e.inv ≫ arrow a ≫ e.hom) = 𝟙 _
  rw [p.map_comp, p.map_comp, map_arrow, Category.id_comp, ← p.map_comp,
    e.inv_hom_id, p.map_id]

/-- Theorem 11.9. Conjugation and its inverse restrict to the
vertical subgroups at either level. -/
def vertical (p : E ⥤ B) (e : X ≅ Y) : Vertical p X ≃* Vertical p Y where
  toFun a := ⟨Aut.autMulEquivOfIso e a.val, mem e a⟩
  invFun a := ⟨(Aut.autMulEquivOfIso e).symm a.val, mem e.symm a⟩
  left_inv a := Subtype.ext ((Aut.autMulEquivOfIso e).symm_apply_apply a.val)
  right_inv a := Subtype.ext ((Aut.autMulEquivOfIso e).apply_symm_apply a.val)
  map_mul' a b := Subtype.ext (map_mul (Aut.autMulEquivOfIso e) a.val b.val)

/-- Read conjugation on the arrow underlying the automorphism. -/
theorem arrow_vertical (e : X ≅ Y) (a : Vertical p X) :
    arrow (vertical p e a) = e.inv ≫ arrow a ≫ e.hom := rfl

/-- The square on the target automorphism commutes. -/
theorem square (e : X ≅ Y) (a : Vertical p X) :
    e.hom ≫ arrow (vertical p e a) = arrow a ≫ e.hom := by
  rw [arrow_vertical, Iso.hom_inv_id_assoc]

end SHIGURE.Ariadne.Conjugate
