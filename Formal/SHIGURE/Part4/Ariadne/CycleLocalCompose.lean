import Formal.SHIGURE.Part4.Ariadne.CycleLocalArrows

/-! # Translation parameters and the local group law of Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory
variable (T : A ≃ₗ[F] A) (S : Set design.Candidate) (i : Bool)

/-- The parameter adds under composition of actual local comparisons. -/
theorem side_comp {a b c : Side T S i} (g : a ⟶ b) (h : b ⟶ c) :
    sideHom T S i a c (g ≫ h) = sideHom T S i a b g + sideHom T S i b c h := by
  change ((kernel F A).symm ((g.hom ≫ h.hom).app ⟨.t,trivial⟩)).toAdd = _
  rw [LocalReident.comp_app, map_mul]
  exact add_comm (sideHom T S i b c h) (sideHom T S i a b g)

/-- Identity comparisons carry the zero label. -/
theorem side_id (a : Side T S i) : sideHom T S i a a (𝟙 a) = 0 := by
  have h := side_comp T S i (𝟙 a) (𝟙 a)
  rw [Category.id_comp] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

end SHIGURE.Ariadne.RoundTrip
