import Formal.SHIGURE.Part4.Ariadne.CyclePullData

/-! # The comparison square in coordinates in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory Limits
variable (T : A ≃ₗ[F] A) (a b : Ordinary T)

/-- Both components of a morphism must shift the seam by the indicated pair. -/
abbrev Compatible := {p : A × A //
  (p.1,p.1) + seam T b = seam T a + (T p.2,p.2)}

/-- Restricting the components recovers the original commutative square. -/
theorem square_iff (g : a.fst ⟶ b.fst) (h : a.snd ⟶ b.snd) :
    (leg T ∅ false).map g ≫ b.iso.hom = a.iso.hom ≫ (leg T ∅ true).map h ↔
    let u := sideHom T ∅ false a.fst b.fst g
    let v := sideHom T ∅ true a.snd b.snd h
    (u,u) + seam T b = seam T a + (T v,v) := by
  rw [← (seamHom T _ _).injective.eq_iff, seam_comp, seam_comp, empty_leg, empty_leg]
  rfl

/-- The full pair of labels is retained, including the stabilizer at each seam. -/
def comparisons : (a ⟶ b) ≃ Compatible T a b where
  toFun g := ⟨(sideHom T ∅ false _ _ g.fst, sideHom T ∅ true _ _ g.snd),
    (square_iff T a b g.fst g.snd).mp g.w⟩
  invFun p := ⟨(sideHom T ∅ false _ _).symm p.val.1,
    (sideHom T ∅ true _ _).symm p.val.2, by
      rw [square_iff]
      dsimp only
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact p.property⟩
  left_inv _ := CategoricalPullback.hom_ext (Equiv.symm_apply_apply _ _) (Equiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _))

end SHIGURE.Ariadne.RoundTrip
