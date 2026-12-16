import Formal.SHIGURE.Part4.Ariadne.PastingDifferential

/-! # Actual three-cell coherence and the cocycle identity in Lemma 11.3 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Frame
variable {K : Cells V} {R : Selection p q X} (H : Frame K R)

/-- For parallel scripts the comparison is determined exactly by the
sum of the defects. Cancel at the final path in one direction and at
the initial path in the other. -/
theorem paste_eq_iff {a b : Path x y} (c c' : Script K.toFaces a b) :
    H.paste c = H.paste c' ↔ sum R c H.delta = sum R c' H.delta := by
  constructor
  · intro h
    apply R.cancel_act (R.first b)
    exact (H.paste_spec c).symm.trans (by rw [h, H.paste_spec]; rfl)
  · intro h
    apply Strong.cancel_vertical (R.strong_path a)
    rw [H.paste_spec, H.paste_spec]
    exact congrArg (fun t => R.path b ≫ R.act t) h

/-- The actual coherence condition is equivalent to closure of the
particular defect, and does not require that the defect vanish. -/
theorem coherent_iff : H.Coherent ↔ R.d2 K H.delta = 0 := by
  constructor
  · intro h
    funext g
    exact sub_eq_zero.mpr ((H.paste_eq_iff _ _).mp (h g))
  · intro h g
    exact (H.paste_eq_iff _ _).mpr (sub_eq_zero.mp (congrFun h g))

/-- Lemma 11.3 from the three-cell equalities of Setting 11.1. -/
theorem closed (h : H.Coherent) : R.d2 K H.delta = 0 := H.coherent_iff.mp h

end Frame
end SHIGURE.Ariadne
