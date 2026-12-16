import Formal.SHIGURE.Part4.Ariadne.AdjustmentFace

/-! # Cancellation over typed rewrite sequences in Lemma 11.3 -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Frame
variable {K : Cells V} {R : Selection p q X} (H : Frame K R)

include H

/-- The signed contribution of a rewrite on a coboundary is the
difference of the two path corrections. -/
theorem weight_d1 (h : R.C1) {a b : Path x y} (e : Step K.toFaces a b) :
    weight R (K := K) (R.d1 K h) e = R.T h a - R.T h b := by
  cases e with
  | positive f l r => exact (H.T_context h f l r).symm
  | negative f l r =>
    rw [weight, ← H.T_context, neg_sub]

/-- Summing the differences cancels every internal path. -/
theorem total_d1 (h : R.C1) {a b : Path x y} (c : Script K.toFaces a b) :
    total R (K := K) (R.d1 K h) c = R.T h a - R.T h b := by
  induction c with
  | nil => exact (sub_self _).symm
  | cons _ _ ih => rw [total, ih, H.weight_d1, sub_add_sub_cancel]

/-- The second complex identity uses only the common start and end
paths of a three-cell, without its equality of actual comparisons. -/
theorem d2_d1 (h : R.C1) : R.d2 K (R.d1 K h) = 0 := by
  funext g
  exact sub_eq_zero.mpr ((H.total_d1 h (K.upper g)).trans (H.total_d1 h (K.lower g)).symm)

end Frame
end SHIGURE.Ariadne
