import Formal.SHIGURE.Part4.DeformationsObstructions.ThickScript

/-! # Cancellation along the comparison scripts of Section 12.4

We apply the argument of Lemma 11.3 to the vertex modules. Linear
agreement on each face lets the terms from the common prefix cancel.
The suffix transports the remaining difference to the final vertex.
-/

namespace SHIGURE.AffineReduction.Core
open Ariadne Quiver
universe u v w t r s
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
  (P : Core.{u,v,w,t} k V) (K : Cells.{w,t,r,s} V) {x y : V}

/-- Under the linear face relations of Section 12.4, `accumulate`
on the two sides in context recovers the transported value of `d1`. -/
theorem accumulate_context (h : P.Aligned K) (a : P.Values) (f : K.F)
    (l : Path x (K.src f)) (r : Path (K.tgt f) y) :
    P.accumulate a ((l.comp (K.left f)).comp r) -
      P.accumulate a ((l.comp (K.right f)).comp r) = P.carry r (P.d1 K a f) := by
  change _ = P.carry r (P.accumulate a (K.left f) - P.accumulate a (K.right f))
  simp only [P.accumulate_comp, h f, add_sub_add_right_eq_sub, ← map_sub,
    add_sub_add_left_eq_sub]

variable {p q : Path x y}

/-- With linear agreement, the sign in `weight` from Construction 11.2
orders the two path sums by the direction of the rewrite. -/
theorem weight_d1 (h : P.Aligned K) (a : P.Values) (e : Step K.toFaces p q) :
    P.weight K e (P.d1 K a) = P.accumulate a p - P.accumulate a q := by
  cases e with
  | positive f l r => exact (P.accumulate_context K h a f l r).symm
  | negative f l r =>
    change -(P.carry r (P.d1 K a f)) = _
    rw [← P.accumulate_context K h a f l r, neg_sub]

/-- In Lemma 11.3, linear agreement makes intermediate paths cancel
in `replay`, which adds the last rewrite on the left. -/
theorem replay_d1 (h : P.Aligned K) (a : P.Values) (l : Script K.toFaces p q) :
    P.replay K l (P.d1 K a) = P.accumulate a p - P.accumulate a q := by
  induction l with
  | nil => exact (sub_self _).symm
  | cons l e ih =>
    change P.weight K e (P.d1 K a) + P.replay K l (P.d1 K a) = _
    rw [P.weight_d1 K h a e, ih, add_comm, sub_add_sub_cancel]

/-- Lemma 11.3 for the linear cores of Section 12.4. The face relations
and the common initial and final paths of each three-cell suffice. -/
theorem d2_d1 (h : P.Aligned K) (a : P.Values) : P.d2 K (P.d1 K a) = 0 := by
  funext g
  exact sub_eq_zero.mpr
    ((P.replay_d1 K h a (K.upper g)).trans (P.replay_d1 K h a (K.lower g)).symm)

end SHIGURE.AffineReduction.Core
