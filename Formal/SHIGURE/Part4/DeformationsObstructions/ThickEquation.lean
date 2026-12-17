import Formal.SHIGURE.Part4.DeformationsObstructions.ThickMove
import Mathlib.Tactic.Abel

/-! # The correction equation for all face laws in Section 12.4 -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
variable {B R : Type u} [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]
  (π : B →ₐ[k] R)
universe r s
variable (K : Cells.{w,t,r,s} V)

namespace Source
variable {P π K} {c : (P.extend B).C2 K} (S : P.Source π K c)
variable [∀ x, Module.Free k (P.A x)]

/-- Actual affine composition after a change realizes precisely δ plus the differential. -/
theorem change_residual (h : (P.tensor (Kernel π)).Values) (i : K.F) :
    P.residual K B c (S.changeBy h) i =
      insert π (P.A (K.tgt i)) ((S.defect + (P.tensor (Kernel π)).d1 K h) i) := by
  rw [Pi.add_apply,map_add,defect_apply]
  change _ = _ + insert π _ ((P.tensor (Kernel π)).accumulate h (K.left i) -
    (P.tensor (Kernel π)).accumulate h (K.right i))
  rw [map_sub,residual_apply,residual_apply,change_word,change_word]
  abel

/-- Every face law on all inputs is equivalent to the one coefficient equation. -/
theorem repair_iff (e : (P.extend B).Aligned K) (h : (P.tensor (Kernel π)).Values) :
    P.Law K B c (S.changeBy h) ↔ (P.tensor (Kernel π)).d1 K h = -S.defect := by
  rw [P.law_iff K B e,eq_neg_iff_add_eq_zero,add_comm]
  constructor
  · intro a
    funext i
    apply faithful π (P.A (K.tgt i))
    rw [← change_residual,a,Pi.zero_apply,Pi.zero_apply,map_zero]
  · intro a
    funext i
    rw [change_residual,a,Pi.zero_apply,Pi.zero_apply,map_zero]

end Source
end Core

end SHIGURE.AffineReduction
