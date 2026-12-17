import Formal.SHIGURE.Part4.DeformationsObstructions.ThickPaste

/-! # The actual three-cell condition and the second differential (Section 12.4) -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver
variable {k : Type u} [CommRing k] {V : Type w} [Quiver.{t} V]
namespace Core
variable (P : Core.{u,v,w,t} k V) {x y z : V}
universe r s
variable (K : Cells.{w,t,r,s} V)
variable (T : Type u) [CommRing T] [Algebra k T]

/-- For the three-cells of Setting 11.1 in Section 12.4, the lifted comparisons agree as affine maps exactly when their values are closed. -/
theorem coherent_iff (f : P.Family T) (c : (P.extend T).C2 K) :
    P.Coherent K T f c ↔ (P.extend T).d2 K c = 0 := by
  constructor
  · intro h
    funext i
    have e := congrArg (fun g : (T ⊗[k] P.A (K.finish i)) ≃ᵃ[T] (T ⊗[k] P.A (K.finish i)) =>
      g 0) (h i)
    dsimp only at e
    rw [paste_apply,paste_apply,add_zero,add_zero] at e
    exact sub_eq_zero.mpr e
  · intro e i
    apply AffineEquiv.ext
    intro z
    have h : (P.extend T).replay K (K.upper i) c -
        (P.extend T).replay K (K.lower i) c = 0 := congrFun e i
    rw [paste_apply,paste_apply,sub_eq_zero.mp h]

end Core

end SHIGURE.AffineReduction
