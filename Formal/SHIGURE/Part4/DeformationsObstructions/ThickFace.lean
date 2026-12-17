import Formal.SHIGURE.Part4.DeformationsObstructions.ThickDifferential

/-! # The actual affine law on the two paths in a face

## Implementation notes

We impose the law on all inputs so that origin evaluation requires a proof
of sufficiency. Comparing only translations would lose the linear constraint.
Adding the comparison at the target of the left path gives the sign of δ
in the repair equation of Section 12.4.
-/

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

/-- The comparison translation postcomposes the left path at its target. -/
def Law (c : (P.extend T).C2 K) (f : P.Family T) : Prop :=
  ∀ i (a : T ⊗[k] P.A (K.src i)),
    (c i : T ⊗[k] P.A (K.tgt i)) + P.word T f (K.left i) a = P.word T f (K.right i) a

/-- Read the actual discrepancy on each face at its source origin. -/
def residual (c : (P.extend T).C2 K) (f : P.Family T) : (P.extend T).C2 K :=
  fun i => (c i : T ⊗[k] P.A (K.tgt i)) + P.word T f (K.left i) 0 - P.word T f (K.right i) 0

/-- Evaluate the Section 12.4 residual on a single face before reduction
or a change of reference family. -/
theorem residual_apply (c : (P.extend T).C2 K) (f : P.Family T) (i : K.F) :
    P.residual K T c f i =
      (c i : T ⊗[k] P.A (K.tgt i)) + P.word T f (K.left i) 0 - P.word T f (K.right i) 0 :=
  rfl

/-- The primitive equations for the chart in Section 12.4. -/
theorem residual_eq (c : (P.extend T).C2 K) (f : P.Family T) :
    P.residual K T c f = c + (P.extend T).d1 K (P.values T f) := by
  funext i
  rw [residual,word_zero,word_zero,add_sub_assoc]
  rfl

/-- The linear face relations ensure that testing the origin suffices. -/
theorem law_iff (e : (P.extend T).Aligned K) (c : (P.extend T).C2 K) (f : P.Family T) :
    P.Law K T c f ↔ P.residual K T c f = 0 := by
  constructor
  · intro h
    exact funext fun i => sub_eq_zero.mpr (h i 0)
  · intro h i a
    have q : (c i : T ⊗[k] P.A (K.tgt i)) + P.word T f (K.left i) 0 =
        P.word T f (K.right i) 0 := sub_eq_zero.mp (congrFun h i)
    rw [word_apply,word_apply,e i,add_left_comm]
    rw [word_zero,word_zero] at q
    rw [q]

end Core

end SHIGURE.AffineReduction
