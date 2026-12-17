import Formal.SHIGURE.Part4.DeformationsObstructions.ThickDifferential

/-! # Transport of pure tensors along the actual paths (Section 12.4) -/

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
variable (N : Type*) [AddCommGroup N] [Module k N]

/-- Tensoring a vertex change preserves the endpoint difference. -/
theorem d0_pure (a : P.C0) (m : N) (i : Edge V) :
    (P.tensor N).d0 (fun j => a j ⊗ₜ[k] m) i = P.d0 a i ⊗ₜ[k] m :=
  (TensorProduct.sub_tmul (a i.2.1) (P.ρ i (a i.1)) m).symm

/-- Accumulation transports the same coefficient along each edge. -/
theorem path_pure (a : P.Values) (m : N) (p : Path x y) :
    (P.tensor N).accumulate (fun j => a j ⊗ₜ[k] m) p = P.accumulate a p ⊗ₜ[k] m := by
  induction p with
  | nil => rw [accumulate,accumulate,zero_tmul]
  | @cons y z p b ih =>
    rw [accumulate,ih,accumulate,add_tmul]
    rfl

/-- Taking the difference of the two path sums preserves the same coefficient. -/
theorem d1_pure (a : P.Values) (m : N) (i : K.F) :
    (P.tensor N).d1 K (fun j => a j ⊗ₜ[k] m) i = P.d1 K a i ⊗ₜ[k] m := by
  change (P.tensor N).accumulate _ (K.left i) - (P.tensor N).accumulate _ (K.right i) =
    (P.accumulate a (K.left i) - P.accumulate a (K.right i)) ⊗ₜ[k] m
  rw [P.path_pure,P.path_pure,sub_tmul]

end Core

end SHIGURE.AffineReduction
