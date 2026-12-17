import Formal.SHIGURE.Part4.DeformationsObstructions.ChartChange
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartWrite

/-! # Linear equations of the fixed chart in Section 12.4 -/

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

/-- A linear path identity can be tested on vectors coming from the
original vertex, even if the scalar extension is not faithful. -/
theorem aligned_iff :
    (P.extend T).Aligned K ↔ ∀ i (a : P.A (K.src i)),
      (P.extend T).carry (K.left i) (1 ⊗ₜ[k] a) =
        (P.extend T).carry (K.right i) (1 ⊗ₜ[k] a) := by
  constructor
  · intro h i a
    rw [h i]
  · intro h i
    apply LinearEquiv.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul t a =>
      have e : t ⊗ₜ[k] a = t • ((1 : T) ⊗ₜ[k] a) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [e,map_smul,map_smul,h i]

variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]

/-- One coordinate of a discrepancy of linear parts. -/
def linearEntry (i : K.F) (a : P.A (K.src i))
    (j : Fin (Module.finrank k (P.A (K.tgt i)))) : T :=
  Chart.read k (P.A (K.tgt i)) T
    ((P.extend T).carry (K.left i) (1 ⊗ₜ[k] a) -
      (P.extend T).carry (K.right i) (1 ⊗ₜ[k] a)) j

/-- Impose the linear relations exactly at the test algebra. -/
theorem linear_iff :
    (P.extend T).Aligned K ↔ ∀ i a j, P.linearEntry K T i a j = 0 := by
  rw [aligned_iff]
  exact forall_congr' fun i => forall_congr' fun a =>
    sub_eq_zero.symm.trans (Chart.read_zero_iff k (P.A (K.tgt i)) _).symm

end Core

end SHIGURE.AffineReduction
