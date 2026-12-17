import Formal.SHIGURE.Part4.DeformationsObstructions.ThickConcat

/-! # Cell differentials on modules in Section 12.4 -/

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

/-- Vertex changes, before fixing a subdiagram. -/
abbrev C0 := ∀ i, P.A i

/-- Face values lie in the module at the common target. -/
abbrev C2 := ∀ f : K.F, P.A (K.tgt f)

/-- Three-cell values lie at the common endpoint of both scripts. -/
abbrev C3 := ∀ g : K.G, P.A (K.finish g)

/-- The linear face relations from the affine input. -/
def Aligned : Prop := ∀ f, P.carry (K.left f) = P.carry (K.right f)

/-- The difference of the two endpoint changes transported to the target. -/
def d0 : P.C0 →ₗ[k] P.Values where
  toFun b e := b e.2.1 - P.ρ e (b e.1)
  map_add' b c := by funext e; simp only [Pi.add_apply,map_add,add_sub_add_comm]
  map_smul' a b := by funext e; simp only [Pi.smul_apply,map_smul,smul_sub,RingHom.id_apply]

/-- The transported sum is linear over the original ground ring. -/
def sumMap (p : Path x y) : P.Values →ₗ[k] P.A y where
  toFun b := P.accumulate b p
  map_add' b c := by
    induction p with
    | nil => exact (zero_add _).symm
    | cons p e ih => rw [accumulate,accumulate,accumulate,ih,map_add,Pi.add_apply,add_add_add_comm]
  map_smul' a b := by
    induction p with
    | nil => exact (smul_zero _).symm
    | cons p e ih =>
      rw [accumulate,accumulate,ih,map_smul,Pi.smul_apply,RingHom.id_apply,smul_add]

/-- The first differential uses the same left-minus-right convention as (11.3). -/
def d1 : P.Values →ₗ[k] P.C2 K :=
  LinearMap.pi fun f => P.sumMap (K.left f) - P.sumMap (K.right f)

end Core

end SHIGURE.AffineReduction
