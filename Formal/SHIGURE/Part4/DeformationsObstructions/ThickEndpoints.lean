import Formal.SHIGURE.Part4.DeformationsObstructions.ThickDifferential

/-! # Cancellation at intermediate vertices in Section 12.4 -/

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

/-- The intermediate vertex terms cancel even on a path with repeated edges. -/
theorem endpoints (b : P.C0) (p : Path x y) :
    P.accumulate (P.d0 b) p = b y - P.carry p (b x) := by
  induction p with
  | nil => exact (sub_self _).symm
  | @cons y z p e ih =>
    change P.ρ ⟨y,z,e⟩ (P.accumulate (P.d0 b) p) +
      (b z - P.ρ ⟨y,z,e⟩ (b y)) = b z - P.ρ ⟨y,z,e⟩ (P.carry p (b x))
    rw [ih,map_sub,add_comm,sub_add_sub_cancel]

/-- The first two maps compose to zero by the linear face relations. -/
theorem d1_d0 (h : P.Aligned K) (b : P.C0) : P.d1 K (P.d0 b) = 0 := by
  funext f
  change P.accumulate (P.d0 b) (K.left f) - P.accumulate (P.d0 b) (K.right f) = 0
  rw [endpoints,endpoints,h f,sub_self]

end Core

end SHIGURE.AffineReduction
