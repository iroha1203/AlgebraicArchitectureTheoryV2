import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBasedFiber

/-! # Theorem 12.2 with the actual fixed base of Section 12.4 -/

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
variable (L : Layout K)
open Constants
namespace Source
variable {P π K} {a : (P.extend B).C2 K} (src : P.Source π K a)
  [Finite (Edge V)] [Finite K.F] [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]

/-- Apply Theorem 12.2 with the specified constants and the original
square-zero extension, retaining the complete family of lifts. -/
theorem fixed_zero_iff (v : (src.constants L).Valid) (hp : Function.Surjective π)
    (h : RingHom.ker π ^ 2 = ⊥) :
    let x := (src.constants L).point v
    letI := x.toRingHom.toAlgebra
    letI := (π.comp x).toRingHom.toAlgebra
    let f := Chart.based π x
    FamilyLift.obstruction f ((universal P K L).represent R (universal_valid P K L))
      (Comparison.original f src (src.fixed_value L v)) hp = 0 ↔
        Nonempty (src.Actual L Set.univ) := by
  let x := (src.constants L).point v
  letI := x.toRingHom.toAlgebra
  letI := (π.comp x).toRingHom.toAlgebra
  exact Comparison.zero_iff (Chart.based π x) src (src.fixed_value L v)
    (universal_valid P K L) hp h

end Source
end Core

end SHIGURE.AffineReduction
