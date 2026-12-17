import Formal.SHIGURE.Part4.DeformationsObstructions.ChartShiftedExt

/-! # The two existence criteria over the prescribed fixed coefficient ring -/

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


/-- Both specified classes vanish exactly for a lift of the same original
operations with all prescribed comparisons and fixed edges. -/
theorem fixed_detected (hp : Function.Surjective π) (sq : RingHom.ker π ^ 2 = ⊥)
    (r : src.Respects L) (e : (P.extend B).Aligned K) (h : P.Coherent K B src.family a) :
    let v := src.constants_valid L r e h
    let x := (src.constants L).point v
    letI := x.toRingHom.toAlgebra
    letI := (π.comp x).toRingHom.toAlgebra
    let f := Chart.based π x
    let c := universal P K L
    let w := universal_valid P K L
    (FamilyLift.obstruction f (c.represent R w)
        (Comparison.original f src (src.fixed_value L v)) hp = 0 ↔
      src.classD L Set.univ r e h = 0) ∧
    (src.classD L Set.univ r e h = 0 ↔ Nonempty (src.Actual L Set.univ)) := by
  have z := src.classD_zero L Set.univ r e h
  exact ⟨(src.fixed_zero_iff L (src.constants_valid L r e h) hp sq).trans z.symm,z⟩

end Source
end Core

end SHIGURE.AffineReduction
