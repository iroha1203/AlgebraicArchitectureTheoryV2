import Formal.SHIGURE.Part4.DeformationsObstructions.ChartExtShift
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartBasedZero

/-! # The comparison over the fixed coefficient ring in the deformation grading -/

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


/-- For the fixed coefficients specified over the thicker ring, the
cotangent obstruction in Theorem 12.2 maps to the class in H¹(D).
The comparison homomorphism is the relative Ext map followed by the
sign-preserving shift. -/
theorem fixed_class (hp : Function.Surjective π) (sq : RingHom.ker π ^ 2 = ⊥)
    (r : src.Respects L) (e : (P.extend B).Aligned K) (h : P.Coherent K B src.family a) :
    let v := src.constants_valid L r e h
    let x := (src.constants L).point v
    letI := x.toRingHom.toAlgebra
    letI := (π.comp x).toRingHom.toAlgebra
    let f := Chart.based π x
    let c := universal P K L
    let w := universal_valid P K L
    let m := Comparison.extMap f src hp (src.fixed_value L v) w sq e
    let s := ((P.tensor (Kernel (f.restrictScalars k))).degreeOne K L Set.univ
      (P.aligned_kernel (f.restrictScalars k) K e)).symm
    (s.toAddMonoidHom.comp m)
      (FamilyLift.obstruction f (c.represent R w)
        (Comparison.original f src (src.fixed_value L v)) hp) = src.classD L Set.univ r e h := by
  let v := src.constants_valid L r e h
  let x := (src.constants L).point v
  letI := x.toRingHom.toAlgebra
  letI := (π.comp x).toRingHom.toAlgebra
  let f := Chart.based π x
  let c := universal P K L
  let w := universal_valid P K L
  exact Comparison.ext_shift f src (src.fixed_value L v) w hp sq e r h

end Source
end Core

end SHIGURE.AffineReduction
