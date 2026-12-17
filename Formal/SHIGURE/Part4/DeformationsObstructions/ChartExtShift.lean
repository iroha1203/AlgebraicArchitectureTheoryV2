import Formal.SHIGURE.Part4.DeformationsObstructions.ChartExtValue

/-! # The sign-preserving shift of the specified class in Section 12.4 -/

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
variable (L : Layout K)
namespace Constants
variable {P K L} {S : Type u} [CommRing S] [Algebra k S]
  (c : P.Constants K L S)
  (T : Type u) [CommRing T] [Algebra k T] [Algebra S T] [IsScalarTower k S T]

variable {T} {D : Type u} [CommRing D] [Algebra k D] [Algebra S D]
  [IsScalarTower k S D] (f : T →ₐ[S] D)
namespace Comparison
variable {c} {a : (P.extend T).C2 K}
  (src : P.Source (f.restrictScalars k) K a)
  (idn : c.over T = src.constants L)
variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
  [Finite (Edge V)] (v : c.Valid)
open Algebra SquareZero
variable (hp : Function.Surjective f) (sq : RingHom.ker f ^ 2 = ⊥)
  (e : (P.extend T).Aligned K)


/-- Section 12.4 transports the specified class with unchanged sign.
The fixed laws r give a relative cochain, linear alignment e gives the
complex, and the actual three-cell coherence h gives closedness. -/
theorem ext_shift (r : src.Respects L) (h : P.Coherent K T src.family a) :
    let s := ((P.tensor (Kernel (f.restrictScalars k))).degreeOne K L Set.univ
      (P.aligned_kernel (f.restrictScalars k) K e)).symm
    (s.toAddMonoidHom.comp (extMap f src hp idn v sq e))
      (FamilyLift.obstruction f (c.represent D v) (original f src idn) hp) =
      src.classD L Set.univ r e h :=
  congrArg ((P.tensor (Kernel (f.restrictScalars k))).degreeOne K L Set.univ
    (P.aligned_kernel (f.restrictScalars k) K e)).symm (ext_value f src idn v hp sq e r h)

end Comparison
end Constants
end Core

end SHIGURE.AffineReduction
