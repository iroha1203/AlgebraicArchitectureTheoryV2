import Formal.SHIGURE.Part4.DeformationsObstructions.ChartExtValue
import Formal.SHIGURE.Part4.DeformationsObstructions.ChartPointZero

/-! # Detection on the specified class in Section 12.4 -/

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


include sq in
/-- Only the specified Ext class is tested here. No injectivity on
other classes is required to compare the two existence criteria. -/
theorem detected (r : src.Respects L) (h : P.Coherent K T src.family a) :
    (FamilyLift.obstruction f (c.represent D v) (original f src idn) hp = 0 ↔
      src.obstruction L Set.univ r e h = 0) ∧
    (src.obstruction L Set.univ r e h = 0 ↔ Nonempty (src.Actual L Set.univ)) := by
  have z := src.obstruction_zero L Set.univ r e h
  exact ⟨(zero_iff f src idn v hp sq).trans z.symm,z⟩

end Comparison
end Constants
end Core

end SHIGURE.AffineReduction
