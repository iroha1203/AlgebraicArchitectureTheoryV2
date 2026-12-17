import Formal.SHIGURE.Part4.DeformationsObstructions.ChartActual
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftObstruction

/-! # The specified class of Theorem 12.2 on actual affine operations -/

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
  (v : c.Valid)
variable [Finite (Edge V)]

/-- The point is fixed by the original operations. Its specified
cotangent class detects the entire strict lifting problem. -/
theorem zero_iff (hp : Function.Surjective f) (h : RingHom.ker f ^ 2 = ⊥) :
    FamilyLift.obstruction f (c.represent D v) (original f src idn) hp = 0 ↔
      Nonempty (src.Actual L Set.univ) :=
  (FamilyLift.zero_iff f (c.represent T v) (c.represent D v) (c.mapModels f v)
    (c.natural f v) (original f src idn) hp h).trans (actual f src idn v).nonempty_congr

end Comparison
end Constants
end Core

end SHIGURE.AffineReduction
