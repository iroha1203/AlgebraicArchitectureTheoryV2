import Formal.SHIGURE.Part4.DeformationsObstructions.ChartToActual

/-! # Identifying the full strict fiber of Section 12.4 -/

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

/-- The two recoveries are inverse on actual operations with their
fixed identifications, not only on their classes. -/
def actual :
    FamilyLift.Solutions (c.mapModels f v) (original f src idn) ≃ src.Actual L Set.univ where
  toFun := toActual f src idn v
  invFun := fromActual f src idn v
  left_inv _ := rfl
  right_inv _ := rfl

variable [Finite (Edge V)]

/-- Point lifts are in bijection with the actual lifts at full scope. -/
def points :
    FamilyLift.Points f (c.represent D v) (original f src idn) ≃ src.Actual L Set.univ :=
  (c.strictFiber f v (original f src idn)).trans (actual f src idn v)

/-- The identification retains every original map over the larger ring. -/
theorem points_apply (g : FamilyLift.Points f (c.represent D v) (original f src idn)) :
    src.forget (points f src idn v g).val = (c.represent T v g.val).val.val := rfl

end Comparison
end Constants
end Core

end SHIGURE.AffineReduction
