import Formal.SHIGURE.Part4.DeformationsObstructions.ThickDifferential

/-! # The linear contribution of a comparison script in Section 12.4 -/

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

variable {a b : Path x y}

/-- One face contributes with the specified orientation, transported along the suffix. -/
def weight : Step K.toFaces a b → (P.C2 K →ₗ[k] P.A y)
  | .positive f _ r => (P.carry r).toLinearMap.comp (LinearMap.proj f)
  | .negative f _ r => -((P.carry r).toLinearMap.comp (LinearMap.proj f))

/-- Sum of all contributions on the actual script from Construction 11.2. -/
def replay : ∀ {d : Path x y}, Script K.toFaces a d → (P.C2 K →ₗ[k] P.A y)
  | _, @Quiver.Path.nil _ .(K.toFaces.steps x y) _ => 0
  | _, @Quiver.Path.cons _ .(K.toFaces.steps x y) _ _ _ l e =>
    P.weight K e + replay l

/-- The third differential compares the upper and lower scripts. -/
def d2 : P.C2 K →ₗ[k] P.C3 K :=
  LinearMap.pi fun g => P.replay K (K.upper g) - P.replay K (K.lower g)

end Core

end SHIGURE.AffineReduction
