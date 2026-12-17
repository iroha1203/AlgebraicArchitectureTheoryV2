import Formal.SHIGURE.Part4.DeformationsObstructions.ChartModelMap
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftFiber

/-! # Strict comparison of scheme points with actual operations -/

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
variable [∀ x, Module.Free k (P.A x)] [∀ x, Module.Finite k (P.A x)]
variable {T} {D : Type u} [CommRing D] [Algebra k D] [Algebra S D]
  [IsScalarTower k S D] (f : T →ₐ[S] D)

/-- Strict equality after reducing all the operations is equivalent to
commutation on all inputs, subject to the actual law at each end. -/
theorem mapModels_iff (v : c.Valid) (g : c.Models T) (h : c.Models D) :
    c.mapModels f v g = h ↔
      ∀ e, Reduces (f.restrictScalars k) (P.ρ e) (g.val.val e) (h.val.val e) := by
  constructor
  · rintro rfl e
    exact specializes f _ _
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    funext e
    apply (translation (P.ρ e) D).injective
    exact ((reduces_iff _ _ _ _).mp (specializes f g.val.val e)).symm.trans
      ((reduces_iff _ _ _ _).mp (a e))

variable [Finite (Edge V)]

/-- The evaluation of points is natural for the separate semantic reduction. -/
theorem natural (v : c.Valid) (g : c.Ring →ₐ[S] T) :
    c.represent D v (f.comp g) = c.mapModels f v (c.represent T v g) := by
  symm
  apply (c.mapModels_iff f v _ _).mpr
  intro e
  apply (reduces_iff _ _ _ _).mpr
  exact congrFun (c.represent_map f v g) e

/-- The strict fiber over an actual family is the point fiber of Theorem 12.2. -/
def strictFiber (v : c.Valid) (g : c.Models D) :
    FamilyLift.Points f (c.represent D v) g ≃ FamilyLift.Solutions (c.mapModels f v) g :=
  FamilyLift.compare f (c.represent T v) (c.represent D v) _ (c.natural f v) g

end Constants
end Core

end SHIGURE.AffineReduction
