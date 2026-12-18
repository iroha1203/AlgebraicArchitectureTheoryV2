import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubicRing
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCubicPairs
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDirectionPoint

/-! # The specified directions at the origin of Example 12.17 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
namespace Cubic
open MvPolynomial
variable {k : Type} [CommRing k]
open Algebra
open scoped Ideal.Quotient

/-- The origin as a point of the actual coordinate ring. -/
scoped instance originAlgebra (k : Type) [CommRing k] :
    Algebra (Coordinate k) k := (point (k := k) 0 origin).toAlgebra

/-- Compatibility with the structural map of k. -/
scoped instance originTower (k : Type) [CommRing k] :
    IsScalarTower k (Coordinate k) k :=
  IsScalarTower.of_algebraMap_eq' (point (k := k) (0 : Fin 4 → k) origin).comp_algebraMap.symm

/-- All four coordinates vanish at this point. -/
theorem at_zero (k : Type) [CommRing k] : center (presentation k) = 0 :=
  funext (point_apply (k := k) (0 : Fin 4 → k) origin)

/-- Each advertised direction gives an intrinsic first-order point. -/
theorem tangent (k : Type) [CommRing k] (i : Fin 3) :
    axes k i ∈ Tangent (presentation k) := by
  apply (dual_iff _ _).mp
  let f := point (k := k) _ (pair k i i)
  refine ⟨firstAxis.comp f,fun j => ?_⟩
  rw [at_zero,AlgHom.comp_apply]
  dsimp only [f]
  rw [point_apply]
  rfl

/-- The three tangent vectors in T. -/
def vector (k : Type) [CommRing k] (i : Fin 3) : Tangent (presentation k) :=
  ⟨axes k i,tangent k i⟩

end Cubic

end SHIGURE.Mixed
