import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorSecond
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Descending the second column to cohomology for Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- A change of representative in the second column gives a total
differential, so projection really descends to cohomology. -/
theorem second_ker (i : ℤ) :
    LinearMap.ker (project (productComplex D r) (i-1)) ≤
      LinearMap.ker ((project _ i).comp (insertSecond D r i)) := by
  intro y hy
  apply (second_zero D r i y).mpr
  exact ⟨0,(map_zero _).trans (Eq.symm hy)⟩

/-- The connecting map from product classes to total classes. -/
def connecting (i : ℤ) :
    (productComplex D r).homology (i-1) →ₗ[R] (totalComplex D r).homology i :=
  let f := project (productComplex D r) (i-1)
  (f.ker.liftQ ((project _ i).comp (insertSecond D r i)) (second_ker D r i)).comp
    (f.quotKerEquivOfSurjective (project_onto _ _)).symm.toLinearMap

/-- The sign convention uses the second coordinate with no negation. -/
theorem connecting_project (i : ℤ) (y : Closed (productComplex D r) (i-1)) :
    connecting D r i (project _ _ y) = project _ _ (insertSecond D r i y) := by
  unfold connecting
  dsimp only
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- Exactness at the second copy of the preceding product cohomology. -/
theorem exact_connecting (i : ℤ) :
    Function.Exact (homologyMap (phiComplex D r) (i-1)) (connecting D r i) := by
  intro x
  obtain ⟨y,rfl⟩ := project_onto _ _ x
  rw [connecting_project]
  exact second_zero D r i y

end SHIGURE.Milnor
