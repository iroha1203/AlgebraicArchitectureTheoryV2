import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorColumns

/-! # The tower of actual cohomology modules in (13.2)

## Implementation notes

Keep the product of the individual cohomology modules, with the
actual projection maps. Taking the inverse limit at this step would
impose compatibility before computing the kernel of the shift.
-/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- Take the cohomology of each stage with its induced transition. -/
def cohomology (i : ℤ) : Tower.{u,v} R where
  obj n := (D n).homology i
  step n := (homologyMap (r n) i).hom

/-- The projection to one stage exists without compatibility equations. -/
def coordinate (n : ℕ) : productComplex D r ⟶ D n where
  f _ := ModuleCat.ofHom (LinearMap.proj n)
  comm' := by
    intro i j e
    change i+1 = j at e
    subst j
    rw [productComplex_d]
    rfl

/-- Read the cohomology of the product at every stage. -/
def read (i : ℤ) : (productComplex D r).homology i →ₗ[R] (cohomology D r i).Sections :=
  LinearMap.pi fun n => (homologyMap (coordinate D r n) i).hom

/-- On a cocycle, the image in each component is the class of its coordinate. -/
theorem read_project (i : ℤ) (x : Closed (productComplex D r) i) (n : ℕ) :
    read D r i (project _ i x) n =
      project (D n) i (onCycles (coordinate D r n) i x) :=
  project_map _ _ _

end SHIGURE.Milnor
