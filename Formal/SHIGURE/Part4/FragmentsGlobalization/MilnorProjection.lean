import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorDescent

/-! # The map to product cohomology in (13.2) -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- First projection on actual cohomology. -/
abbrev first (i : ℤ) := (homologyMap (totalFst D r) i).hom

/-- A pure second coordinate is killed by the first projection. -/
theorem first_connecting (i : ℤ) (y : (productComplex D r).homology (i-1)) :
    first D r i (connecting D r i y) = 0 := by
  obtain ⟨z,rfl⟩ := project_onto _ _ y
  rw [connecting_project]
  change homologyMap (totalFst D r) i (project _ i (insertSecond D r i z)) = 0
  rw [project_map]
  exact map_zero (project (productComplex D r) i)

/-- The first coordinate of a total cocycle is closed. -/
theorem fst_closed (i : ℤ) (p : Closed (totalComplex D r) i) :
    p.val.1 ∈ Closed (productComplex D r) i :=
  (onCycles (totalFst D r) i p).property

/-- The first coordinate is killed by the induced shift difference. -/
theorem shift_first (i : ℤ) (p : (totalComplex D r).homology i) :
    homologyMap (phiComplex D r) i (first D r i p) = 0 := by
  obtain ⟨z,rfl⟩ := project_onto _ _ p
  change homologyMap (phiComplex D r) i (homologyMap (totalFst D r) i (project _ _ z)) = _
  rw [project_map,project_map,project_zero _ i (i-1) (sub_add_cancel i 1),
    product_d D r (sub_add_cancel i 1)]
  exact ⟨z.val.2,((closed_iff D r i z.val).mp z.property).2.symm⟩

end SHIGURE.Milnor
