import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorNormalize

/-! # The comparison is surjective on cohomology in Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- Every total class has a representative of the form (z,0). -/
theorem comparison_surjective (h : ∀ n q, Function.Surjective ((r n).f q)) (i : ℤ) :
    Function.Surjective (homologyMap (limitToTotal D r) i) := by
  intro t
  obtain ⟨p,rfl⟩ := project_onto (totalComplex D r) i t
  obtain ⟨hx,he⟩ := (closed_iff D r i p.val).mp p.property
  obtain ⟨a,ha⟩ := phi_onto D r h (i-1) p.val.2
  obtain ⟨z,hz⟩ := normalize D r i p.val.1 p.val.2 hx he a ha
  refine ⟨project (limitComplex D r) i z,?_⟩
  rw [project_map]
  symm
  apply (project_eq _ i (i-1) (sub_add_cancel i 1) _ _).mpr
  apply (differential_iff D r i _).mpr
  refine ⟨a,0,hz.symm,?_⟩
  change _ = p.val.2 - 0
  rw [map_zero,ha,sub_zero]

end SHIGURE.Milnor
