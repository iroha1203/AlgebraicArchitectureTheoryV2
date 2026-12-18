import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorKernel

/-! # Injectivity of the cohomology comparison in Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- In (13.3), if `d(a,b) = (z,0)`, lift `b = Φ y` by degreewise surjectivity.
Then `a - d y` is a compatible primitive of `z` in the inverse limit. -/
theorem compatible_primitive (h : ∀ n q, Function.Surjective ((r n).f q))
    (i : ℤ) (z : (degreeTower D r i).L)
    (hz : ∃ w : (totalComplex D r).X (i-1),
      (totalComplex D r).d (i-1) i w = (limitToTotal D r).f i z) :
    ∃ x : (limitComplex D r).X (i-1), (limitComplex D r).d (i-1) i x = z := by
  obtain ⟨a, b, ha, hb⟩ := (differential_iff D r i (z.val, 0)).mp hz
  obtain ⟨y, hy⟩ := phi_onto D r h (i-1-1) b
  have comm : productD D r (i-1-1) (i-1) ((degreeTower D r (i-1-1)).phi y) =
      (degreeTower D r (i-1)).phi (productD D r (i-1-1) (i-1) y) :=
    DFunLike.congr_fun (prodMap_phi (degreeD D r (i-1-1) (i-1))) y
  have hx : (degreeTower D r (i-1)).phi (a - productD D r (i-1-1) (i-1) y) = 0 := by
    rw [map_sub, ← comm, hy]
    exact hb
  let x : (degreeTower D r (i-1)).L := ⟨a - productD D r (i-1-1) (i-1) y, hx⟩
  refine ⟨x, (kernel_d D r i x z).mpr ?_⟩
  change productD D r (i-1) i (a - productD D r (i-1-1) (i-1) y) = z.val
  rw [map_sub, productD_squared, sub_zero]
  exact ha

/-- For the degreewise surjective tower of Theorem 13.5, the inclusion
of compatible families into (13.3) detects vanishing in cohomology. -/
theorem comparison_injective (h : ∀ n q, Function.Surjective ((r n).f q)) (i : ℤ) :
    Function.Injective (homologyMap (limitToTotal D r) i) := by
  apply (injective_iff_map_eq_zero (homologyMap (limitToTotal D r) i).hom).mpr
  intro c hc
  obtain ⟨x, rfl⟩ := project_onto (limitComplex D r) i c
  change homologyMap (limitToTotal D r) i (project (limitComplex D r) i x) = 0 at hc
  rw [project_map, project_zero _ i (i-1) (sub_add_cancel i 1)] at hc
  rw [project_zero _ i (i-1) (sub_add_cancel i 1)]
  exact compatible_primitive D r h i x.val hc

end SHIGURE.Milnor
