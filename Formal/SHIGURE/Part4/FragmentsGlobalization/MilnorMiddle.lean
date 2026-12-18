import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorProjection

/-! # Exactness at the total cohomology of (13.3) -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- Remove a first component which is a differential. The residual
second coordinate then represents a product class. -/
theorem residual (i : ℤ) (z : Closed (totalComplex D r) i)
    (a : Terms D r (i-1)) (ha : productD D r (i-1) i a = z.val.1) :
    ∃ y : Closed (productComplex D r) (i-1),
      project _ i z = project _ i (insertSecond D r i y) := by
  let b : Terms D r (i-1) := z.val.2 - (degreeTower D r (i-1)).phi a
  have hb : b ∈ Closed (productComplex D r) (i-1) := by
    apply (product_closed D r (sub_add_cancel i 1) b).mpr
    have k : productD D r (i-1) i ((degreeTower D r (i-1)).phi a) =
        (degreeTower D r i).phi (productD D r (i-1) i a) :=
      DFunLike.congr_fun (prodMap_phi (degreeD D r (i-1) i)) a
    unfold b
    rw [map_sub,k,ha,((closed_iff D r i z.val).mp z.property).2,sub_self]
  refine ⟨⟨b,hb⟩,?_⟩
  rw [project_eq _ i (i-1) (sub_add_cancel i 1),differential_iff]
  refine ⟨a,0,?_,?_⟩
  · change _ = z.val.1 - 0
    rw [sub_zero,ha]
  · change _ = z.val.2 - b
    rw [map_zero,sub_zero]
    exact (sub_sub_cancel z.val.2 _).symm

/-- Exactness at total cohomology without a condition on the tower. -/
theorem exact_middle (i : ℤ) :
    Function.Exact (connecting D r i) (first D r i) := by
  intro x
  constructor
  · obtain ⟨z,rfl⟩ := project_onto _ _ x
    intro h
    change homologyMap (totalFst D r) i (project _ i z) = 0 at h
    rw [project_map,project_zero _ i (i-1) (sub_add_cancel i 1),
      product_d D r (sub_add_cancel i 1)] at h
    obtain ⟨a,ha⟩ := h
    obtain ⟨y,hy⟩ := residual D r i z a ha
    exact ⟨project _ _ y,(connecting_project D r i y).trans hy.symm⟩
  · rintro ⟨y,rfl⟩
    exact first_connecting D r i y

end SHIGURE.Milnor
