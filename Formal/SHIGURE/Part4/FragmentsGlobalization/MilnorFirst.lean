import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorProjection

/-! # Exactness at the next product cohomology in Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- A class killed by the shift is represented by the first component
of a total cocycle. No surjectivity hypothesis occurs in this lift. -/
theorem exact_shift (i : ℤ) :
    Function.Exact (first D r i) (homologyMap (phiComplex D r) i) := by
  intro x
  constructor
  · obtain ⟨z,rfl⟩ := project_onto (productComplex D r) i x
    intro h
    change homologyMap (phiComplex D r) i (project _ _ z) = 0 at h
    rw [project_map,project_zero _ i (i-1) (sub_add_cancel i 1),
      product_d D r (sub_add_cancel i 1)] at h
    obtain ⟨y,hy⟩ := h
    let t : Closed (totalComplex D r) i := ⟨(z.val,y),
      (closed_iff D r i _).mpr
        ⟨(product_closed D r (rfl : i+1 = i+1) z.val).mp z.property,hy.symm⟩⟩
    refine ⟨project _ i t,?_⟩
    change homologyMap (totalFst D r) i (project _ i t) = project _ i z
    rw [project_map]
    rfl
  · rintro ⟨t,rfl⟩
    exact shift_first D r i t

end SHIGURE.Milnor
