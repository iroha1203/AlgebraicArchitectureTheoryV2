import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorDifference

/-! # A test for failure of the comparison in Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- A total cocycle in the image of the comparison has second coordinate
in the sum of the shift image and the differential image. -/
theorem second_image (i : ℤ) (p : Closed (totalComplex D r) i)
    (h : ∃ t, homologyMap (limitToTotal D r) i t = project _ i p) :
    ∃ a : Terms D r (i-1), ∃ b : Terms D r (i-1-1),
      (degreeTower D r (i-1)).phi a - productD D r (i-1-1) (i-1) b = p.val.2 := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨x,rfl⟩ := project_onto _ _ t
  rw [project_map] at ht
  have e := (project_eq _ i (i-1) (sub_add_cancel i 1) _ _).mp ht.symm
  obtain ⟨a,b,_,hb⟩ := (differential_iff D r i _).mp e
  refine ⟨a,b,hb.trans ?_⟩
  exact sub_zero _

/-- When the product differential vanishes, the second coordinate
must itself be a shift difference. -/
theorem second_required (i : ℤ) (p : Closed (totalComplex D r) i)
    (h : ∀ b, productD D r (i-1-1) (i-1) b = 0)
    (bad : ∀ a, (degreeTower D r (i-1)).phi a ≠ p.val.2) :
    ¬ ∃ t, homologyMap (limitToTotal D r) i t = project _ i p := by
  intro hit
  obtain ⟨a,b,hb⟩ := second_image D r i p hit
  rw [h,sub_zero] at hb
  exact bad a hb

end SHIGURE.Milnor
