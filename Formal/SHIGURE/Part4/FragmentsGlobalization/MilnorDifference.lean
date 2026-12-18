import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorColumns

/-! # Representatives of zero in the total complex of (13.3) -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- At degree i the predecessor is i-1. A pair is in the image exactly
when a single primitive accounts for both components with the indicated sign. -/
theorem differential_iff (i : ℤ) (z : TotalDegree D r i) :
    (∃ w : (totalComplex D r).X (i-1), (totalComplex D r).d (i-1) i w = z) ↔
      ∃ a : Terms D r (i-1), ∃ b : Terms D r (i-1-1),
        productD D r (i-1) i a = z.1 ∧
        (degreeTower D r (i-1)).phi a - productD D r (i-1-1) (i-1) b = z.2 := by
  have hd : ∀ j k : ℤ, ∀ e : j+1 = k, ∀ w : TotalDegree D r j,
      (totalComplex D r).d j k w =
        (productD D r j k w.1,
          (degreeTower D r (k-1)).phi (reindexSections D r (eq_sub_iff_add_eq.mpr e) w.1) -
            productD D r (j-1) (k-1) w.2) := by
    rintro j _ rfl w
    rw [totalComplex_d]
    change totalD D r j w = _
    rw [totalD_apply]
    have move : ∀ a b : ℤ, ∀ h : a = b, ∀ x : Terms D r a,
        reindexSections D r h ((degreeTower D r a).phi x) =
          (degreeTower D r b).phi (reindexSections D r h x) := by
      rintro a _ rfl x
      rfl
    rw [move]
  change (∃ w : TotalDegree D r (i-1), _) ↔ _
  rw [Prod.exists]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  rw [hd _ _ (sub_add_cancel i 1),Prod.ext_iff]
  rfl

end SHIGURE.Milnor
