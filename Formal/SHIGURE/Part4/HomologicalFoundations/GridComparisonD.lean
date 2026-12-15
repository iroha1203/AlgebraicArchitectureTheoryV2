import Formal.SHIGURE.Part4.HomologicalFoundations.GridCompare

/-! # Both differential signs in the comparison of total complexes (C.1) -/

namespace SHIGURE.Transitivity.Grid
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] (K : Grid R)
local notation "c" => ComplexShape.down ℕ

/-- The horizontal part of the standard total differential has sign one.
At the left edge there is no contribution. -/
theorem compare_horizontal {i j n : ℕ} (e : i+j = n+1) (x : K.cell i j) (p q : ℕ) :
    K.coordinate n p q (K.compare n (HomologicalComplex₂.d₁ K c i j n x)) =
      K.h p q ((K.single e x).val (p+1) q) := by
  cases i with
  | zero =>
    rw [HomologicalComplex₂.d₁_eq_zero K c 0 j n (by decide),
      single_other K e _ (Or.inl (by omega)), map_zero]
    exact (congrArg (K.coordinate n p q) (map_zero (K.compare n).hom)).trans (map_zero _)
  | succ i =>
    have e' : i+j = n := by omega
    rw [HomologicalComplex₂.d₁_eq K c (ComplexShape.down_mk (i+1) i rfl) j n e']
    change K.coordinate n p q (K.compare n (((1 : ℤˣ) •
      ((K.d (i+1) i).f j ≫ HomologicalComplex₂.ιTotal K c i j n e')) x)) = _
    rw [one_smul, ModuleCat.comp_apply, ι_compare]
    change (K.single e' (K.h i j x)).val p q = _
    by_cases h : p = i ∧ q = j
    · obtain ⟨rfl, rfl⟩ := h
      rw [single_same, single_same]
    · rw [single_other K e' _ (not_and_or.mp h), single_other K e _ (by omega), map_zero]

/-- Convert the sign in the category of modules to an R-scalar. -/
private theorem sign_apply {X Y : ModuleCat.{u} R} (f : X ⟶ Y) (x : X) (i : ℕ) :
    (((-1 : ℤˣ)^i • f) x) = (-1 : R)^i • f x := by
  rw [Units.smul_def, Units.val_pow_eq_pow_val]
  change ((-1 : ℤ)^i • f.hom) x = _
  rw [LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul R]
  simp

/-- The vertical part is signed by the horizontal degree also at the
bottom edge, where its value is zero. -/
theorem compare_vertical {i j n : ℕ} (e : i+j = n+1) (x : K.cell i j) (p q : ℕ) :
    K.coordinate n p q (K.compare n (HomologicalComplex₂.d₂ K c i j n x)) =
      (-1 : R)^p • K.v p q ((K.single e x).val p (q+1)) := by
  cases j with
  | zero =>
    rw [HomologicalComplex₂.d₂_eq_zero K c i 0 n (by decide),
      single_other K e _ (Or.inr (by omega)), map_zero, smul_zero]
    exact (congrArg (K.coordinate n p q) (map_zero (K.compare n).hom)).trans (map_zero _)
  | succ j =>
    have e' : i+j = n := by omega
    rw [HomologicalComplex₂.d₂_eq K c i (ComplexShape.down_mk (j+1) j rfl) n e']
    change K.coordinate n p q ((K.compare n).hom (((-1 : ℤˣ)^i •
      ((K.X i).d (j+1) j ≫ HomologicalComplex₂.ιTotal K c i j n e')) x)) = _
    rw [sign_apply, map_smul, map_smul, ModuleCat.comp_apply]
    change (-1 : R)^i • K.coordinate n p q
      (K.compare n (HomologicalComplex₂.ιTotal K c i j n e' (K.v i j x))) = _
    rw [ι_compare]
    change (-1 : R)^i • (K.single e' (K.v i j x)).val p q = _
    by_cases h : p = i ∧ q = j
    · obtain ⟨rfl, rfl⟩ := h
      rw [single_same, single_same]
    · rw [single_other K e' _ (not_and_or.mp h), single_other K e _ (by omega), map_zero,
        smul_zero, smul_zero]

end SHIGURE.Transitivity.Grid
