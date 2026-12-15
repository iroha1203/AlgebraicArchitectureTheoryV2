import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyLift

/-! # Eliminating one column by a vertical lift (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Grid
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {K : Grid R} {C : ChainComplex (ModuleCat.{u} R) ℕ}
  (a : ∀ i, K.cell i 0 →ₗ[R] C.X i)
  {i j n : ℕ}

/-- Place a signed vertical preimage one row above the chosen coordinate. -/
def correction (e : i+j = n) (y : K.cell i (j+1)) : K.diagonal (n+1) :=
  K.single (i := i) (j := j+1) (by omega) ((-1 : R)^i • y)

/-- The correction itself vanishes under the augmentation. -/
theorem correction_edge (e : i+j = n) (y : K.cell i (j+1)) :
    edge a (n+1) (correction e y) = 0 := by
  change a _ ((correction e y).val _ _) = 0
  unfold correction
  rw [single_other _ _ _ (Or.inr (by omega)), map_zero]

/-- In the chosen column the two signs cancel. -/
theorem correction_at (e : i+j = n) (y : K.cell i (j+1)) :
    (K.differential n (correction e y)).val i j = K.v i j y := by
  rw [differential_apply, correction, single_same, single_other _ _ _ (Or.inl (by omega)),
    map_zero, zero_add, map_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The correction cannot introduce any components to the right. -/
theorem correction_right (e : i+j = n) (y : K.cell i (j+1)) {p : ℕ} (q : ℕ) (hp : i < p) :
    (K.differential n (correction e y)).val p q = 0 := by
  rw [differential_apply, correction, single_other _ _ _ (Or.inl (by omega)),
    single_other _ _ _ (Or.inl (by omega)), map_zero, map_zero, smul_zero, add_zero]

end SHIGURE.Transitivity.Grid
