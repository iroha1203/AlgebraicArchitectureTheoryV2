import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Kernel

/-! # Coordinate tests for hidden integer directions

Theorem 21.25, splitting the feasibility condition in (21.15).

## Implementation notes

We first obtain the two component conditions for any submodule of
directions. Applying this to the intersection of the input directions
and an observation kernel gives the stated criterion without a finite
generation assumption on either the submodule or the observation group.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q n : ℕ} (D : Mat ℤ q p) (B : Mat ℤ q n)

/-- Pointwise version of the tests on the rows of `UB`. -/
theorem exists_correction_iff (v : Fin n → ℤ) :
    (∃ h, D *ᵥ h = B *ᵥ v) ↔
      (∀ i : Fin (rank D), (integerForm D).diag.entries i ∣
        ((U D * B) *ᵥ v) (pivot D i)) ∧
      ∀ i : Fin q, rank D ≤ i.val → ((U D * B) *ᵥ v) i = 0 := by
  rw [← omega_eq_zero_iff, omega_zero_iff_parts, torsion_zero_iff, free_zero_iff,
    Matrix.mulVec_mulVec]

/-- The integer image containment is the pointwise feasibility test
on precisely the directions in the given submodule. -/
theorem map_le_range_iff_forall (M : Submodule ℤ (Fin n → ℤ)) :
    M.map B.mulVecLin ≤ LinearMap.range D.mulVecLin ↔
      ∀ v ∈ M, ∃ h, D *ᵥ h = B *ᵥ v := by
  constructor
  · exact fun h v hv => h (Submodule.mem_map_of_mem hv)
  · rintro h _ ⟨v, hv, rfl⟩
    exact h v hv

/-- Theorem 21.25. Each pivot row of `UBM` lies in its principal
integer ideal and each remaining row is zero exactly when all changes
in `BM` are in the integral correction image. -/
theorem map_le_range_iff (M : Submodule ℤ (Fin n → ℤ)) :
    M.map B.mulVecLin ≤ LinearMap.range D.mulVecLin ↔
      (∀ i : Fin (rank D), ∀ v ∈ M, (integerForm D).diag.entries i ∣
        ((U D * B) *ᵥ v) (pivot D i)) ∧
      ∀ i : Fin q, rank D ≤ i.val → ∀ v ∈ M, ((U D * B) *ᵥ v) i = 0 := by
  rw [map_le_range_iff_forall]
  constructor
  · intro h
    exact ⟨fun i v hv => ((exists_correction_iff D B v).mp (h v hv)).1 i,
      fun i hi v hv => ((exists_correction_iff D B v).mp (h v hv)).2 i hi⟩
  · rintro ⟨ht, hf⟩ v hv
    exact (exists_correction_iff D B v).mpr ⟨fun i => ht i v hv, fun i hi => hf i hi v hv⟩

/-- The same conditions stated directly for the subgroup of unobserved
directions in Theorem 21.23, with an arbitrary additive observation group. -/
theorem hidden_iff {G : Type*} [AddCommGroup G] (N : Submodule ℤ (Fin n → ℤ))
    (O : (Fin n → ℤ) →+ G) :
    (N ⊓ LinearMap.ker O.toIntLinearMap).map B.mulVecLin ≤ LinearMap.range D.mulVecLin ↔
      (∀ i : Fin (rank D), ∀ v ∈ N, O v = 0 → (integerForm D).diag.entries i ∣
        ((U D * B) *ᵥ v) (pivot D i)) ∧
      ∀ i : Fin q, rank D ≤ i.val → ∀ v ∈ N, O v = 0 → ((U D * B) *ᵥ v) i = 0 := by
  rw [map_le_range_iff]
  simp only [Submodule.mem_inf, LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, and_imp]

end SHIGURE.IntegerAffineRepair.Obstruction
