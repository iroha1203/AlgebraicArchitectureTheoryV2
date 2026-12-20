import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Kernel

/-! # Free obstruction of an affine integer input family

Theorem 21.25, reduction to observations with finite codomain.

## Implementation notes

The vanishing of the free coordinates on a translated input family is
equivalent to two separate requirements. Its origin must have zero free
obstruction, and the integer linear part must vanish on every allowed
direction. The criterion uses no solvable base point.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q n : ℕ} (D : Mat ℤ q p) (B : Mat ℤ q n)
variable (b₀ : Fin q → ℤ) (v₀ : Fin n → ℤ) (N : Submodule ℤ (Fin n → ℤ))

/-- The homogeneous free obstruction from the rows of `UB`. -/
theorem free_B_iff (v : Fin n → ℤ) :
    free D (B *ᵥ v) = 0 ↔ ∀ i : Fin q, rank D ≤ i.val → ((U D * B) *ᵥ v) i = 0 := by
  rw [free_zero_iff, Matrix.mulVec_mulVec]

/-- Decompose the free obstruction at an arbitrary translated input. -/
theorem free_translate (v : Fin n → ℤ) :
    free D (b₀ + B *ᵥ (v₀ + v)) =
      free D (b₀ + B *ᵥ v₀) + free D (B *ᵥ v) := by
  rw [Matrix.mulVec_add, ← add_assoc, map_add]

/-- Theorem 21.25. Free vanishing on the whole family is exactly
vanishing at the origin together with vanishing on the directions. -/
theorem free_family_iff :
    (∀ v ∈ N, free D (b₀ + B *ᵥ (v₀ + v)) = 0) ↔
      free D (b₀ + B *ᵥ v₀) = 0 ∧ ∀ v ∈ N, free D (B *ᵥ v) = 0 := by
  constructor
  · intro h
    have h₀ := h 0 N.zero_mem
    rw [add_zero] at h₀
    refine ⟨h₀, fun v hv => ?_⟩
    simpa only [free_translate, h₀, zero_add] using h v hv
  · rintro ⟨h₀, h⟩ v hv
    rw [free_translate, h₀, h v hv, zero_add]

/-- The two conditions in the row coordinates of (21.16). -/
theorem free_family_iff_rows :
    (∀ v ∈ N, free D (b₀ + B *ᵥ (v₀ + v)) = 0) ↔
      (∀ i : Fin q, rank D ≤ i.val → (U D *ᵥ (b₀ + B *ᵥ v₀)) i = 0) ∧
      ∀ v ∈ N, ∀ i : Fin q, rank D ≤ i.val → ((U D * B) *ᵥ v) i = 0 := by
  rw [free_family_iff, free_zero_iff]
  exact and_congr Iff.rfl (forall_congr' fun v => forall_congr' fun _ => free_B_iff D B v)

end SHIGURE.IntegerAffineRepair.Obstruction
