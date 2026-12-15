import Formal.SHIGURE.Part4.HomologicalFoundations.GridMap

/-! # Single-coordinate chains in a total complex (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Grid
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] (K : Grid R) {i j n : ℕ}

/-- Embed a term of a diagonal by zero extension to all other coordinates. -/
def single (e : i + j = n) (x : K.cell i j) : K.diagonal n :=
  ⟨Pi.single i (Pi.single j x), by
    intro a b h
    by_cases ha : a = i
    · subst a
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (show b ≠ j by omega)]
    · rw [Pi.single_eq_of_ne ha]
      rfl⟩

/-- The chosen coordinate retrieves the original element. -/
theorem single_same (e : i + j = n) (x : K.cell i j) :
    (K.single e x).val i j = x := by
  simp only [single, Pi.single_eq_same]

/-- Every other coordinate of a single-term chain vanishes. -/
theorem single_other (e : i + j = n) (x : K.cell i j) {a b : ℕ}
    (h : a ≠ i ∨ b ≠ j) : (K.single e x).val a b = 0 := by
  dsimp only [single]
  by_cases ha : a = i
  · subst a
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (h.resolve_left (not_not.mpr rfl))]
  · rw [Pi.single_eq_of_ne ha]
    rfl

variable {K} {L : Grid R} (g : K ⟶ L)

/-- The componentwise map takes a single-coordinate chain to the
single-coordinate chain on its image. -/
theorem onDiagonal_single (e : i + j = n) (x : K.cell i j) :
    onDiagonal g n (K.single e x) = L.single e (component g i j x) := by
  apply Subtype.ext
  funext a b
  rw [onDiagonal_apply]
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    rw [single_same, single_same]
  · have he := not_and_or.mp h
    rw [single_other K e x he, map_zero, single_other L e _ he]

end SHIGURE.Transitivity.Grid
