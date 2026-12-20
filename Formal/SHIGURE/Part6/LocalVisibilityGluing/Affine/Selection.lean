import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Stacked

/-! # Selecting finite rows without changing the input dimension

Setting 20.24 in finite matrix coordinates.

## Implementation notes

Rows of unselected readings are filled with zero, so the matrix size
and its extraction maps are fixed for all selections. Equality of the
resulting observations is proved equivalent to the test using only the
selected rows. Missing endpoint blocks can likewise be set to zero.
-/

namespace SHIGURE.LocalVisibility.Affine

open Matrix Smith
universe r i
variable {R : Type r} [CommRing R] {I : Type i} {m n b : ℕ}

section Placement

variable [DecidableEq I] {k : I → ℕ} {l : I}

/-- Place a matrix on its designated patch. Other patches contribute zero
in their own coordinates. -/
def place (A : Mat R m (k l)) (i : I) : Mat R m (k i) :=
  if h : l = i then h ▸ A else 0

/-- The public matrix on its intended patch is unchanged. -/
theorem place_self (A : Mat R m (k l)) : place (k := k) (l := l) A l = A := by
  rw [place, dif_pos rfl]

/-- Every unrelated patch contributes zero to this block. -/
theorem place_other (A : Mat R m (k l)) {i : I} (h : l ≠ i) :
    place (k := k) (l := l) A i = 0 := by
  rw [place, dif_neg h]

end Placement

variable [Fintype I] [LinearOrder I] {q : I → ℕ}
variable (B : Mat R b n) (A : ∀ i, Mat R (q i) n) (s : Finset I)

/-- Augment the initial public reading by the selected candidates. -/
def augment : Mat R (b + size q) n :=
  appendRows B (stackRows q fun i => if i ∈ s then A i else 0)

/-- Matrix multiplication by the augmented matrix yields the initial
value and the selected additions, padded by zeros. -/
theorem augment_mulVec (x : Fin n → R) :
    augment B A s *ᵥ x =
      Fin.append (B *ᵥ x) (pack q fun i => if i ∈ s then A i *ᵥ x else 0) := by
  rw [augment, appendRows_mulVec, stackRows_mulVec]
  apply congrArg (Fin.append (B *ᵥ x))
  apply congrArg (pack q)
  funext i
  split
  · rfl
  · exact Matrix.zero_mulVec _

/-- The selected matrix implements the product comparison of Setting 20.24. -/
theorem augment_eq_iff (x y : Fin n → R) :
    augment B A s *ᵥ x = augment B A s *ᵥ y ↔
      B *ᵥ x = B *ᵥ y ∧ ∀ i ∈ s, A i *ᵥ x = A i *ᵥ y := by
  rw [augment_mulVec, augment_mulVec, append_eq_iff, pack_eq_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    simpa only [if_pos hi] using h i
  · intro h i
    split
    · exact h i ‹i ∈ s›
    · rfl

/-- Reading a larger selection preserves all distinctions of a smaller one. -/
theorem augment_refine {s t : Finset I} (hst : s ⊆ t) {x y : Fin n → R}
    (h : augment B A t *ᵥ x = augment B A t *ᵥ y) :
    augment B A s *ᵥ x = augment B A s *ᵥ y := by
  obtain ⟨hB, hA⟩ := (augment_eq_iff B A t x y).mp h
  exact (augment_eq_iff B A s x y).mpr ⟨hB, fun i hi => hA i (hst hi)⟩

end SHIGURE.LocalVisibility.Affine
