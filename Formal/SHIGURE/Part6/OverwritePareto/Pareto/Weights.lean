import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Frontier

/-! # Positive weighted objectives

## Implementation notes

Theorem 21.34 asks for a single minimizer of a given weighted sum as
well as the entire frontier. The weighted search compares exact
rationals and keeps an actual witness. Positivity of both weights is
used to deduce Pareto minimality, while computational optimality itself
also works if a weight vanishes.
-/

namespace SHIGURE.Overwrite.Pareto

open scoped NNRat

universe r
variable {D : Type r} {α β : ℚ≥0}

/-- Theorem 21.34. The specified scalar objective for a price pair. -/
def total (α β : ℚ≥0) (x : Price) : ℚ≥0 := α * x.1 + β * x.2

/-- Theorem 21.34. With positive weights, improving a pair strictly
decreases the cost of the objective. -/
theorem total_strictMono (ha : 0 < α) (hb : 0 < β) : StrictMono (total α β) := by
  intro x y lt
  obtain ⟨h₁, h₂, h | h⟩ := price_lt_iff.mp lt
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
      (mul_le_mul_of_nonneg_left h₂ hb.le)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ ha.le)
      (mul_lt_mul_of_pos_left h hb)

/-- Theorem 21.34. Every positive weighted minimum is Pareto minimal. -/
theorem minimal_of_total {B : Set Price} {x : Price} (ha : 0 < α) (hb : 0 < β)
    (hx : x ∈ B) (least : ∀ y ∈ B, total α β x ≤ total α β y) : Minimal (· ∈ B) x :=
  minimal_iff_forall_lt.mpr ⟨hx, fun _ lt hy => (total_strictMono ha hb lt).not_ge (least _ hy)⟩

/-- Theorem 21.34. Produce a witness of least scalar cost, or signal
an empty feasible family. -/
def weighted (α β : ℚ≥0) (price : D → Price) (xs : List D) : Option D :=
  xs.argmin (fun x => total α β (price x))

variable {price : D → Price} {xs : List D} {x : D}

/-- The minimum search detects exactly the absence of witnesses. -/
theorem weighted_none_iff : weighted α β price xs = none ↔ xs = [] :=
  List.argmin_eq_none

/-- API for a successful weighted minimizer in the enumerated family. -/
theorem weighted_some (e : weighted α β price xs = some x) :
    x ∈ xs ∧ ∀ y ∈ xs, total α β (price x) ≤ total α β (price y) :=
  ⟨List.argmin_mem e, fun _ hy => List.le_of_mem_argmin (f := fun d => total α β (price d)) hy e⟩

/-- Theorem 21.34. A complete enumeration yields an actual weighted
minimizer and proves its Pareto minimality. -/
theorem weighted_minimal {B : Set Price}
    (enumerated : ∀ y, (∃ d ∈ xs, price d = y) ↔ y ∈ B)
    (ha : 0 < α) (hb : 0 < β) (e : weighted α β price xs = some x) :
    x ∈ xs ∧ Minimal (· ∈ B) (price x) ∧
      ∀ y ∈ B, total α β (price x) ≤ total α β y := by
  obtain ⟨hx, h⟩ := weighted_some e
  have least : ∀ y ∈ B, total α β (price x) ≤ total α β y := by
    intro y hy
    obtain ⟨d, hd, rfl⟩ := (enumerated y).mpr hy
    exact h d hd
  exact ⟨hx, minimal_of_total ha hb ((enumerated _).mp ⟨x, hx, rfl⟩) least, least⟩

end SHIGURE.Overwrite.Pareto
