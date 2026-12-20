import Formal.SHIGURE.Part6.RepairObservation.Effective.Observation
import Mathlib.Data.Finset.Sort

/-! # Matrix coordinates of selected observation labels

Proposition 21.9 and Theorem 21.25, row selection.

## Implementation notes

The supplied order enumerates only the chosen labels. A finite table
can use the order of first occurrence from Proposition 20.26. No
collection of all answer vectors or field elements is used.
-/

namespace SHIGURE.Correction.Effective.Rows

open Matrix Smith
universe r j
variable {R : Type r} [CommRing R] {n : ℕ} {J : Type j} [LinearOrder J]
variable (O : Rows R J n) (S : Finset J)

/-- Read just the selected coordinates from a vector indexed by questions. -/
def restrict (y : J → R) (i : Fin S.card) : R := y (S.orderEmbOfFin rfl i)

/-- Original observation matrix with the chosen rows in finite order. -/
def matrix : Mat R S.card n := Matrix.of (restrict S O.A)

/-- The diagonal block of coefficients for the slack coordinates. -/
def moduli : Mat R S.card S.card := Matrix.diagonal (restrict S O.m)

/-- Direct comparison of ordered rows with the original labels. -/
theorem matrix_mulVec (v : Fin n → R) :
    O.matrix S *ᵥ v = restrict S (O.A *ᵥ v) := rfl

/-- Testing a predicate on the enumerated coordinates tests it on
exactly the selected labels. -/
theorem forall_iff (P : J → Prop) :
    (∀ i, P (S.orderEmbOfFin rfl i)) ↔ ∀ j ∈ S, P j := by
  constructor
  · intro h j hj
    obtain ⟨i, rfl⟩ : j ∈ Set.range (S.orderEmbOfFin rfl) := by
      simpa only [Finset.range_orderEmbOfFin] using hj
    exact h i
  · exact fun h i => h _ (S.orderEmbOfFin_mem rfl i)

/-- The selected matrix arithmetic uses the original modulus on each row. -/
theorem matches_selected_iff (y : J → R) (v : Fin n → R) :
    O.Matches S y v ↔ ∀ i, restrict S O.m i ∣ (O.matrix S *ᵥ v - restrict S y) i :=
  (forall_iff S (fun j => O.m j ∣ (O.A *ᵥ v) j - y j)).symm

end SHIGURE.Correction.Effective.Rows
