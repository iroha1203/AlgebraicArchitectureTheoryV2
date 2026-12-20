import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Search
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Weighted

/-! # Public completion with nonnegative real prices

## Implementation notes

Setting 20.24 assigns a price to every potential reading. We use the
static set price of Chapter 21, including infinity for infeasibility.
The finite search of Theorem 20.25 compares rational prices exactly.
Its output also minimizes the real price under the canonical embedding.
The comparison theorem does not impose arithmetic on the finite search
beyond the given nonnegative rational operations.
-/

namespace SHIGURE.LocalVisibility.Supplement

open Query.Decision
open scoped NNRat NNReal ENNReal
universe i d x w j z
variable {J : Type j}

/-- A finite set of rational prices has exactly the same total in
the two representations, even at zero and for the empty set. -/
theorem setCost_rational (c : J → ℚ≥0) (s : Finset J) :
    setCost (fun j => (c j : ℝ≥0)) s = ((cost c s : ℝ≥0) : ℝ≥0∞) := by
  rw [setCost_eq_coe]
  exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
    (map_sum (NNRat.castHom ℝ≥0) c s).symm

/-- The finite optimization with rational costs computes the optimal
real price for the same selection problem. -/
theorem Completions.real_minimum {P : Finset J → Prop} {c : J → ℚ≥0}
    (a : Completions P c) :
    minCost (fun j => (c j : ℝ≥0)) P = ((cost c a.least : ℝ≥0) : ℝ≥0∞) := by
  rw [← setCost_rational]
  refine le_antisymm (minCost_le _ a.optimal.sufficient) (le_minCost fun t ht => ?_)
  rw [setCost_rational, setCost_rational, ENNReal.coe_le_coe, NNRat.cast_le]
  exact a.optimal.minimum_cost t ht

namespace Menu

variable {I : Type i} {E : Type d} {X : I → Type x} {W : E → Type w}
  {S : Shared X W} (M : Menu S J) {Z : I → Type z}
  (e : ∀ i, X i → Z i) (ok : ∀ i, Set (Z i)) (c : J → ℝ≥0)

/-- With general nonnegative prices, the optimum can be taken over
the hitting condition of (20.9) on the original two types of failures. -/
theorem minimum_separation :
    minCost c (M.Sufficient e ok) =
      minCost c (fun s => ∀ b : M.Failure e ok, ∃ j ∈ s, M.Separates b j) :=
  congrArg (minCost c) (funext fun s => propext (M.sufficient_iff_separates e ok s))

/-- A finite menu attains the infimum whenever each initial failure
can be removed. The candidate spaces themselves may be infinite. -/
theorem minimum_attained [Fintype J] :
    (∃ s, M.Sufficient e ok s ∧ setCost c s = minCost c (M.Sufficient e ok)) ↔
      ∀ b : M.Failure e ok, ∃ j, M.Separates b j := by
  rw [← M.all_iff_separable, ← M.exists_iff_all e ok]
  exact ⟨fun ⟨s, h, _⟩ => ⟨s, h⟩, exists_minCost c⟩

end Menu
end SHIGURE.LocalVisibility.Supplement
