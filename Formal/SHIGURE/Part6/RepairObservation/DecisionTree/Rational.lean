import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Search
import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Static
import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Optimal
import Mathlib.Data.NNRat.Order
import Mathlib.Data.Rat.Cast.Order

/-! # Exact rational implementations

## Implementation notes

The finite computation of Theorem 21.20 uses only comparisons and sums
of nonnegative rationals. The static search scans sublists of the supplied
column list and the adaptive search uses the current candidate count as
depth. Both calculations are separate from the noncomputable comparison
map into the real-valued optimization problem.
-/

namespace SHIGURE.Query.DecisionTree

open Decision
open scoped NNRat NNReal ENNReal

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}

/-- Comparison to the weights in Setting 21.19 via mathlib's rational cast. -/
noncomputable def realWeight : ℚ≥0 →+ ℝ≥0 :=
  (NNRat.castHom ℝ≥0).toAddMonoidHom

/-- API for transferring rational price comparisons. -/
theorem realWeight_mono : Monotone realWeight :=
  NNRat.cast_mono

/-- §21.10. The effective price of a fixed set uses exact rational addition. -/
def rationalCost (c : J → ℚ≥0) (t : Finset J) : ℚ≥0 :=
  ∑ j ∈ t, c j

/-- API comparing the rational schedule price with the real-valued objective. -/
theorem interpret_rationalCost (c : J → ℚ≥0) (t : Finset J) :
    interpret realWeight (rationalCost c t : WithTop ℚ≥0) = setCost (realWeight ∘ c) t := by
  rw [interpret_coe, setCost_eq_coe, rationalCost, map_sum]
  rfl

variable [DecidableEq Z] [∀ j, DecidableEq (A j)]
variable {q : ∀ j : J, U → A j} {p : U → Z} {c : J → ℚ≥0} {s : Finset U}
variable {us : List U} {js : List J}

section Static

variable [DecidableEq J]

/-- Theorem 21.20. Effective static search returning a cheapest schedule
or `none` when the static problem has infinite cost. -/
def staticPlan (q : ∀ j : J, U → A j) (p : U → Z) (c : J → ℚ≥0)
    (js : List J) (s : Finset U) : Option (List J) :=
  cheapest js (hitsTest q p s) (rationalCost c)

/-- Theorem 21.20. The rational static optimizer detects infeasibility exactly. -/
theorem staticPlan_none_iff (cols : ∀ j, j ∈ js) :
    staticPlan q p c js s = none ↔ staticValue q p (realWeight ∘ c) s = ∞ := by
  rw [staticValue_eq_top_iff]
  exact cheapest_eq_none_iff cols hitsTest_iff (rationalCost c)

/-- Theorem 21.20. Every successful static result passes the test and
its finite rational cost is exactly the mathematical minimum. -/
theorem staticPlan_some (cols : ∀ j, j ∈ js) {ks : List J}
    (e : staticPlan q p c js s = some ks) :
    ks.Nodup ∧ Hits q p s ks.toFinset ∧
      interpret realWeight (rationalCost c ks.toFinset : WithTop ℚ≥0) =
        staticValue q p (realWeight ∘ c) s := by
  obtain ⟨hn, hh, hm⟩ := cheapest_spec cols
    (hitsTest_iff (q := q) (p := p) (s := s)) e
  refine ⟨hn, hh, ?_⟩
  rw [staticValue_eq]
  refine le_antisymm (le_minCost ?_) ?_
  · intro t ht
    rw [← interpret_rationalCost]
    exact interpret_mono realWeight_mono (WithTop.coe_le_coe.mpr (hm t ht))
  · rw [interpret_rationalCost]
    exact minCost_le _ hh

end Static

variable [DecidableEq U]

/-- Theorem 21.20. Executable adaptive optimization with rational weights.
The first component is the score or infinity and the second is a finite tree. -/
def optimize (q : ∀ j : J, U → A j) (p : U → Z) (c : J → ℚ≥0)
    (us : List U) (js : List J) (s : Finset U) : WithTop ℚ≥0 × Tree A Z :=
  search q p c us js s.card s

/-- Theorem 21.20. Exact rational computation of the unrestricted adaptive
value, including impossibility. -/
theorem optimize_value (q : ∀ j : J, U → A j) (p : U → Z) (c : J → ℚ≥0)
    (rows : ∀ x ∈ s, x ∈ us) (cols : ∀ j, j ∈ js) :
    interpret realWeight (optimize q p c us js s).1 = value q p (realWeight ∘ c) s :=
  search_eq_value realWeight_mono q p c rows cols le_rfl

/-- §21.10. A failed adaptive calculation precludes every correct
history rule, and every such obstruction is detected by the calculation. -/
theorem optimize_top_iff (rows : ∀ x ∈ s, x ∈ us) (cols : ∀ j, j ∈ js) :
    (optimize q p c us js s).1 = ⊤ ↔ ¬ ∃ r, Correct (restricted q s) (goal p s) r := by
  rw [← value_eq_top_iff (realWeight ∘ c), ← optimize_value q p c rows cols,
    interpret_eq_top_iff]

/-- Theorem 21.20. A finite adaptive result supplies an optimal tree and
a budgeted classifier giving the exact output on every input. -/
theorem optimize_spec [DecidableEq J] (rows : ∀ x ∈ s, x ∈ us) (cols : ∀ j, j ∈ js)
    (finite : (optimize q p c us js s).1 ≠ ⊤) :
    Correct (restricted q s) (goal p s) (optimize q p c us js s).2.compile ∧
      worstCost (restricted q s) (optimize q p c us js s).2.compile (realWeight ∘ c) =
        value q p (realWeight ∘ c) s ∧
      ∀ x ∈ s, execute (optimize q p c us js s).2.compile (fun j => q j x) [] s.card =
        some (p x) := by
  apply search_optimal realWeight_mono rows cols le_rfl
  rw [← optimize_value q p c rows cols]
  exact lt_top_iff_ne_top.mpr (mt interpret_eq_top_iff.mp finite)

end SHIGURE.Query.DecisionTree
