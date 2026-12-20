import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Examples
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Generated
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Prices

/-! # A deletion pass can retain a more expensive public reading

Theorem 20.25, the distinction between the two minimizations.

## Implementation notes

On the same two Boolean patches as in `Examples`, one candidate
publishes the bit and the other its complement. Each reading is
applied to the shared coordinate and copied to both endpoints.
Their observations distinguish exactly the same pairs. Deleting
the cheaper candidate first thus keeps the more expensive one.
-/

namespace SHIGURE.LocalVisibility.Supplement.Prices

open Examples
open scoped NNRat

/-- Two different shared observations of the same overlap. -/
def readings (j : Bool) : Reading (fun _ : Bool => Bool) (fun _ : Unit => Bool) Bool :=
  .overlap () (fun x => if j then x else !x)

/-- The input to the finite table algorithm, including the two copies. -/
abbrev priced := Menu.ofReadings silent readings

/-- This menu satisfies the shared extraction condition of Setting 20.24. -/
theorem available : priced.Available :=
  Menu.ofReadings_available silent readings Examples.available.1

/-- The chosen observation, at either price, determines the shared bit. -/
theorem reflects (j x y : Bool)
    (h : (if j then x else !x) = (if j then y else !y)) : x = y := by
  cases j <;> simpa using h

/-- Each candidate resolves all initial failures, of both kinds. -/
theorem separates (b : priced.Failure eval ok) (j : Bool) : priced.Separates b j := by
  cases b with
  | inl p =>
    rcases p with ⟨i, ⟨⟨x, y⟩, _, h⟩⟩
    intro he
    apply h
    cases i
    · exact reflects j x y (Option.some.inj (congrArg (fun z => z.2.1 () rfl) he))
    · exact reflects j x y (Option.some.inj (congrArg (fun z => z.2.2 () rfl) he))
  | inr x =>
    refine ⟨(), fun he => x.property.2 ?_⟩
    rintro ⟨⟩
    exact reflects j _ _ (Option.some.inj he)

/-- The test in `Prices.deletion` and `Prices.cheaper` is exactly
sufficiency for this pair of shared instructions. -/
theorem sufficient_eq : priced.Sufficient eval ok = enough := by
  funext s
  apply propext
  rw [Menu.sufficient_iff_separates]
  constructor
  · intro h
    obtain ⟨j, hj, _⟩ := h (.inl pair)
    cases j
    · exact Or.inr hj
    · exact Or.inl hj
  · rintro (h | h) b
    · exact ⟨true, h, separates b true⟩
    · exact ⟨false, h, separates b false⟩

/-- The order of deletion leaves the expensive candidate in this
menu, irrespective of the particular implementation of the test. -/
theorem expensive (d : DecidablePred (priced.Sufficient eval ok)) :
    byDeletion (priced.Sufficient eval ok) d [true, false] = {false} := by
  revert d
  rw [sufficient_eq]
  intro d
  rw [Subsingleton.elim d test]
  exact deletion

/-- The price optimum among actual sufficient publications is unique. -/
theorem cheapest {s} (hs : Optimal (priced.Sufficient eval ok) price s) : s = {true} := by
  rw [sufficient_eq] at hs
  have ht : enough {true} := Or.inl (Finset.mem_singleton_self _)
  have hsub : {true} ⊆ s := by
    rcases hs.sufficient with h | h
    · exact Finset.singleton_subset_iff.mpr h
    · have hc := (cost_mono price (Finset.singleton_subset_iff.mpr h)).trans
        (hs.minimum_cost _ ht)
      rw [different_costs.2, different_costs.1] at hc
      exact (not_le_of_gt zero_lt_one hc).elim
  exact le_antisymm (hs.minimal.2 ht hsub) hsub

/-- With the original finite tables, the deletion output costs one
and the optimal output costs zero. Both are inclusion-minimal. -/
theorem different_outputs :
    ∃ a, Menu.solveReadings silent readings eval ok table [true, false] cover price = .inl a ∧
      a.reduced = {false} ∧ a.least = {true} ∧
      cost price a.least < cost price a.reduced := by
  have hs : priced.Sufficient eval ok {true} := by
    rw [sufficient_eq]
    exact Or.inl (Finset.mem_singleton_self _)
  obtain ⟨a, ha⟩ := (Menu.solveReadings_success_iff silent readings eval ok table
    [true, false] cover price).mpr ⟨_, hs⟩
  have hl := cheapest a.optimal
  have hr : a.reduced = {false} := by
    unfold Menu.solveReadings Menu.solveTable Menu.solve at ha
    split at ha
    · cases Sum.inl.inj ha
      dsimp only [optimize]
      exact expensive _
    · contradiction
  refine ⟨a, ha, hr, hl, ?_⟩
  rw [hl, hr, different_costs.1, different_costs.2]
  exact zero_lt_one

end SHIGURE.LocalVisibility.Supplement.Prices
