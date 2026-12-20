import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Cost
import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Static

/-! # Optimality from one reference input

## Implementation notes

Theorems 20.7, 21.6, 21.21 and 21.23 have the same two steps. A correct
run at a reference input forces a necessary condition on its distinct
questions. Every finite set satisfying that condition gives a fixed
schedule. Keeping the two implications separate allows an algebraic
criterion to be substituted directly for the static test, without
assuming that every adaptive problem is static.
-/

namespace SHIGURE.Query.Decision

universe u v w z c
variable {J : Type v} {A : J → Type w} {U : Type u} {Z : Type z}
variable {C : Type c} [CompleteLattice C]
variable {q : ∀ j : J, U → A j} {valid : U → Z → Prop}
variable {charge : List J → C} {price : Finset J → C}

/-- API for the cost of a fixed schedule, even when the input is empty. -/
theorem exists_rule_le_of_selects (charge : List J → C) {s : Finset J}
    (hs : Selects (observe q (s : Set J)) valid) :
    ∃ r, Correct q valid r ∧ worst q r charge ≤ charge s.toList := by
  obtain ⟨r, h⟩ := exists_rule_of_selects hs
  refine ⟨r, ?_, worst_le_iff.mpr ?_⟩
  · intro x
    obtain ⟨z, hz⟩ := h x
    exact ⟨_, z, hz⟩
  · intro x js z e
    obtain ⟨_, e', _⟩ := h x
    exact le_of_eq (congrArg charge (e.unique e').1)

/-- §§20.4, 21.4. Every sufficient set gives an adaptive upper bound
by executing the static schedule on each input. -/
theorem adaptive_le_minValue (q : ∀ j : J, U → A j) (valid : U → Z → Prop)
    (P : Finset J → Prop) (upper : ∀ s, P s → Selects (observe q s) valid)
    (once : ∀ s, charge s.toList ≤ price s) :
    adaptive q valid charge ≤ minValue price P := by
  apply le_minValue
  intro s hs
  obtain ⟨r, hc, hr⟩ := exists_rule_le_of_selects charge (s := s) (upper s hs)
  exact (hc.adaptive_le charge).trans (hr.trans (once s))

open scoped Classical in
/-- §§20.4, 21.4, 21.10. The price of a cheapest admissible set bounds
even one particular correct rule's worst execution from below. -/
theorem Correct.minValue_le_worst {r : Rule A Z} (hc : Correct q valid r)
    (x : U) (P : Finset J → Prop)
    (lower : ∀ (s : Finset J) t, (∀ y, observe q (s : Set J) x = observe q s y →
      valid y t) → P s)
    (dedup : ∀ js : List J, price js.toFinset ≤ charge js) :
    minValue price P ≤ worst q r charge := by
  obtain ⟨js, _, e, _⟩ := hc x
  exact (minValue_le price (hc.forces e P lower)).trans ((dedup js).trans (e.le_worst charge))

open scoped Classical in
/-- Shared optimum theorem. The benchmark run supplies the lower bound
even if the competing correct rules have unbounded running lengths. -/
theorem adaptive_eq_minValue (q : ∀ j : J, U → A j) (valid : U → Z → Prop)
    (x : U) (P : Finset J → Prop)
    (lower : ∀ (s : Finset J) t, (∀ y, observe q (s : Set J) x = observe q s y →
      valid y t) → P s)
    (upper : ∀ s, P s → Selects (observe q s) valid)
    (dedup : ∀ js : List J, price js.toFinset ≤ charge js)
    (once : ∀ s, charge s.toList ≤ price s) :
    adaptive q valid charge = minValue price P :=
  le_antisymm (adaptive_le_minValue q valid P upper once)
    (le_adaptive fun _ hc => hc.minValue_le_worst x P lower dedup)

/-- API for attaining an adaptive optimum when an admissible finite set
meets the lower bound. -/
theorem exists_optimal_rule {s : Finset J} (hs : Selects (observe q (s : Set J)) valid)
    (bound : charge s.toList ≤ adaptive q valid charge) :
    ∃ r, Correct q valid r ∧ worst q r charge = adaptive q valid charge := by
  obtain ⟨r, hc, hr⟩ := exists_rule_le_of_selects charge hs
  exact ⟨r, hc, le_antisymm (hr.trans bound) (hc.adaptive_le charge)⟩

end SHIGURE.Query.Decision
