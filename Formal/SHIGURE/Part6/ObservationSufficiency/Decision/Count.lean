import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Optimal
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card

/-! # Optimal numbers of queries

## Implementation notes

Theorems 20.7 and 21.6 take minima in `ℕ∞`. A supremum in the same
order also accounts for correct rules with arbitrarily long finite runs.
The order on extended naturals ensures attainment for every nonempty
family, including infinite query types. Static sets and adaptive rules
are optimized separately and compared by replaying the reference input.
-/

namespace SHIGURE.Query.Decision

universe u v w z
variable {J : Type v} {A : J → Type w} {U : Type u} {Z : Type z}

/-- §20.4. Worst execution length of a rule, including repetitions. -/
noncomputable def worstCount (q : ∀ j : J, U → A j) (r : Rule A Z) : ℕ∞ :=
  worst q r (fun js => (js.length : ℕ∞))

/-- §§20.4, 21.4. Optimal worst execution length over correct rules. -/
noncomputable def adaptiveCount (q : ∀ j : J, U → A j) (valid : U → Z → Prop) : ℕ∞ :=
  adaptive q valid (fun js => (js.length : ℕ∞))

/-- Equation (21.7). Least admissible cardinality, with empty minimum equal to top. -/
noncomputable def minCount (P : Finset J → Prop) : ℕ∞ :=
  minValue (fun s => (s.card : ℕ∞)) P

/-- §21.8. Optimal number of queries fixed in advance. -/
noncomputable def staticCount (q : ∀ j : J, U → A j) (valid : U → Z → Prop) : ℕ∞ :=
  minCount (fun s : Finset J => Selects (observe q s) valid)

variable {q : ∀ j : J, U → A j} {valid : U → Z → Prop} {r : Rule A Z}
variable {P Q : Finset J → Prop} {n : ℕ∞}

/-- API bounding the worst count below by the length of a particular run. -/
theorem Runs.length_le_worstCount {x : U} {js : List J} {z : Z} (e : Runs q r x [] js z) :
    (js.length : ℕ∞) ≤ worstCount q r :=
  e.le_worst (fun ks => (ks.length : ℕ∞))

/-- API for a uniform bound over all executions of a rule. -/
theorem worstCount_le_iff :
    worstCount q r ≤ n ↔ ∀ x js z, Runs q r x [] js z → (js.length : ℕ∞) ≤ n :=
  worst_le_iff

/-- API for proving an adaptive count lower bound against every correct rule. -/
theorem le_adaptiveCount (h : ∀ r, Correct q valid r → n ≤ worstCount q r) :
    n ≤ adaptiveCount q valid :=
  le_adaptive h

/-- API for using an actual correct rule as a count upper bound. -/
theorem Correct.adaptiveCount_le (hc : Correct q valid r) :
    adaptiveCount q valid ≤ worstCount q r :=
  hc.adaptive_le (fun js => (js.length : ℕ∞))

/-- API for using one specific bounded execution at each input. -/
theorem adaptiveCount_le_of_runs (r : Rule A Z) (h : ∀ x, ∃ js z,
    Runs q r x [] js z ∧ valid x z ∧ (js.length : ℕ∞) ≤ n) :
    adaptiveCount q valid ≤ n :=
  adaptive_le_of_runs r h

/-- §§20.4, 21.4. If a correct rule exists, one realizes the adaptive optimum. -/
theorem exists_optimal_count (h : ∃ r, Correct q valid r) :
    ∃ r, Correct q valid r ∧ worstCount q r = adaptiveCount q valid := by
  haveI : Nonempty {r // Correct q valid r} := nonempty_subtype.mpr h
  obtain ⟨r, e⟩ := ENat.exists_eq_iInf (fun r : {r // Correct q valid r} => worstCount q r.val)
  exact ⟨r.val, r.property, e⟩

/-- API for a lower bound on every candidate in (21.7). -/
theorem le_minCount (h : ∀ s, P s → n ≤ (s.card : ℕ∞)) : n ≤ minCount P :=
  le_minValue h

/-- API for a feasible choice in (21.7). -/
theorem minCount_le {s : Finset J} (hs : P s) : minCount P ≤ (s.card : ℕ∞) :=
  minValue_le (fun t => (t.card : ℕ∞)) hs

/-- API for the inclusion comparison used for scope enlargement in §21.7. -/
theorem minCount_mono (h : ∀ s, P s → Q s) : minCount Q ≤ minCount P :=
  minValue_mono (fun s => (s.card : ℕ∞)) h

/-- §§20.4, 21.4. The empty case of the static cardinality formula. -/
theorem minCount_eq_top_iff : minCount P = ⊤ ↔ ¬ ∃ s, P s :=
  minValue_eq_top_iff (price := fun s : Finset J => (s.card : ℕ∞)) fun s => ENat.coe_ne_top s.card

/-- §§20.4, 21.4. The nonempty minimum is realized by a finite set. -/
theorem exists_minCount (h : ∃ s, P s) :
    ∃ s, P s ∧ (s.card : ℕ∞) = minCount P := by
  haveI : Nonempty {s // P s} := nonempty_subtype.mpr h
  obtain ⟨s, e⟩ := ENat.exists_eq_iInf (fun s : {s // P s} => (s.val.card : ℕ∞))
  exact ⟨s.val, s.property, e⟩

/-- §21.8. A fixed sufficient set is always available to an adaptive rule. -/
theorem adaptiveCount_le_staticCount (q : ∀ j : J, U → A j) (valid : U → Z → Prop) :
    adaptiveCount q valid ≤ staticCount q valid :=
  adaptive_le_minValue q valid (fun s => Selects (observe q s) valid) (fun _ h => h)
    (charge := fun js => (js.length : ℕ∞)) (price := fun s => (s.card : ℕ∞))
    (fun s => le_of_eq (congrArg Nat.cast (Finset.length_toList s)))

open scoped Classical in
/-- Shared count theorem for Theorems 20.7 and 21.6. One reference input
forces the condition on the distinct questions of every correct run. -/
theorem adaptiveCount_eq_minCount (q : ∀ j : J, U → A j) (valid : U → Z → Prop)
    (x : U) (P : Finset J → Prop)
    (lower : ∀ (s : Finset J) t, (∀ y, observe q (s : Set J) x = observe q s y →
      valid y t) → P s)
    (upper : ∀ s, P s → Selects (observe q s) valid) :
    adaptiveCount q valid = minCount P :=
  adaptive_eq_minValue q valid x P lower upper
    (charge := fun js => (js.length : ℕ∞)) (price := fun s => (s.card : ℕ∞))
    (fun js => ENat.coe_le_coe.mpr (List.toFinset_card_le js))
    (fun s => le_of_eq (congrArg Nat.cast (Finset.length_toList s)))

/-- §21.4. All impossible inputs have a common failure output, hence need
no observations. The same conclusion holds for any constant valid output. -/
theorem adaptiveCount_zero (q : ∀ j : J, U → A j) (z : Z) (h : ∀ x, valid x z) :
    adaptiveCount q valid = 0 :=
  bot_unique (adaptive_le_nil q (fun js => (js.length : ℕ∞)) z h)

/-- API for static count lower and upper bounds using the real observation image. -/
theorem staticCount_eq_minCount (q : ∀ j : J, U → A j) (valid : U → Z → Prop)
    (P : Finset J → Prop) (e : ∀ s : Finset J, Selects (observe q s) valid ↔ P s) :
    staticCount q valid = minCount P := by
  have hp : (fun s : Finset J => Selects (observe q s) valid) = P :=
    funext fun s => propext (e s)
  exact congrArg minCount hp

end SHIGURE.Query.Decision
