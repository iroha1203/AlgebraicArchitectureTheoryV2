import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Optimal
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-! # Weighted deterministic observations

Setting 21.19 and the common optimality argument of Theorems 21.21 and
21.23. The validity relation also allows the choice of repairs in §21.14.

## Implementation notes

A weight is a finite nonnegative real, including zero. Extended nonnegative
reals model the empty infimum and unbounded execution costs. For arbitrary
query types we use infima. Attainment of the static minimum for real
weights uses the finiteness of the query type in §21.10. Finiteness of
the input type is unnecessary for the reference-input argument.
-/

namespace SHIGURE.Query.Decision

open scoped NNReal ENNReal

universe u v w z
variable {J : Type v} {A : J → Type w} {U : Type u} {Z : Type z}

/-- Setting 21.19. Charge every occurrence of a question in execution order. -/
noncomputable def runCost (c : J → ℝ≥0) (js : List J) : ℝ≥0∞ :=
  (js.map fun j => (c j : ℝ≥0∞)).sum

/-- Setting 21.19. Charge each question in a static set exactly once. -/
noncomputable def setCost (c : J → ℝ≥0) (s : Finset J) : ℝ≥0∞ :=
  ∑ j ∈ s, (c j : ℝ≥0∞)

/-- §21.10. Supremal weighted cost of a rule, counting every repetition. -/
noncomputable def worstCost (q : ∀ j : J, U → A j) (r : Rule A Z)
    (c : J → ℝ≥0) : ℝ≥0∞ :=
  worst q r (runCost c)

/-- §21.10. Optimal worst weighted cost over correct adaptive procedures. -/
noncomputable def adaptiveCost (q : ∀ j : J, U → A j) (valid : U → Z → Prop)
    (c : J → ℝ≥0) : ℝ≥0∞ :=
  adaptive q valid (runCost c)

/-- §21.10. Infimum of prices of finite sets satisfying the given condition. -/
noncomputable def minCost (c : J → ℝ≥0) (P : Finset J → Prop) : ℝ≥0∞ :=
  minValue (setCost c) P

/-- §21.10. Static optimum for a decoder choosing one valid output per fiber. -/
noncomputable def staticCost (q : ∀ j : J, U → A j) (valid : U → Z → Prop)
    (c : J → ℝ≥0) : ℝ≥0∞ :=
  minCost c (fun s => Selects (observe q s) valid)

variable {q : ∀ j : J, U → A j} {valid valid' : U → Z → Prop} {r : Rule A Z}
variable {P Q : Finset J → Prop} {b : ℝ≥0∞} {c : J → ℝ≥0}

/-- API for a leaf. No questions incur zero cost. -/
theorem runCost_nil (c : J → ℝ≥0) : runCost c [] = 0 := rfl

/-- API for an internal node. The next question adds its full weight. -/
theorem runCost_cons (c : J → ℝ≥0) (j : J) (js : List J) :
    runCost c (j :: js) = c j + runCost c js := by
  simp only [runCost, List.map_cons, List.sum_cons]

/-- API identifying the extended set price with a finite sum of real weights. -/
theorem setCost_eq_coe (c : J → ℝ≥0) (s : Finset J) :
    setCost c s = ((∑ j ∈ s, c j : ℝ≥0) : ℝ≥0∞) :=
  ENNReal.coe_finset_sum.symm

/-- §21.10. Discarding repetitions cannot increase the price of a run. -/
theorem setCost_le_runCost [DecidableEq J] (c : J → ℝ≥0) (js : List J) :
    setCost c js.toFinset ≤ runCost c js := by
  induction js with
  | nil => simp only [List.toFinset_nil, setCost, Finset.sum_empty, runCost_nil, le_rfl]
  | cons j js ih =>
    rw [runCost_cons, List.toFinset_cons]
    by_cases hj : j ∈ js.toFinset
    · rw [Finset.insert_eq_of_mem hj]
      exact ih.trans le_add_self
    · change (∑ k ∈ insert j js.toFinset, (c k : ℝ≥0∞)) ≤ _
      rw [Finset.sum_insert hj]
      exact add_le_add le_rfl ih

/-- §21.10. A fixed schedule pays the exact static price. -/
theorem runCost_toList (c : J → ℝ≥0) (s : Finset J) :
    runCost c s.toList = setCost c s :=
  Finset.sum_map_toList s (fun j => (c j : ℝ≥0∞))

/-- API for charging one particular execution to a rule. -/
theorem Runs.runCost_le_worstCost {x : U} {js : List J} {z : Z}
    (e : Runs q r x [] js z) (c : J → ℝ≥0) : runCost c js ≤ worstCost q r c :=
  e.le_worst (runCost c)

/-- API for a worst-cost upper bound over all runs of a rule. -/
theorem worstCost_le_iff :
    worstCost q r c ≤ b ↔ ∀ x js z, Runs q r x [] js z → runCost c js ≤ b :=
  worst_le_iff

/-- API for an adaptive lower bound against every correct procedure. -/
theorem le_adaptiveCost (h : ∀ r, Correct q valid r → b ≤ worstCost q r c) :
    b ≤ adaptiveCost q valid c :=
  le_adaptive h

/-- API for an adaptive upper bound from an actual correct rule. -/
theorem Correct.adaptiveCost_le (hc : Correct q valid r) (c : J → ℝ≥0) :
    adaptiveCost q valid c ≤ worstCost q r c :=
  hc.adaptive_le (runCost c)

/-- API for proving an upper bound using one actual run per input. -/
theorem adaptiveCost_le_of_runs (r : Rule A Z) (h : ∀ x, ∃ js z,
    Runs q r x [] js z ∧ valid x z ∧ runCost c js ≤ b) :
    adaptiveCost q valid c ≤ b :=
  adaptive_le_of_runs r h

/-- Setting 21.19. Empty input has worst cost zero for every rule. -/
theorem worstCost_of_isEmpty [IsEmpty U] (q : ∀ j : J, U → A j) (r : Rule A Z)
    (c : J → ℝ≥0) : worstCost q r c = 0 :=
  worst_of_isEmpty q r (runCost c)

/-- Theorem 21.20. The empty problem has value zero even with no available outputs. -/
theorem adaptiveCost_of_isEmpty [IsEmpty U] (q : ∀ j : J, U → A j) (valid : U → Z → Prop)
    (c : J → ℝ≥0) : adaptiveCost q valid c = 0 :=
  adaptive_of_isEmpty q valid (runCost c)

/-- §§21.10, 21.11. A constant valid output, including a common failure
answer on entirely infeasible data, costs zero. -/
theorem adaptiveCost_zero (q : ∀ j : J, U → A j) (c : J → ℝ≥0) (z : Z)
    (h : ∀ x, valid x z) : adaptiveCost q valid c = 0 :=
  bot_unique (adaptive_le_nil q (runCost c) z h)

/-- API for a lower bound over all admissible finite sets. -/
theorem le_minCost (h : ∀ s, P s → b ≤ setCost c s) : b ≤ minCost c P :=
  le_minValue h

/-- API for using one admissible set as a cost upper bound. -/
theorem minCost_le (c : J → ℝ≥0) {s : Finset J} (hs : P s) : minCost c P ≤ setCost c s :=
  minValue_le (setCost c) hs

/-- API for comparing costs when a kernel condition is weakened. -/
theorem minCost_mono (c : J → ℝ≥0) (h : ∀ s, P s → Q s) :
    minCost c Q ≤ minCost c P :=
  minValue_mono (setCost c) h

/-- §21.10. Every actual static set has finite cost. -/
theorem minCost_eq_top_iff : minCost c P = ∞ ↔ ¬ ∃ s, P s := by
  apply minValue_eq_top_iff
  intro s
  rw [setCost_eq_coe]
  exact ENNReal.coe_ne_top

/-- §§21.10, 21.11. A finite query type and at least one admissible set
suffice to attain the real-valued minimum. -/
theorem exists_minCost [Finite J] (c : J → ℝ≥0) (h : ∃ s, P s) :
    ∃ s, P s ∧ setCost c s = minCost c P := by
  classical
  letI := Fintype.ofFinite J
  let sets := Finset.univ.filter P
  have mem (s : Finset J) : s ∈ sets ↔ P s :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht, hm⟩ := sets.exists_min_image (setCost c) ⟨s, (mem s).mpr hs⟩
  exact ⟨t, (mem t).mp ht, le_antisymm (le_minCost fun a ha => hm a ((mem a).mpr ha))
    (minCost_le c ((mem t).mp ht))⟩

/-- §21.10. Fixed schedules give the universal static upper bound. -/
theorem adaptiveCost_le_staticCost (q : ∀ j : J, U → A j) (valid : U → Z → Prop)
    (c : J → ℝ≥0) : adaptiveCost q valid c ≤ staticCost q valid c :=
  adaptive_le_minValue q valid (fun s => Selects (observe q s) valid) (fun _ h => h)
    (fun s => (runCost_toList c s).le)

/-- §21.10. Convert static selection into an equivalent criterion such as
hitting every separated pair or satisfying a kernel inclusion. -/
theorem staticCost_eq_minCost (q : ∀ j : J, U → A j) (valid : U → Z → Prop)
    (c : J → ℝ≥0) (P : Finset J → Prop)
    (e : ∀ s : Finset J, Selects (observe q s) valid ↔ P s) :
    staticCost q valid c = minCost c P :=
  congrArg (minCost c) (funext fun s => propext (e s))

open scoped Classical in
/-- Shared weighted optimum argument of Theorems 21.21 and 21.23.
The lower bound concerns all correct adaptive rules, including repeats. -/
theorem adaptiveCost_eq_minCost (q : ∀ j : J, U → A j) (valid : U → Z → Prop)
    (c : J → ℝ≥0) (x : U) (P : Finset J → Prop)
    (lower : ∀ (s : Finset J) t, (∀ y, observe q (s : Set J) x = observe q s y →
      valid y t) → P s)
    (upper : ∀ s, P s → Selects (observe q s) valid) :
    adaptiveCost q valid c = minCost c P :=
  adaptive_eq_minValue q valid x P lower upper (setCost_le_runCost c)
    (fun s => (runCost_toList c s).le)

/-- §§21.10, 21.11. The finite weighted optimum is attained whenever the
static characterization holds and there is an admissible finite set. -/
theorem exists_optimal_cost [Finite J] (upper : ∀ s, P s → Selects (observe q s) valid)
    (opt : adaptiveCost q valid c = minCost c P) (h : ∃ s, P s) :
    ∃ r, Correct q valid r ∧ worstCost q r c = adaptiveCost q valid c := by
  obtain ⟨s, hs, e⟩ := exists_minCost c h
  refine exists_optimal_rule (s := s) (charge := runCost c) (upper s hs) ?_
  exact ((runCost_toList c s).trans (e.trans opt.symm)).le

/-- §21.14. The validity implication lets the original adaptive procedures
serve unchanged in the enlarged scope. -/
theorem adaptiveCost_mono (q : ∀ j : J, U → A j) (c : J → ℝ≥0)
    (h : ∀ x z, valid x z → valid' x z) : adaptiveCost q valid' c ≤ adaptiveCost q valid c :=
  adaptive_mono q (runCost c) h

/-- §21.14. The same implication also preserves every static choice. -/
theorem staticCost_mono (q : ∀ j : J, U → A j) (c : J → ℝ≥0)
    (h : ∀ x z, valid x z → valid' x z) : staticCost q valid' c ≤ staticCost q valid c :=
  minCost_mono c fun _ hs => selects_mono_valid hs h

end SHIGURE.Query.Decision
