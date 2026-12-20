import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Branch

/-! # Executions on finite candidate subtypes

## Implementation notes

For Theorem 21.20 recursive calls change the candidate subtype but keep
the original input and readouts. We compare runs before and after this
restriction. The worst cost of a correct rule on nonempty finite data is
attained, by selecting one terminating run at each candidate and applying
the finite maximum principle. No common bound is part of correctness.
-/

namespace SHIGURE.Query.DecisionTree

open Decision
open scoped NNReal ENNReal

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable {q : ∀ j : J, U → A j} {p : U → Z} {s : Finset U} {r : Rule A Z}
variable {c : J → ℝ≥0} {b : ℝ≥0∞}

/-- API for changing the candidate type along a branch without changing
the history seen by the rule or the computed output. -/
theorem runs_restricted_iff {x : s} {h : History A} {js : List J} {z : Z} :
    Runs (restricted q s) r x h js z ↔ Runs q r x.val h js z := by
  induction js generalizing h with
  | nil => rw [runs_nil_iff, runs_nil_iff]
  | cons _ _ ih => rw [runs_cons_iff, runs_cons_iff, ih]; rfl

/-- API for correctness on the current state using runs on the original inputs. -/
theorem correct_iff :
    Correct (restricted q s) (goal p s) r ↔ ∀ x ∈ s, ∃ js, Runs q r x [] js (p x) := by
  constructor
  · intro h x hx
    obtain ⟨js, z, e, hz⟩ := h ⟨x, hx⟩
    change p x = z at hz
    rw [hz]
    exact ⟨js, runs_restricted_iff.mp e⟩
  · intro h x
    obtain ⟨js, e⟩ := h x.val x.property
    exact ⟨js, p x.val, runs_restricted_iff.mpr e, rfl⟩

/-- API bounding the parent cost below from a specific original input. -/
theorem runCost_le_worst {x : U} {js : List J} {z : Z} (hx : x ∈ s)
    (e : Runs q r x [] js z) (c : J → ℝ≥0) :
    runCost c js ≤ worstCost (restricted q s) r c :=
  ((runs_restricted_iff (s := s) (x := ⟨x, hx⟩)).mpr e).runCost_le_worstCost c

/-- API for proving both correctness and a worst cost upper bound from
a bounded valid execution at each candidate. -/
theorem correct_and_worst_le
    (h : ∀ x ∈ s, ∃ js, Runs q r x [] js (p x) ∧ runCost c js ≤ b) :
    Correct (restricted q s) (goal p s) r ∧ worstCost (restricted q s) r c ≤ b := by
  constructor
  · refine correct_iff.mpr ?_
    intro x hx
    obtain ⟨js, e, _⟩ := h x hx
    exact ⟨js, e⟩
  · apply worstCost_le_iff.mpr
    intro x js z e
    obtain ⟨ks, e', hb⟩ := h x.val x.property
    rw [((runs_restricted_iff.mp e).unique e').1]
    exact hb

/-- Theorem 21.20. Every correct history rule on a nonempty finite state
attains its worst cost on an actual finite run. -/
theorem worst_attained (hc : Correct (restricted q s) (goal p s) r)
    (hs : s.Nonempty) (c : J → ℝ≥0) :
    ∃ x ∈ s, ∃ js, Runs q r x [] js (p x) ∧
      worstCost (restricted q s) r c = runCost c js := by
  let path := fun x : s => (correct_iff.mp hc x.val x.property).choose
  have run (x : s) : Runs q r x.val [] (path x) (p x.val) :=
    (correct_iff.mp hc x.val x.property).choose_spec
  obtain ⟨y, hy⟩ := hs
  obtain ⟨x, _, hm⟩ := Finset.univ.exists_max_image (fun x : s => runCost c (path x))
    ⟨⟨y, hy⟩, Finset.mem_univ _⟩
  refine ⟨x.val, x.property, path x, run x, le_antisymm ?_
    (runCost_le_worst x.property (run x) c)⟩
  apply worstCost_le_iff.mpr
  intro u js z e
  rw [((runs_restricted_iff.mp e).unique (run u)).1]
  exact hm u (Finset.mem_univ _)

/-- A terminating run charges a finite sum of finite individual weights. -/
theorem runCost_lt_top (c : J → ℝ≥0) (js : List J) : runCost c js < ∞ := by
  induction js with
  | nil => rw [runCost_nil]; exact ENNReal.zero_lt_top
  | cons j js ih =>
    rw [runCost_cons]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ih⟩

/-- API for inferring a finite value from any correct rule on finite input. -/
theorem value_lt_top_of_correct (hc : Correct (restricted q s) (goal p s) r)
    (c : J → ℝ≥0) : value q p c s < ∞ := by
  by_cases h : Uniform p s
  · rw [value_uniform q c h]
    exact ENNReal.zero_lt_top
  obtain ⟨_, _, js, _, e⟩ := worst_attained hc (nonempty_of_not_uniform h) c
  exact lt_of_le_of_lt ((hc.adaptiveCost_le c).trans e.le) (runCost_lt_top c js)

/-- Theorem 21.20. The infinite adaptive value is equivalent to the
absence of a correct procedure on this finite state. -/
theorem value_eq_top_iff (c : J → ℝ≥0) :
    value q p c s = ∞ ↔ ¬ ∃ r, Correct (restricted q s) (goal p s) r := by
  refine ⟨?_, fun hn => adaptive_eq_top_of_no_correct hn (runCost c)⟩
  rintro top ⟨r, hc⟩
  exact (value_lt_top_of_correct hc c).ne top

end SHIGURE.Query.DecisionTree
