import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Weighted

/-! # Executable upper bounds for the weighted optimum

## Implementation notes

The output tree must give a valid run at its quoted cost on every real
input. This direction needs only coverage of the input rows. Even a
search with too few columns or a small depth budget implements any
finite price that it reports. The reverse inequality uses full column
coverage and a sufficient budget separately.
-/

namespace SHIGURE.Query.DecisionTree

open Decision
open scoped NNReal ENNReal

universe u v w z k
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z} {K : Type k}
variable [DecidableEq U] [DecidableEq J] [DecidableEq Z] [∀ j, DecidableEq (A j)]
variable [AddMonoid K] [LinearOrder K] [OrderBot K]
variable {q : ∀ j : J, U → A j} {p : U → Z} {s : Finset U} {us : List U} {js : List J}
variable {f : K →+ ℝ≥0} {c : J → K} {n : ℕ}

/-- API for a correct zero-step execution at any constant nonempty state. -/
theorem search_runs_uniform (f : K →+ ℝ≥0) (q : ∀ j : J, U → A j) (c : J → K)
    (js : List J) (n : ℕ) (rows : ∀ x ∈ s, x ∈ us) (h : Uniform p s)
    {x : U} (hx : x ∈ s) :
    ∃ ks, Runs q (search q p c us js n s).2.compile x [] ks (p x) ∧
      ks.length ≤ n ∧ runCost (f ∘ c) ks ≤ interpret f (search q p c us js n s).1 := by
  rw [search_uniform h, terminal_eq rows h hx]
  exact ⟨[], runs_leaf _ _ _, Nat.zero_le _, bot_le⟩

/-- Theorem 21.20, upper bound. The generated tree issues at most the
budgeted number of questions, returns the required output, and pays
no more than the computed value at every actual input. -/
theorem search_runs (hm : Monotone f) (rows : ∀ x ∈ s, x ∈ us)
    (finite : interpret f (search q p c us js n s).1 < ∞) {x : U} (hx : x ∈ s) :
    ∃ ks, Runs q (search q p c us js n s).2.compile x [] ks (p x) ∧
      ks.length ≤ n ∧ runCost (f ∘ c) ks ≤ interpret f (search q p c us js n s).1 := by
  induction n generalizing s with
  | zero =>
    by_cases h : Uniform p s
    · exact search_runs_uniform f q c js 0 rows h hx
    rw [search, if_neg h] at finite
    exact (lt_irrefl ∞ finite).elim
  | succ n ih =>
    by_cases h : Uniform p s
    · exact search_runs_uniform f q c js _ rows h hx
    cases e : chooseSplit q c js s (search q p c us js n) with
    | none =>
      rw [search_none h e] at finite
      exact (lt_irrefl ∞ finite).elim
    | some j =>
      rw [search_some h e] at finite ⊢
      have hy : q j x ∈ replies q s j := mem_replies.mpr ⟨x, hx, rfl⟩
      have hx' : x ∈ fiber q s j (q j x) := mem_fiber.mpr ⟨hx, rfl⟩
      have lim := child_cost_le hm c (search q p c us js n) hy
      have childFin := lt_of_le_of_lt (le_add_self.trans lim) finite
      obtain ⟨ks, run, len, cost⟩ := ih (s := fiber q s j (q j x))
        (fun a ha => rows a (mem_fiber.mp ha).1) childFin hx'
      refine ⟨j :: ks, ?_, Nat.succ_le_succ len, ?_⟩
      · exact (runs_node_iff (child := fun y : replies q s j =>
          (search q p c us js n (fiber q s j y.val)).2) hy).mpr run
      · rw [runCost_cons]
        exact (add_le_add le_rfl cost).trans lim

/-- Theorem 21.20. The finite price is realized by a correct rule with
the stated bound under the original worst-cost semantics. -/
theorem search_sound (hm : Monotone f) (rows : ∀ x ∈ s, x ∈ us)
    (finite : interpret f (search q p c us js n s).1 < ∞) :
    Correct (restricted q s) (goal p s) (search q p c us js n s).2.compile ∧
      worstCost (restricted q s) (search q p c us js n s).2.compile (f ∘ c) ≤
        interpret f (search q p c us js n s).1 := by
  apply correct_and_worst_le
  intro x hx
  obtain ⟨ks, run, _, cost⟩ := search_runs hm rows finite hx
  exact ⟨ks, run, cost⟩

/-- Theorem 21.20. An explicit finite budget suffices for executing the
constructed history rule, with access only to the unknown input's replies. -/
theorem execute_search (hm : Monotone f) (rows : ∀ x ∈ s, x ∈ us)
    (finite : interpret f (search q p c us js n s).1 < ∞) {x : U} (hx : x ∈ s) :
    execute (search q p c us js n s).2.compile (fun j => q j x) [] n = some (p x) := by
  obtain ⟨_, run, len, _⟩ := search_runs hm rows finite hx
  exact run.execute_eq len

omit [DecidableEq J] in
/-- API for the value upper bound. Choosing decidable equality on query
names for the compiled rule is immaterial to the value. -/
theorem value_le_search (hm : Monotone f) (q : ∀ j : J, U → A j) (p : U → Z)
    (c : J → K) (js : List J) (n : ℕ) (rows : ∀ x ∈ s, x ∈ us) :
    value q p (f ∘ c) s ≤ interpret f (search q p c us js n s).1 := by
  classical
  rcases eq_top_or_lt_top (interpret f (search q p c us js n s).1) with h | h
  · exact le_top.trans h.ge
  obtain ⟨hc, bound⟩ := search_sound hm rows h
  exact (hc.adaptiveCost_le _).trans bound

end SHIGURE.Query.DecisionTree
