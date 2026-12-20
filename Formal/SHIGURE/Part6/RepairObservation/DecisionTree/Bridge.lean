import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Restriction
import Formal.SHIGURE.Part6.RepairObservation.DecisionTree.Tree

/-! # Finite decision trees for arbitrary terminating rules

## Implementation notes

Theorem 21.20 starts with the same unrestricted history rules as
Theorem 21.6. Finitely many inputs give a finite maximum of the lengths
of their executions. Truncation at this depth retains every real path
and branches only on the finite image of a readout. No normalization
of repeated queries is needed for this comparison.
-/

namespace SHIGURE.Query.DecisionTree

open Decision
open scoped NNReal ENNReal

universe u v w z
variable {U : Type u} {J : Type v} {A : J → Type w} {Z : Type z}
variable {q : ∀ j : J, U → A j} {p : U → Z} {s : Finset U} {r : Rule A Z}

/-- §21.10. Pointwise termination gives a uniform bound on a finite
candidate set, even for zero-priced questions. -/
theorem exists_depth (hc : Correct (restricted q s) (goal p s) r) :
    ∃ n : ℕ, ∀ x ∈ s, ∃ js, Runs q r x [] js (p x) ∧ js.length ≤ n := by
  let path := fun x : s => (correct_iff.mp hc x.val x.property).choose
  refine ⟨Finset.univ.sup (fun x : s => (path x).length), fun x hx => ?_⟩
  exact ⟨path ⟨x, hx⟩, (correct_iff.mp hc x hx).choose_spec,
    Finset.le_sup (f := fun y : s => (path y).length) (Finset.mem_univ (⟨x, hx⟩ : s))⟩

section Truncation

variable [∀ j, DecidableEq (A j)]

/-- §21.10. Expand a rule to the given depth on realized replies only. -/
def truncate (q : ∀ j : J, U → A j) : ℕ → Finset U → Rule A Z → Tree A Z
  | 0, _, r => .leaf ((r []).bind Sum.getRight?)
  | n + 1, s, r =>
    match r [] with
    | none => .leaf none
    | some (.inr z) => .leaf (some z)
    | some (.inl j) => .node j (replies q s j) (fun a =>
        truncate q n (fiber q s j a.val) (after r j a.val))

/-- API for an actual run within the truncation depth. Every repeated
query survives in the same order. -/
theorem runs_truncate [DecidableEq J] {x : U} {js : List J} {z : Z} {n : ℕ} (hx : x ∈ s)
    (run : Runs q r x [] js z) (len : js.length ≤ n) :
    Runs q (truncate q n s r).compile x [] js z := by
  induction js generalizing n r s with
  | nil =>
    have d := runs_nil_iff.mp run
    cases n <;> rw [truncate, d] <;> exact runs_leaf q x z
  | cons j js ih =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ len).elim
    | succ n =>
      have d := (runs_cons_iff.mp run).1
      have hy : q j x ∈ replies q s j := mem_replies.mpr ⟨x, hx, rfl⟩
      have hx' : x ∈ fiber q s j (q j x) := mem_fiber.mpr ⟨hx, rfl⟩
      rw [truncate, d]
      exact (runs_node_iff (child := fun a : replies q s j =>
        truncate q n (fiber q s j a.val) (after r j a.val)) hy).mpr
          (ih hx' ((runs_step_iff d).mp run) (Nat.le_of_succ_le_succ len))

end Truncation

open scoped Classical in
/-- Theorem 21.20. The union of the finite executions is representable
by a finite tree with exactly the same questions and final outputs on
all real inputs, irrespective of costs. -/
theorem exists_equivalent_tree (hc : Correct (restricted q s) (goal p s) r) :
    ∃ tree : Tree A Z, Correct (restricted q s) (goal p s) tree.compile ∧
      ∀ x ∈ s, ∀ js z, Runs q tree.compile x [] js z ↔ Runs q r x [] js z := by
  obtain ⟨n, h⟩ := exists_depth hc
  refine ⟨truncate q n s r, correct_iff.mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨js, run, len⟩ := h x hx
    exact ⟨js, runs_truncate hx run len⟩
  · intro x hx js z
    obtain ⟨ks, e, len⟩ := h x hx
    have t := runs_truncate hx e len
    constructor
    · intro run
      obtain ⟨rfl, rfl⟩ := run.unique t
      exact e
    · intro run
      obtain ⟨rfl, rfl⟩ := run.unique e
      exact t

section FullTable

variable [Fintype U]

/-- Setting 21.19. On the full candidate table, the restriction of
correctness is equivalent to querying the original type itself. -/
theorem correct_univ_iff :
    Correct (restricted q Finset.univ) (goal p Finset.univ) r ↔
      Correct q (fun x z => p x = z) r := by
  rw [correct_iff]
  constructor
  · intro h x
    obtain ⟨js, e⟩ := h x (Finset.mem_univ _)
    exact ⟨js, p x, e, rfl⟩
  · intro h x _
    obtain ⟨js, _, e, rfl⟩ := h x
    exact ⟨js, e⟩

/-- Setting 21.19. Reindexing the full table leaves every rule's worst
cost unchanged, including all repeated queries. -/
theorem worstCost_univ (q : ∀ j : J, U → A j) (r : Rule A Z) (c : J → ℝ≥0) :
    worstCost (restricted q Finset.univ) r c = worstCost q r c := by
  apply le_antisymm
  · exact worstCost_le_iff.mpr fun _ _ _ e =>
      (runs_restricted_iff.mp e).runCost_le_worstCost c
  · exact worstCost_le_iff.mpr fun x _ _ e => runCost_le_worst (Finset.mem_univ x) e c

/-- Theorem 21.20. The recursive problem on the full set computes exactly
the adaptive optimum of the original readouts and output. -/
theorem value_univ (q : ∀ j : J, U → A j) (p : U → Z) (c : J → ℝ≥0) :
    value q p c Finset.univ = adaptiveCost q (fun x z => p x = z) c := by
  apply le_antisymm
  · apply le_adaptiveCost
    intro r hc
    rw [← worstCost_univ]
    exact (correct_univ_iff.mpr hc).adaptiveCost_le c
  · apply le_adaptiveCost
    intro r hc
    rw [worstCost_univ]
    exact (correct_univ_iff.mp hc).adaptiveCost_le c

/-- Setting 21.19. Static admissibility on the full set is Theorem 20.4
for the original input type and selected product of queries. -/
theorem selects_univ_iff {t : Set J} :
    Selects (observe (restricted q Finset.univ) t) (goal p Finset.univ) ↔
      Sufficient (observe q t) p := by
  rw [show goal p Finset.univ = (fun x z => p x.val = z) from rfl, selects_eq_iff]
  constructor
  · intro h x y e
    exact h (a := ⟨x, Finset.mem_univ _⟩) (b := ⟨y, Finset.mem_univ _⟩) e
  · exact fun h x y e => h (a := x.val) (b := y.val) e

/-- Theorem 21.20. The static optimum also agrees with the original
unrestricted input type when all candidates are present. -/
theorem staticValue_univ (q : ∀ j : J, U → A j) (p : U → Z) (c : J → ℝ≥0) :
    staticValue q p c Finset.univ = staticCost q (fun x z => p x = z) c := by
  apply staticCost_eq_minCost
  intro t
  exact selects_univ_iff.trans (selects_eq_iff _ p).symm

end FullTable

end SHIGURE.Query.DecisionTree
