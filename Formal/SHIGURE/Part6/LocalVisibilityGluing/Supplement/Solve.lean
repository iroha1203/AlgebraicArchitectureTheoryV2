import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Search
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Feasibility
import Mathlib.Data.Fintype.OfMap

/-! # Completion from finite candidate tables

Theorem 20.25, complete construction from the primitive input tables.

## Implementation notes

The input list of optional readings determines its own finite type
structure. We use the separation table for every decision, including
the test of the full list. The successful result carries the outputs
of deletion and of exhaustive weighted search. Failure retains the
initial internal pair or family that no reading can separate.
-/

namespace SHIGURE.LocalVisibility.Supplement.Menu

open scoped NNRat
universe i d x w j z
variable {I : Type i} {E : Type d} {X : I → Type x} {W : E → Type w} {J : Type j}
variable {S : Shared X W} (M : Menu S J) {Z : I → Type z}
variable (e : ∀ i, X i → Z i) (ok : ∀ i, Set (Z i))
variable (T : Table X)
variable [∀ i, DecidableEq (Z i)] [∀ i, DecidableEq (M.initial.localValue i)]
variable [Fintype E] [∀ d, DecidableEq (W d)] [∀ d, DecidableEq (M.initial.sharedValue d)]
variable [DecidableEq I] [∀ i, DecidablePred (· ∈ ok i)]
variable [∀ j i, DecidableEq ((M.extra j).localValue i)]
variable [∀ j d, DecidableEq ((M.extra j).sharedValue d)]
variable [DecidableEq J] (js : List J) (cover : ∀ j, j ∈ js)

/-- Enumerate all choices satisfying both requirements of Setting 20.24. -/
def tablePassing : List (Finset J) :=
  letI := Fintype.ofList js cover
  passing (M.Sufficient e ok) (M.tableDecision e ok T) js

/-- The enumeration uses the candidate list, with no extra closure requirements. -/
theorem mem_tablePassing (s : Finset J) :
    s ∈ M.tablePassing e ok T js cover ↔ M.Sufficient e ok s := by
  letI := Fintype.ofList js cover
  exact mem_passing _ (M.tableDecision e ok T) js cover s

variable (c : J → ℚ≥0)

/-- Theorem 20.25. Construct both minimal completions or exhibit the
full-selection failure from the finite tables. -/
def solveTable : Completions (M.Sufficient e ok) c ⊕ M.Obstruction e ok :=
  letI := Fintype.ofList js cover
  M.solve e ok (M.checkTable e ok T) js cover c

/-- Both answers are computed whenever any sufficient completion exists. -/
theorem solveTable_success_iff :
    (∃ a, M.solveTable e ok T js cover c = .inl a) ↔ ∃ s, M.Sufficient e ok s := by
  letI := Fintype.ofList js cover
  exact M.solve_success_iff e ok (M.checkTable e ok T) js cover c

/-- Infeasibility returns a concrete unseparated failure. -/
theorem solveTable_failure_iff :
    (∃ b, M.solveTable e ok T js cover c = .inr b) ↔ ¬ ∃ s, M.Sufficient e ok s := by
  letI := Fintype.ofList js cover
  exact M.solve_failure_iff e ok (M.checkTable e ok T) js cover c

/-- The obstruction returned upon impossibility has an empty separation
set, so the same original failure persists for every selection. -/
theorem solveTable_obstruction (h : ¬ ∃ s, M.Sufficient e ok s) :
    letI := Fintype.ofList js cover
    ∃ b, M.solveTable e ok T js cover c = .inr b ∧ M.separators b.val = ∅ := by
  letI := Fintype.ofList js cover
  obtain ⟨b, hb⟩ := (M.solveTable_failure_iff e ok T js cover c).mpr h
  exact ⟨b, hb, M.obstruction_empty e ok b⟩

/-- In the absence of any initial failure, both outputs are the empty
selection at zero cost, including for lists of zero-cost readings. -/
theorem solveTable_empty (h : M.failures e ok T = []) :
    ∃ a, M.solveTable e ok T js cover c = .inl a ∧
      a.reduced = ∅ ∧ a.least = ∅ ∧ cost c a.reduced = 0 ∧ cost c a.least = 0 := by
  have h₀ : M.Sufficient e ok ∅ := by
    apply (M.empty_iff_no_failure e ok).mpr
    exact ⟨fun b => List.not_mem_nil (h ▸ M.mem_failures e ok T b)⟩
  obtain ⟨a, ha⟩ := (M.solveTable_success_iff e ok T js cover c).mpr ⟨_, h₀⟩
  exact ⟨a, ha, a.empty h₀⟩

end SHIGURE.LocalVisibility.Supplement.Menu
