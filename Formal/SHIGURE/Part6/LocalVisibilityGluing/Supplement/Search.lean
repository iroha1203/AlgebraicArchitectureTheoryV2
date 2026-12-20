import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Removal
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Weighted
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Certificate

/-! # Two constructions of minimal public completions

Theorem 20.25 and Proposition 20.26 for a computed test at each selection.

## Implementation notes

The two outputs can differ. The deletion pass uses its input order,
while the second computation compares every passing subset by exact
price and cardinality. Testing the full list first supplies either a
starting point for both constructions or an actual obstruction, without
using any classical choice in the algorithm.
-/

namespace SHIGURE.LocalVisibility.Supplement

open scoped NNRat
universe j
variable {J : Type j}

/-- The separate answers to the unweighted and weighted problems. -/
structure Completions (P : Finset J → Prop) (c : J → ℚ≥0) where
  /-- The set computed by repeated deletion. -/
  reduced : Finset J
  /-- No proper subset passes the test. -/
  minimal : Minimal P reduced
  /-- The choice returned by the full cost and cardinality search. -/
  least : Finset J
  /-- Price optimality and the specified tie-breaking rule. -/
  optimal : Optimal P c least

/-- If the empty selection suffices both algorithms return it, and
the total extra price of either answer is zero. -/
theorem Completions.empty {P : Finset J → Prop} {c : J → ℚ≥0}
    (a : Completions P c) (h : P ∅) :
    a.reduced = ∅ ∧ a.least = ∅ ∧ cost c a.reduced = 0 ∧ cost c a.least = 0 := by
  have he : a.reduced = ∅ := le_antisymm (a.minimal.2 h (Finset.empty_subset _))
    (Finset.empty_subset _)
  obtain ⟨hl, hz⟩ := a.optimal.empty h
  exact ⟨he, hl, he.symm ▸ cost_empty c, hz⟩

/-- Compute both outputs from a successful test on the full candidate table. -/
def optimize [DecidableEq J] (P : Finset J → Prop) (test : DecidablePred P)
    (mono : Monotone P) (js : List J) (cover : ∀ j, j ∈ js) (c : J → ℚ≥0)
    (pass : P js.toFinset) : Completions P c :=
  let a := weighted P test js c cover pass
  ⟨byDeletion P test js, byDeletion_minimal P test mono js pass, a.val, a.property⟩

namespace Menu

universe i d x w z
variable {I : Type i} {E : Type d} {X : I → Type x} {W : E → Type w}
variable {S : Shared X W} (M : Menu S J) {Z : I → Type z}
variable (e : ∀ i, X i → Z i) (ok : ∀ i, Set (Z i))

/-- The same effective completion interface for finite tables and
affine candidate families. -/
abbrev Check := ∀ s, M.Sufficient e ok s ⊕' M.Residual e ok s

variable [DecidableEq J] (check : M.Check e ok)
variable (js : List J) (cover : ∀ j, j ∈ js) (c : J → ℚ≥0)

/-- Theorem 20.25 and Proposition 20.26. Return both certified minimal choices, or
the pair or tuple that survives even the full public selection. -/
def solve : Completions (M.Sufficient e ok) c ⊕ M.Obstruction e ok :=
  match check js.toFinset with
  | .inl h => .inl (optimize (M.Sufficient e ok)
      (fun s => M.decisionOfCheck e ok s (check s)) (M.sufficient_mono e ok) js cover c h)
  | .inr b => .inr (M.obstructionOfFull e ok (fun j => List.mem_toFinset.mpr (cover j)) b)

/-- Either optimization problem succeeds precisely when some selection passes. -/
theorem solve_success_iff :
    (∃ a, M.solve e ok check js cover c = .inl a) ↔ ∃ s, M.Sufficient e ok s := by
  constructor
  · exact fun ⟨a, _⟩ => ⟨a.reduced, a.minimal.1⟩
  · intro h
    cases M.solve e ok check js cover c with
    | inl a => exact ⟨a, rfl⟩
    | inr b => exact (M.obstruction_invalid e ok b h).elim

/-- Impossibility always returns a specific failure of the actual initial data. -/
theorem solve_failure_iff :
    (∃ b, M.solve e ok check js cover c = .inr b) ↔ ¬ ∃ s, M.Sufficient e ok s := by
  constructor
  · exact fun ⟨b, _⟩ => M.obstruction_invalid e ok b
  · intro h
    cases M.solve e ok check js cover c with
    | inl a => exact (h ⟨a.least, a.optimal.sufficient⟩).elim
    | inr b => exact ⟨b, rfl⟩

end Menu
end SHIGURE.LocalVisibility.Supplement
