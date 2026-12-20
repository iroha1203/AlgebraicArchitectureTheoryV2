import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Optimal

/-! # Original matrix guarantees for the affine optimization

Proposition 20.26, minimality, prices, and persistent failures.

## Implementation notes

The optimization uses the product formulation of Setting 20.24. The
results below compare the returned choices directly with all the
selected matrix tests. Conversely an obstruction supplies a counterexample
at each selection, with identical original candidate coordinates.
-/

namespace SHIGURE.LocalVisibility.Affine.Menu

open scoped NNRat
universe r i d j
variable {R : Type r} [CommRing R] {I : Type i} {E : Type d} {J : Type j}
variable [LinearOrder I] [Fintype E] [LinearOrder E] [Fintype J] [LinearOrder J]
variable {D : Data R I E} (M : Menu D J) {c : J → ℚ≥0}

/-- The very same selections remain minimal and optimal with respect
to the original simultaneous matrix tests. -/
def matrixAnswers
    (a : Supplement.Completions (M.toMenu.Sufficient D.e (fun _ => {0})) c) :
    Supplement.Completions M.Good c where
  reduced := a.reduced
  minimal := ⟨(M.good_iff_sufficient _).mpr a.minimal.1,
    fun t ht => a.minimal.2 ((M.good_iff_sufficient t).mp ht)⟩
  least := a.least
  optimal := ⟨(M.good_iff_sufficient _).mpr a.optimal.1,
    fun t ht => a.optimal.2 t ((M.good_iff_sufficient t).mp ht)⟩

/-- The same unseparable failure is available as an actual matrix
counterexample for any selection, including the full selection. -/
def failureAt (b : M.toMenu.Obstruction D.e (fun _ => {0})) (t : Finset J) :
    D.Failure (M.localMatrix t) (M.sharedMatrix t) :=
  M.failureOfResidual t (M.toMenu.remaining D.e _ b t)

/-- Reinterpreting each matrix witness as an initial failure always
returns the very same pair or family. -/
theorem failureAt_original (b : M.toMenu.Obstruction D.e (fun _ => {0})) (t : Finset J) :
    (M.residualOfFailure t (M.failureAt b t)).val = b.val := by
  rcases b with ⟨p | x, h⟩ <;> rfl

section Computation

variable [IsDomain R] [DecidableEq R] [Fintype I] (s : Smith.Strategy R)
variable (c : J → ℚ≥0)

/-- Proposition 20.26. Give both inclusion-minimal outputs and the full
price comparison with every sufficient matrix choice. -/
theorem optimal_outputs (h : ∃ t, M.Good t) :
    ∃ a, M.complete s c = .inl a ∧ Minimal M.Good a.reduced ∧ Minimal M.Good a.least ∧
      ∀ t, M.Good t → Supplement.cost c a.least ≤ Supplement.cost c t ∧
        (Supplement.cost c a.least = Supplement.cost c t → a.least.card ≤ t.card) := by
  obtain ⟨a, ha⟩ := (M.complete_success_iff s c).mpr h
  let ans := M.matrixAnswers a
  exact ⟨a, ha, ans.minimal, ans.optimal.minimal,
    fun t ht => ⟨ans.optimal.minimum_cost t ht, ans.optimal.minimum_card t ht⟩⟩

/-- The failure of every completion is certified by an actual failure
with an empty finite separation set. -/
theorem obstruction_output (h : ¬ ∃ t, M.Good t) :
    ∃ b, M.complete s c = .inr b ∧ M.toMenu.separators b.val = ∅ ∧
      ∀ t, (M.residualOfFailure t (M.failureAt b t)).val = b.val := by
  obtain ⟨b, hb⟩ := (M.complete_failure_iff s c).mpr
    (fun hf => h ⟨Finset.univ, hf⟩)
  exact ⟨b, hb, M.toMenu.obstruction_empty D.e _ b, M.failureAt_original b⟩

/-- No initial failure means no readings need be bought, even in the
presence of zero-price candidates. -/
theorem empty_outputs (h : M.Good ∅) :
    ∃ a, M.complete s c = .inl a ∧ a.reduced = ∅ ∧ a.least = ∅ ∧
      Supplement.cost c a.reduced = 0 ∧ Supplement.cost c a.least = 0 := by
  obtain ⟨a, ha⟩ := (M.complete_success_iff s c).mpr ⟨_, h⟩
  exact ⟨a, ha, (M.matrixAnswers a).empty h⟩

end Computation
end SHIGURE.LocalVisibility.Affine.Menu
