import Formal.SHIGURE.Part6.RepairObservation.Effective.Representative

/-! # Computed correction and decision for actual replies

Proposition 21.9 and Theorem 21.25, execution of a selected test.

## Implementation notes

First compute a representative for the replies, then solve the original
correction equation there. Inconsistent replies and an insoluble equation
both return the failure symbol. For replies arising from an input, the
decision test transports only the Boolean result while the stronger
numerical test transports the whole correction.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith
universe r j
variable {R : Type r} [CommRing R] [IsDomain R] [DecidableEq R]
variable {n p q k : ℕ} {J : Type j} [LinearOrder J]
variable (P : Data R n p q k) (σ : Strategy R)

/-- Correct a given input, with failure denoting an insoluble equation. -/
def correct (v : Fin n → R) : Option (Fin p → R) :=
  (σ.reduce P.D).solve (P.target v)

/-- The equation solver gives a valid answer for the specified input. -/
theorem correct_valid (v) : P.E.Valid v (P.correct σ v) := by
  cases h : P.correct σ v with
  | none => exact ((σ.reduce P.D).solve_none_iff _).mp h
  | some x => exact (σ.reduce P.D).solve_some _ h

variable (O : Rows R J n) (S : Finset J) (y : J → R)

/-- Compute the actual output solely from the selected replies. -/
def output : Option (Fin p → R) :=
  (P.representative σ O S y).bind (P.correct σ)

omit [IsDomain R] in
/-- A selected reply is processed by first finding a representative
and then solving the correction equation at that point. -/
theorem output_eq_bind :
    P.output σ O S y = (P.representative σ O S y).bind (P.correct σ) := rfl

/-- Inconsistent replies do not produce a spurious correction. -/
theorem output_of_inconsistent (h : ¬ ∃ v ∈ P.F, O.Matches S y v) :
    P.output σ O S y = none := by
  rw [output, (P.representative_none_iff σ O S y).mpr h]
  rfl

/-- On the computed representative the returned numerical answer is always valid. -/
theorem output_valid {v} (h : P.representative σ O S y = some v) :
    P.E.Valid v (P.output σ O S y) := by
  rw [output, h]
  exact P.correct_valid σ v

/-- Under the decision kernel condition, the tag gives the correct answer
at the unknown input, even when no common numerical answer is possible. -/
theorem output_decision (h : ∀ u, P.Hidden O S u → P.E.B u ∈ LinearMap.range P.E.D)
    {v} (hv : v ∈ P.F) (hm : O.Matches S y v) :
    P.E.Decision v (P.output σ O S y).isSome := by
  obtain ⟨w, hw⟩ := P.representative_exists σ O S y hv hm
  obtain ⟨hf, hy⟩ := P.representative_some σ O S y hw
  have he : P.E.obstruction w = P.E.obstruction v := by
    rw [← sub_eq_zero, P.E.obstruction_sub, P.E.direction_eq_zero]
    exact h _ (P.hidden_sub O S hf hv hy hm)
  exact (P.E.decision_of_valid (P.output_valid σ O S y hw)).trans
    (by rw [P.E.solvable_iff, he, ← P.E.solvable_iff])

/-- Under the numerical kernel condition the entire result, including a
concrete correction when one exists, is valid at the unknown input. -/
theorem output_numerical (h : ∀ u, P.Hidden O S u → P.E.B u = 0)
    {v} (hv : v ∈ P.F) (hm : O.Matches S y v) :
    P.E.Valid v (P.output σ O S y) := by
  obtain ⟨w, hw⟩ := P.representative_exists σ O S y hv hm
  obtain ⟨hf, hy⟩ := P.representative_some σ O S y hw
  have he : P.E.rhs w = P.E.rhs v := by
    rw [← sub_eq_zero, P.E.rhs_sub]
    exact h _ (P.hidden_sub O S hf hv hy hm)
  exact (P.E.valid_congr he _).mp (P.output_valid σ O S y hw)

end SHIGURE.Correction.Effective.Data
