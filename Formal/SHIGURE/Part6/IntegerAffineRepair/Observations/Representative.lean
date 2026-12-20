import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Kernel
import Formal.SHIGURE.Part6.RepairObservation.Effective.Selected

/-! # Execution on the selected integer and residue replies

Theorem 21.25, representative and output computation.

## Implementation notes

Lift exactly the requested coordinates to integers and fill the unused
positions with zero. The already verified solver uses only the selected
coordinates, so this is the same computation as decoding any full
history with those entries. The decision guarantee needs only the first
kernel test. Numerical correctness uses the second one.
-/

namespace SHIGURE.Correction.Effective

open Smith
universe j
variable {J : Type j} [LinearOrder J] {n p q k : ℕ}

namespace Rows

variable (O : Rows ℤ J n) (S : Finset J)

/-- Lift a vector of responses at just the selected coordinates. -/
def liftReplies (y : ∀ j : S, O.Answer j.val) : J → ℤ :=
  pad S (fun j => O.liftAnswer j.val (y j))

/-- The lifted equation represents exactly the supplied observation tuple. -/
theorem matches_liftReplies_iff (y : ∀ j : S, O.Answer j.val) (v : Fin n → ℤ) :
    O.Matches S (O.liftReplies S y) v ↔ O.observe S v = y := by
  constructor
  · intro h
    funext j
    apply (O.ask_eq_iff j.val v (y j)).mpr
    have hm := h j.val j.property
    rw [liftReplies, pad_mem _ _ _ j.property] at hm
    exact hm
  · intro h j hj
    rw [liftReplies, pad_mem _ _ _ hj]
    exact (O.ask_eq_iff j v _).mp (congrFun h ⟨j, hj⟩)

end Rows

namespace Data

variable (P : Data ℤ n p q k) (O : Rows ℤ J n) (S : Finset J)

/-- An extension of the selected history yields exactly the same output. -/
theorem output_liftReplies_eq (z : ∀ j, O.Answer j) :
    P.output integerStrategy O S (O.liftReplies S (O.selected S z)) =
      P.output integerStrategy O S (O.decode z) := by
  apply P.output_eq_of
  intro j hj
  rw [Rows.liftReplies, Rows.pad_mem _ _ _ hj]
  rfl

variable (y : ∀ j : S, O.Answer j.val)

/-- The representative computation detects precisely the unrealizable tuples. -/
theorem representative_lift_none_iff :
    P.representative integerStrategy O S (O.liftReplies S y) = none ↔
      ¬ ∃ v ∈ P.F, O.observe S v = y := by
  simp only [P.representative_none_iff, O.matches_liftReplies_iff]

/-- Every returned representative really lies in the requested observation fiber. -/
theorem representative_lift_some {v}
    (h : P.representative integerStrategy O S (O.liftReplies S y) = some v) :
    v ∈ P.F ∧ O.observe S v = y := by
  obtain ⟨hv, hm⟩ := P.representative_some _ _ _ _ h
  exact ⟨hv, (O.matches_liftReplies_iff _ _ _).mp hm⟩

/-- Correctness of the computed decision on the actual selected observations. -/
theorem output_decision_observe (h : P.decisionFailure integerStrategy O S = none)
    {v} (hv : v ∈ P.F) (hy : O.observe S v = y) :
    P.E.Decision v (P.output integerStrategy O S (O.liftReplies S y)).isSome :=
  P.output_decision _ _ _ _ ((P.decisionFailure_none_iff _ _ _).mp h) hv
    ((O.matches_liftReplies_iff _ _ _).mpr hy)

/-- Correctness of the actual correction vector or failure symbol. -/
theorem output_numerical_observe (h : P.numericalFailure integerStrategy O S = none)
    {v} (hv : v ∈ P.F) (hy : O.observe S v = y) :
    P.E.Valid v (P.output integerStrategy O S (O.liftReplies S y)) :=
  P.output_numerical _ _ _ _ ((P.numericalFailure_none_iff _ _ _).mp h) hv
    ((O.matches_liftReplies_iff _ _ _).mpr hy)

end Data
end SHIGURE.Correction.Effective
