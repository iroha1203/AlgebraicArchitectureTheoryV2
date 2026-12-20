import Formal.SHIGURE.Part6.RepairObservation.Plans.Decoders
import Formal.SHIGURE.Part6.RepairObservation.Effective.Witness

/-! # Producing an anchor and a hidden displacement

## Implementation notes

Proposition 21.9 and Theorem 21.25. The computed negative outcome
contains enough data to exhibit two concrete inputs with identical
answers. Rejection cannot happen in the all-insoluble case. All
entries of the original matrix and the input generators stay fixed.
-/

namespace SHIGURE.Correction.Effective.Data

open Matrix Smith Query Query.Decision Query.Enumeration

universe r j a
variable {R : Type r} [CommRing R] [IsDomain R] [DecidableEq R]
  {n p q k : ℕ} {J : Type j} [LinearOrder J] {A : J → Type a}
  (P : Data R n p q k) (σ : Strategy R) (O : Rows R J n)
  (lift : ∀ j, A j → R)

/-- A rejected decision schedule supplies a feasible point together
with a direction hidden by its questions and changing feasibility. -/
theorem rejected_decision (js : List J) (h : P.decisionDecoder σ O lift js = none) :
    ∃ v u, P.decisionWitness σ O js.toFinset = some (v, u) ∧
      P.Hidden O js.toFinset u ∧ P.E.B u ∉ LinearMap.range P.E.D := by
  obtain ⟨⟨a, ha⟩, u, hu⟩ := (fromScan_none_iff _ _ _ _ _).mp h
  exact ⟨_, _, P.decisionWitness_of_results σ O _ ha hu, P.decisionFailure_some σ O _ hu⟩

/-- The numerical failure supplies a displacement changing the right
hand side, even when feasibility itself is constant. -/
theorem rejected_numerical (js : List J) (h : P.numericalDecoder σ O lift js = none) :
    ∃ v u, P.numericalWitness σ O js.toFinset = some (v, u) ∧
      P.Hidden O js.toFinset u ∧ P.E.B u ≠ 0 := by
  obtain ⟨⟨a, ha⟩, u, hu⟩ := (fromScan_none_iff _ _ _ _ _).mp h
  exact ⟨_, _, P.numericalWitness_of_results σ O _ ha hu, P.numericalFailure_some σ O _ hu⟩

end SHIGURE.Correction.Effective.Data
