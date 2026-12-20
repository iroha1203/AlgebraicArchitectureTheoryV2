import Formal.SHIGURE.Part6.IntegerAffineRepair.Observations.Kernel
import Formal.SHIGURE.Part6.RepairObservation.Effective.Witness

/-! # Integral counterexample pairs with identical replies

Theorem 21.25, certificates of failed observation tests.

## Implementation notes

The solver obtains its own solvable anchor and hidden displacement
from integer equations. Their sum gives a second actual input. Agreement
is in the selected product of the response groups, so the same pair also
gives an identical answer at each individual selected label.
-/

namespace SHIGURE.Correction.Effective.Data

open Smith
universe j
variable {J : Type j} [LinearOrder J] {n p q k : ℕ}
variable (P : Data ℤ n p q k) (O : Rows ℤ J n) (S : Finset J)

/-- The returned pair gives the same answers but opposite decisions. -/
theorem decisionWitness_observe {v u}
    (h : P.decisionWitness integerStrategy O S = some (v, u)) :
    v ∈ P.F ∧ v + u ∈ P.F ∧ O.observe S v = O.observe S (v + u) ∧
      P.E.Solvable v ∧ ¬ P.E.Solvable (v + u) := by
  obtain ⟨hv, hu, hm, hs, hn⟩ := P.decisionWitness_some _ _ _ h
  exact ⟨hv, hu, ((O.observe_iff_matches _ _ _).mpr hm).symm, hs, hn⟩

/-- The returned pair admits no common correction or common failure symbol. -/
theorem numericalWitness_observe {v u}
    (h : P.numericalWitness integerStrategy O S = some (v, u)) :
    v ∈ P.F ∧ v + u ∈ P.F ∧ O.observe S v = O.observe S (v + u) ∧
      P.E.Solvable v ∧ ¬ ∃ z, P.E.Valid v z ∧ P.E.Valid (v + u) z := by
  obtain ⟨hv, hu, hm, hs, hn⟩ := P.numericalWitness_some _ _ _ h
  exact ⟨hv, hu, ((O.observe_iff_matches _ _ _).mpr hm).symm, hs, hn⟩

/-- Failure of the first kernel condition at a family containing a
solvable point always produces a concrete pair. -/
theorem decisionWitness_exists (hs : ∃ v ∈ P.F, P.E.Solvable v)
    (h : ¬ (P.N ⊓ LinearMap.ker (O.observe S).toIntLinearMap).map P.E.B ≤
      LinearMap.range P.E.D) :
    ∃ v u, P.decisionWitness integerStrategy O S = some (v, u) := by
  obtain ⟨a, ha⟩ := (P.anchor_exists_iff integerStrategy).mpr hs
  cases he : P.decisionFailure integerStrategy O S with
  | none => exact (h ((P.decisionFailure_iff_observe O S).mp he)).elim
  | some u => exact ⟨_, u, P.decisionWitness_of_results _ _ _ ha he⟩

/-- Failure of the second kernel condition yields a numerical pair. -/
theorem numericalWitness_exists (hs : ∃ v ∈ P.F, P.E.Solvable v)
    (h : ¬ P.N ⊓ LinearMap.ker (O.observe S).toIntLinearMap ≤ LinearMap.ker P.E.B) :
    ∃ v u, P.numericalWitness integerStrategy O S = some (v, u) := by
  obtain ⟨a, ha⟩ := (P.anchor_exists_iff integerStrategy).mpr hs
  cases he : P.numericalFailure integerStrategy O S with
  | none => exact (h ((P.numericalFailure_iff_observe O S).mp he)).elim
  | some u => exact ⟨_, u, P.numericalWitness_of_results _ _ _ ha he⟩

end SHIGURE.Correction.Effective.Data
