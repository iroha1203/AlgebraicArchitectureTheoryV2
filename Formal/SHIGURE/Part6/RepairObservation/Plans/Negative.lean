import Formal.SHIGURE.Part6.RepairObservation.Plans.Branches
import Formal.SHIGURE.Part6.RepairObservation.Plans.Counterexample
import Formal.SHIGURE.Part6.RepairObservation.Plans.Minimum

/-! # Certifying failure of the entire field search

## Implementation notes

Proposition 21.9. On rejection we use the computed witness for the
entire menu. The origin of the known fiber, the solvable input and
the hidden displacement are each found by elimination. In particular
the supplied pair refers to the original coordinates of the problem.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith Query Query.Decision Query.Enumeration

universe r j
variable {K : Type r} [Field K] [DecidableEq K] {n p q l : ℕ}
  {J : Type j} [LinearOrder J] (D : Mat K q p) (B : Mat K q n) (b : Fin q → K)
  (L : Mat K l n) (s : Fin l → K) (A : Matrix J (Fin n) K)
variable (cols : List J) (all : ∀ j, j ∈ cols)

/-- Recover the computed anchor and displacement for the decision problem. -/
def decisionPair : Option ((Fin n → K) × (Fin n → K)) :=
  (known D B b L s).bind fun P =>
    P.decisionWitness (fieldStrategy K) (linearRows A) cols.toFinset

/-- The same computation with the stronger test for a common correction. -/
def numericalPair : Option ((Fin n → K) × (Fin n → K)) :=
  (known D B b L s).bind fun P =>
    P.numericalWitness (fieldStrategy K) (linearRows A) cols.toFinset

local notation "E" => problem D B b

include all in
/-- Failure of the global decision search produces two inputs with identical
answers to every question and opposite decisions. -/
theorem decisionPlan_counterexample (h : decisionPlan D B b L s A cols = none) :
    ∃ v u, decisionPair D B b L s A cols = some (v, u) ∧
      L *ᵥ v = s ∧ L *ᵥ u = 0 ∧ L *ᵥ (v + u) = s ∧ A *ᵥ u = 0 ∧
      A *ᵥ (v + u) = A *ᵥ v ∧ (E).Solvable v ∧ ¬ (E).Solvable (v + u) ∧
      (E).direction u ≠ 0 := by
  have bad := (fieldDecision_decodes D B b L s A).failure all h
  cases e : known D B b L s with
  | none => rw [(field_empty D B b L s A e).1] at bad; cases bad
  | some P =>
    rw [(field_of_known D B b L s A e).1] at bad
    obtain ⟨v, u, pair, hide, fail⟩ :=
      P.rejected_decision (fieldStrategy K) (linearRows A) (fun _ => id) cols bad
    obtain ⟨hv, hw, _, sol, hn⟩ := P.decisionWitness_some _ _ _ pair
    obtain ⟨hl, ha⟩ := (known_hidden_iff D B b L s A _ e u).mp hide
    have za : A *ᵥ u = 0 := funext fun j => ha j (List.mem_toFinset.mpr (all j))
    rw [(known_some _ _ _ _ _ e).2.2.2.2] at hv hw
    have eq : P.E = E := known_equation _ _ _ _ _ e
    rw [← eq]
    refine ⟨v, u, ?_, hv, hl, hw, za, ?_, sol, hn, (P.E.direction_eq_zero u).not.mpr fail⟩
    · rw [decisionPair, e]
      exact pair
    · rw [Matrix.mulVec_add, za, add_zero]

include all in
/-- Failure of the numerical search gives two inputs with no common answer,
including the failure tag, even if they are both soluble. -/
theorem numericalPlan_counterexample (h : numericalPlan D B b L s A cols = none) :
    ∃ v u, numericalPair D B b L s A cols = some (v, u) ∧
      L *ᵥ v = s ∧ L *ᵥ u = 0 ∧ L *ᵥ (v + u) = s ∧ A *ᵥ u = 0 ∧
      A *ᵥ (v + u) = A *ᵥ v ∧ (E).Solvable v ∧ B *ᵥ u ≠ 0 ∧
      ¬ ∃ z, (E).Valid v z ∧ (E).Valid (v + u) z := by
  have bad := (fieldNumerical_decodes D B b L s A).failure all h
  cases e : known D B b L s with
  | none => rw [(field_empty D B b L s A e).2] at bad; cases bad
  | some P =>
    rw [(field_of_known D B b L s A e).2] at bad
    obtain ⟨v, u, pair, hide, fail⟩ :=
      P.rejected_numerical (fieldStrategy K) (linearRows A) (fun _ => id) cols bad
    obtain ⟨hv, hw, _, sol, hn⟩ := P.numericalWitness_some _ _ _ pair
    obtain ⟨hl, ha⟩ := (known_hidden_iff D B b L s A _ e u).mp hide
    have za : A *ᵥ u = 0 := funext fun j => ha j (List.mem_toFinset.mpr (all j))
    rw [(known_some _ _ _ _ _ e).2.2.2.2] at hv hw
    have eq : P.E = E := known_equation _ _ _ _ _ e
    rw [eq] at sol hn fail
    refine ⟨v, u, ?_, hv, hl, hw, za, ?_, sol, fail, hn⟩
    · rw [numericalPair, e]
      exact pair
    · rw [Matrix.mulVec_add, za, add_zero]

end SHIGURE.Correction.Effective
