import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Elimination
import Formal.SHIGURE.Part6.RepairObservation.Plans.Outcome
import Formal.SHIGURE.Part6.RepairObservation.Plans.Negative

/-! # The field algorithms on arbitrary finite tables

## Implementation notes

Proposition 21.9. A table gives a list of question names together
with equality testing. The order required internally for elimination
is computed from the positions of the names. The output retains the
original names. The two alternatives are a pair of vectors and a
minimum schedule with an executable procedure.
-/

namespace SHIGURE.Correction.Effective

open Matrix Smith Query Query.Decision LocalVisibility.Affine

universe r j
variable {K : Type r} [Field K] [DecidableEq K] {n p q l : ℕ}
  {J : Type j} [DecidableEq J] (D : Mat K q p) (B : Mat K q n) (b : Fin q → K)
  (L : Mat K l n) (s : Fin l → K) (A : Matrix J (Fin n) K)
variable (cols : List J) (all : ∀ j, j ∈ cols)

/-- Decision algorithm, returning a counterexample or a procedure. -/
def solveDecision (all : ∀ j, j ∈ cols) :
    ((Fin n → K) × (Fin n → K)) ⊕ (List J × Rule (fun _ : J => K) Bool) :=
  letI := tableOrder cols all
  outcome (decisionPlan D B b L s A cols) (fun _ => decisionPair D B b L s A cols)
    fun h => by
      obtain ⟨v, u, e, _⟩ := decisionPlan_counterexample D B b L s A cols all h
      exact ⟨v, u, e⟩

/-- Numerical algorithm with an actual failure pair on rejection. -/
def solveNumerical (all : ∀ j, j ∈ cols) :
    ((Fin n → K) × (Fin n → K)) ⊕ (List J × Rule (fun _ : J => K) (Option (Fin p → K))) :=
  letI := tableOrder cols all
  outcome (numericalPlan D B b L s A cols) (fun _ => numericalPair D B b L s A cols)
    fun h => by
      obtain ⟨v, u, e, _⟩ := numericalPlan_counterexample D B b L s A cols all h
      exact ⟨v, u, e⟩

local notation "Q" => ask (inputs L s) (probes A)
local notation "E" => problem D B b

/-- The returned Boolean program is correct and its budget is optimal. -/
theorem solveDecision_positive {js r} (h : solveDecision D B b L s A cols all = .inr (js, r)) :
    Correct Q (fun v => (E).Decision v.val) r ∧
      worstCount Q r = js.length ∧ worstCount Q r =
        adaptiveCount Q (fun v => (E).Decision v.val) := by
  letI := tableOrder cols all
  exact (decisionPlan_some D B b L s A cols all ((outcome_positive _ _ _ _).mp h)).2.2.2

/-- The same guarantee for the generated numerical program. -/
theorem solveNumerical_positive {js r}
    (h : solveNumerical D B b L s A cols all = .inr (js, r)) :
    Correct Q (fun v => (E).Valid v.val) r ∧
      worstCount Q r = js.length ∧ worstCount Q r =
        adaptiveCount Q (fun v => (E).Valid v.val) := by
  letI := tableOrder cols all
  exact (numericalPlan_some D B b L s A cols all ((outcome_positive _ _ _ _).mp h)).2.2.2

/-- A returned pair certifies the absence of every adaptive decision rule. -/
theorem solveDecision_negative {v u} (h : solveDecision D B b L s A cols all = .inl (v, u)) :
    (¬ ∃ r, Correct Q (fun w => (E).Decision w.val) r) ∧
      L *ᵥ v = s ∧ L *ᵥ u = 0 ∧ L *ᵥ (v + u) = s ∧ A *ᵥ u = 0 ∧
      A *ᵥ (v + u) = A *ᵥ v ∧ (E).Solvable v ∧ ¬ (E).Solvable (v + u) ∧
      (E).direction u ≠ 0 := by
  letI := tableOrder cols all
  obtain ⟨bad, pair⟩ := (outcome_negative _ _ _ _).mp h
  obtain ⟨x, y, e, ok⟩ := decisionPlan_counterexample D B b L s A cols all bad
  cases Option.some.inj (e.symm.trans pair)
  exact ⟨(decisionPlan_none _ _ _ _ _ _ cols all).mp bad, ok⟩

/-- A numerical counterexample rules out every adaptive rule, even rules
allowed to choose arbitrarily among several valid numerical outputs. -/
theorem solveNumerical_negative {v u}
    (h : solveNumerical D B b L s A cols all = .inl (v, u)) :
    (¬ ∃ r, Correct Q (fun w => (E).Valid w.val) r) ∧
      L *ᵥ v = s ∧ L *ᵥ u = 0 ∧ L *ᵥ (v + u) = s ∧ A *ᵥ u = 0 ∧
      A *ᵥ (v + u) = A *ᵥ v ∧ (E).Solvable v ∧ B *ᵥ u ≠ 0 ∧
      ¬ ∃ z, (E).Valid v z ∧ (E).Valid (v + u) z := by
  letI := tableOrder cols all
  obtain ⟨bad, pair⟩ := (outcome_negative _ _ _ _).mp h
  obtain ⟨x, y, e, ok⟩ := numericalPlan_counterexample D B b L s A cols all bad
  cases Option.some.inj (e.symm.trans pair)
  exact ⟨(numericalPlan_none _ _ _ _ _ _ cols all).mp bad, ok⟩

end SHIGURE.Correction.Effective
