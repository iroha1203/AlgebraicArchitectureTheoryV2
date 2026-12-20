import Formal.SHIGURE.Part6.RepairObservation.Plans.Tables
import Formal.SHIGURE.Part6.RepairObservation.Effective.Scalar

/-! # From the original scalar matrices to the two different outcomes

## Implementation notes

Proposition 21.9. No information is known, and no questions are
permitted. We run the two search constructions on the same equation
h = v. Their outcomes differ over every effective field. The negative
case checks the actual pair produced by elimination.
-/

namespace SHIGURE.Correction.Effective.Scalar

open Matrix Smith Query Query.Decision

universe r
variable (K : Type r) [Field K] [DecidableEq K]

local notation "I" => (1 : Mat K 1 1)
local notation "L" => (0 : Mat K 0 1)
local notation "A" => (0 : Matrix Empty (Fin 1) K)
local notation "Q" => ask (inputs L 0) (probes A)

/-- The decision program terminates immediately with the positive reply. -/
theorem decision_program :
    ∃ r, solveDecision I I 0 L 0 A [] (fun j => j.elim) = .inr ([], r) ∧
      r [] = some (.inr true) := by
  cases h : solveDecision I I 0 L 0 A [] (fun j => j.elim) with
  | inl pair =>
    obtain ⟨v, u⟩ := pair
    have bad := (solveDecision_negative _ _ _ _ _ _ _ _ h).2.2.2.2.2.2.2.1
    exact (bad (solvable K (v + u))).elim
  | inr plan =>
    obtain ⟨js, r⟩ := plan
    have ok := (solveDecision_positive _ _ _ _ _ _ _ _ h).1
    cases js with
    | cons j _ => cases j
    | nil =>
      obtain ⟨is, z, run, hz⟩ := ok ⟨0, Matrix.zero_mulVec _⟩
      have ez : z = true := hz.mpr (solvable K 0)
      subst z
      cases is with
      | cons j _ => cases j
      | nil => exact ⟨r, rfl, runs_nil_iff.mp run⟩

omit [DecidableEq K] in
/-- A procedure attempting the numerical task would be forced to return
the same vector at zero and one. -/
theorem no_program :
    ¬ ∃ r, Correct Q (fun v => (problem I I 0).Valid v.val) r := by
  rintro ⟨r, hr⟩
  obtain ⟨js, z, run, hz⟩ := hr ⟨0, Matrix.zero_mulVec _⟩
  have one : (problem I I 0).Valid 1 z :=
    hr.valid_of_agree (y := ⟨1, Matrix.zero_mulVec _⟩) run (fun j => j.elim)
  cases z with
  | none => exact hz (solvable K 0)
  | some a =>
    have e : (0 : Fin 1 → K) = 1 :=
      ((equation K 0 a).mp hz).symm.trans ((equation K 1 a).mp one)
    exact zero_ne_one (congrFun e 0)

/-- The actual numerical algorithm produces a nonzero displacement and a
pair of inputs that cannot share any correction. -/
theorem numerical_counterexample :
    ∃ v u, solveNumerical I I 0 L 0 A [] (fun j => j.elim) = .inl (v, u) ∧ u ≠ 0 ∧
      ¬ ∃ z, (data K).E.Valid v z ∧ (data K).E.Valid (v + u) z := by
  cases h : solveNumerical I I 0 L 0 A [] (fun j => j.elim) with
  | inl pair =>
    obtain ⟨v, u⟩ := pair
    obtain ⟨_, _, _, _, _, _, _, ne, fail⟩ := solveNumerical_negative _ _ _ _ _ _ _ _ h
    rw [Matrix.one_mulVec] at ne
    exact ⟨v, u, rfl, ne, fail⟩
  | inr plan =>
    obtain ⟨js, r⟩ := plan
    exact (no_program K ⟨r, (solveNumerical_positive _ _ _ _ _ _ _ _ h).1⟩).elim

end SHIGURE.Correction.Effective.Scalar
