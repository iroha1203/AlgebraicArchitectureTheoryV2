import Formal.SHIGURE.Part6.RepairObservation.Restore.DecisionSolver

/-! # Opposite outcomes without any permitted questions

## Implementation notes

Use the one-coordinate equation of Proposition 21.9 and change only
its differential. When the equation is h = v, the decision procedure
succeeds immediately even though a numerical procedure cannot exist.
For 0 = v, zero and one force different decisions on the same empty
history, so search must return an actual counterexample.
-/

namespace SHIGURE.Correction.DecisionExample
open Query.Decision

variable (k : Type*) [Field k] [DecidableEq k]

local notation "V" => Fin 1 → k
local notation "A" => LinearEquiv.refl k (V)
local notation "test" => (fun E : Correction k (V) (V) (V) =>
  solveDecisionInCoordinates E A A A A 0 0 (fun j : Empty => Empty.elim j) [] (fun j => Empty.elim j))

/-- The algorithm returns the zero-query positive rule on h = v.
An alleged failure would produce an insoluble finite equation. -/
theorem immediate :
    let E : Correction k (V) (V) (V) := ⟨LinearMap.id, LinearMap.id, 0⟩
    ∃ r, test E = .inr ([], r) ∧ r [] = some (.inr true) := by
  intro E
  have yes (v : V) : E.Solvable v := ⟨v, (zero_add v).symm⟩
  cases h : test E with
  | inl p =>
    obtain ⟨x, u⟩ := p
    have mat := (E.solveDecisionInCoordinates_inl_iff A A A A 0 0 _ _ _ _ _).mp h
    have bad := (Effective.solveDecision_negative _ _ _ _ _ _ _ _ mat).2.2.2.2.2.2.2.1
    exact (bad ((E.solvable_inCoordinates_iff A A A (x + u)).mpr (yes _))).elim
  | inr p =>
    obtain ⟨js, r⟩ := p
    cases js with
    | cons j _ => cases j
    | nil =>
      obtain ⟨z, run, _, ok⟩ := E.solveDecisionInCoordinates_runs A A A A 0 0 _ _ _ h ⟨0, rfl⟩
      rw [ok.mpr (yes 0)] at run
      exact ⟨r, rfl, runs_nil_iff.mp run⟩

/-- The same search on 0 = v is forced to return two indistinguishable
points. This excludes the positive branch even for an infinite field. -/
theorem rejection :
    let E : Correction k (V) (V) (V) := ⟨0, LinearMap.id, 0⟩
    ∃ x u, test E = .inl (x, u) := by
  intro E
  cases h : test E with
  | inl p => exact ⟨p.1, p.2, rfl⟩
  | inr p =>
    obtain ⟨js, r⟩ := p
    cases js with
    | cons j _ => cases j
    | nil =>
      obtain ⟨z, x, _, ok⟩ := E.solveDecisionInCoordinates_runs A A A A 0 0 _ _ _ h ⟨0, rfl⟩
      obtain ⟨w, y, _, hw⟩ := E.solveDecisionInCoordinates_runs A A A A 0 0 _ _ _ h ⟨1, rfl⟩
      have eq : w = z :=
        Sum.inr.inj (Option.some.inj ((runs_nil_iff.mp y).symm.trans (runs_nil_iff.mp x)))
      obtain ⟨_, impossible⟩ := hw.mp (eq.trans (ok.mpr ⟨0, (zero_add 0).symm⟩))
      have bad : (0 : V) = 1 := impossible.trans (zero_add _)
      exact (zero_ne_one (congrFun bad 0)).elim

end SHIGURE.Correction.DecisionExample
