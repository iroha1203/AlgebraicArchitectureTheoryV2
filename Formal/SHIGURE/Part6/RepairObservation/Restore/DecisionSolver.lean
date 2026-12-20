import Formal.SHIGURE.Part6.RepairObservation.Restore.Decoder
import Formal.SHIGURE.Part6.RepairObservation.Linear.InputChange

/-! # A decision procedure in the original input space

## Implementation notes

Proposition 21.9. The finite search takes matrices of the four specified
charts. Keep the Boolean rule and all its query names. On failure
apply the inverse input chart to both the point and the displacement.
Thus the output can be used directly on the original equation. There
is no choice of a section of the differential in this algorithm.
-/

namespace SHIGURE.Correction
open Matrix Query Query.Decision Effective

variable {k X H Y I J : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
  [AddCommGroup I] [Module k I] {n d t l : ℕ}
  (E : Correction k X H Y) (a : X ≃ₗ[k] (Fin n → k))
  (b : H ≃ₗ[k] (Fin d → k)) (c : Y ≃ₗ[k] (Fin t → k))
  (i : I ≃ₗ[k] (Fin l → k)) (L : X →ₗ[k] I) (s : I) (query : J → X →ₗ[k] k)
  [DecidableEq k] [DecidableEq J] (cols : List J) (all : ∀ j, j ∈ cols)

local notation "search" => solveDecision (coordinateMatrix b c E.D) (coordinateMatrix a c E.B)
  (c E.b) (coordinateMatrix a i L) (i s) (coordinateRows a query) cols all

/-- Proposition 21.9. Return a counterexample in the original input
module or a procedure using only scalar replies. -/
def solveDecisionInCoordinates (all : ∀ j, j ∈ cols) :
    (X × X) ⊕ (List J × Rule (fun _ : J => k) Bool) :=
  (solveDecision (coordinateMatrix b c E.D) (coordinateMatrix a c E.B)
    (c E.b) (coordinateMatrix a i L) (i s) (coordinateRows a query) cols all).map
    (Prod.map a.symm a.symm) id

/-- The successful branch preserves the exact history rule, including
its behavior away from realized histories. -/
theorem solveDecisionInCoordinates_inr_iff (js r) :
    E.solveDecisionInCoordinates a b c i L s query cols all = .inr (js, r) ↔
      search = .inr (js, r) := by
  unfold solveDecisionInCoordinates
  cases search <;> simp

/-- Re-encoding the counterexample recovers both computed vectors. -/
theorem solveDecisionInCoordinates_inl_iff (v u : X) :
    E.solveDecisionInCoordinates a b c i L s query cols all = .inl (v, u) ↔
      search = .inl (a v, a u) := by
  unfold solveDecisionInCoordinates
  rcases search with ⟨x, y⟩ | p
  · simp [Prod.map, LinearEquiv.symm_apply_eq]
  · simp

/-- Actual runs use exactly the listed queries and recover the correct
answer within that budget on the original known fiber. -/
theorem solveDecisionInCoordinates_runs {js r}
    (plan : E.solveDecisionInCoordinates a b c i L s query cols all = .inr (js, r))
    (v : {v // L v = s}) :
    ∃ z, Runs (fun j (x : {v // L v = s}) => query j x.val) r v [] js z ∧
      execute r (fun j => query j v.val) [] js.length = some z ∧ E.Decision v.val z := by
  have mat := (E.solveDecisionInCoordinates_inr_iff a b c i L s query cols all js r).mp plan
  letI := LocalVisibility.Affine.tableOrder cols all
  letI : DecidableEq J := LinearOrder.toDecidableEq
  obtain ⟨z, run, _, ok⟩ := decisionPlan_runs _ _ _ _ _ _ cols
    ((outcome_positive _ _ _ _).mp mat) (coordinateInputs a i L s v)
  have h := (runs_on_input_iff (coordinateInputs a i L s)
    (q := ask (inputs (coordinateMatrix a i L) (i s)) (probes (coordinateRows a query)))
    (p := fun j (x : {v // L v = s}) => query j x.val)
    (fun j x => (coordinateInputs_probe a i L s query x j).symm) r v [] js z).mpr run
  exact ⟨z, h, h.execute_eq le_rfl, (E.decision_inCoordinates_iff a b c v.val z).mp ok⟩

end SHIGURE.Correction
