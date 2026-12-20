import Formal.SHIGURE.Part6.RepairObservation.Restore.DecisionSolver

/-! # Decision counterexamples in the original input space

Proposition 21.9(3). The point and displacement returned by the finite
solver give two inputs with equal replies and opposite solvability.

## Implementation notes

Decode the two homogeneous tests on the displacement separately. The
known rows keep the second input in the same fiber, and each probe
annihilates the displacement. Equation (21.3) then identifies the
obstruction at the second input. Replaying a run directly on this pair
rules out every adaptive decision procedure on the original fiber.
-/

namespace SHIGURE.Correction
open Query.Decision

variable {k X H Y I J : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
  [AddCommGroup I] [Module k I] {n d t l : ℕ}
  (E : Correction k X H Y) (a : X ≃ₗ[k] (Fin n → k))
  (b : H ≃ₗ[k] (Fin d → k)) (c : Y ≃ₗ[k] (Fin t → k))
  (i : I ≃ₗ[k] (Fin l → k)) (L : X →ₗ[k] I) (s : I) (query : J → X →ₗ[k] k)
  [DecidableEq k] [DecidableEq J] (cols : List J) (all : ∀ j, j ∈ cols)

/-- Proposition 21.9(3). Failure on the supplied finite charts and complete
query table gives an explicit violation of the decision kernel condition
in (21.5), witnessed at a solvable input of the original equation. -/
theorem solveDecisionInCoordinates_failure {x u : X}
    (plan : E.solveDecisionInCoordinates a b c i L s query cols all = .inl (x, u)) :
    L x = s ∧ L u = 0 ∧ L (x + u) = s ∧ (∀ j, query j (x + u) = query j x) ∧
      E.Solvable x ∧ ¬ E.Solvable (x + u) ∧ E.direction u ≠ 0 ∧
      ¬ ∃ r, Correct (fun j (v : {v // L v = s}) => query j v.val)
        (fun v => E.Decision v.val) r := by
  have mat := (E.solveDecisionInCoordinates_inl_iff a b c i L s query cols all x u).mp plan
  obtain ⟨_, hx, hu, _, hidden, _, sol, _, moved⟩ :=
    Effective.solveDecision_negative _ _ _ _ _ _ cols all mat
  rw [coordinateMatrix_encode, i.injective.eq_iff] at hx
  rw [coordinateMatrix_encode, map_eq_zero_iff _ i.injective] at hu
  have hxu : L (x + u) = s := by rw [map_add, hx, hu, add_zero]
  have agrees (j : J) : query j (x + u) = query j x := by
    have hz : query j u = 0 := by
      simpa only [coordinateRows_mulVec, a.symm_apply_apply, Pi.zero_apply] using congrFun hidden j
    rw [map_add, hz, add_zero]
  have yes := (E.solvable_inCoordinates_iff a b c x).mp sol
  have ne := (E.direction_inCoordinates_iff a b c u).not.mp moved
  have no : ¬ E.Solvable (x + u) := by
    rw [E.solvable_iff, E.obstruction_at yes]
    exact ne
  refine ⟨hx, hu, hxu, agrees, yes, no, ne, ?_⟩
  exact no_correct_of_indistinguishable (x := ⟨x, hx⟩) (y := ⟨x + u, hxu⟩)
    (fun j => (agrees j).symm) (fun _ h h' => no (h'.mp (h.mpr yes)))

end SHIGURE.Correction
