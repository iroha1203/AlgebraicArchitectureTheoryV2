import Formal.SHIGURE.Part6.RepairObservation.Linear.Rank

/-! # Free linear questions on a known input fiber

Theorem 21.15 and the lower bound for fixed menus in §21.7.

## Implementation notes

Only the original input space needs finite dimension. The two adaptive
minima use the whole dual of this space. The kernel of the prior reading
is used for computing rank, while actual questions are asked on the input
itself. Theorem 21.6 measures all runs, including repeated questions.
-/

namespace SHIGURE.Correction

open Module Query.Decision

variable {k V H Y I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
  [AddCommGroup I] [Module k I] [FiniteDimensional k V]
  (E : Correction k V H Y) (L : V →ₗ[k] I) (s : I)
  {x : {v // L v = s}} (sol : E.Solvable x.val)

local notation "Q" => (ask (fun v => L v = s) (fun f : Dual k V => f))

include sol

/-- Theorem 21.15, first equality for the decision cost in (21.13).
A full coordinate reading of the residual image on the hidden inputs
attains the lower bound against all adaptive rules. -/
theorem decision_count_dual :
    adaptiveCount Q (fun v => E.Decision v.val) =
      (finrank k (E.direction.comp L.ker.subtype).range : ℕ∞) :=
  (E.decision_count _ (known L s) sol).trans (minCount_dual L.ker E.direction)

/-- Theorem 21.15, first equality for the numerical cost in (21.13).
The hidden part of the right hand side must be recovered in full. -/
theorem numerical_count_dual :
    adaptiveCount Q (fun v => E.Valid v.val) =
      (finrank k (E.B.comp L.ker.subtype).range : ℕ∞) :=
  (E.numerical_count _ (known L s) sol).trans (minCount_dual L.ker E.B)

/-- §21.7. For a fixed menu of scalar readings the two ranks still
give lower bounds, including when the optimal lengths are infinite. -/
theorem ranks_le_counts {J : Type*} (q : J → Dual k V) :
    (finrank k (E.direction.comp L.ker.subtype).range : ℕ∞) ≤
      adaptiveCount (ask (fun v => L v = s) q) (fun v => E.Decision v.val) ∧
    (finrank k (E.B.comp L.ker.subtype).range : ℕ∞) ≤
      adaptiveCount (ask (fun v => L v = s) q) (fun v => E.Valid v.val) := by
  rw [E.decision_count q (known L s) sol, E.numerical_count q (known L s) sol]
  exact ⟨rank_le_minCount _ _ _, rank_le_minCount _ _ _⟩

end SHIGURE.Correction
