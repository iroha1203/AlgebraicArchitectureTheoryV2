import Formal.SHIGURE.Part6.RepairObservation.Scope.Block
import Formal.SHIGURE.Part6.RepairObservation.Scope.Free
import Formal.SHIGURE.Part6.RepairObservation.Strata.Problem

/-! # Optimal unrestricted costs for the matrix system (21.9)

## Implementation notes

Use the input set, correction problem and two output relations of
Theorem 21.12. For (21.13) replace the given query menu with the full
dual of the input coordinates. The ranks and their differences are
natural numbers, embedded into the extended naturals only after the
dimension computations.
-/

namespace SHIGURE.RepairCharts.Equations

open Matrix Module Query.Decision

variable {k I N P H Ω : Type*} [Field k] [Fintype N] [Fintype H]
  (E : Equations k I N P H Ω)

/-- The decision rank in (21.13), without a solvability hypothesis.
The two subtracted ranks count the corrections and the known rows. -/
theorem direction_rank :
    finrank k (E.problem.direction.comp E.L.mulVecLin.ker.subtype).range =
      (fromBlocks E.D E.B 0 E.L).rank - E.D.rank - E.L.rank := by
  have h := E.problem.finrank_sup_direction E.L.mulVecLin.ker
  change finrank k ↥(E.D.mulVecLin.range ⊔ E.L.mulVecLin.ker.map E.B.mulVecLin) =
    E.D.rank + _ at h
  rw [fromBlocks_rank, h]
  omega

/-- The numerical rank in (21.13) is the exact increment when the
input coefficient rows are added below the known rows. -/
theorem input_rank :
    finrank k (E.problem.B.comp E.L.mulVecLin.ker.subtype).range =
      (fromRows E.L E.B).rank - E.L.rank := by
  rw [LinearMap.range_comp, Submodule.range_subtype, fromRows_rank, Nat.add_sub_cancel_left]
  rfl

variable {x : E.inputs} (sol : E.problem.Solvable x.val)

local notation "Q" => (Correction.ask E.inputs (fun f : Dual k (N → k) => f))

include sol

/-- Theorem 21.15. The decision minimum on the entire known matrix
fiber, computed by the original block matrix of (21.13). -/
theorem decision_count_dual :
    adaptiveCount Q E.decision =
      (((fromBlocks E.D E.B 0 E.L).rank - E.D.rank - E.L.rank : ℕ) : ℕ∞) :=
  (E.problem.decision_count_dual E.L.mulVecLin E.s sol).trans
    (congrArg Nat.cast E.direction_rank)

/-- Theorem 21.15. The numerical minimum on the same input fiber,
computed by the original vertical stack of (21.13). -/
theorem numerical_count_dual :
    adaptiveCount Q E.numerical = (((fromRows E.L E.B).rank - E.L.rank : ℕ) : ℕ∞) :=
  (E.problem.numerical_count_dual E.L.mulVecLin E.s sol).trans
    (congrArg Nat.cast E.input_rank)

end SHIGURE.RepairCharts.Equations
