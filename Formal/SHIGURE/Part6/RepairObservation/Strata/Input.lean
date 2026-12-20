import Formal.SHIGURE.Part6.RepairObservation.Charts.Partition
import Formal.SHIGURE.Part6.RepairObservation.Strata.Problem

/-! # Three states of the known input fiber in Theorem 21.12

## Implementation notes

Check the consistency of the known system separately from the joint
system. The classification refers to actual inputs and solutions of the
correction problem. Only the two tests on augmented ranks are computed
from the rank data of a stratum.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Matrix

/-- The mutually exclusive alternatives of Theorem 21.12. -/
inductive InputState
  /-- No input satisfies the known equations. -/
  | empty
  /-- Some inputs exist but every input is impossible to repair. -/
  | impossible
  /-- There is a known input and a correction for it. -/
  | soluble
  deriving DecidableEq

/-- The two augmented rank tests of (21.10). -/
def RankData.state (r : RankData) : InputState :=
  if r.known = r.knownAug then
    if r.joint = r.jointAug then .soluble else .impossible
  else .empty

namespace Equations

variable {I N P H Ω J : Type*} {D : J → Type*}
  {k : Type*} [Field k] [Fintype N] [Fintype H] (E : Equations k I N P H Ω)

/-- At least one input in the known fiber is repairable. -/
def Feasible : Prop := ∃ x : E.inputs, E.problem.Solvable x.val

/-- Nonempty input is exactly consistency of the first augmented system. -/
theorem nonempty_rank : Nonempty E.inputs ↔ E.ranks.known = E.ranks.knownAug :=
  nonempty_subtype.trans E.hasInput_iff

/-- The second system tests a solvable input and its correction simultaneously. -/
theorem feasible_rank : E.Feasible ↔ E.ranks.joint = E.ranks.jointAug := by
  refine Iff.trans ?_ E.hasSolution_iff
  constructor
  · rintro ⟨x, h, he⟩
    exact ⟨x.val, h, x.property, he⟩
  · rintro ⟨v, h, he, hs⟩
    exact ⟨⟨v, he⟩, h, hs⟩

/-- The empty branch refers to the actual absence of inputs. -/
theorem empty_iff : E.ranks.state = .empty ↔ IsEmpty E.inputs := by
  rw [← not_nonempty_iff, E.nonempty_rank]
  unfold RankData.state
  split_ifs <;> simp_all

/-- The nonempty impossible branch retains a witness that inputs exist. -/
theorem impossible_iff : E.ranks.state = .impossible ↔
    Nonempty E.inputs ∧ ∀ x : E.inputs, ¬ E.problem.Solvable x.val := by
  rw [← not_exists]
  change _ ↔ Nonempty E.inputs ∧ ¬ E.Feasible
  rw [E.nonempty_rank, E.feasible_rank]
  unfold RankData.state
  split_ifs <;> simp_all

/-- A solution of the joint equations also witnesses nonempty input. -/
theorem soluble_iff : E.ranks.state = .soluble ↔ E.Feasible := by
  by_cases h : E.Feasible
  · have ne : Nonempty E.inputs := h.nonempty
    simp [RankData.state, E.nonempty_rank.mp ne, E.feasible_rank.mp h, h]
  · by_cases hk : E.ranks.known = E.ranks.knownAug <;>
      simp [RankData.state, mt E.feasible_rank.mpr h, h, hk]

/-- The state is independent of which questions are selected. -/
theorem bundle_state (row : ∀ j, D j → Ω) (s : Set J) :
    (E.bundle row s).ranks.state = E.ranks.state := rfl

end Equations

end SHIGURE.RepairCharts
