import Formal.SHIGURE.Part4.Ariadne.ObserveInputData
import Formal.SHIGURE.Part4.Ariadne.ParallelRepairLocal

/-! # Testing the permission hypothesis of Theorem 11.24 on actual operations -/

noncomputable section
namespace SHIGURE.Ariadne.Observation
open ParallelEdges AffineTower
namespace Missing
local notation "v" => inputs 1 1
local notation "D" => selection (ops v) (ops v)
local notation "U" => region false

/-- The global shift solving the one-variable equation in Section 11.12. -/
def shiftOne : design.C1 D ∅ :=
  ⟨(place v 1).val,(place v 1).property,fun c => c.property.elim⟩

/-- Keeping the common edge allowed satisfies the hypothesis. -/
theorem common_allowed : ∀ x, read design D ∅ U x ∈ permitted design D U Set.univ :=
  compatible _ _ _ _ _ fun _ h => (h trivial).elim

/-- Forbidding that same edge locally breaks the hypothesis. -/
theorem mismatch : ¬ ∀ x, read design D ∅ U x ∈ permitted design D U ∅ := by
  intro h
  have e0 := (compatible_iff design D ∅ U ∅).mp h ⟨e, Or.inl rfl⟩ (by simp) shiftOne
  have a : common v (place v 1) = 0 := (congrArg (label (ops v) (ops v) Vertex.t) e0).trans
    (map_zero _)
  exact one_ne_zero ((common_place v 1).symm.trans a)

end Missing
end SHIGURE.Ariadne.Observation
