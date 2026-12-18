import Formal.SHIGURE.Part6.ObservationRevision.TwoRecords
import Formal.SHIGURE.Part6.ObservationRevision.Reverification

/-! # Rechecking the claimed zero after observing one

## Implementation notes

The first candidate alone would give a definite yes. A check finds
one instead, so the remaining index cannot refer to the tested
occurrence. The second candidate agrees with the observation.
The new trusted family is consistent but already refutes the claim.
-/

namespace SHIGURE.Observation.TwoRecords
open TotalConflict

/-- Ask whether the output is zero. -/
def question (w : World (frame 2)) : Prop := w.total () .empty = 0

/-- The old plan would suffice if the first candidate were verified. -/
theorem expected : plans.Supports question true {0} :=
  (plans.supports_iff _ _ _).mpr
    ⟨⟨chooseOutput 0, (mem_plans _ _).mpr fun _ h => (Set.eq_of_mem_singleton h).symm⟩,
      fun _ h => (mem_plans _ _).mp h 0 rfl⟩

/-- Instead, output one is verified. -/
def updated := plans.revise 0 (plans.entry 1)

/-- Record the different outcome and omit the unsupported claim. -/
theorem changed :
    plans.entry 1 ∈ updated.trusted.records ∧ plans.entry 0 ∉ updated.trusted.records := by
  refine ⟨Or.inl rfl, fun h => ?_⟩
  have he : plans.entry 1 ≠ plans.entry 0 := by
    intro he
    have h₁ : Entry.Matches (chooseOutput 1) (plans.entry 1) :=
      ((chooseOutput 1).model.graph_total_iff _ _ _).mpr rfl
    rw [he] at h₁
    exact (by decide : (1 : Fin 2) ≠ 0) ((chooseOutput 1).model.graph_total_iff _ _ _ |>.mp h₁)
  exact ((plans.retired 0 _ he).mp h).elim

/-- Both branches of the revision retain the empty selection. -/
theorem span :
    (plans.select ∅).Span (plans.select {0}) (updated.select ∅) := by
  simpa [updated] using
    plans.revision_span 0 (plans.entry 1) ∅

/-- Verified data determine the second value. -/
theorem mem_updated (w) : w ∈ updated.trusted.Comp ↔ w.total () .empty = 1 := by
  rw [updated, Candidates.mem_revised]
  exact (and_iff_right (show w ∈ plans.trusted.Comp from
    ⟨trivial, fun _ h => h.elim⟩)).trans (w.model.graph_total_iff _ _ _)

/-- Every remaining candidate holds at a bad completion, giving an empty edge. -/
theorem empty_edge : ∅ ∈ updated.edges question true := by
  apply (updated.empty_edge_iff _ _).mpr
  refine ⟨chooseOutput 1, (updated.mem_select _ _).mpr ⟨(mem_updated _).mpr rfl, ?_⟩,
    (by decide : (1 : Fin 2) ≠ 0)⟩
  intro j _
  have hj : j.val = 1 := by
    have := j.property
    omega
  change Entry.Matches (chooseOutput 1) (plans.entry j.val)
  rw [hj]
  exact ((chooseOutput 1).model.graph_total_iff _ _ _).mpr rfl

/-- Recompute with pointwise finite tests on the verified presentation. -/
def rerun (v : Bool) :=
  plans.recompute 0 (plans.entry 1) question v labels
    (isTrue ⟨chooseOutput 1, (mem_updated _).mpr rfl⟩)
    (updated.tableTest question v finite
      (fun w => decidable_of_iff _ (mem_updated w).symm)
      (fun w => decEq (w.total () .empty) 0))

/-- No plan establishes zero. The empty plan already certifies its negation. -/
theorem results : rerun true = (true, []) ∧ rerun false = (true, [∅]) := by decide

end SHIGURE.Observation.TwoRecords
