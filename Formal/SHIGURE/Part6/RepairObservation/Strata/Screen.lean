import Formal.SHIGURE.Part6.RepairObservation.Strata.Kernel

/-! # Sufficiency on all three input states

## Implementation notes

The two rank equations in (21.11) apply when the joint augmented system
is consistent. If it is inconsistent, the failure answers are valid on
every attained input. The empty case has no attained observation at all.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Query Query.Decision

/-- A decision test using only the rank table. -/
def RankData.Decides (r : RankData) : Prop :=
  r.joint = r.jointAug → r.decision = r.differential + r.observation

/-- The analogous test for concrete numerical answers. -/
def RankData.Corrects (r : RankData) : Prop :=
  r.joint = r.jointAug → r.numerical = r.observation

namespace Equations

variable {I N P H Ω J : Type*} {D : J → Type*}
  {k : Type*} [Field k] [Fintype N] [Fintype H]
  (E : Equations k I N P H Ω) (row : ∀ j, D j → Ω) (s : Set J)

/-- Without a soluble input, the same negative outputs work on every
observation fiber, and correct rules need no queries. -/
theorem no_reference (h : ¬ E.Feasible) :
    Selects (observe (E.ask row) s) E.decision ∧
    Selects (observe (E.ask row) s) E.numerical ∧ E.costs row = (0, 0) := by
  have bad : ∀ x : E.inputs, ¬ E.problem.Solvable x.val := not_exists.mp h
  have hc := E.problem.impossible_counts (E.question row) bad
  exact ⟨(selects_iff_common _ _).mpr fun _ =>
      ⟨false, fun x _ => (E.problem.decide_false _).mpr (bad x)⟩,
    (selects_iff_common _ _).mpr fun _ => ⟨none, fun x _ => bad x⟩,
    Prod.ext hc.1 hc.2⟩

/-- Empty input is handled vacuously with zero queries and no observations,
including for a question set with no members. -/
theorem empty_fiber (h : E.ranks.state = .empty) :
    Selects (observe (E.ask row) s) E.decision ∧
    Selects (observe (E.ask row) s) E.numerical ∧ E.costs row = (0, 0) ∧
    Set.range (observe (E.ask row) s) = ∅ := by
  letI := E.empty_iff.mp h
  have hs := E.no_reference row s (fun ⟨x, _⟩ => isEmptyElim x)
  obtain ⟨hd, hn, hr⟩ := E.problem.empty_counts (E.question row) E.inputs
  exact ⟨hs.1, hs.2.1, Prod.ext hd hn, hr s⟩

/-- On nonempty, universally insoluble input there is at least one
observation, although the same two zero-question rules still suffice. -/
theorem impossible_fiber (h : E.ranks.state = .impossible) :
    Selects (observe (E.ask row) s) E.decision ∧
    Selects (observe (E.ask row) s) E.numerical ∧ E.costs row = (0, 0) ∧
    (Set.range (observe (E.ask row) s)).Nonempty := by
  obtain ⟨⟨x⟩, bad⟩ := E.impossible_iff.mp h
  obtain ⟨hd, hn, hc⟩ := E.no_reference row s (not_exists.mpr bad)
  exact ⟨hd, hn, hc, _, x, rfl⟩

/-- The decision test across all branches, in terms of actual observations. -/
theorem decision_test :
    Selects (observe (E.ask row) s) E.decision ↔ (E.bundle row s).ranks.Decides := by
  change _ ↔ E.ranks.joint = E.ranks.jointAug →
    (E.bundle row s).K.rank = E.D.rank + (E.bundle row s).Q.rank
  rw [← E.feasible_rank]
  exact ⟨fun H h => (E.decides_rank row s h).mp H, fun H => by
    by_cases h : E.Feasible
    · exact (E.decides_rank row s h).mpr (H h)
    · exact (E.no_reference row s h).1⟩

/-- The numerical test across all branches, with no condition on the
uniqueness of a concrete correction. -/
theorem numerical_test :
    Selects (observe (E.ask row) s) E.numerical ↔ (E.bundle row s).ranks.Corrects := by
  change _ ↔ E.ranks.joint = E.ranks.jointAug →
    (Matrix.fromRows (E.bundle row s).Q E.B).rank = (E.bundle row s).Q.rank
  rw [← E.feasible_rank]
  exact ⟨fun H h => (E.corrects_rank row s h).mp H, fun H => by
    by_cases h : E.Feasible
    · exact (E.corrects_rank row s h).mpr (H h)
    · exact (E.no_reference row s h).2.1⟩

end Equations

end SHIGURE.RepairCharts
