import Formal.SHIGURE.Part6.RepairObservation.Selected.Adaptive
import Formal.SHIGURE.Part6.RepairObservation.Selected.Static

/-! # Exact optimal query counts for one finite law

## Implementation notes

Proposition 21.16 compares the two classes of procedures on the same
input type, observations and repair predicate. The selector returns a
named index. Only the adaptive procedure can use this reply to choose
a single bit before the evaluation ends.
-/

namespace SHIGURE.Query.Selected

open Decision

variable {m : ℕ}

/-- An explicit run with a common length on a nonempty family realizes
that exact worst count, including the contribution of repetitions. -/
theorem exact_worst_count (hm : 2 ≤ m) (r : Rule (Reply (m := m)) Bool) (n : ℕ)
    (run : ∀ x, ∃ js z, Runs read r x [] js z ∧ js.length = n) :
    worstCount read r = n := by
  apply le_antisymm
  · apply worstCount_le_iff.mpr
    intro x js z h
    obtain ⟨_, _, e, len⟩ := run x
    rw [(h.unique e).1, len]
  · obtain ⟨_, _, e, len⟩ := run (base ⟨1, hm⟩)
    rw [← len]
    exact e.length_le_worstCount

/-- Proposition 21.16. The two constructed procedures attain the two
respective optima. -/
theorem attained (hm : 2 ≤ m) :
    worstCount read (strategy m) = adaptiveCount (read (m := m)) valid ∧
      worstCount read (plan (schedule m) finish) = staticCount (read (m := m)) valid := by
  rw [adaptive_eq hm, static_eq hm]
  exact ⟨exact_worst_count hm _ 2 (fun x => ⟨_, _, strategy_runs x, rfl⟩),
    exact_worst_count hm _ (m + 1) (fun x =>
      ⟨_, _, runs_plan (finish_record x), schedule_length m⟩)⟩

/-- Proposition 21.16. The optimal adaptive and nonadaptive query
counts are respectively two and the number of bits plus one. -/
theorem query_counts (hm : 2 ≤ m) :
    adaptiveCount (read (m := m)) valid = 2 ∧
      staticCount (read (m := m)) valid = ((m + 1 : ℕ) : ℕ∞) ∧
      adaptiveCount (read (m := m)) valid < staticCount (read (m := m)) valid := by
  rw [adaptive_eq hm, static_eq hm]
  exact ⟨rfl, rfl, ENat.coe_lt_coe.mpr (Nat.lt_succ_of_le hm)⟩

/-- The second operation really changes with the selector, while the
underlying tested law stays fixed. -/
theorem different_second_query (hm : 2 ≤ m) :
    ∃ x y : Input m, x.2 = y.2 ∧ x.1 ≠ y.1 ∧
      Runs read (strategy m) x [] [none, some x.1] true ∧
      Runs read (strategy m) y [] [none, some y.1] false := by
  let i : Fin m := ⟨1, hm⟩
  obtain ⟨j, ne⟩ := exists_other hm i
  refine ⟨base i, changedIndex i j, rfl, ne.symm, ?_, ?_⟩
  · simpa only [base, if_pos rfl, decide_true] using strategy_runs (base i)
  · simpa [changedIndex, base, ne] using strategy_runs (changedIndex i j)

end SHIGURE.Query.Selected
