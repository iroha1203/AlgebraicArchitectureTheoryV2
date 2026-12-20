import Mathlib.Data.Finset.Card
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Sublists

/-! # Effective search over static query sets

## Implementation notes

The finite-table input of Theorem 20.7(3) provides an explicit enumeration,
which may contain repeats. Sublists of its deduplication cover all finite
sets, with a computable order for the resulting schedule. We scan the
admissible lists for an argument of minimum price. This also supports
nonnegative rational prices in §21.10. The algorithm uses only the table,
the Boolean criterion and comparisons of prices.
-/

namespace SHIGURE.Query.Decision

universe v w
variable {J : Type v} {C : Type w} [DecidableEq J] [LinearOrder C]

/-- §20.4. Enumerate each admissible static set in its original table order. -/
def schedules (xs : List J) (test : Finset J → Bool) : List (List J) :=
  xs.dedup.sublists.filter (fun js => test js.toFinset)

/-- §20.4. A finite scan returns a cheapest admissible list or reports failure. -/
def cheapest (xs : List J) (test : Finset J → Bool) (price : Finset J → C) :
    Option (List J) :=
  (schedules xs test).argmin (fun js => price js.toFinset)

variable {xs js : List J} {test : Finset J → Bool} {price : Finset J → C}
variable {P : Finset J → Prop}

/-- API certifying the order and the test for each generated schedule. -/
theorem mem_schedules_iff :
    js ∈ schedules xs test ↔ js.Sublist xs.dedup ∧ test js.toFinset = true := by
  rw [schedules, List.mem_filter, List.mem_sublists]

/-- §20.4. Every admissible set occurs if the input table covers the query type. -/
theorem exists_schedule (cover : ∀ j, j ∈ xs) {s : Finset J} (ok : test s = true) :
    ∃ js ∈ schedules xs test, js.toFinset = s := by
  let l := xs.dedup.filter fun j => decide (j ∈ s)
  have hl : l.toFinset = s := by
    ext j
    rw [List.mem_toFinset, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
    exact and_iff_right (cover j)
  exact ⟨l, mem_schedules_iff.mpr ⟨List.filter_sublist, hl.symm ▸ ok⟩, hl⟩

/-- §20.4. Successful minimization gives a duplicate-free list passing
the test and a price bounded by every other passing set. -/
theorem cheapest_spec (cover : ∀ j, j ∈ xs) (correct : ∀ s, test s = true ↔ P s)
    (e : cheapest xs test price = some js) :
    js.Nodup ∧ P js.toFinset ∧ ∀ s, P s → price js.toFinset ≤ price s := by
  have h : js ∈ (schedules xs test).argmin (fun l => price l.toFinset) := e
  obtain ⟨sub, ok⟩ := mem_schedules_iff.mp (List.argmin_mem h)
  refine ⟨sub.nodup (List.nodup_dedup _), (correct _).mp ok, ?_⟩
  intro s hs
  obtain ⟨l, hl, rfl⟩ := exists_schedule cover ((correct s).mpr hs)
  exact List.le_of_mem_argmin (f := fun l : List J => price l.toFinset) hl h

/-- §20.4. Negative results of the finite search are complete and sound. -/
theorem cheapest_eq_none_iff (cover : ∀ j, j ∈ xs) (correct : ∀ s, test s = true ↔ P s)
    (price : Finset J → C) : cheapest xs test price = none ↔ ¬ ∃ s, P s := by
  rw [cheapest, List.argmin_eq_none]
  constructor
  · rintro h ⟨s, hs⟩
    obtain ⟨l, hl, _⟩ := exists_schedule cover ((correct s).mpr hs)
    exact List.not_mem_nil (h ▸ hl)
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    exact h ⟨_, (correct _).mp (mem_schedules_iff.mp hl).2⟩

end SHIGURE.Query.Decision
