import Formal.SHIGURE.Part6.ObservationSufficiency.Decision.Plan
import Mathlib.Data.Finset.Basic

/-! # Reading the right hand sides from a run

## Implementation notes

Proposition 21.9 uses scalar answers. Theorem 21.25 also has residue
answers, so we allow the representative of a reply to depend on the
index. The query order is kept by the run. The elimination routine can
recover every requested coordinate from its history, even with repeated
requests. A zero fills the unused slots.
-/

namespace SHIGURE.Correction.Effective

open Query.Decision

universe u r j a
variable {R : Type r} [Zero R] {J : Type j} [DecidableEq J] {A : J → Type a}
  (lift : ∀ j, A j → R)

/-- Extract the coefficient supplied by the most recent occurrence of a question. -/
def replies : History A → J → R
  | [], _ => 0
  | entry :: h, j =>
    if entry.1 = j then lift entry.1 entry.2 else replies h j

/-- The extracted value is correct whenever the label occurs and
every entry was obtained from the specified evaluation. -/
theorem replies_of_mem (y : ∀ j, A j) (h : History A)
    (ok : ∀ e ∈ h, e.2 = y e.1) (j : J) (hj : (⟨j, y j⟩ : Sigma A) ∈ h) :
    replies lift h j = lift j (y j) := by
  induction h with
  | nil => cases hj
  | cons e h ih =>
    rw [replies]
    split
    next eq => rw [ok e List.mem_cons_self, eq]
    next ne =>
      exact ih (fun t ht => ok t (List.mem_cons_of_mem e ht))
        ((List.mem_cons.mp hj).resolve_left fun eq => ne (congrArg Sigma.fst eq.symm))

/-- Every coordinate passed to the matrix solver is obtained solely from
the answers to the scheduled requests. -/
theorem replies_record {X : Type u} (q : ∀ j, X → A j) (x : X)
    (js : List J) {j : J} (hj : j ∈ js.toFinset) :
    replies lift (record q x js) j = lift j (q j x) := by
  apply replies_of_mem lift (fun i => q i x)
  · intro e he
    rw [record, List.mem_reverse, List.mem_map] at he
    obtain ⟨i, _, rfl⟩ := he
    rfl
  · rw [record, List.mem_reverse, List.mem_map]
    exact ⟨j, List.mem_toFinset.mp hj, rfl⟩

end SHIGURE.Correction.Effective
