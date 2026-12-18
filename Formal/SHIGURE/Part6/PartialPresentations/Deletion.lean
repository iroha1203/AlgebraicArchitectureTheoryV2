import Formal.SHIGURE.Part6.PartialPresentations.RecordFamily
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Dedup

/-! # Deleting one record at a time (Theorem 18.3)

## Implementation notes

A rejected deletion has a completion witness. This witness continues to
work after any later deletions, so each label needs only one visit. We
recurse structurally on the remaining list, storing the initial rejection
and every new decision, including a concrete witness for each retained
record. The history type enforces the exact change of active set.
-/

namespace SHIGURE.Observation.Family

universe u v w
variable {σ : Signature.{u}} {F : Frame σ} {ι : Type v} [DecidableEq ι]
  (D : Family F ι) (E : Finset ι → Type w)

/-- One failed consistency test with its actual diagnostic data. -/
structure Failure (s : Finset ι) where
  /-- A rejected table or matrix obstruction. -/
  reason : E s
  /-- No structural completion exists. -/
  impossible : ¬ (D.select s).Comp.Nonempty

/-- A history connecting the original problem to its final subproblem. -/
inductive History : Finset ι → Finset ι → Type (max u v w)
  | done (s) : History s s
  | remove {s t : Finset ι} (i : ι) (active : i ∈ s)
      (failure : D.Failure E (s.erase i)) (rest : History (s.erase i) t) : History s t
  | keep {s t : Finset ι} (i : ι) (active : i ∈ s)
      (witness : ↥(D.select (s.erase i)).Comp) (rest : History s t) : History s t

/-- The invariant after visiting a list of labels, possibly with repetitions. -/
structure Pass (s : Finset ι) (todo : List ι) where
  /-- The remaining labels. -/
  core : Finset ι
  /-- No new label was introduced. -/
  subset : core ⊆ s
  /-- Every test has retained its evidence. -/
  history : D.History E s core
  /-- The remaining problem is still inconsistent. -/
  failed : D.Failure E core
  /-- Each visited label that remains is essential. -/
  essential : ∀ i ∈ core, i ∈ todo → (D.select (core.erase i)).Comp.Nonempty

variable {D E}

/-- Propagate essentiality through a step that has dropped the current label. -/
private theorem after_drop {i : ι} {s : Finset ι} {xs : List ι}
    (p : D.Pass E s xs) (hi : i ∉ s) :
    ∀ j ∈ p.core, j ∈ i :: xs → (D.select (p.core.erase j)).Comp.Nonempty := by
  intro j hj h
  rcases List.mem_cons.mp h with rfl | h'
  · exact (hi (p.subset hj)).elim
  · exact p.essential j hj h'

/-- Run the supplied test on each single deletion, keeping successful witnesses. -/
def prune (test : D.Test E) :
    (todo : List ι) → (s : Finset ι) → D.Failure E s → D.Pass E s todo
  | [], s, h => ⟨s, Finset.Subset.refl _, .done s, h, fun _ _ he => by cases he⟩
  | i :: xs, s, h =>
    if hi : i ∈ s then
      match test (s.erase i) with
      | .failed e hn =>
        let failure : D.Failure E (s.erase i) := ⟨e, hn⟩
        let p := prune test xs (s.erase i) failure
        ⟨p.core, Finset.Subset.trans p.subset (Finset.erase_subset _ _),
          .remove i hi failure p.history, p.failed, after_drop p (Finset.notMem_erase _ _)⟩
      | .found x =>
        let p := prune test xs s h
        ⟨p.core, p.subset, .keep i hi x p.history, p.failed, by
          intro j hj h'
          rcases List.mem_cons.mp h' with rfl | ht
          · exact ⟨x.val, D.antitone (Finset.erase_subset_erase _ p.subset) x.property⟩
          · exact p.essential j hj ht⟩
    else
      let p := prune test xs s h
      ⟨p.core, p.subset, p.history, p.failed, after_drop p hi⟩

end SHIGURE.Observation.Family
