import Formal.SHIGURE.Part6.ObservationRevision.TotalConflict
import Formal.SHIGURE.Part6.ObservationRevision.TableSearch
import Formal.SHIGURE.Part6.ObservationRevision.Provenance

/-! # One item with two conflicting prescriptions

## Implementation notes

Different sources identify a common output item and prescribe different
values. Treating the same entries as unverified hypotheses illustrates
why a transversal test alone can accept an inconsistent selection.
The predicate in that test is false in every completion, so both
candidates together exclude every counterexample.
-/

namespace SHIGURE.Observation.TwoRecords
open TotalConflict

/-- Both local names refer to exactly the same item. -/
def sources : Sources (frame 2) (Fin 2) where
  background := Set.univ
  Name _ := Unit
  identify _ _ := .output (.total ()) .empty
  records i := [⟨(), .known i⟩]

/-- The two same-name prescriptions as individual hypotheses. -/
def plans : Candidates (frame 2) (Fin 2) where
  trusted := ⟨Set.univ, ∅⟩
  entry i := .output (.total ()) .empty (.known i)

/-- All hypotheses in S must prescribe the actual value. -/
theorem mem_plans (S) (w) :
    w ∈ (plans.select S).Comp ↔ ∀ i ∈ S, w.total () .empty = i := by
  rw [Candidates.mem_select]
  have he (i) : Entry.Matches w (plans.entry i) ↔ w.total () .empty = i :=
    w.model.graph_total_iff _ _ _
  simp only [he, and_iff_right (show w ∈ plans.trusted.Comp from
    ⟨trivial, fun _ h => h.elim⟩)]

/-- In particular a common item retains both prescriptions if both are selected. -/
theorem same_completion (S) : (sources.join S).Comp = (plans.select S).Comp := by
  ext w
  rw [Sources.mem_join, Candidates.mem_select]
  have he (i) : sources.entries i = [plans.entry i] := rfl
  simp only [he, List.mem_singleton, forall_eq]
  exact and_congr_left' (iff_of_true trivial ⟨trivial, fun _ h => h.elim⟩)

/-- There is no jointly compatible completion. -/
theorem inconsistent : ¬ (plans.select Set.univ).Comp.Nonempty := by
  rintro ⟨w, hw⟩
  have he := (mem_plans _ w).mp hw
  exact (by decide : (0 : Fin 2) ≠ 1) ((he 0 trivial).symm.trans (he 1 trivial))

/-- An empty selection has counterexamples, and a selection hitting every
edge can be inconsistent. Thus nonemptiness in Theorem 19.11 is essential. -/
theorem hits_but_invalid :
    Hits (plans.edges (fun _ => False) true) Set.univ ∧
    ¬ plans.Supports (fun _ => False) true Set.univ := by
  rw [hits_univ_iff, plans.empty_edge_iff, plans.supports_iff]
  exact ⟨fun ⟨w, hw, _⟩ => inconsistent ⟨w, hw⟩, fun h => inconsistent h.1⟩

/-- Complete finite input for the single total table and no slots. -/
def finite : (frame 2).FiniteData :=
  let empty : Enumeration Empty := ⟨[], fun x => nomatch x⟩
  { carrier := fun _ => (⟨[0, 1], by decide⟩ : Enumeration (Fin 2))
    carrierEq := fun _ => inferInstance
    total := ⟨[()], by simp⟩
    totalEq := inferInstance
    relation := empty
    relationEq := inferInstance
    partialOp := empty
    partialOpEq := inferInstance
    quantity := empty
    quantityEq := inferInstance
    slot := empty
    slotEq := inferInstance
    value := fun i => nomatch i }

/-- The two indices, listed once each. -/
def labels : Enumeration (Fin 2) := ⟨[0, 1], by decide⟩

/-- Run the exhaustive source test on the common item. -/
def conflicts : List (Finset (Fin 2)) :=
  sources.conflicts labels (sources.tableTest finite fun _ => isTrue trivial)

/-- The computed conflict contains both sources. -/
theorem result : conflicts = [Finset.univ] := by decide

end SHIGURE.Observation.TwoRecords
