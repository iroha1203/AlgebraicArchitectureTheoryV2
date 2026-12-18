import Formal.SHIGURE.Part6.ObservationRevision.LinkedRecords

/-! # The cone of Example 19.5 and the inconsistent addition

## Implementation notes

Although the change only names ξ, the retained equality forces η
into every closed superset. In contrast ζ stays outside. The same
projection fails to be preserved if the two records are imposed
together, because projection of the empty family is empty.
-/

namespace SHIGURE.Observation.LinkedRecords
open Revision

/-- Only the specification on ξ differs between the endpoints. -/
theorem delta_eq : (system 0).delta (system 1) = {0} := by
  ext i
  rw [Endpoint.mem_delta]
  simp only [system, iff_self, not_true_eq_false, false_and, exists_false, or_false,
    Set.mem_singleton_iff]
  by_cases hi : i = 0
  · subst i
    decide
  · simp [hi]

/-- The set of all supports in the revision consists of the equality edge. -/
theorem edges_eq : (system 0).edges (system 1) = {{0, 1}} := by
  change Constraint.support '' ({link} ∪ {link}) = {link.support}
  rw [Set.union_self, Set.image_singleton]

/-- The cone contains precisely ξ and η. Its complement still contains ζ. -/
theorem region_eq : (system 0).region (system 1) = {0, 1} := by
  have hi := (system 0).delta_subset (system 1)
  rw [delta_eq] at hi
  apply Set.Subset.antisymm
  · apply Endpoint.region_least
    · rw [delta_eq]
      exact Set.singleton_subset_iff.mpr (Or.inl rfl)
    · rw [edges_eq, closed_iff]
      exact fun _ h => Or.inl (Set.eq_of_mem_singleton h).subset
  · have hs := (system 0).split (system 1) (c := link) (Or.inl rfl)
    exact hs.resolve_right fun h => h (show 0 ∈ link.support from Or.inl rfl) (hi rfl)

/-- Keep the old and new prescriptions simultaneously. -/
def both : Presentation frame :=
  ⟨Set.univ, insert (record false (.known 1)) (side 0).records⟩

/-- The inconsistent alternative really is an addition to the old side. -/
theorem adds_both : (side 0).Adds both := ⟨Set.subset_insert _ _, Set.Subset.rfl⟩

/-- An endpoint cannot stand for the retained records in this replacement. -/
theorem not_span : ¬ (side 0).Span (side 0) (side 1) := fun h => not_adds h.2

/-- The structural graph cannot assign two different known outputs. -/
theorem both_empty : both.Comp = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro w hw
  have h0 := ((mem_side _ _).mp (adds_both.subset hw)).1
  have h1 : w.total false .empty = 1 :=
    (record_iff w false (.known 1)).mp (((both.mem_comp _).mp hw).2 _ (Or.inl rfl))
  exact (by decide : (0 : Fin 2) ≠ 1) (h0.symm.trans h1)

/-- Read the independent slot. -/
def readZ (w : World frame) : Fin 2 := w.slot 2

/-- The possible ζ values form the full range before and after replacement. -/
theorem independent_image (b) : readZ '' (side b).Comp = Set.univ := by
  ext z
  exact iff_of_true ⟨_, realizes b z, rfl⟩ trivial

/-- An inconsistent addition loses even the independent projection. -/
theorem projection_lost : readZ '' both.Comp = ∅ ∧ readZ '' both.Comp ≠ readZ '' (side 0).Comp := by
  rw [both_empty, Set.image_empty, independent_image]
  exact ⟨rfl, Set.empty_ne_univ⟩

end SHIGURE.Observation.LinkedRecords
