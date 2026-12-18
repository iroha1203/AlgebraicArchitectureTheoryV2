import Formal.SHIGURE.Part6.ObservationRevision.LinkedImpact

/-! # The empty endpoint in Example 19.5

## Implementation notes

Keep ξ = 0 in the specified values and add ξ = 1 as a rule.
The support of the new rule is a singleton. Both endpoints still
leave ζ outside their cone, even though only one admits a solution.
-/

namespace SHIGURE.Observation.LinkedRecords
open Revision

/-- The added prescription as a separate test on ξ. -/
def extra : Constraint (fun _ : Fin 3 => Fin 2) where
  support := {0}
  test x := x 0 = 1

/-- The coordinate presentation of the simultaneous prescriptions. -/
def conflict : Endpoint (fun _ : Fin 3 => Fin 2) :=
  ⟨insert extra (system 0).rules, (system 0).specified⟩

/-- Both supports remain valid even when the two prescriptions disagree. -/
theorem conflict_local : conflict.Local := by
  rintro c (hc | hc)
  · change c = extra at hc
    subst c
    exact fun {_ _} h => congrArg (· = 1) (h 0 rfl)
  · exact system_local 0 c hc

/-- As for the old endpoint, the coordinate solutions are exact. -/
theorem conflict_image : World.slot '' both.Comp = conflict.solutions := by
  rw [both_empty, Set.image_empty, eq_comm]
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hr, hs⟩ := (conflict.mem_solutions x).mp hx
  have he : x 0 = 1 := hr extra (Or.inl rfl)
  exact (by decide : (0 : Fin 2) ≠ 1) ((hs 0 0 rfl).symm.trans he)

/-- Adding the rule does not bring ζ into the cone. -/
theorem conflict_outside : ({2} : Set (Fin 3)) ⊆ ((system 0).region conflict)ᶜ := by
  have hh : (system 0).region conflict ⊆ ({0, 1} : Set (Fin 3)) := by
    apply Endpoint.region_least
    · intro i hi
      obtain h | ⟨c, hc, hi⟩ := ((system 0).mem_delta conflict i).mp hi
      · exact (h rfl).elim
      have he : c = extra := by
        by_contra hn
        exact hc ⟨Or.inr, fun h => Or.resolve_left h hn⟩
      subst c
      exact Or.inl hi
    · rw [closed_iff]
      rintro _ ⟨c, hc, rfl⟩
      left
      rcases hc with (h | h | h)
      · change c = link at h
        subst c
        exact Set.Subset.rfl
      · change c = extra at h
        subst c
        exact fun _ hi => Or.inl hi
      · change c = link at h
        subst c
        exact Set.Subset.rfl
  rw [Set.singleton_subset_iff]
  exact fun h => (by simp : (2 : Fin 3) ∉ ({0, 1} : Set (Fin 3))) (hh h)

/-- Equation (19.3) fails for W = {ζ} when the second side is empty. -/
theorem conflict_projection :
    ({2} : Set (Fin 3)).restrict '' (system 0).solutions ≠
      ({2} : Set (Fin 3)).restrict '' conflict.solutions := by
  rw [← image_eq, ← conflict_image, both_empty, Set.image_empty, Set.image_empty]
  exact ((Set.Nonempty.image _ (Set.Nonempty.image _ ⟨_, realizes 0 0⟩))).ne_empty

end SHIGURE.Observation.LinkedRecords
