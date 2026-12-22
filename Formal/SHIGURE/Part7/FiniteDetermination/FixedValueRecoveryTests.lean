import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueRecovery

/-! # Fixed-reduct tests on the named observation

## Implementation notes

Both choices pass precisely the same fixed object test. The difference
appears on the actual Hom, already for the constant quantity. Use the
finite comparison algorithm with names reconstructed solely from the
fixed reduct, and also test whether an incomplete or colliding table
could qualify as a display.
-/

namespace SHIGURE.FiniteDetermination.Search.FixedValueExample

open CategoryTheory Observation Reconstruction Reconstruction.ChoiceExample

/-- The unique label of this presentation. -/
private abbrev position : Discrete Unit := ⟨()⟩

/-- Each of the original choices qualifies as a fixed object. -/
def selected (b : Bool) : carrierOnly.Accepted :=
  ⟨world b, (point b).value.property, (carrierOnly.test_iff _).mp rfl⟩

/-- The designated value sort is exactly the image of the prescribed inclusion. -/
private theorem sort_image (i : Discrete Unit) :
    (labels.input i).frame.fixed = Set.range inclusion.val.onSort :=
  Set.ext fun s => ⟨fun _ => ⟨s,rfl⟩,fun _ => Set.mem_univ s⟩

/-- Use just the tagged values of the given finite reduct. -/
def derived : ValueNames labels :=
  FixedReduct.names (L := labels) (fun _ => inclusion) position carrierOnly
    (fun _ _ => rfl) sort_image

/-- An omitted name or a collision contradicts the actual two fixed entries. -/
theorem no_missing_or_collision (d : ValueNames.{0,0,0,0} labels) :
    d.name position ⟨(),false⟩ ≠ none ∧ d.name position ⟨(),true⟩ ≠ none ∧
    d.name position ⟨(),false⟩ ≠ d.name position ⟨(),true⟩ := by
  have hn (b : Bool) := (d.defined position ⟨(),b⟩).mpr (Set.mem_univ _)
  obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp (hn false)
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (hn true)
  refine ⟨by rw [hs]; nofun,by rw [ht]; nofun,fun h => ?_⟩
  exact Bool.false_ne_true (eq_of_heq (Sigma.mk.inj (d.unique position _ _ s hs
    (h.symm.trans hs))).2)

/-- The derived table accepts both directions of the identity and rejects
the exchange, including as a predicate on the actual comparison. -/
theorem derived_test :
    derived.Preserves (𝟙 (point false)) ∧ ¬ derived.Preserves exchange ∧
      derived.check (𝟙 (point false)) = true ∧ derived.check exchange = false :=
  ⟨derived.preserves_id _,fun h => Bool.false_ne_true ((derived.check_iff _).mpr h),
    (derived.check_iff _).mpr (derived.preserves_id _),rfl⟩

/-- On the two actual expansion tables the finite list recovers the
identity. Every candidate for a change of chosen constant is rejected. -/
theorem entry_test :
    (∃ f ∈ (derived.entries position carrierOnly (selected false) (selected false)).values,
      derived.recover position carrierOnly (selected false) (selected false)
        (sort_image position) f = 𝟙 _) ∧
    IsEmpty (derived.Entry position carrierOnly (selected false) (selected true)) ∧
    (derived.entries position carrierOnly (selected false) (selected true)).values = [] := by
  obtain ⟨f,hf,e,_⟩ := derived.entries_complete position carrierOnly
    (selected false) (selected false) (sort_image position) (𝟙 _)
  have missing : IsEmpty (derived.Entry position carrierOnly (selected false) (selected true)) := by
    refine ⟨fun g => ?_⟩
    let m := input.identityMaps (carrierOnly.lawful (selected false))
      (carrierOnly.lawful (selected true)) g.val
    have hc : m.hom.onSort () false = true := m.hom.quantity_comm () Assignment.empty
    have he : m.hom.onSort () false = g.val.val () false :=
      input.identityMaps_apply _ _ g.val () false
    have hr := derived.entry_fixes position carrierOnly (selected false) (selected true)
      g () (Set.mem_univ _) false
    exact Bool.false_ne_true (hr.symm.trans (he.symm.trans hc))
  exact ⟨⟨f,hf,e⟩,missing,List.eq_nil_iff_forall_not_mem.mpr fun g => (missing.false g).elim⟩

end SHIGURE.FiniteDetermination.Search.FixedValueExample
