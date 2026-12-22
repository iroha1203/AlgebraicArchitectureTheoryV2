import Formal.SHIGURE.Part7.LocalReconstruction.CoverageRecordExamples

/-! # Reference checks on a complete record (Proposition 19.14)

## Implementation notes

Keep every entry, including the domain of the partial constant, fixed.
Changing just the background at the total constant can remove the
completion even though the new background is itself inhabited and all
required Law checks still pass. Conversely, omitting the partial
constant can keep a completion while failing the Law.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Coverage.RecordExamples

open Observation PartialExamples Canonical

/-- The designated Law asks for a defined partial constant. -/
def requiresValue : Law sig :=
  ⟨[], .truth, .atom (.domain (sig := sig) () (fun i => nomatch i))⟩

/-- The full reports differ in the bit queried by the Law. Its premise
is truth, so it imposes no further restriction on the assignment. -/
theorem requires_value_test :
    checks (answers present) requiresValue ∧
      missing ∈ (union (family missing)).Comp ∧ ¬ checks (answers missing) requiresValue := by
  let ρ : Renaming ([] : List sig.SortType) [] := fun i => nomatch i
  refine ⟨?_, union_mem missing, ?_⟩
  · intro e _
    change e.pull ρ ∈ Domain (answers present) ()
    rw [Assignment.eq_empty (e.pull ρ)]
    exact domain_test.1
  · intro h
    have a := h .empty (by change True; trivial)
    change (Assignment.empty (X := frame.carrier)).pull ρ ∈ Domain (answers missing) () at a
    rw [Assignment.eq_empty ((Assignment.empty (X := frame.carrier)).pull ρ)] at a
    exact domain_test.2 a

/-- The requirement on the total constant is external to the reported answers. -/
def requireTotal (b : Bool) (i : Index present) : Observation.Presentation frame :=
  {family present i with background := {a | a.total () .empty = b}}

/-- The two nonempty backgrounds give exactly the same reported entries. -/
theorem unchanged (b : Bool) :
    (∀ i, ((requireTotal b i).background).Nonempty) ∧
    reports (requireTotal b) present.slot = answers present :=
  ⟨fun _ => ⟨candidate b (some false) false, rfl⟩, rfl⟩

/-- Every entry and the Law remain valid under either reference condition. -/
theorem checks_intact (b : Bool) :
    Full (reports (requireTotal b) present.slot) ∧
    Structural (reports (requireTotal b) present.slot) ∧
      checks (reports (requireTotal b) present.slot) requiresValue :=
  ⟨full present, structural present, requires_value_test.1⟩

/-- With the specified slot the completion exists exactly when the reference
to the total constant agrees with the full record. -/
theorem reference_iff (b : Bool) :
    (∃ a : World frame, a.slot = present.slot ∧ a ∈ (union (requireTotal b)).Comp) ↔
      b = false := by
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨back,actual⟩ := (union_iff (requireTotal b) a).mp h
    rw [ha] at actual
    have eq := (full present).unique_structure (structural present)
      (show Realizes (answers present) a from actual)
    have m := eq.trans ((full present).unique_structure (structural present)
      (realizes present)).symm
    have e : a = present := World.ext m ha
    obtain ⟨i, _⟩ := output_test.1
    subst a
    exact (back i).symm
  · rintro rfl
    refine ⟨present, rfl, (union_iff _ _).mpr ⟨?_, realizes present⟩⟩
    exact fun _ => rfl

end SHIGURE.Reconstruction.Coverage.RecordExamples
