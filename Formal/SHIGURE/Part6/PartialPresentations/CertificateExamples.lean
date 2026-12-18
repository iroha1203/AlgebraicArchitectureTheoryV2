import Formal.SHIGURE.Part6.PartialPresentations.CoreExample
import Formal.SHIGURE.Part6.PartialPresentations.RowExample

/-! # Checking the boundaries of consistency certificates

Use the same two readings for the positive and negative cases. In the
finite model one remaining record has a witness. In the affine model
leaving an equation unlabelled would wrongly impose it as background.
-/

namespace SHIGURE.Observation.CoreExample

open LawExample

/-- Wrongly filtering Example 18.2 gives exactly the fiber of genuinely contradictory input. -/
theorem indistinguishable :
    {w ∈ (presentation (.known 1)).Comp | law.Holds w.model} = (family.select core).Comp := by
  rw [filtered_empty, Set.not_nonempty_iff_eq_empty.mp core_minimal.1]

/-- Diagnostics exist for the inconsistent input, including a reason for each candidate. -/
theorem failed_table :
    Nonempty (family.TableFailure core) ∧ ∀ w, Nonempty (family.TableViolation core w) := by
  let e := (Family.failureOf test core core_minimal.1).reason
  refine ⟨⟨e⟩, fun w => ?_⟩
  obtain ⟨⟨x, v⟩, _, rfl⟩ := List.mem_map.mp (e.complete w)
  exact ⟨v⟩

/-- The actual completion after deletion rules out every kind of spurious rejection. -/
theorem no_failure :
    let s := core.erase 0
    IsEmpty (family.TableViolation s (constant 1)) ∧ IsEmpty (family.TableFailure s) ∧
      IsEmpty (family.Failure family.TableFailure s) ∧
      IsEmpty (family.Pass family.TableFailure s [1]) ∧
      IsEmpty (Rejections (family.select s)) := by
  have hw := deletion_witnesses.1
  refine ⟨⟨fun e => e.not_mem hw⟩, ⟨fun e => e.not_nonempty ⟨_, hw⟩⟩,
    ⟨fun f => f.impossible ⟨_, hw⟩⟩, ⟨fun p => ?_⟩, ⟨fun e => e.impossible ⟨_, hw⟩⟩⟩
  exact p.failed.impossible ⟨_, family.antitone p.subset hw⟩

/-- The general negative table can also be recovered on the inconsistent input. -/
theorem rejection :
    Nonempty (Rejections (family.select core)) :=
  ⟨⟨finiteData.worlds.values.attachWith _ (fun w _ h => core_minimal.1 ⟨w, h⟩),
    by simpa using finiteData.worlds.complete⟩⟩

/-- A deletion trace cannot introduce a previously absent label. -/
theorem no_insertion : IsEmpty (family.History family.TableFailure ∅ {0}) := by
  constructor
  intro e
  generalize ht : ({0} : Finset (Fin 3)) = t at e
  cases e with
  | done => exact (by decide : ({0} : Finset (Fin 3)) ≠ ∅) ht
  | remove i hi _ _ => exact Finset.notMem_empty i hi
  | keep i hi _ _ => exact Finset.notMem_empty i hi

end SHIGURE.Observation.CoreExample

namespace SHIGURE.Observation.RowExample

/-- Dropping both equations cannot encode the two conflicting observations. -/
theorem no_empty_encoding :
    IsEmpty (Affine ((data ℤ).select [0, 1].toFinset) (restrictRows (system ℤ) some ∅)) :=
  ⟨fun a => inconsistent ℤ (a.nonempty_iff.mpr ⟨0, free ℤ 0⟩)⟩

/-- Assigning all rows to the background would force every value to match record one. -/
theorem no_wrong_owner :
    IsEmpty (RowEncoding (data ℤ) (system ℤ) (fun _ => none)) := by
  constructor
  intro a
  have h := (a.record (world ℤ 0) (Set.mem_univ _) 1).mpr (by simp)
  exact (show (0 : ℤ) ≠ 1 by decide) ((matches_iff ℤ _ _).mp h)

end SHIGURE.Observation.RowExample
