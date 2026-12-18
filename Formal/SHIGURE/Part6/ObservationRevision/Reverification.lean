import Formal.SHIGURE.Part6.ObservationRevision.SupportSearch

/-! # Recomputing after an unexpected verification (Proposition 19.12)

## Implementation notes

Remove exactly the investigated occurrence from the index type.
A different hypothesis may still carry the same entry, and a trusted
record is never deleted by this step. The verified result is kept
for every subsequent selection. The new family need not be jointly
consistent, so the new tests are indexed by the new presentation.
-/

namespace SHIGURE.Observation.Candidates
universe u v
variable {σ : Signature.{u}} {F : Frame σ} {ι : Type v}
  (D : Candidates F ι) (i : ι) (actual : Entry F)

/-- Promote the actual result to trusted status and retire the tested candidate. -/
def revise : Candidates F {j // j ≠ i} where
  trusted := ⟨D.trusted.background, insert actual D.trusted.records⟩
  entry j := D.entry j.val

/-- The new trusted family is cut out by the actual observation alone. -/
theorem mem_revised (w : World F) :
    w ∈ (D.revise i actual).trusted.Comp ↔ w ∈ D.trusted.Comp ∧ Entry.Matches w actual := by
  rw [Presentation.mem_comp, Presentation.mem_comp]
  refine ⟨fun h => ⟨⟨h.1, fun e he => h.2 e (.inr he)⟩, h.2 _ (.inl rfl)⟩, ?_⟩
  rintro ⟨⟨hb, hr⟩, ha⟩
  refine ⟨hb, ?_⟩
  rintro e (rfl | he)
  · exact ha
  · exact hr e he

/-- A differing candidate can occur in the new trusted records only if it
was independently trusted already. -/
theorem retired (h : actual ≠ D.entry i) :
    D.entry i ∈ (D.revise i actual).trusted.records ↔ D.entry i ∈ D.trusted.records :=
  ⟨fun he => Or.resolve_left he (Ne.symm h), Or.inr⟩

/-- The exact new completion test for any remaining candidates. -/
theorem mem_revised_select (S : Set {j // j ≠ i}) (w : World F) :
    w ∈ ((D.revise i actual).select S).Comp ↔
      w ∈ (D.select (Subtype.val '' S)).Comp ∧ Entry.Matches w actual := by
  rw [mem_select, mem_revised, D.mem_select]
  exact ⟨fun h => ⟨⟨h.1.1, by rintro _ ⟨j, hj, rfl⟩; exact h.2 j hj⟩, h.1.2⟩,
    fun h => ⟨⟨h.1.1, h.2⟩, fun j hj => h.1.2 _ ⟨j, hj, rfl⟩⟩⟩

/-- Replace the tested occurrence while retaining the other selected records. -/
theorem revision_span (S : Set {j // j ≠ i}) :
    (D.select (Subtype.val '' S)).Span (D.select (insert i (Subtype.val '' S)))
      ((D.revise i actual).select S) := by
  refine ⟨D.adds (Set.subset_insert _ _), ?_, Set.Subset.rfl⟩
  rintro e (he | ⟨j, ⟨k, hk, rfl⟩, rfl⟩)
  · exact .inl (.inr he)
  · exact .inr ⟨k, hk, rfl⟩

/-- Remove the tested occurrence from the executable traversal. -/
def remaining [DecidableEq ι] (e : Enumeration ι) : Enumeration {j // j ≠ i} :=
  ⟨(e.values.filter (· ≠ i)).attachWith (· ≠ i)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2),
    fun j => (List.mem_attachWith _ j).mpr
      (List.mem_filter.mpr ⟨e.complete j.val, decide_eq_true j.property⟩)⟩

variable [DecidableEq ι] (p : World F → Prop) (v : Bool) (e : Enumeration ι)
  (check : Decidable (D.revise i actual).trusted.Comp.Nonempty)
  (test : (D.revise i actual).Test p v)

/-- Return the consistency bit of the verified data and all recomputed minimal supports. -/
def recompute : Bool × List (Finset {j // j ≠ i}) :=
  (@decide _ check, (D.revise i actual).supports p v (remaining i e) test)

/-- Both parts of the recomputation refer to the new, verified family. -/
theorem recompute_spec :
    ((D.recompute i actual p v e check test).1 = true ↔
      ∃ w ∈ D.trusted.Comp, Entry.Matches w actual) ∧
    ∀ s, s ∈ (D.recompute i actual p v e check test).2 ↔
      Minimal ((D.revise i actual).Supports p v) (s : Set {j // j ≠ i}) := by
  refine ⟨?_, fun s => (D.revise i actual).mem_supports p v _ test s⟩
  exact decide_eq_true_iff.trans (exists_congr fun w => D.mem_revised i actual w)

end SHIGURE.Observation.Candidates
