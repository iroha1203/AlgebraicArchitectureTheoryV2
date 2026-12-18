import Formal.SHIGURE.Part6.ObservationRevision.DefiniteAddition
import Formal.SHIGURE.Part6.PartialPresentations.SlotTransversal

/-! # Trusted presentations and unverified records (Setting 19.10)

## Implementation notes

The candidate index identifies an occurrence, even when two entries
happen to be equal. A Boolean specifies one of the two requested definite
values. Unknown and inconsistency remain distinct possible results of an
evaluation. The text's formula is interpreted at a fixed assignment.
Using a predicate on worlds also permits the affine tests of Chapter 18.
The finite algorithms take a complete enumeration of the index type.
-/

namespace SHIGURE.Observation
universe u v
variable {σ : Signature.{u}} {F : Frame σ} {ι : Type v}

/-- Trusted observations and individually identified hypotheses. -/
structure Candidates (F : Frame σ) (ι : Type v) where
  /-- The trusted part may already have a structural background. -/
  trusted : Presentation F
  /-- Unverified entries to consider for adoption. -/
  entry : ι → Entry F

namespace Candidates
variable (D : Candidates F ι)

/-- The presentation T_S, keeping all original records. -/
def select (S : Set ι) : Presentation F :=
  ⟨D.trusted.background, D.trusted.records ∪ D.entry '' S⟩

/-- An original completion survives precisely when it satisfies the selected records. -/
theorem mem_select (S : Set ι) (x : World F) :
    x ∈ (D.select S).Comp ↔
      x ∈ D.trusted.Comp ∧ ∀ i ∈ S, Entry.Matches x (D.entry i) := by
  rw [Presentation.mem_comp, Presentation.mem_comp]
  refine ⟨fun h => ⟨⟨h.1, fun e he => h.2 e (.inl he)⟩,
    fun i hi => h.2 _ (.inr ⟨i, hi, rfl⟩)⟩, ?_⟩
  rintro ⟨⟨hb, ht⟩, hs⟩
  refine ⟨hb, ?_⟩
  rintro e (he | ⟨i, hi, rfl⟩)
  · exact ht e he
  · exact hs i hi

/-- No selection changes the trusted records. -/
theorem adds_trusted (S) : D.trusted.Adds (D.select S) :=
  ⟨Set.subset_union_left, Set.Subset.rfl⟩

/-- Verifying additional candidates strengthens the selection. -/
theorem adds {S T : Set ι} (h : S ⊆ T) : (D.select S).Adds (D.select T) :=
  ⟨Set.union_subset_union_right _ (Set.image_mono h), Set.Subset.rfl⟩

/-- The designated definite answer, excluding unknown by construction. -/
def target (v : Bool) : Truth := if v then .yes else .no

/-- Both designated answers are definite. -/
theorem target_ne (v : Bool) : target v ≠ .unknown := by cases v <;> decide

variable (p : World F → Prop) (v : Bool)

/-- A sufficient selection cannot use an inconsistent presentation. -/
def Supports (S : Set ι) : Prop := value (D.select S).Comp p = some (target v)

/-- Test support using ordinary classical evaluations at all completions. -/
theorem supports_iff (S) : D.Supports p v S ↔
    (D.select S).Comp.Nonempty ∧ ∀ w ∈ (D.select S).Comp, (target v).Allows (p w) := by
  constructor
  · intro h
    refine ⟨?_, fun _ hw => value_allows hw h⟩
    by_contra hn
    exact (show (none : Option Truth) ≠ some (target v) by simp) (((value_none _ p).mpr hn).symm.trans h)
  · exact fun h => value_of_allows h.1 (target_ne v) h.2

/-- The bad completions in Setting 19.10 are taken before adopting any candidate. -/
def bad : Set (World F) := {w | w ∈ D.trusted.Comp ∧ ¬ (target v).Allows (p w)}

/-- Equation (19.7), indexed by the original candidates. -/
def disagreement (w : World F) : Set ι := {i | ¬ Entry.Matches w (D.entry i)}

/-- The hypergraph of disagreements over the entire bad family. -/
def edges : Set (Set ι) := D.disagreement '' D.bad p v

/-- Read an edge as a concrete counterexample and the records that exclude it. -/
theorem mem_edges (E) : E ∈ D.edges p v ↔ ∃ w ∈ D.trusted.Comp,
    ¬ (target v).Allows (p w) ∧ D.disagreement w = E :=
  ⟨fun ⟨w, ⟨hw, hn⟩, he⟩ => ⟨w, hw, hn, he⟩, fun ⟨w, hw, hn, he⟩ => ⟨w, ⟨hw, hn⟩, he⟩⟩

end Candidates
end SHIGURE.Observation
