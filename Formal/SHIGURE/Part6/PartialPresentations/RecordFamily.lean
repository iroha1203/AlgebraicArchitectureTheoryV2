import Formal.SHIGURE.Part6.PartialPresentations.PresentationCompletion
import Mathlib.Data.Finset.Basic

/-! # Consistency tests with retained evidence (Theorem 18.3)

## Implementation notes

Labels are distinct even if two records happen to agree. A finite subset
selects the active entries, leaving the signature, slots and background
fixed. The failure type is indexed by this same subset so that the trace
of deletion can carry different failed tests or matrix rows at each step.
-/

namespace SHIGURE.Observation

universe u v w
variable {σ : Signature.{u}} {F : Frame σ} {ι : Type v}

/-- A successful test supplies an actual completion. A failure includes diagnostic data. -/
inductive Check (P : Presentation F) (E : Type w)
  | found (point : ↥P.Comp)
  | failed (evidence : E) (impossible : ¬ P.Comp.Nonempty)

/-- Read the exact nonemptiness decision without losing the richer test interface. -/
def Check.decision {P : Presentation F} {E : Type w} :
    Check P E → Decidable P.Comp.Nonempty
  | .found x => isTrue ⟨x.val, x.property⟩
  | .failed _ h => isFalse h

/-- Fixed background and individually addressable records. -/
structure Family (F : Frame σ) (ι : Type v) where
  /-- All conditions that cannot be deleted. -/
  background : Set (World F)
  /-- One record per label. -/
  entry : ι → Entry F

namespace Family

variable (D : Family F ι)

/-- The presentation selected for a test. -/
def select (s : Finset ι) : Presentation F :=
  ⟨D.background, {e | ∃ i ∈ s, D.entry i = e}⟩

/-- Check active labels, even when several name the same primitive item. -/
theorem mem_select (s : Finset ι) (x : World F) :
    x ∈ (D.select s).Comp ↔
      x ∈ D.background ∧ ∀ i ∈ s, Entry.Matches x (D.entry i) := by
  rw [Presentation.mem_comp]
  refine ⟨fun h => ⟨h.1, fun i hi => h.2 _ ⟨i, hi, rfl⟩⟩, ?_⟩
  rintro ⟨hb, h⟩
  refine ⟨hb, ?_⟩
  rintro e ⟨i, hi, rfl⟩
  exact h i hi

/-- The empty selection tests precisely the fixed background. -/
theorem select_empty : (D.select ∅).Comp = D.background := by
  ext x
  simp [mem_select]

/-- Removing labels preserves all witnesses, including their slot assignments. -/
theorem antitone {s t : Finset ι} (h : s ⊆ t) :
    (D.select t).Comp ⊆ (D.select s).Comp := by
  intro x hx
  obtain ⟨hb, he⟩ := (D.mem_select _ _).mp hx
  exact (D.mem_select _ _).mpr ⟨hb, fun i hi => he i (h hi)⟩

/-- A single test procedure applicable after any subset of deletions. -/
abbrev Test (E : Finset ι → Type w) := (s : Finset ι) → Check (D.select s) (E s)

end Family
end SHIGURE.Observation
