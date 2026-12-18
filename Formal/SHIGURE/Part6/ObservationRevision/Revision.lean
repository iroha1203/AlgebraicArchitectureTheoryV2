import Formal.SHIGURE.Part6.PartialPresentations.PresentationCompletion

/-! # Additions and revisions of partial presentations (Definition 19.1)

## Implementation notes

A common frame fixes the signature, carriers and typed names. An addition
can strengthen the background and can add records. The middle presentation
of a span identifies retained information. Neither endpoint needs to extend
the other, and their records need not be jointly realizable.
-/

namespace SHIGURE.Observation.Presentation

universe u
variable {σ : Signature.{u}} {F : Frame σ} {P Q T : Presentation F}

/-- Retain every record and only add conditions. -/
def Adds (P Q : Presentation F) : Prop :=
  P.records ⊆ Q.records ∧ Q.background ⊆ P.background

/-- Componentwise description of an addition. -/
theorem adds_iff : P.Adds Q ↔ P.records ⊆ Q.records ∧ Q.background ⊆ P.background := Iff.rfl

/-- Succession of additions remains an addition. -/
theorem Adds.trans (h : P.Adds Q) (g : Q.Adds T) : P.Adds T :=
  ⟨h.1.trans g.1, g.2.trans h.2⟩

/-- Equation (19.1), also when the new records are inconsistent. -/
theorem Adds.subset (h : P.Adds Q) : Q.Comp ⊆ P.Comp := by
  intro w hw
  obtain ⟨hb, he⟩ := (Q.mem_comp w).mp hw
  exact (P.mem_comp w).mpr ⟨h.2 hb, fun e he' => he e (h.1 he')⟩

/-- Revision from P to Q through the common part T. -/
def Span (T P Q : Presentation F) : Prop := T.Adds P ∧ T.Adds Q

/-- Both changes from the retained records must be additions. -/
theorem span_iff : T.Span P Q ↔ T.Adds P ∧ T.Adds Q := Iff.rfl

/-- The common presentation contains both completion families. -/
theorem Span.subsets (h : T.Span P Q) : P.Comp ⊆ T.Comp ∧ Q.Comp ⊆ T.Comp :=
  ⟨h.1.subset, h.2.subset⟩

end SHIGURE.Observation.Presentation
