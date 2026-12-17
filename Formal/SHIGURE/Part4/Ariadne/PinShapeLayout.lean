import Formal.SHIGURE.Part4.Ariadne.PinShapePart

/-! # Fixed cells and old candidates in Proposition 11.10 -/

namespace SHIGURE.Ariadne.Pin
open Quiver
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)

/-- Keep the old candidates and mark every new edge as a candidate.
Only the permission set will prohibit their use. -/
def layout : Layout (shape D) where
  P := part D D.P
  candidates := (old D '' D.candidates) ∪ Set.range (copy D)
  outside := by
    rintro _ (⟨e, he, rfl⟩ | ⟨e, rfl⟩)
    · exact mt (edge_part D D.P e).mp (D.outside e he)
    · exact copy_outside D D.P e

/-- Names of the original candidates in the point environment. -/
def shared (e : D.Candidate) : (layout D).Candidate :=
  ⟨old D e.val, Or.inl ⟨e.val, e.property, rfl⟩⟩

/-- Every new edge is a candidate, even for an always allowed source. -/
def fresh (e : Free D) : (layout D).Candidate := ⟨copy D e, Or.inr ⟨e, rfl⟩⟩

/-- The original permission set selects only original candidates. -/
def scope (S : Set D.Candidate) : Set (layout D).Candidate := shared D '' S

/-- Proposition 11.10. Reflect and preserve the old permissions. -/
theorem scope_shared (S : Set D.Candidate) (e : D.Candidate) :
    shared D e ∈ scope D S ↔ e ∈ S := by
  refine ⟨?_, fun h => ⟨e, h, rfl⟩⟩
  rintro ⟨a, ha, h⟩
  have g : a = e := Subtype.ext (old_injective D (congrArg Subtype.val h))
  exact g ▸ ha

/-- Proposition 11.10. No fresh candidate may be adjusted. -/
theorem forbidden (S : Set D.Candidate) (e : Free D) : fresh D e ∉ scope D S := by
  rintro ⟨a, _, h⟩
  exact old_ne_copy D a.val e (congrArg Subtype.val h)

/-- Split checks of forbidden values between the two kinds of candidates. -/
theorem cases_candidate (e : (layout D).Candidate) :
    (∃ a, e = shared D a) ∨ (∃ b, e = fresh D b) := by
  rcases e.property with ⟨a, ha, h⟩ | ⟨b, h⟩
  · exact Or.inl ⟨⟨a, ha⟩, Subtype.ext h.symm⟩
  · exact Or.inr ⟨b, Subtype.ext h.symm⟩

end SHIGURE.Ariadne.Pin
