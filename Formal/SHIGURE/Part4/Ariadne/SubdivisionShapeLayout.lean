import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapePart

/-! # All permission sets after subdividing an always allowed edge in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open Quiver
universe u v r s
variable {V : Type u} [Quiver.{v} V] (e : Edge V) {K : Cells.{u,v,r,s} V}

variable (D : Layout K)

/-- The same fixed cells and candidates, read by their original names. -/
def layout : Layout (shape e K) where
  P := part e D.P
  candidates := project e ⁻¹' D.candidates
  outside a ha := D.outside (project e a) ha

/-- No new fixed or candidate restriction appears on either segment. -/
theorem always_iff (a : Edge (Node e)) :
    a ∈ (layout e D).always ↔ project e a ∈ D.always := Iff.rfl

variable (h : e ∈ D.always)

include h in
/-- The new vertex is free and both segments are always allowed. -/
theorem free : Node.mid ∉ (layout e D).P.vertices ∧
    first e ∈ (layout e D).always ∧ second e ∈ (layout e D).always :=
  ⟨h.1, h, h⟩

/-- An old candidate survives under its own name. -/
def remaining (b : D.Candidate) : Rest e :=
  ⟨b.val, fun g => h.2 (g ▸ b.property)⟩

/-- The old candidate names are in bijection with the new ones. -/
def candidate : D.Candidate ≃ (layout e D).Candidate where
  toFun b := ⟨keep e (remaining e D h b), b.property⟩
  invFun a := ⟨project e a.val, a.property⟩
  left_inv _ := rfl
  right_inv a := Subtype.ext ((project_eq e a.val (remaining e D h
    ⟨project e a.val, a.property⟩)).mp rfl).symm

/-- Transport any choice of permissions with the unchanged candidate names. -/
def scope (S : Set D.Candidate) : Set (layout e D).Candidate := candidate e D h '' S

/-- Precisely the same candidates are allowed. -/
theorem mem_scope (S : Set D.Candidate) (b : D.Candidate) :
    candidate e D h b ∈ scope e D h S ↔ b ∈ S :=
  (candidate e D h).injective.mem_set_image

/-- The assignment preserves all permission inclusions. -/
theorem scope_mono {S T : Set D.Candidate} (i : S ⊆ T) :
    scope e D h S ⊆ scope e D h T :=
  Set.image_mono i

end SHIGURE.Ariadne.Subdivision
