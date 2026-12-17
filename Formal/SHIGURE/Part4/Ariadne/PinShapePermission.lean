import Formal.SHIGURE.Part4.Ariadne.PinShapeLayout

/-! # The old partition in Proposition 11.10 -/

namespace SHIGURE.Ariadne.Pin
open Quiver
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)

/-- The original candidate names are exactly the old edges
whose images are candidates. -/
theorem candidate_iff (e : Edge V) :
    old D e ∈ (layout D).candidates ↔ e ∈ D.candidates := by
  refine ⟨?_, fun h => Or.inl ⟨e, h, rfl⟩⟩
  rintro (⟨a, h, g⟩ | ⟨b, g⟩)
  · exact old_injective D g ▸ h
  · exact (old_ne_copy D e b g.symm).elim

/-- No always allowed edge becomes a candidate on the old side
of the point environment. -/
theorem always_iff (e : Edge V) :
    old D e ∈ (layout D).always ↔ e ∈ D.always :=
  and_congr (not_congr (edge_part D D.P e)) (not_congr (candidate_iff D e))

/-- Enlarging the shared scope keeps all new edges forbidden
and respects the inclusion on original names. -/
theorem scope_mono {S T : Set D.Candidate} (h : S ⊆ T) :
    scope D S ⊆ scope D T :=
  Set.image_mono h

end SHIGURE.Ariadne.Pin
