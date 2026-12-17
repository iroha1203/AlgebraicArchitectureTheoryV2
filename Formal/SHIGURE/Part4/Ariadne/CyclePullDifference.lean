import Formal.SHIGURE.Part4.Ariadne.CyclePullArrows
import Formal.SHIGURE.Part4.Ariadne.CycleClassData

/-! # Components of seams in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory Limits
variable (T : A ≃ₗ[F] A)

/-- The relative displacement records the second label minus the first. -/
def displacement (a : Ordinary T) : A := (seam T a).2 - (seam T a).1

/-- Only the return label can affect this difference. -/
theorem displacement_move (a b : Ordinary T) (p : Compatible T a b) :
    displacement T b = displacement T a + (p.val.2 - T p.val.2) := by
  have h := congrArg (fun z : A × A => z.2 - z.1) p.property
  change p.val.1 + (seam T b).2 - (p.val.1 + (seam T b).1) =
    (seam T a).2 + p.val.2 - ((seam T a).1 + T p.val.2) at h
  rw [add_sub_add_left_eq_sub, add_sub_add_comm] at h
  exact h

/-- Once the return label is prescribed, the diagonal label solves the other equation. -/
theorem displacement_lift (a b : Ordinary T) (c : A)
    (h : displacement T b = displacement T a + (c - T c)) :
    Nonempty (Compatible T a b) := by
  refine ⟨⟨((seam T a).2 + c - (seam T b).2,c), Prod.ext ?_ (sub_add_cancel _ _)⟩⟩
  change (seam T a).2 + c - (seam T b).2 + (seam T b).1 = (seam T a).1 + T c
  change (seam T b).2 - (seam T b).1 = _ at h
  rw [sub_eq_iff_eq_add.mp h, displacement]
  abel

/-- Two objects are isomorphic exactly when the projected differences agree. -/
theorem seam_iso (a b : Ordinary T) :
    IsIsomorphic a b ↔ project T (displacement T a) = project T (displacement T b) := by
  rw [project_eq]
  constructor
  · rintro ⟨g⟩
    exact ⟨_,displacement_move T a b (comparisons T a b g.hom)⟩
  · rintro ⟨c,h⟩
    obtain ⟨p⟩ := displacement_lift T a b c h
    let g := (comparisons T a b).symm p
    letI := invertible T g
    exact ⟨asIso g⟩

end SHIGURE.Ariadne.RoundTrip
