import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapeNames

/-! # Projection of edge names in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open Quiver
universe u v r s
variable {V : Type u} [Quiver.{v} V] (e : Edge V) {K : Cells.{u,v,r,s} V}

/-- Collapse the two new segments to their common old name.
Preimages under this map describe all subdivided regions. -/
def project (a : Edge (Node e)) : Edge V :=
  Sum.elim Subtype.val (fun _ => e) (names e a)

/-- Surviving edges retain their old names. -/
theorem project_keep (b : Rest e) : project e (keep e b) = b.val := rfl

/-- Projecting the first segment recovers the subdivided edge. -/
theorem project_first : project e (first e) = e := rfl

/-- Projecting the second segment recovers the same edge. -/
theorem project_second : project e (second e) = e := rfl

/-- The subdivision recovers every old edge, even in a loop. -/
theorem project_surjective : Function.Surjective (project e) := by
  intro b
  by_cases h : b = e
  · exact ⟨first e, h.symm⟩
  · exact ⟨keep e ⟨b,h⟩, rfl⟩

/-- Only the chosen name has a nonsingleton fiber. -/
theorem project_eq (a : Edge (Node e)) (b : Rest e) :
    project e a = b.val ↔ a = keep e b := by
  refine ⟨fun h => ?_, fun h => by rw [h, project_keep]⟩
  rcases cases_edge e a with ⟨c, rfl⟩ | rfl | rfl
  · exact congrArg (keep e) (Subtype.ext h)
  · exact (b.property h.symm).elim
  · exact (b.property h.symm).elim

end SHIGURE.Ariadne.Subdivision
