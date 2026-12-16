import Formal.SHIGURE.Part4.Ariadne.SectionsData
import Formal.SHIGURE.Part4.Ariadne.ScopeExample

/-! # Relative restriction in the two-loop example of Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Piece
universe u
variable {G : Type u} [CommGroup G]

/-- Use the physical target kernel for each of the two parallel loops. -/
abbrev fibers (G : Type u) [CommGroup G] (e : Edge (Quiver.SingleObj Bool)) :=
  (selection G).A e.2.1

/-- The correcting edge cochain lies in the relative group on the face. -/
def onFace (g : G) : Relative (fibers G) firstLoop.edges boundary.edges :=
  project (fibers G) firstLoop.edges boundary.edges
    (⟨rightOnly g, discarded g⟩ : firstLoop.rel1 (selection G))

/-- Local restriction retains the physical repair equation. -/
theorem onFace_equation (g : G) :
    boundary.d1 (selection G) (onFace g).val = -boundary.delta (frame g) :=
  local_equation g

/-- Setting the same nonidentity correction on both edges violates the fixed condition. -/
theorem not_relative (g : G) (h : g ≠ 1) :
    (fun e : boundary.edges => coordinate e.val.2.1 g) ∉
      Relative (fibers G) firstLoop.edges boundary.edges := by
  intro e
  have a := (mem_relative _ _ _).mp e ⟨⟨vertex, vertex, false⟩, trivial⟩ rfl
  apply h
  exact (delta_iff g ()).mp ((delta_coordinate g ()).trans a)

end SHIGURE.Ariadne.ReferenceExample
