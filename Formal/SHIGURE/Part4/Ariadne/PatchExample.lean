import Formal.SHIGURE.Part4.Ariadne.PatchData
import Formal.SHIGURE.Part4.Ariadne.LocalArrowTest

/-! # A vertical comparison before and after dropping the face in (11.6) -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable (G : Type u) [CommGroup G]

/-- Keep the first loop and the vertex of the two-loop presentation. -/
theorem first_in_face : firstLoop.Sub boundary :=
  ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ h => False.elim h, fun _ h => False.elim h⟩

/-- Even when the second loop is dropped, the entire vertex action is retained. -/
theorem retained_shift (g : G) :
    arrow (((Patch.restrict (frame (1 : G)) freeLayout.P first_in_face).map
      (localShift G g)).app ⟨vertex, trivial⟩) = g := rfl

/-- Restriction does not identify a nontrivial vertex component with the identity. -/
theorem retained_shift_ne (g : G) (hg : g ≠ 1) :
    (Patch.restrict (frame (1 : G)) freeLayout.P first_in_face).map (localShift G g) ≠ 𝟙 _ := by
  intro h
  exact hg (congrArg (fun f : LocalReident ((localStatic G).restrict first_in_face)
    ((localStatic G).restrict first_in_face) => arrow (f.app ⟨vertex, trivial⟩)) h)

end SHIGURE.Ariadne.ReferenceExample
