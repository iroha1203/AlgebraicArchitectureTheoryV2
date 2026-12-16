import Formal.SHIGURE.Part4.Ariadne.RepairRealize
import Formal.SHIGURE.Part4.Ariadne.ScopeExample

/-! # A repair requiring permission for the second loop in Definition 11.4 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- A solution on the full scope. -/
def solution (g : G) : Solution (frame g) layout Set.univ :=
  ⟨⟨rightOnly g, permitted g⟩, right_equation g⟩

/-- Allowing the second loop suffices to produce a repair by actual lifts. -/
def repair (g : G) : Repair (frame g) layout Set.univ := (solution g).realize

/-- Without permission, the two actual operations must both be the
reference operations, so a nonidentity comparison is impossible. -/
theorem no_repair (g : G) (hg : g ≠ 1) : IsEmpty (Repair (frame g) layout ∅) := by
  refine ⟨fun A => ?_⟩
  have he : A.op = (selection G).base := by
    funext e
    cases h : (e.2.2 : Bool) with
    | false => exact A.fixed e h
    | true => exact A.forbidden ⟨e, h⟩ (fun a => a)
  have eq := A.face ()
  rw [he] at eq
  exact hg ((delta_iff g ()).mp (((frame g).delta_zero_iff ()).mpr eq))

end SHIGURE.Ariadne.ReferenceExample
