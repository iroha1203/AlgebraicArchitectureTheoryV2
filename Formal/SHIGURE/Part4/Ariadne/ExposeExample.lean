import Formal.SHIGURE.Part4.Ariadne.ExposeRead
import Formal.SHIGURE.Part4.Ariadne.RepairExample

/-! # Shared readings on the two parallel loops of Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Expose
open CategoryTheory ReferenceExample CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- Read the correction on the second loop. The shared value is zero
exactly when the given comparison of the two paths is the identity. -/
theorem loop (g : G) :
    ((read (fun _ : Unit => ⟨vertex, vertex, true⟩) (fun _ : Unit => vertex)
      (frame g) layout Set.univ).obj (repair g)).value () = 0 ↔ g = 1 := by
  have h : (repair g).coord = rightOnly g :=
    congrArg (fun A => A.h.val) (Solution.solve_realize (solution g))
  change (repair g).coord ⟨vertex, vertex, true⟩ = 0 ↔ _
  rw [h]
  exact (congrArg (fun x => x = 0) (delta_coordinate g ()).symm).to_iff.trans (delta_iff g ())

end SHIGURE.Ariadne.Expose
