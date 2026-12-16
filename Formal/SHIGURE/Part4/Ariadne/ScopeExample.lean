import Formal.SHIGURE.Part4.Ariadne.ScopeData
import Formal.SHIGURE.Part4.Ariadne.PieceExample

/-! # A fixed loop and a single candidate edge in Definition 11.4 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- The face can be fixed exactly for the identity comparison. -/
theorem fixed_test (g : G) : boundary.Fixed (frame g) ↔ g = 1 := by
  rw [Closed.fixed_iff]
  exact ⟨fun h => (delta_iff g ()).mp (congrFun h ⟨(), trivial⟩),
    fun h => funext fun f => (delta_iff g f.val).mpr h⟩

/-- The first loop is fixed and the second loop is a candidate. -/
def layout : Layout cells where
  P := firstLoop
  candidates := {e | (e.2.2 : Bool) = true}
  outside _ h k := Bool.false_ne_true (Eq.trans (Eq.symm k) h)

/-- The chosen fixed loop carries no face constraint. -/
theorem fixed_loop (g : G) : layout.P.Fixed (frame g) := fun _ h => False.elim h

/-- The full permission set allows the corrective cochain. -/
theorem permitted (g : G) : rightOnly g ∈ layout.C1 (selection G) Set.univ :=
  ⟨discarded g, fun _ h => (h trivial).elim⟩

/-- Without that permission a nontrivial correction fails the support test. -/
theorem forbidden (g : G) (h : g ≠ 1) :
    rightOnly g ∉ layout.C1 (selection G) ∅ := by
  intro e
  have a := e.2 ⟨⟨vertex, vertex, true⟩, rfl⟩ (fun h => h)
  apply h
  exact (delta_iff g ()).mp ((delta_coordinate g ()).trans a)

end SHIGURE.Ariadne.ReferenceExample
