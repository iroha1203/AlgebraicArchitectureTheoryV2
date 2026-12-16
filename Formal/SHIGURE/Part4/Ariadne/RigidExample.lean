import Formal.SHIGURE.Part4.Ariadne.RigidComparison
import Formal.SHIGURE.Part4.Ariadne.RepairLoopExample
import Formal.SHIGURE.Part4.Ariadne.RepairExample

/-! # Distinguishing edges and comparisons in the strict presentation of Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- The diagram with the second edge allowed realizes the original comparison. -/
theorem rigid_comparison (g : G) (f : cells.F) :
    ((repair g).rigid.diagram.mapIso (Shape.comparison cells f)).hom = g :=
  congrArg Iso.hom ((repair g).rigid.toCoreDiagram.diagram_comparison f)

/-- Without that permission no such diagram exists for a nonidentity comparison. -/
theorem no_rigid (g : G) (h : g ≠ 1) : IsEmpty (Rigid (frame g) layout ∅) :=
  ⟨fun A => (no_repair g h).false A.repair⟩

/-- When the edges are forbidden but the vertex is free,
a nonidentity reidentification survives in the actual diagram. -/
theorem rigid_detected (g : G) (h : g ≠ 1) :
    ((rigidEquivalence (frame (1 : G)) freeLayout ∅).functor.map (loopAction g)).iso ≠
      Iso.refl _ := by
  intro e
  exact h (congrArg (fun f => f.hom.app (Shape.vertex cells vertex)) e)

end SHIGURE.Ariadne.ReferenceExample
