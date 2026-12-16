import Formal.SHIGURE.Part4.Ariadne.RestrictDiagram
import Formal.SHIGURE.Part4.Ariadne.ScopeExample

/-! # A fixed shape can drop one loop at a retained vertex -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample
universe u
variable {G : Type u} [CommGroup G]

/-- The retained loop is an actual generator of the fixed diagram. -/
def retained : Edge firstLoop.Point :=
  ⟨⟨vertex, trivial⟩, ⟨vertex, trivial⟩, ⟨false, rfl⟩⟩

/-- The retained edge maps to the first of the two original loops. -/
theorem retained_edge :
    firstLoop.index.map (Shape.edge firstLoop.skeleton retained) =
      Shape.edge cells ⟨vertex, vertex, false⟩ :=
  firstLoop.index_edge retained

/-- The second edge has the very same endpoints but is absent from the fixed generators. -/
theorem omitted_edge (e : Edge firstLoop.Point) :
    firstLoop.forgetEdge e ≠ ⟨vertex, vertex, true⟩ := by
  intro h
  have k : firstLoop.forgetEdge e ∈ firstLoop.edges := e.2.2.property
  rw [h] at k
  exact Bool.false_ne_true (Eq.symm k)

/-- The reference diagram on just the retained loop is defined even with a
nonidentity comparison on the omitted face. -/
theorem fixed_loop_map (g : G) :
    (firstLoop.fixedDiagram (frame g) (fixed_loop g)).map
      (Shape.edge firstLoop.skeleton retained) = 𝟙 (SingleObj.star G) :=
  (firstLoop.fixedDiagram_edge (frame g) (fixed_loop g) retained).trans (base_eq_id G _)

end SHIGURE.Ariadne.ReferenceExample
