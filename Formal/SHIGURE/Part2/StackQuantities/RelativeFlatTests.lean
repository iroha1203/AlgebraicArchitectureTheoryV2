import Formal.SHIGURE.Part2.Quotient.StackGeometry
import Mathlib.CategoryTheory.Bicategory.Grothendieck

/-! # Original structural flat tests for relative quantity geometry -/

noncomputable section
namespace SHIGURE.StackQuantities
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite
universe u
variable {F : StackGeometry.SchemePF.{u}}

/-- The flat fppf site is selected by flatness and local finite presentation
of the original structural test map, before constructing its residual ideal. -/
def PrimitiveStructureOnStack.IsFlatTest (T : CoGrothendieck F) : Prop :=
  StackGeometry.SchemeMorphProperty (StackGeometry.schemePoint F T.fiber)
    (fun {_ _} f => Flat f ∧ LocallyOfFinitePresentation f)

end SHIGURE.StackQuantities
