import Formal.SHIGURE.Part4.Ariadne.FromActionData
import Formal.SHIGURE.Part4.Ariadne.RuleRecordTest

/-! # Identity operations and the conditional change family of Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory ActionRule CellExample
attribute [local instance] ActionRule.output
universe u
variable (G : Type u) [CommGroup G]

/-- A conditional change at the regular identity model with both loops forbidden. -/
def identityChange : Family (frame (1 : G)) freeLayout ∅ Unit :=
  includeRecord _ _ _ _ (accepted G)

/-- Its underlying state is the original arrow from the empty source. -/
theorem identity_state :
    ((changes _ _ _ _).obj (identityChange G).fst.fst).of.hom = Active.state (identityModel G) := rfl

/-- Retaining a change of presentation keeps the chosen coordinate in the actual fiber. -/
theorem coordinate_kept (b : (selection G).C0) :
    (includeRecord _ _ _ _ (labeled G b)).fst.fst.obj.label = b := rfl

/-- The evaluation witness cannot turn the two constant maps into an accepted change. -/
theorem impossible_state (g : G) (hg : g ≠ 1)
    (A : Family (frame (1 : G)) freeLayout ∅ Unit) : A.fst.fst.obj ≠ rawConstant G := by
  intro h
  exact rejected_constant G g hg (h ▸ A.fst.fst.property)

end SHIGURE.Ariadne.ReferenceExample
