import Formal.SHIGURE.Part4.Ariadne.RuleRecordRules
import Formal.SHIGURE.Part4.Ariadne.ActionLawTest

/-! # The action rules can reject an arbitrary parameter in Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory ActionRule CellExample
attribute [local instance] ActionRule.output
universe u
variable (G : Type u) [CommGroup G]

/-- A raw record with both loops forbidden and the vertex free. -/
def rawIdentity : ActionRule.Record (frame (1 : G)) freeLayout ∅ Unit :=
  ⟨(identityData G).op, ()⟩

/-- This output lies in the actual admissible groupoid of Definition 8.1. -/
def accepted : Adm (frame (1 : G)) freeLayout ∅ Unit :=
  ⟨rawIdentity G, free_allowed G⟩

/-- The same groupoid of raw records also contains both constant operations. -/
def rawConstant : ActionRule.Record (frame (1 : G)) freeLayout ∅ Unit :=
  ⟨(constantData G).op, ()⟩

/-- They are rejected at the very same frame and permission set. -/
theorem rejected_constant (g : G) (hg : g ≠ 1) :
    rawConstant G ∉ admissible (frame (1 : G)) freeLayout ∅ Unit shape.outputType :=
  fun h => constant_fails G g hg h.equivariant

/-- A change of presentation is allowed to remember all vertex coordinates. -/
def labeled (b : (selection G).C0) : Adm (frame (1 : G)) freeLayout ∅ (selection G).C0 :=
  ⟨⟨(identityData G).op, b⟩, free_allowed G⟩

end SHIGURE.Ariadne.ReferenceExample
