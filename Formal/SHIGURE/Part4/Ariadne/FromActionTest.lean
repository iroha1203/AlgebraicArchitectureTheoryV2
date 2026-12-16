import Formal.SHIGURE.Part4.Ariadne.FromActionEquivalence
import Formal.SHIGURE.Part4.Ariadne.FromActionExample

/-! # A nontrivial physical comparison recovered through both fibers -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory ActionRule CellExample
attribute [local instance] ActionRule.output
universe u
variable (G : Type u) [CommGroup G]

/-- Both the source identification and the unique value are preserved by the shift. -/
def familyShift (g : G) : identityChange G ⟶ identityChange G :=
  liftComparison _ _ (admissibleShift G g)

/-- Reading this comparison through the two pullbacks gives back the complete loop action. -/
theorem shift_recovered (g : G) :
    arrow (((strictRecovery (frame (1 : G)) freeLayout ∅).functor.map (familyShift G g)).app
      vertex) = g := by
  change (selection G).act ((0 : (selection G).A vertex) + coordinate vertex g) = g
  rw [zero_add]
  rfl

/-- In particular no nonzero comparison can become the identity in the conditional family. -/
theorem shift_visible (g : G) (hg : g ≠ 1) : familyShift G g ≠ 𝟙 _ := by
  intro h
  exact admissibleShift_ne G g hg (congrArg (fun f => f.fst.fst) h)

end SHIGURE.Ariadne.ReferenceExample
