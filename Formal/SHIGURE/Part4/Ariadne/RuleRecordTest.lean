import Formal.SHIGURE.Part4.Ariadne.RuleRecordExample
import Formal.SHIGURE.Part4.Ariadne.RuleRecordInvariant
import Formal.SHIGURE.Part4.Ariadne.RuleRecordPresentation

/-! # Detection of translations and rejection of failed outputs in Definition 8.1 -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory ActionRule CellExample ConstrainedChanges
attribute [local instance] ActionRule.output
universe u
variable (G : Type u) [CommGroup G]

/-- Both forbidden operations admit the simultaneous translation as a comparison. -/
def admissibleShift (g : G) : accepted G ⟶ accepted G :=
  (ActionRule.comparisonEquiv (accepted G) (accepted G)).symm
    ⟨shiftMap G g, shift_pointed G g⟩

/-- The nonzero comparison survives passage to the admissible subgroupoid. -/
theorem admissibleShift_ne (g : G) (hg : g ≠ 1) : admissibleShift G g ≠ 𝟙 _ := by
  intro h
  apply shift_parameter G g hg
  exact congrArg (fun f : accepted G ⟶ accepted G => f.hom.raw.app vertex 0) h

/-- Comparison invariance rules out a map to a failed parameter. -/
theorem no_comparison (g : G) (hg : g ≠ 1) : IsEmpty (rawIdentity G ⟶ rawConstant G) :=
  ⟨fun f => rejected_constant G g hg ((invariant (frame (1 : G)) freeLayout ∅ Unit f).mp
    (accepted G).property)⟩

/-- The retained vertex label is read back exactly after syntax evaluation. -/
theorem eval_label (b : (selection G).C0) :
    ((evaluate (frame (1 : G)) freeLayout ∅ (selection G).C0).obj
      (toSyntax _ _ _ _ (labeled G b))).obj.label = b := by
  rw [evaluate_toSyntax]
  rfl

end SHIGURE.Ariadne.ReferenceExample
