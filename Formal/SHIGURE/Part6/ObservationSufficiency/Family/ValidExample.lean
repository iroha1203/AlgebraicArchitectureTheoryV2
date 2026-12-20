import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Validity
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Example

/-! # A proposed bit and all of its fixed identifications

## Implementation notes

The nullary Boolean rule has two admissible parameters. Once the fixed
diagram is imposed, its mark rules out the second parameter even though
the entire evaluation target is permitted. The test below reads just the
raw bit. No condition on its endpoint mark or its value is built into it.
-/

noncomputable section
namespace SHIGURE.SolutionFamily.TwoPoint

open CategoryTheory

attribute [local instance] bitGroupoid

/-- The proposed parameter only specifies the Boolean entry of the record. -/
def matchesBit (i : Inputs) (b : Bool)
    (x : (fixedRule restriction diagram bitEndpoint input).Marked i) : Prop :=
  x.fst.fst.obj.as = b

/-- The raw parameter test agrees with the original Boolean entry. -/
theorem matchesBit_iff (i : Inputs) (b : Bool)
    (x : (fixedRule restriction diagram bitEndpoint input).Marked i) :
    matchesBit i b x ↔ x.fst.fst.obj.as = b := Iff.rfl

/-- The supplied solution of the fixed declaration passes exactly one
parameter test. -/
theorem fixed_tests :
    matchesBit point false fixedDiagramSolution.val.fiber.fst ∧
      ¬ matchesBit point true fixedDiagramSolution.val.fiber.fst :=
  ⟨rfl, no_true_label fixedDiagramSolution.val⟩

/-- Both outcomes for Section 20.3, on one input and the same rule. -/
theorem fixed_validity :
    fixedDiagramEvaluation.Valid matchesBit point false ∧
      ¬ fixedDiagramEvaluation.Valid matchesBit point true := by
  refine ⟨⟨fixedDiagramSolution.val.fiber, fixed_tests.1⟩, ?_⟩
  rintro ⟨x, h⟩
  exact no_true_label ⟨point, x⟩ h

end SHIGURE.SolutionFamily.TwoPoint
