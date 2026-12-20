import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Parameters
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

open CategoryTheory ConstrainedChanges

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
    fixedDiagramEvaluation.Valid (C := fun _ => Bool) matchesBit point false ∧
      ¬ fixedDiagramEvaluation.Valid (C := fun _ => Bool) matchesBit point true := by
  refine ⟨⟨fixedDiagramSolution.val.fiber, fixed_tests.1⟩, ?_⟩
  rintro ⟨x, h⟩
  exact no_true_label ⟨point, x⟩ h

/-- The nullary typed candidate given by the original Boolean parameter. -/
def bit (b : Bool) : RuleCandidate bitRule shape.outputType :=
  ⟨.app () b (fun i => Fin.elim0 i), _, RuleEvaluates.app (R := bitRule) () b
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) trivial⟩

/-- Evaluation in the syntax of Definition 8.1 recovers the record. -/
theorem bit_eval (b : Bool) : (bit b).eval = Discrete.mk b :=
  ((bit b).eval_eq_iff _).mpr (RuleEvaluates.app (R := bitRule) () b
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) trivial)

/-- Expose the bit before imposing the value test. -/
def label (i : Inputs) (x : (fixedRule restriction diagram bitEndpoint input).Marked i) :
    bitRule.Data shape.outputType := x.fst.fst.obj

/-- The typed expression imposes exactly the same primitive test as the bit. -/
theorem label_iff (i : Inputs) (b : Bool)
    (x : (fixedRule restriction diagram bitEndpoint input).Marked i) :
    Matches (H := fun _ => bitRule) (d := shape.outputType) label i (bit b) x ↔
      matchesBit i b x := by
  rw [Matches, bit_eval]
  exact ⟨fun e => congrArg Discrete.as e, fun h => Discrete.ext h⟩

/-- Positive and negative tests on the actual typed syntax. Both expressions
are defined and admissible. Only the first has a completed solution. -/
theorem typed_validity :
    let t := Matches (H := fun _ => bitRule) (d := shape.outputType) label
    fixedDiagramEvaluation.Valid t point (bit false) ∧
      ¬ fixedDiagramEvaluation.Valid t point (bit true) := by
  refine ⟨⟨fixedDiagramSolution.val.fiber, (label_iff _ _ _).mpr fixed_tests.1⟩, ?_⟩
  rintro ⟨x, h⟩
  exact fixed_validity.2 ⟨x, (label_iff _ _ _).mp h⟩

end SHIGURE.SolutionFamily.TwoPoint
