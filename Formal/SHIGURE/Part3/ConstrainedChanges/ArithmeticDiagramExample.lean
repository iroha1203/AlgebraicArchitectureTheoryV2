import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramObjects
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticMovingExample
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerCandidateExamples

/-! # Scalar equations on the original quadratic diagram of Definition 8.5 -/

noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLawExample

open PolynomialRealizations SemanticChanges.CompletionCandidates GeneralQuadraticExamples

/-- Keep the original required equation, inverse marks, closed data and nonempty extra locus. -/
def constraints (n : ℤ) : DiagramLaws quadraticSpec where
  Name _ := Unit
  finite _ := inferInstance
  law _ := ArithmeticMovingExample.laws n

/-- Only the coefficient of the displayed scalar Law varies. -/
theorem model_test :
    (constraints 2).Holds quadraticSemantic ∧ ¬ (constraints 1).Holds quadraticSemantic :=
  ⟨fun _ _ => ArithmeticMovingExample.positive, fun h => ArithmeticMovingExample.negative (h () ())⟩

/-- The independent raw coefficient test distinguishes the two integers on the same data. -/
theorem coefficient_test :
    (constraints 2).Coefficients quadraticSemantic.toNaturalDiagramData.readout ∧
    ¬ (constraints 1).Coefficients quadraticSemantic.toNaturalDiagramData.readout :=
  ⟨((constraints 2).holds_iff _).mp model_test.1,
    fun h => model_test.2 (((constraints 1).holds_iff _).mpr h)⟩

/-- The original nonlinear model lifts to a genuine point of the new affine chart. -/
def point : (constraints 2).compile.chart.CoordinateRing →ₐ[ℤ] ℤ :=
  (constraints 2).ringPoints.symm ⟨quadraticSemantic, model_test.1⟩

/-- Reading the point recovers the whole diagram including all matrix and parameter data. -/
theorem recover : ((constraints 2).ringPoints point).val = quadraticSemantic :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- The original diagram has no lift after changing just this coefficient. -/
theorem no_lift (p : (constraints 1).compile.chart.CoordinateRing →ₐ[ℤ] ℤ) :
    ((constraints 1).ringPoints p).val ≠ quadraticSemantic := by
  intro e
  apply model_test.2
  rw [← e]
  exact ((constraints 1).ringPoints p).property

end SHIGURE.ConstrainedChanges.DiagramLawExample
