import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftExamples
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerCandidateExamples

/-! # The two lifting tests on the nonlinear marked model of Definition 8.5 -/

noncomputable section
namespace SHIGURE.MarkedLift
open SemanticChanges.CompletionCandidates GeneralQuadraticExamples ConstrainedChanges SquareZero

/-- The original quadratic family has a fixed block, inverse arrows and
a unit condition. Both obstruction tests use this diagram modulo two. -/
theorem quadratic_contrast :
    let E := (semanticDiagramCoefficientFunctor (P := quadraticSpec)
      (Algebra.ofId ℤ (ZMod 4))).obj quadraticSemantic
    let D := (semanticDiagramCoefficientFunctor (P := quadraticSpec) modTwo).obj E
    obstruction quadraticSpec D modTwo surjective_modTwo = 0 ∧
      obstruction (withTwo quadraticSpec) (withTwoSolution quadraticSpec D)
        modTwo surjective_modTwo ≠ 0 :=
  contrast quadraticSpec _

end SHIGURE.MarkedLift
