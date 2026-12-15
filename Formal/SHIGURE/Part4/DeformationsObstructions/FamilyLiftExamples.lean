import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftObstruction
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftExamples

/-! # Positive and negative semantic fibers over the same marked diagram -/

noncomputable section
namespace SHIGURE.FamilyLift
open SemanticChanges.CompletionCandidates ConstrainedChanges
open ConstrainedChanges.FinitePolynomialCandidateBaseChange SquareZero

/-- Apply the general comparison to independently defined whole diagrams. -/
theorem diagram_test (P : PolynomialDiagramSpec ℤ) (D : SemanticDiagram P (ZMod 2)) :
    obstruction modTwo P.ringPointSemanticEquiv D MarkedLift.surjective_modTwo = 0 ↔
      Nonempty (MarkedLift.Solutions P D modTwo) :=
  zero_iff modTwo P.ringPointSemanticEquiv P.ringPointSemanticEquiv
    (semanticDiagramCoefficientFunctor (P := P) modTwo).obj
    (fun _ => (ringPointSemanticEquiv_natural P _ _).symm)
    D MarkedLift.surjective_modTwo four_square

/-- The original lift and its obstruction after adding the equation two equals zero.
All models and arrow coordinates in the reduction are kept unchanged. -/
theorem diagram_pair (P : PolynomialDiagramSpec ℤ) (E : SemanticDiagram P (ZMod 4)) :
    let D := (semanticDiagramCoefficientFunctor (P := P) modTwo).obj E
    obstruction modTwo P.ringPointSemanticEquiv D MarkedLift.surjective_modTwo = 0 ∧
    obstruction modTwo (MarkedLift.withTwo P).ringPointSemanticEquiv
      (MarkedLift.withTwoSolution P D) MarkedLift.surjective_modTwo ≠ 0 := by
  intro D
  refine ⟨(diagram_test P D).mpr ⟨⟨E, rfl⟩⟩, fun h => ?_⟩
  obtain ⟨x⟩ := (diagram_test _ _).mp h
  exact (MarkedLift.withTwo_empty P).false x.val

end SHIGURE.FamilyLift
