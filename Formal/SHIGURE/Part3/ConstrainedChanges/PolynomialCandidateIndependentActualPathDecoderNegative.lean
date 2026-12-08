import Formal.SHIGURE.Part2.Marked.TwoThreeLocalBasis
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentActualPathNegative
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitChartExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalChartObject

/-! # The same changed original generator is rejected by affine path matrices -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

private noncomputable def integralFrame (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    Marked.freeModuleSheaf (Spec (.of ℤ)) (P.rank v s) ≅ (changedDiagram.model v).str.carrier s :=
  Marked.Examples.twoThreeRankOneFreeIso (Spec (.of ℤ))

private theorem changedShared (e : P.shape.Edge) :
    fixedMatrices (P.sharedSorts e) (P.sharedRanks e)
      ((PolynomialCandidateFullObject.rawData P changedDiagram.model changedDiagram.edge
        integralFrame changedDiagram.parameter).matrices e) := by
  intro s hs
  exact (Set.notMem_empty s hs).elim

private noncomputable def changedNatural : NaturalDiagramData P ℤ :=
  PolynomialCandidateFullObject.naturalData P changedDiagram.model changedDiagram.edge integralFrame
    changedDiagram.parameter changedShared

private theorem changedRead (e : P.shape.Edge) :
    specFreeChartCarrierNaturalsEquiv (P.rank e.1) (P.rank e.2.1)
      (changedDiagram.model e.1).str.carrier (changedDiagram.model e.2.1).str.carrier
      (integralFrame e.1) (integralFrame e.2.1) (P.interpretation e).onSort
      (changedDiagram.edge e).onSort = (changedNatural.edge e).val :=
  (specFreeChartChangeEquiv_carriers (R := ℤ) (S := P.theory e.1) (T := P.theory e.2.1)
    (m := P.rank e.1) (n := P.rank e.2.1) (P.degree e.1) (P.degree e.2.1)
    (changedDiagram.model e.1) (changedDiagram.model e.2.1) (integralFrame e.1) (integralFrame e.2.1)
    (P.interpretation e) (changedDiagram.edge e)).symm

/-- The actual changed original nonlinear diagram's integral affine matrix
readout fails the very residual required by the chart-only decoder. -/
theorem changedDiagram_not_affineMatrixRelations :
    ¬ ∀ (r : P.shape.RelationName) s i j,
      diagramPathMatrix P changedNatural.readout.matrices (P.shape.left r) s i j =
        diagramPathMatrix P changedNatural.readout.matrices (P.shape.right r) s
          (Fin.cast (congrArg (P.rank (P.shape.target r))
            (congrFun (P.relationTyping r).onSort_eq s)) i) j := by
  intro matrix
  have native := framedAffinePaths_relations_of_matrices P changedDiagram.model changedDiagram.edge
    integralFrame changedNatural changedRead matrix
  exact changedDiagram_not_originalRelations native

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample
