import Formal.SHIGURE.Part2.Marked.TwoThreeLocalBasis
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentActualPathNegative
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitChartExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalChartObject

/-! # The same changed original generator is rejected by affine path matrices -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

/-- Choose rank-one integral frames to test the path matrices of Definition 8.5 after changing the
second generator. -/
private noncomputable def integralFrame (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    Marked.freeModuleSheaf (Spec (.of ℤ)) (P.rank v s) ≅ (changedDiagram.model v).str.carrier s :=
  Marked.Examples.twoThreeRankOneFreeIso (Spec (.of ℤ))

/-- Discharge the shared matrix conditions of Definition 8.5 from the empty shared sets so the test
isolates the path relation. -/
private theorem changedShared (e : P.shape.Edge) :
    fixedMatrices (P.sharedSorts e) (P.sharedRanks e)
      ((PolynomialCandidateFullObject.rawData P changedDiagram.model changedDiagram.edge
        integralFrame changedDiagram.parameter).matrices e) := by
  intro s hs
  exact (Set.notMem_empty s hs).elim

/-- Extract the natural edge actions required by Definition 8.5 from the altered integral diagram
before checking its parallel paths. -/
private noncomputable def changedNatural : NaturalDiagramData P ℤ :=
  PolynomialCandidateFullObject.naturalData P changedDiagram.model changedDiagram.edge integralFrame
    changedDiagram.parameter changedShared

/-- Use the integral frames to identify the altered carrier maps with the edge actions used in the
Definition 8.5 matrix test. -/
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
