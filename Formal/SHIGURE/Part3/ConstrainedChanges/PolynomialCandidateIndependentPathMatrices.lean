import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAffinePathReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentAffineExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentSharedChartMatrix

/-! # The independently given original Execution supplies the affine path matrices -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (a : A.affineCover.I₀)

/-- The actual original named Execution relations give every entry of the
named path matrix equalities on this independent affine chart. -/
theorem affineRawData_path_relations (law : A.OriginalRelations) (r : P.shape.RelationName) :
    ∀ s i j, diagramPathMatrix P (A.affineRawData a).matrices (P.shape.left r) s i j =
      diagramPathMatrix P (A.affineRawData a).matrices (P.shape.right r) s
        (Fin.cast (congrArg (P.rank (P.shape.target r)) (congrFun (P.relationTyping r).onSort_eq s)) i) j :=
  PolynomialCandidateFullObject.path_matrices P (A.affinePulledModel (A.affineChart a)) (A.affinePulledEdge (A.affineChart a))
    (A.affineFrame a) (A.affineParameter (A.affineChart a)) (A.affineRawMatrices_shared a) (A.affineOriginalRelations a law) r

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
