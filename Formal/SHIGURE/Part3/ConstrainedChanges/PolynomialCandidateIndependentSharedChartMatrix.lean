import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentChartReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentSharedChartSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSharedMatrix

/-! # The shared matrix restriction in the reverse original chart readout -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateComparisonFrames

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (r : A.affineCover.I₀)

/-- The actual shared edge equation gives the original fixed matrix
restriction in the reverse chart coordinates, including rank zero. -/
theorem affineRawMatrices_shared (e : P.shape.Edge) :
    fixedMatrices (P.sharedSorts e) (P.sharedRanks e) ((A.affineRawData r).matrices e) := by
  let c := A.affineChart r
  exact specFramedShared_matrix (R := c.ring) (S := P.theory e.1) (T := P.theory e.2.1)
    (m := P.rank e.1) (n := P.rank e.2.1) (P.degree e.1) (P.degree e.2.1)
    (A.affinePulledModel c e.1) (A.affinePulledModel c e.2.1) (c.frame e.1) (c.frame e.2.1)
    (P.interpretation e) (A.affinePulledEdge c e) (P.sharedSorts e) (P.sharedRanks e)
    (A.affineSharedGenerator_comm r e)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
