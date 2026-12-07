import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOverlapEdgeCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSpecPullbackPathRelations

/-! # Original local descent laws generated directly from the raw points and GL -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)

/-- The original GL squares on every test and the original named path
relations supply the two conditions for actual diagram descent. -/
theorem originalPointLocalLaws : D.localDiagram.Laws :=
  D.localDiagram.lawsOfConditions D.edgeCompatible D.localPaths_respectsRelations

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
