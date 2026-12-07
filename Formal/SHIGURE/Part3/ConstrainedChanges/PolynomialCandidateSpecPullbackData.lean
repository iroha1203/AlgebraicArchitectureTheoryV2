import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGlobalPointVertexModels
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAffinePathRelations

/-! # The affine point action on the original cover members

The original bounded affine models and every original mixed H define the
same native vertex and state data after pullback to the actual cover member.
-/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointLocal

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)

/-- Definition 8.5's native affine data read from the original point on each
cover member. These data supply the shared affine source of all generators. -/
def chartNativeData (r : cover.I₀) : NaturalDiagramData P Γ(cover.X r, ⊤) := by
  letI : Algebra k Γ(cover.X r, ⊤) :=
    SHIGURE.globalSectionsAlgebra (PolynomialEvaluationChart.coverTest T cover r)
  exact native P (D.point r)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
