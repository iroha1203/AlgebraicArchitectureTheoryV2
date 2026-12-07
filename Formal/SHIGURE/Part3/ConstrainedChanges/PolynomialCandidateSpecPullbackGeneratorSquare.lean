import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateBoundedPullbackRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSpecPullbackVertex

/-! # Whole original generator comparison along the affine pullback -/

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
open AlgebraicGeometry CategoryTheory SchemeDescent Opposite PolynomialRealizations
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointLocal
open scoped CategoryTheory.Pseudofunctor.StrongTrans

open PolynomialCandidatePointOverlap

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)

/-- Each original generator commutes with the two actual vertex
comparisons in the total model category. Both arrows are the original mixed
H over the original theory interpretation. -/
theorem chartGeneratorRecovery (r : cover.I₀) (e : P.shape.Edge) :
    nativeWholeRecoveryFormula
      ((nativePolynomialPullback (cover.X r).toSpecΓ).map
        ((realizedEdges P (D.chartNativeData r)).map e.2.2))
      ((D.localDiagram.localEdges r).map e.2.2)
      (D.chartVertexIso r e.1) (D.chartVertexIso r e.2.1) := by
  rcases e with ⟨a, b, h⟩
  exact boundedGeneratorPullbackSquare (cover.X r).toSpecΓ
    (S := polynomialCandidateVertexTheory P a) (T := polynomialCandidateVertexTheory P b)
    (P.interpretation ⟨a, b, h⟩) (Realization.model (D.chartNativeData r) a)
    (Realization.model (D.chartNativeData r) b) (Realization.edge (D.chartNativeData r) ⟨a, b, h⟩)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
