import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSpecPullbackData

/-! # Original polynomial diagram comparisons on the actual cover -/

section

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointLocal

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)

/-- Pulling an original affine bounded vertex back to its actual cover
member gives the bounded model used by the generated local diagram. -/
def chartVertexFiberIso (r : cover.I₀) (a : P.shape.Vertex) :
    ((nativePolynomialPullback (cover.X r).toSpecΓ).obj
      ((realizedEdges P (D.chartNativeData r)).obj a)).fiber ≅
        (D.localDiagram.localVertex r a).fiber := by
  have pullbackEq := LocallyFreePolynomialModels.pullback_ofBounded
    (T := (polynomialCandidateVertexTheory P a).obj) (cover.X r).toSpecΓ
    (Realization.model (D.chartNativeData r) a)
  exact eqToIso pullbackEq

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

end

end

section

universe u v
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointLocal

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
  {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
  (D : RawPairwiseGL P T cover)

/-- The same original vertex comparison in the total model category, using
the identity theory comparison and both directions of the fiber isomorphism. -/
def chartVertexIso (r : cover.I₀) (a : P.shape.Vertex) :
    (nativePolynomialPullback (cover.X r).toSpecΓ).obj
      ((realizedEdges P (D.chartNativeData r)).obj a) ≅ D.localDiagram.localVertex r a :=
  (sheafPolynomialFixedInclusion (cover.X r) (polynomialCandidateVertexTheory P a)).mapIso
    (X := ((nativePolynomialPullback (cover.X r).toSpecΓ).obj
      ((realizedEdges P (D.chartNativeData r)).obj a)).fiber)
    (Y := (D.localDiagram.localVertex r a).fiber) (D.chartVertexFiberIso r a)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

end

end
