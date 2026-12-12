import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalArrayOverlap

/-! # Shared frame compatibility on the extracted arrays

## Implementation notes

The frames of the original tests are also the frames on which the
explicit evaluation imposes the shared overlap condition.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidatePointPairwise
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))

/-- Theorem 8.6 uses this overlap lemma to transfer the prescribed shared frames along the atlas
inverse law.
Shared names are preserved by the actual decoded frames. -/
theorem originalArrays_sharedCompatible (z : P.shape.Vertex) (s : (P.signature z).SortType)
    (hs : IsOriginalSharedSort P z s) :
    PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
      ((A.originalExplicitAtlas law U tests).vertex z) s (Marked.freeModuleSheaf T.left (P.rank z s))
      (freeModuleSheaf_quasiCoherent T.left (P.rank z s))
      ((A.originalExplicitAtlas law U tests).toFramedNative.chartFreeMark (U := U) z s) :=
  @Eq.mpr _ _ (congrArg (fun B : FramedNativeAtlas P (affineAtlasCover U) =>
    PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
      (B.native.vertex z) s (Marked.freeModuleSheaf T.left (P.rank z s))
      (freeModuleSheaf_quasiCoherent T.left (P.rank z s)) (B.chartFreeMark (U := U) z s))
    ((A.originalFramedAtlas law U tests).toExplicit_toFramedNative (A.originalFramedAtlas_shared law U tests)))
    (A.originalFramedAtlas_sharedCompatible law U tests z s hs)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
