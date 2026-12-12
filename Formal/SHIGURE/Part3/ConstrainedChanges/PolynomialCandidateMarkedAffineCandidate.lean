import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitMarkedConditions

/-! # Candidate objects on varying affine covers

## Implementation notes

For Definition 8.5 every presentation chooses its own charts. The
vertex transitions are those of the explicit atlas. The remaining
overlaps use its decoded local maps only. The object contains no
global diagram, choice of descent or comparison with such a diagram.
Keep the additional equations and inverse records separate.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open IndependentMarkedDiagram
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- The local data for the evaluation step of Theorem 8.6 combine the
arrays of Definition 8.5 with the gluing conditions of Proposition 7.9. -/
structure MarkedAffineCandidate {k : Type u} [CommRing k]
    (P : PolynomialDiagramSpec k) (T : Over (Spec (.of k))) where
  /-- The affine open cover in the locally free case of Theorem 8.6. -/
  U : Scheme.AffineOpenCover.{u,u} T.left
  /-- The local coefficient and matrix arrays of Definition 8.5. -/
  D : ExplicitAffineAtlas P U
  /-- The rectangular generator overlap required by Proposition 7.9. -/
  overlap : ∀ e s, D.matrixOverlap e s
  /-- Separate local identifications for the fixed names of Definition 8.5. -/
  arrays : ∀ r : U.I₀, D.chartFixedArrays T r
  /-- Each fixed identification descends by the fixed reduct condition of Proposition 7.9. -/
  fixed : ∀ f : P.FixedBlock, PolynomialFixedReductCompatible (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
      (P.degree (P.fixedVertex f)).toSheaf (affineAtlasCover U) (D.vertex (P.fixedVertex f))
      (originalFixedSource P T f) ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
      (fun r => (D.fixedIdentificationEquiv T r f).symm (arrays r f))
  /-- The prescribed shared frames of Definition 8.5 agree on overlaps. -/
  common : ∀ (z : P.shape.Vertex) (s : (P.signature z).SortType), IsOriginalSharedSort P z s →
      PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
        (D.vertex z) s (Marked.freeModuleSheaf T.left (P.rank z s))
        (freeModuleSheaf_quasiCoherent T.left (P.rank z s)) (D.toFramedNative.chartFreeMark (U := U) z s)
  /-- Overlap for retained columns uses the same vertex transitions of Proposition 7.9. -/
  sections : ∀ p : P.Parameter, ParameterDatumCompatible (affineAtlasCover U)
      (polynomialCarrierDescentData (P.theory (P.parameterVertex p))
        (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf (affineAtlasCover U)
        (D.vertex (P.parameterVertex p)) (P.parameterSort p)) (fun r => (D.core r).parameterOn (D.carrier r) (D.frame r) p)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
