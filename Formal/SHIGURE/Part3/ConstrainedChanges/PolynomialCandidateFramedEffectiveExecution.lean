import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedEffectiveDiagram

/-! # The original execution and shared frames after descent

## Implementation notes

Use the recovery part of the simultaneous frame construction to
identify the chosen shared basis. The named relations on the resulting
global diagram follow from the existing unmarked descent theorem.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {U : Scheme.AffineOpenCover.{u,u} T.left}
    (B : FramedNativeAtlas P (affineAtlasCover U)) (law : B.native.Laws)
    (shared : ∀ r : U.I₀, B.Shared r) (marks : ∀ r : U.I₀, B.chartFixedIsos T r)
    (fixed : ∀ f : P.FixedBlock, PolynomialFixedReductCompatible (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
      (P.degree (P.fixedVertex f)).toSheaf (affineAtlasCover U) (B.native.vertex (P.fixedVertex f))
      (originalFixedSource P T f) ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
      (fun r => marks r f))
    (common : ∀ (z : P.shape.Vertex) (s : (P.signature z).SortType), IsOriginalSharedSort P z s →
      PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
        (B.native.vertex z) s (Marked.freeModuleSheaf T.left (P.rank z s))
        (freeModuleSheaf_quasiCoherent T.left (P.rank z s)) (B.chartFreeMark (U := U) z s))
    (sections : ∀ p : P.Parameter, ParameterDatumCompatible (affineAtlasCover U)
      (polynomialCarrierDescentData (P.theory (P.parameterVertex p))
        (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf (affineAtlasCover U)
        (B.native.vertex (P.parameterVertex p)) (P.parameterSort p)) (fun r => B.param r p))

/-- The chosen shared frames are the ones that read the supplied atlas
through the actual counits on every vertex. -/
theorem gluedDiagram_frames (z : P.shape.Vertex) (s : (P.signature z).SortType)
    (h : IsOriginalSharedSort P z s) (r : U.I₀) :
    pullFreeFrame (U.f r) ((B.gluedDiagram (T := T) law shared marks fixed common sections).sharedFrame z s h) ≪≫
        polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf
          (affineAtlasCover U) (B.native.vertex z) r s = B.frame r z s :=
  (B.exists_globalFrames law shared common).choose_spec.2 z s h r

/-- Descent lemma for Theorem 8.6. The relations on descended native paths allow the glued diagram
to be read on the original execution quotient. -/
theorem gluedDiagram_relations :
    (B.gluedDiagram (T := T) (U := U) law shared marks fixed common sections).OriginalRelations :=
  B.native.descendedPaths_respectsRelations law

/-- The original action of the global marked object is the ordinary
effective descent of the native quotient. -/
theorem gluedDiagram_execution :
    (B.gluedDiagram (T := T) (U := U) law shared marks fixed common sections).originalExecution
      (B.gluedDiagram_relations (T := T) (U := U) law shared marks fixed common sections) = B.native.descendedDiagram law := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas
