import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateExplicitMarkedEvaluation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalRegluedDiagram

/-! # Congruence of the joint descent construction

## Implementation notes

Theorem 8.6 compares an extracted atlas with the supplied one. Align
the framed diagrams and their fixed marks first. The proofs of the
overlap conditions then have identical types.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open IndependentMarkedDiagram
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

    (B' : FramedNativeAtlas P (affineAtlasCover U)) (law' : B'.native.Laws)
    (shared' : ∀ r : U.I₀, B'.Shared r) (marks' : ∀ r : U.I₀, B'.chartFixedIsos T r)
    (fixed' : ∀ f : P.FixedBlock, PolynomialFixedReductCompatible (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
      (P.degree (P.fixedVertex f)).toSheaf (affineAtlasCover U) (B'.native.vertex (P.fixedVertex f))
      (originalFixedSource P T f) ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
      (fun r => marks' r f))
    (common' : ∀ (z : P.shape.Vertex) (s : (P.signature z).SortType), IsOriginalSharedSort P z s →
      PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
        (B'.native.vertex z) s (Marked.freeModuleSheaf T.left (P.rank z s))
        (freeModuleSheaf_quasiCoherent T.left (P.rank z s)) (B'.chartFreeMark (U := U) z s))
    (sections' : ∀ p : P.Parameter, ParameterDatumCompatible (affineAtlasCover U)
      (polynomialCarrierDescentData (P.theory (P.parameterVertex p))
        (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf (affineAtlasCover U)
        (B'.native.vertex (P.parameterVertex p)) (P.parameterSort p)) (fun r => B'.param r p))

/-- This comparison lemma for Theorem 8.6 requires agreement of the framed data and the
individual fixed names.
Equality of the native framed data and all fixed isomorphisms
identifies the global evaluations, independently of the proof terms. -/
theorem gluedDiagram_congr (native : B = B') (isos : HEq marks marks') :
    B.gluedDiagram (T := T) (U := U) law shared marks fixed common sections =
    B'.gluedDiagram (T := T) (U := U) law' shared' marks' fixed' common' sections' := by
  cases native
  cases eq_of_heq isos
  rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas
