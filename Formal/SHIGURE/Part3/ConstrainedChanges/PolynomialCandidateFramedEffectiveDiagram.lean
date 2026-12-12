import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedGlobalMarks
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedSharedRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedFixedGlue
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedParameterGlue

/-! # The global marked diagram of compatible affine data

## Implementation notes

In Theorem 8.6 the shared frame, every fixed identification and each
retained section have to use the same descended vertex as every incident
mixed change. The only gluing hypotheses are the existing overlap squares
on the supplied local data.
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

/-- Glue the original operations, changes and marks on one global family
of vertex models using the respective transition equations. -/
def gluedDiagram : IndependentMarkedDiagram P T :=
  let h := B.exists_globalFrames law shared common
  @attachMarks k _ P T (affineAtlasCover U) B.native law
    (fun f => @gluedFixed k _ P T U B marks f (fixed f))
    h.choose h.choose_spec.1
    (fun p => @gluedParameter k _ P T.left U B p (sections p))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas
