import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedEffectiveExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraEffective

/-! # The original affine tests of the descended marked diagram

## Implementation notes

In Theorem 8.6 the extra equations are imposed on the coefficients of
the actual diagram. Use the inverse of the C2 counit to move the given
chart frames to the newly descended diagram, with the specified shared
sorts still framed by its global marks.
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

/-- Theorem 8.6 uses this test to read the local frames back through the counit of Proposition
7.9.
The actual test on the global object induced by one chart frame. -/
def counitTest (r : U.I₀) :
    (B.gluedDiagram (T := T) (U := U) law shared marks fixed common sections).OriginalAffineTest (U.f r) where
  frame z s := B.frame r z s ≪≫
    (polynomialDescendedLocalCarrierIso (P.equation z) (P.rank z) (P.degree z).toSheaf
      (affineAtlasCover U) (B.native.vertex z) r s).symm
  shared z s h := by
    have a := B.gluedDiagram_frames (T := T) law shared marks fixed common sections z s h r
    rw [← a]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- For coefficient extraction in Theorem 8.6, this chart uses only the given shared frames and
local laws.
Forgetting the extra locus gives the original untested chart. -/
def localTestData (r : U.I₀) : FramedTestData P (Spec (U.X r)) where
  model := B.model r
  edge := B.edge r
  frame := B.frame r
  parameter := B.param r

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas
