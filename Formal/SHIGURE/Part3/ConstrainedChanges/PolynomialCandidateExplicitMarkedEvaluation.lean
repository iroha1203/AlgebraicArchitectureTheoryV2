import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedDescentConditions

/-! # A marked candidate evaluates on the original base

## Implementation notes

For Theorem 8.6 the coefficients tested after descent must be those
of the supplied candidate. Use the inverse matrices for the local
fixed names and the very same decoded operations for all descent
squares, retaining the original rectangular overlap.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open IndependentMarkedDiagram
open SemanticChanges SemanticChanges.CompletionCandidates

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {U : Scheme.AffineOpenCover.{u,u} T.left}
    (D : ExplicitAffineAtlas P U) (overlap : ∀ e s, D.matrixOverlap e s)
    (arrays : ∀ r : U.I₀, D.chartFixedArrays T r)
    (fixed : ∀ f : P.FixedBlock, PolynomialFixedReductCompatible (P.equation (P.fixedVertex f)) (P.rank (P.fixedVertex f))
      (P.degree (P.fixedVertex f)).toSheaf (affineAtlasCover U) (D.vertex (P.fixedVertex f))
      (originalFixedSource P T f) ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
      (fun r => (D.fixedIdentificationEquiv T r f).symm (arrays r f)))
    (common : ∀ (z : P.shape.Vertex) (s : (P.signature z).SortType), IsOriginalSharedSort P z s →
      PolynomialFixedMarkCompatible (P.equation z) (P.rank z) (P.degree z).toSheaf (affineAtlasCover U)
        (D.vertex z) s (Marked.freeModuleSheaf T.left (P.rank z s))
        (freeModuleSheaf_quasiCoherent T.left (P.rank z s)) (D.toFramedNative.chartFreeMark (U := U) z s))
    (sections : ∀ p : P.Parameter, ParameterDatumCompatible (affineAtlasCover U)
      (polynomialCarrierDescentData (P.theory (P.parameterVertex p))
        (P.rank (P.parameterVertex p)) (P.degree (P.parameterVertex p)).toSheaf (affineAtlasCover U)
        (D.vertex (P.parameterVertex p)) (P.parameterSort p)) (fun r => (D.core r).parameterOn (D.carrier r) (D.frame r) p))

/-- For Theorem 8.6 this construction uses the mixed overlap and the three gluing conditions on
marks.
The global marked diagram evaluated from the actual chart matrices. -/
def evaluateMarked : IndependentMarkedDiagram P T :=
  D.toFramedNative.gluedDiagram (T := T) (U := U) (D.matrix_iff_native_laws.mp overlap)
    D.toFramedNative_shared (fun r f => (D.fixedIdentificationEquiv T r f).symm (arrays r f))
    fixed common sections

/-- This step in Theorem 8.6 descends the given local path relations by Proposition 7.9.
The evaluation respects every original named relation. -/
theorem evaluateMarked_relations :
    (D.evaluateMarked (T := T) (U := U) overlap arrays fixed common sections).OriginalRelations :=
  D.toFramedNative.gluedDiagram_relations (T := T) (U := U) (D.matrix_iff_native_laws.mp overlap)
    D.toFramedNative_shared (fun r f => (D.fixedIdentificationEquiv T r f).symm (arrays r f))
    fixed common sections

/-- This comparison for Theorem 8.6 uses the same mixed matrices in the two descent
constructions.
The same matrix evaluation acts on the whole execution quotient. -/
theorem evaluateMarked_execution :
    (D.evaluateMarked (T := T) (U := U) overlap arrays fixed common sections).originalExecution
      (D.evaluateMarked_relations (T := T) (U := U) overlap arrays fixed common sections) = D.executionOfMatrices overlap :=
  D.toFramedNative.gluedDiagram_execution (T := T) (U := U) (D.matrix_iff_native_laws.mp overlap)
    D.toFramedNative_shared (fun r f => (D.fixedIdentificationEquiv T r f).symm (arrays r f))
    fixed common sections

/-- For Theorem 8.6 the input frames induce this test via the counit of Proposition 7.9.
The test for the original chart on the evaluated marked diagram. -/
def evaluationTest (r : U.I₀) :
    (D.evaluateMarked (T := T) (U := U) overlap arrays fixed common sections).OriginalAffineTest (U.f r) :=
  D.toFramedNative.counitTest (T := T) (U := U) (D.matrix_iff_native_laws.mp overlap)
    D.toFramedNative_shared (fun r f => (D.fixedIdentificationEquiv T r f).symm (arrays r f))
    fixed common sections r

/-- This inverse law for Theorem 8.6 uses the given matrix compatibility and the three overlaps
on marks.
The readout of the evaluated global diagram is exactly the chart data
from which it was generated, including all coefficients and columns. -/
theorem evaluationTest_data (r : U.I₀) :
    OriginalAffineTest.readout (D.evaluateMarked (T := T) (U := U) overlap arrays fixed common sections)
      (D.evaluationTest (T := T) (U := U) overlap arrays fixed common sections r) = (D.core r).data :=
  (D.toFramedNative.counitTest_data (T := T) (U := U) (D.matrix_iff_native_laws.mp overlap)
    D.toFramedNative_shared (fun r f => (D.fixedIdentificationEquiv T r f).symm (arrays r f))
    fixed common sections r).trans
    (D.toFramedNative_readout r)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ExplicitAffineAtlas
