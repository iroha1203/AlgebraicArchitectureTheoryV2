import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMarkedAtlasComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignLocus

/-! # Comparison invariance at the prescribed positive section

## Implementation notes

Only the prescribed entry of the independent chart is needed.
Work over every affine test and every original diagram, including
the endpoints of comparisons between distinct indices.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies PolynomialRealizations MvPolynomial
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise.RawPairwiseGL
open ActualModelExamples SheafPolynomialQuadraticExamples SheafPolynomialTwoThreeDescentExamples
open RealizationFamilies.Quotient IndependentMarkedDiagram
open AtlasExample (charts)

/-- The additional condition of Definition 8.5 is forced by
the positive section on any independent diagram of this shape. -/
theorem positiveExtra_onDiagram (D : IndependentMarkedDiagram twoSignSpec integral)
    {R : Type} [CommRing R] {q : Spec (.of R) ⟶ integral.left}
    (t : D.OriginalAffineTest q) (h : OriginalAffineTest.Allowed D t (twoSignDeclaration false)) :
    OriginalAffineTest.ExtraConditions D t := by
  letI : Algebra ℤ R := (extraTestScalarMap (T := integral) q).toAlgebra
  let x := (OriginalAffineTest.readout D t).coordinates
  have v := h ordinaryStateCoordinate (Set.mem_singleton _)
  change x ordinaryStateCoordinate = (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
    (q.appTop.hom 1) at v
  constructor
  · intro i
    nomatch i
  · intro j
    cases j
    change IsUnit (aeval x (C (3 : ℤ) - C (2 : ℤ) * X ordinaryStateCoordinate))
    rw [map_sub, map_mul, MvPolynomial.aeval_X, v, map_one, map_one]
    norm_num

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
