import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignAdmissible

/-! # The opposite prescription fails on every atlas

## Implementation notes

For Theorem 8.6 this obstruction concerns the same independent object
as the positive example. Its signed frame is allowed, but a unit five
on D(3) would reduce to a unit zero in the residue field at five.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies PolynomialRealizations MvPolynomial
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateComparisonFrames PolynomialCandidatePointPairwise.RawPairwiseGL
open ActualModelExamples SheafPolynomialQuadraticExamples SheafPolynomialTwoThreeDescentExamples
open RealizationFamilies.Quotient IndependentMarkedDiagram
open AtlasExample (charts)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- An actual test of Definition 8.5 uses a sign change in the
ordinary frame, leaving the required shared frame unchanged. -/
private def signedTest : twoSignDiagram.OriginalAffineTest ordinaryThreeMap where
  frame := (originalOrdinaryUnitTest true).frame
  shared := (originalOrdinaryUnitTest true).shared

/-- This test is allowed for the opposite prescription of Definition 8.5
since changing the state frame negates the coordinate of the section. -/
theorem twoSignAllowedNegative :
    OriginalAffineTest.Allowed twoSignDiagram signedTest (twoSignDeclaration true) := by
  intro i hi
  have e : i = ordinaryStateCoordinate := Set.mem_singleton_iff.mp hi
  subst i
  exact ordinaryUnit_signed_allowed ordinaryStateCoordinate (Set.mem_singleton _)

/-- The positive test of Theorem 8.6 uses the two specified affine opens
and the ordinary integral frames of the nonlinear diagram. -/
theorem twoSign_admits :
    twoSignDiagram.admitsMarkedAtlas (twoSignDeclaration false) :=
  ⟨charts, twoSignCharts, twoSignValid⟩

/-- The opposite prescription fails Definition 8.5 on the very same
diagram. Comparison invariance rules out every alternative cover. -/
theorem twoSign_rejects :
    ¬ twoSignDiagram.admitsMarkedAtlas (twoSignDeclaration true) := by
  intro h
  have all := ((twoSignDiagram.admitsMarkedAtlas_iff (twoSignDeclaration true) (twoSignInvariant true)).mp h).2
  have five : IsUnit (5 : OrdinaryThreeRing) := (twoSignTest_iff true signedTest twoSignAllowedNegative).mp
    (all _ _ signedTest twoSignAllowedNegative)
  let residue : OrdinaryThreeRing →+* ZMod 5 :=
    IsLocalization.Away.lift (g := Int.castRingHom (ZMod 5)) (x := 3)
      (by
        change IsUnit (3 : ZMod 5)
        exact ⟨⟨3, 2, by decide, by decide⟩, rfl⟩)
  have zero : residue (5 : OrdinaryThreeRing) = 0 := by
    rw [map_ofNat]
    decide
  letI : Fact (1 < 5) := ⟨by decide⟩
  exact (show ¬ IsUnit (0 : ZMod 5) from not_isUnit_zero) (zero ▸ five.map residue)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
