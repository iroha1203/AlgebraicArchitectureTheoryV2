import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTwoSignDiagram

/-! # Prescribed values test one and five on the same diagram

## Implementation notes

Both the admission proof and the obstruction for Theorem 8.6 use the
same calculation in the original ring, on any allowed affine test.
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

/-- In this test of Definition 8.5 the unit equation depends only
on the prescribed state column, independently of the other bases. -/
theorem twoSignTest_iff (negative : Bool) {R : Type} [CommRing R]
    {q : Spec (.of R) ⟶ integral.left} (t : twoSignDiagram.OriginalAffineTest q)
    (h : OriginalAffineTest.Allowed twoSignDiagram t (twoSignDeclaration negative)) :
    OriginalAffineTest.ExtraConditions twoSignDiagram t ↔ IsUnit (if negative then (5 : R) else 1) := by
  letI : Algebra ℤ R := (extraTestScalarMap (T := integral) q).toAlgebra
  let x := (OriginalAffineTest.readout twoSignDiagram t).coordinates
  have v := h ordinaryStateCoordinate (Set.mem_singleton _)
  change x ordinaryStateCoordinate = (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
    (q.appTop.hom (if negative then -1 else 1)) at v
  have val : aeval x (twoSignSpec.unitValue ()) = if negative then 5 else 1 := by
    change aeval x (C (3 : ℤ) - C (2 : ℤ) * X ordinaryStateCoordinate) = _
    have vx := (MvPolynomial.aeval_X (R := ℤ) x ordinaryStateCoordinate).trans v
    rw [map_sub, map_mul, vx]
    cases negative <;> norm_num
  constructor
  · intro ht
    exact val ▸ (show IsUnit (aeval x (twoSignSpec.unitValue ())) from ht.unit ())
  · intro hu
    constructor
    · intro e
      nomatch e
    · intro b
      cases b
      change IsUnit (aeval x (twoSignSpec.unitValue ()))
      rw [val]
      exact hu

/-- The extra locus in this example satisfies the comparison
invariance of Definition 8.5 for either prescribed global section. -/
theorem twoSignInvariant (negative : Bool) :
    twoSignDiagram.OriginalAllowedExtrasInvariant (twoSignDeclaration negative) :=
  fun _ _ _ a b ha hb => (twoSignTest_iff negative a ha).trans (twoSignTest_iff negative b hb).symm

/-- For Theorem 8.6 the ordinary prescription gives an inverse record
on every chart of D(2) and D(3) since the tested value is one. -/
theorem twoSignValid (r : charts.I₀) :
    twoSignDiagram.HasOriginalExtrasOn (twoSignDeclaration false) (twoSignCharts r) := by
  have h : OriginalAffineTest.Allowed twoSignDiagram (twoSignCharts r) (twoSignDeclaration false) := by
    intro i hi
    have e : i = ordinaryStateCoordinate := Set.mem_singleton_iff.mp hi
    subst i
    change (OriginalAffineTest.readout twoSignDiagram (twoSignCharts r)).coordinates ordinaryStateCoordinate =
      (Scheme.ΓSpecIso (charts.X r)).commRingCatIsoToRingEquiv ((charts.f r).appTop.hom 1)
    rw [twoSignCoordinate, map_one, map_one]
  exact ⟨h, (twoSignTest_iff false (twoSignCharts r) h).mpr isUnit_one⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAtlasExample
