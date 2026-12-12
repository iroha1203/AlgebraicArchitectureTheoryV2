import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraInvariant
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalExtraWitnessUniqueness

/-! # The actual extra inverse variables satisfy the cocycle on original affine tests

## Implementation notes

For Theorem 8.6, two actual frames on the same affine test preserve the original marked data.
The original comparison-invariance premise transfers the unit condition. Use the
unique inverse of the target evaluation, whose scalar need not agree with the
source evaluation. This produces the same record under successive comparisons. Copying the source inverse unchanged
would require equality of the evaluations, which is not assumed.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    {R : Type u} [CommRing R] {q : Spec (.of R) ⟶ T.left}

/-- The original extra equation and inverse record in this actual affine test. -/
noncomputable abbrev OriginalAffineTest.ExtraWitness (test : A.OriginalAffineTest q) :=
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  (OriginalAffineTest.readout A test).OriginalExtraWitness

/-- An allowed reframe sends each inverse variable to the inverse of the
actual target unit readout with the same prescribed values. -/
noncomputable def transferAllowedExtraWitness (declaration : OriginalExtraCoordinates P T)
    (invariance : A.OriginalAllowedExtrasInvariant declaration)
    {source target : A.OriginalAffineTest q}
    (a : OriginalAffineTest.Allowed A source declaration) (b : OriginalAffineTest.Allowed A target declaration)
    (w : OriginalAffineTest.ExtraWitness A source) : OriginalAffineTest.ExtraWitness A target := by
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  exact ((invariance R q source target a b).mp w.conditions).toWitness

/-- A change to the very same frame fixes every chosen inverse. -/
theorem transferAllowedExtraWitness_self (declaration : OriginalExtraCoordinates P T)
    (invariance : A.OriginalAllowedExtrasInvariant declaration)
    {source : A.OriginalAffineTest q}
    (a : OriginalAffineTest.Allowed A source declaration) (w : OriginalAffineTest.ExtraWitness A source) :
    A.transferAllowedExtraWitness declaration invariance a a w = w := by
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  exact PolynomialDiagramSpec.RawData.OriginalExtraWitness.unique _ _

/-- On a common actual affine test, two allowed comparisons transport each inverse
to the same result as the direct allowed comparison. -/
theorem allowedExtraWitness_cocycle (declaration : OriginalExtraCoordinates P T)
    (invariance : A.OriginalAllowedExtrasInvariant declaration)
    {source middle target : A.OriginalAffineTest q}
    (a : OriginalAffineTest.Allowed A source declaration)
    (b : OriginalAffineTest.Allowed A middle declaration)
    (c : OriginalAffineTest.Allowed A target declaration)
    (w : OriginalAffineTest.ExtraWitness A source) :
    A.transferAllowedExtraWitness declaration invariance b c
        (A.transferAllowedExtraWitness declaration invariance a b w) =
      A.transferAllowedExtraWitness declaration invariance a c w := by
  letI : Algebra k R := (extraTestScalarMap (T := T) q).toAlgebra
  exact PolynomialDiagramSpec.RawData.OriginalExtraWitness.unique _ _

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
