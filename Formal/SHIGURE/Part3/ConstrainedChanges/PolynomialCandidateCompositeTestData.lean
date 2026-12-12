import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCompositeTestReadout

/-! # Normalization of the composite readout

## Implementation notes

The two structural maps to the coefficient base may differ by
associativity. Normalize the action of Gamma-Spec through its
underlying ring map, independently of these algebra instances.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)
    {R : Type u} [CommRing R] (q : Spec (.of R) ⟶ U.left)
    (t : (A.pullback f).OriginalAffineTest q)

/-- Theorem 8.6 uses two algebra structures from the two factorizations
of a test. A common ring map suffices to identify all entries. -/
private theorem sameReadout {S : Type u} [CommRing S] (x : P.RawData S)
    (a b : Algebra k S) (c d : Algebra k R)
    (g : letI := a; letI := c; S →ₐ[k] R)
    (h : letI := b; letI := d; S →ₐ[k] R)
    (same : (letI := a; letI := c; g.toRingHom) = (letI := b; letI := d; h.toRingHom)) :
    (letI := a; letI := c; x.mapCoefficients g) =
    (letI := b; letI := d; x.mapCoefficients h) := by
  let applyRing (e : S →+* R) : P.RawData R :=
    { coefficients := fun v i => e (x.coefficients v i)
      matrices := fun i => (x.matrices i).map e
      parameters := fun p j => e (x.parameters p j) }
  exact congrArg applyRing same

/-- The two tests in Theorem 8.6 have the same entire raw data over
the original test ring, including all rectangular matrices. -/
theorem compositeTest_data :
    OriginalAffineTest.readout (A.pullback f) t =
      OriginalAffineTest.readout A (A.compositeTest f q t) := by
  have lhs := (A.pullback f).framedExtraTest_readout t
  have rhs := A.framedExtraTest_readout (A.compositeTest f q t)
  rw [A.compositeTest_readout f q t] at lhs
  refine lhs.symm.trans (Eq.trans ?_ rhs)
  exact sameReadout _ _ _ _ _ _ _ rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
