import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoefficientTestEquiv

/-! # The coordinate readout of a two-stage affine test

## Implementation notes

Use the comparison of the two pullbacks on each vertex. Both
original mixed edges and the free source of each parameter have
to commute with this comparison.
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

/-- The two tests in Theorem 8.6 give identical operations, mixed
edge matrices and parameter arrays over global sections. -/
theorem compositeTest_readout :
    ((A.pullback f).framedExtraTest t).readout =
      (A.framedExtraTest (A.compositeTest f q t)).readout := by
  apply FramedTestData.readout_eq_of_framed_iso _ _ (fun z => (A.model z).pullbackCompIso f.left q)
  · intro z s
    rw [testCompositionIso_hom_onSort]
    rfl
  · intro e s
    rw [testCompositionIso_hom_onSort, testCompositionIso_hom_onSort]
    exact testComposition_naturality f.left q rfl ((A.edge e).onSort s)
  · intro p
    rw [testCompositionIso_hom_onSort]
    exact testComposition_parameter f.left q rfl (A.parameter p)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
