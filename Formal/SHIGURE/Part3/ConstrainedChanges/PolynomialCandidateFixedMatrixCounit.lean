import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFixedSectionCounit

/-! # Recovering each fixed matrix of the actual candidate

## Implementation notes

The fixed chart equivalence decodes each given array. Its right
inverse identifies the re-encoded matrices after normalization.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate

open IndependentMarkedDiagram PolynomialCandidatePointPairwise
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateComparisonFrames
open PolynomialCandidatePointPairwise.RawPairwiseGL RealizationFamilies.Quotient

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (C : MarkedAffineCandidate P T) (r : C.U.I₀)
    (b : P.FixedBlock) (s : (P.fixedSignature b).SortType)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- The original arrays of Definition 8.5 can be read on the
actual evaluated model of Theorem 8.6 without changing the basis. -/
theorem recordedTests_fixedMatrix :
    C.evaluate.val.testFixedMatrix b s (C.recordedTests r) = (C.arrays r b).matrices s := by
  rw [testFixedMatrix_eq, C.recordedTests_fixedSection r b s]
  let e := C.D.fixedIdentificationEquiv T r b
  have eqn := e.apply_symm_apply (C.arrays r b)
  exact congrArg (fun x => x.matrices s) eqn

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.MarkedAffineCandidate
