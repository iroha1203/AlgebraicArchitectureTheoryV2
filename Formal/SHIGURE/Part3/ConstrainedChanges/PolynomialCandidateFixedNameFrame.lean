import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentPullbackFixedPin

/-! # A frame for each prescribed fixed name

## Implementation notes

Keep the original fixed rank separate from the ambient rank.
Two names over one vertex still give two independent frames.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateComparisonFrames
open PolynomialCandidatePointPairwise.RawPairwiseGL RealizationFamilies.Quotient

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T U : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (f : U ⟶ T)
    (b : P.FixedBlock) (s : (P.fixedSignature b).SortType)

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- For Definition 8.5 the fixed identification sends the prescribed
basis to a frame of the named ambient sort. -/
def fixedNameFrame :
    Marked.freeModuleSheaf T.left (P.fixedRank b s) ≅
      (A.model (P.fixedVertex b)).str.carrier ((P.fixedNames b).val.onSort s) :=
  originalFixedFrame (P := P) (T := T) b s ≪≫ (A.fixedMark b).onSort s

/-- Theorem 8.6 transports this frame including the actual fixed
source comparison. The fixed pin determines its forward map. -/
theorem fixedNameFrame_pullback :
    (A.pullback f).fixedNameFrame b s = pullFreeFrame f.left (A.fixedNameFrame b s) := by
  apply Iso.ext
  exact A.pullbackFixedPin f b s

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
