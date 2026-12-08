import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSharedCarrierTransitions
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedComparisons

/-! # The original shared declaration names select the glued carriers -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover) (z : P.shape.Vertex)

/-- The carrier of an original shared-source name is fixed by the literal
shared-source identity in the same original overlap comparisons. -/
theorem originalSharedSourceNameOverlapOne (p : SharedSourceNames P P.shape rfl z) :
    D.OriginalCarrierOverlapOne z (sharedSourceSort P P.shape rfl z p) := by
  rcases p with ⟨⟨e, atVertex⟩, ⟨s, hs⟩⟩
  subst z
  exact D.originalSharedSourceOverlapOne e s hs

/-- A shared-target name selects the original interpreted occurrence,
including when the same original vertex has several named incidences. -/
theorem originalSharedTargetNameOverlapOne (p : SharedTargetNames P P.shape rfl z) :
    D.OriginalCarrierOverlapOne z (sharedTargetSort P P.shape rfl z p) := by
  rcases p with ⟨⟨e, atVertex⟩, ⟨s, hs⟩⟩
  subst z
  exact D.originalSharedTargetOverlapOne e s hs

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
