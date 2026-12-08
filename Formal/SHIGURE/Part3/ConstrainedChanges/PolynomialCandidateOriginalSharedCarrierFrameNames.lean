import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSharedCarrierFrames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalSharedCarrierNames

/-! # The separate original shared declaration names select the actual frames -/

universe u v

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {cover : FppfCover.{u,v} T.left}
    (D : RawPairwiseGL P T cover)

/-- Use the frame of the actual original shared-source incidence. -/
noncomputable def originalSharedSourceFrame (e : P.shape.Edge) (s : (P.signature e.1).SortType)
    (hs : s ∈ P.sharedSorts e) :=
  D.originalIdentityCarrierFrame e.1 s (D.originalSharedSourceOverlapOne e s hs)

/-- Use the frame of the original target incidence at the interpreted sort. -/
noncomputable def originalSharedTargetFrame (e : P.shape.Edge) (s : (P.signature e.1).SortType)
    (hs : s ∈ P.sharedSorts e) :=
  D.originalIdentityCarrierFrame e.2.1 ((P.interpretation e).onSort s)
    (D.originalSharedTargetOverlapOne e s hs)

/-- The original shared-source label selects its frame on the same vertex. -/
noncomputable def originalSharedSourceNameFrame (z : P.shape.Vertex) (p : SharedSourceNames P P.shape rfl z) :=
  D.originalIdentityCarrierFrame z (sharedSourceSort P P.shape rfl z p)
    (D.originalSharedSourceNameOverlapOne z p)

/-- The original shared-target label selects its own interpreted carrier frame. -/
noncomputable def originalSharedTargetNameFrame (z : P.shape.Vertex) (p : SharedTargetNames P P.shape rfl z) :=
  D.originalIdentityCarrierFrame z (sharedTargetSort P P.shape rfl z p)
    (D.originalSharedTargetNameOverlapOne z p)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
