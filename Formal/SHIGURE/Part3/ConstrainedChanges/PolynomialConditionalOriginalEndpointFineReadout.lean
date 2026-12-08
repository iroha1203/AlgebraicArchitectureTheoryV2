import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointCarrierRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalEndpointFamilyOnSharedFrames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointFaithfulness
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointNormalizeCompatibility

/-! # Recover the literal coarse endpoint family from its actual refined overlaps -/

universe u v

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] [Finite sig.SortType]
  {I : Type u} (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  [Finite U.signature.SortType]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e)
  (a : Interpretation (equationTheory E) U)
  (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))

local notation "Cᵣ" => sharedEndpointFrameCover E rank d cover D F
local notation "Dᵣ" => sharedEndpointRefinedData E rank d cover D F
local notation "Lᵣ" => originalEndpointFamilyOnSharedFrames E rank d cover D F a L

/-- Compatibility on the actual refined overlap legs uniquely recovers the same
original coarse family through the actual global endpoint reader. -/
theorem originalEndpointFamily_recovers_of_sharedFrameOverlaps
    (compatible : PolynomialFixedEndpointPairwiseCompatible E rank d Cᵣ Dᵣ F a Lᵣ) :
    ∃! whole : SheafPolynomialEndpointIso a (polynomialDescendedModel E rank d cover D) F,
      originalCoverEndpoint E rank d cover D F a whole = L := by
  obtain ⟨whole, reads, _⟩ := sharedEndpoint_existsUnique_originalReadout E rank d cover D F a Lᵣ
    (normalizedSharedEndpoint_compatible E rank d cover D F a Lᵣ compatible)
  have recovered := originalCoverEndpointFamily_eq_of_refinement E rank d cover D F a
    (fun i => (reads.2 i).trans (originalEndpointFamilyOnSharedFrames_eq E rank d cover D F a L i))
  refine ⟨whole, recovered, ?_⟩
  intro other readOther
  apply endpoint_eq_of_wholePullback cover
  intro r
  calc
    other.pullback (cover.f r) = polynomialNormalizedFixedEndpoint E rank d cover D F a
        (originalCoverEndpoint E rank d cover D F a other) r :=
      (originalCoverEndpoint_normalizes E rank d cover D F a other r).symm
    _ = polynomialNormalizedFixedEndpoint E rank d cover D F a
        (originalCoverEndpoint E rank d cover D F a whole) r :=
      congrArg (fun family => polynomialNormalizedFixedEndpoint E rank d cover D F a family r)
        (readOther.trans recovered.symm)
    _ = whole.pullback (cover.f r) := originalCoverEndpoint_normalizes E rank d cover D F a whole r

end SHIGURE.PolynomialRealizations
