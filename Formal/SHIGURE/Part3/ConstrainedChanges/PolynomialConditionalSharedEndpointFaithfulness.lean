import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalCoverEndpointReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalEndpointFamilyFaithful
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointNativeCoverDescent

/-! # Faithfully reflect the original endpoint family from the actual affine charts -/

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
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e)
  (a : Interpretation (equationTheory E) U) (τ : equationTheory E ≅ U)

local notation "Cᵣ" => sharedEndpointFrameCover E rank d cover D F τ
local notation "A" => polynomialDescendedModel E rank d cover D

/-- Effective descent supplies the whole original global endpoint and
recovery of all actual affine charts through the original cover members. -/
theorem sharedEndpoint_existsUnique_originalReadout (L : SharedEndpointChartFamily E rank d cover D F a τ)
    (compatible : EndpointNativeCoverCompatible Cᵣ (normalizedSharedEndpoint E rank d cover D F a τ L)) :
    ∃! c : SheafPolynomialEndpointIso a A F,
      (∀ i, c.pullback ((Cᵣ).f i) = normalizedSharedEndpoint E rank d cover D F a τ L i) ∧
      ∀ i : (Cᵣ).I₀, restrictEndpointAlong (cover.f i.1) (sharedEndpointFrameMap E rank d cover D F τ i)
        (originalCoverEndpoint E rank d cover D F a c i.1) = L i := by
  obtain ⟨c, hc, unique⟩ :=
    endpointNativeCover_existsUnique Cᵣ (normalizedSharedEndpoint E rank d cover D F a τ L) compatible
  exact ⟨c, ⟨hc, originalCoverEndpoint_recovers E rank d cover D F a τ L c hc⟩,
    fun c' h => unique c' h.1⟩

end SHIGURE.PolynomialRealizations
