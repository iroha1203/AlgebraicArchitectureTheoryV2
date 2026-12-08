import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointFrames
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointRestrictionAlong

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

/-- The actual refinements of all old members detect equality of their
whole independent endpoint families without a choice of frames on the old members. -/
theorem originalCoverEndpointFamily_eq_of_refinement
    {L L' : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r))}
    (same : ∀ i : (Cᵣ).I₀,
      restrictEndpointAlong (cover.f i.1) (sharedEndpointFrameMap E rank d cover D F τ i) (L i.1) =
        restrictEndpointAlong (cover.f i.1) (sharedEndpointFrameMap E rank d cover D F τ i) (L' i.1)) :
    L = L' := by
  funext r
  let localCover := effectiveOpenCoverAsFppf (sharedEndpointMemberCover E rank d cover D F τ r)
  exact endpoint_eq_of_refinedRestriction (cover.f r) localCover (fun i => same ⟨r, i⟩)

end SHIGURE.PolynomialRealizations
