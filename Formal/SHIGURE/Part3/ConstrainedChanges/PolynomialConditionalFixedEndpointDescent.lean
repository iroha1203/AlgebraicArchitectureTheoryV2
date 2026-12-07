import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointCarrierReadout
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointCarrierRecovery

/-! # Descent of an external identification into a fixed polynomial model -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {fixedRank : U.signature.SortType → ℕ} {fixedBounds : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U fixedRank fixedBounds)
  (a : Interpretation (equationTheory E) U)
  (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))

/-- Effective descent on the original bounded polynomial model reconstructs
the complete external identification on all actual cover members. -/
theorem polynomialFixedEndpoint_existsUnique
    (compatible : PolynomialFixedEndpointCompatible E rank d cover D F a L) :
    ∃! c : SheafPolynomialEndpointIso a (polynomialDescendedModel E rank d cover D) F,
      ∀ r, c.pullback (cover.f r) = polynomialNormalizedFixedEndpoint E rank d cover D F a L r :=
  endpointOfFppfCarriers_existsUnique cover
    (polynomialNormalizedFixedEndpoint E rank d cover D F a L)
    (polynomialFixedEndpointCarrier E rank d cover D F a L compatible)
    (polynomialFixedEndpointCarrier_recovers E rank d cover D F a L compatible)

end SHIGURE.PolynomialRealizations
