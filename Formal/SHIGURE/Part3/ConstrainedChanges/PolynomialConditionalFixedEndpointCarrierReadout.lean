import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointCarrierLocality
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointNormalization

/-! # The actual local readout of the descended endpoint carrier -/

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
  (compatible : PolynomialFixedEndpointCompatible E rank d cover D F a L)

/-- The complete carrier readout of the descended mark is the carrier of
the same source-normalized original endpoint. -/
theorem polynomialFixedEndpointCarrier_recovers (r : cover.I₀) (s : sig.SortType) :
    (Scheme.Modules.pullback (cover.f r)).mapIso
      (polynomialFixedEndpointCarrier E rank d cover D F a L compatible s) =
      (polynomialNormalizedFixedEndpoint E rank d cover D F a L r).onSort s :=
  (polynomialFixedEndpointCarrier_mark_recovers E rank d cover D F a L compatible r s).trans
    (Iso.ext (polynomialNormalizedFixedEndpoint_hom E rank d cover D F a L r s).symm)

end SHIGURE.PolynomialRealizations
