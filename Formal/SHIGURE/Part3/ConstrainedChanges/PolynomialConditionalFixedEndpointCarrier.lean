import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointCarrierPackage

/-! # The recovered carrier isomorphism to the original fixed model -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies SemanticChanges

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {fixedRank : U.signature.SortType → ℕ} {fixedBounds : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U fixedRank fixedBounds)
  (a : Interpretation (equationTheory E) U)
  (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))

variable (compatible : PolynomialFixedEndpointCompatible E rank d cover D F a L)

/-- Read the actual carrier isomorphism from the fixed-mark descent. -/
abbrev polynomialFixedEndpointCarrier (s : sig.SortType) :=
  (polynomialFixedEndpointCarrierRecovery E rank d cover D F a L compatible s).globalIso

end SHIGURE.PolynomialRealizations
