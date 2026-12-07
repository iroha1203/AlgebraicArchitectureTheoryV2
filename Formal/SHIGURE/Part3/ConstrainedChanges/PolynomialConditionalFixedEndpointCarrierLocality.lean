import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointCarrier

/-! # Recover the original fixed endpoint on each carrier -/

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

/-- The descended carrier recovers exactly the original local mark after
the actual source counit, retaining the original inverse. -/
theorem polynomialFixedEndpointCarrier_mark_recovers (r : cover.I₀) (s : sig.SortType) :
    (Scheme.Modules.pullback (cover.f r)).mapIso
        (polynomialFixedEndpointCarrier E rank d cover D F a L compatible s) =
      polynomialDescendedLocalCarrierIso E rank d cover D r s ≪≫ (L r).onSort s :=
  ((polynomialFixedEndpointCarrierRecovery E rank d cover D F a L compatible s).recovers r).trans
    (congrArg (fun mark => polynomialDescendedLocalCarrierIso E rank d cover D r s ≪≫ mark r)
      (polynomialFixedEndpointTargetMark_eq E rank d cover D F a L s))

end SHIGURE.PolynomialRealizations
