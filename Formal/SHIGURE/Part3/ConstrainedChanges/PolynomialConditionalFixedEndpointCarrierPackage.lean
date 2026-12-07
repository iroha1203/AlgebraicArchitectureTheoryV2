import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointTargetMarkCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointMarkRecovery

/-! # Construct the carrier package for the named target module -/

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

/-- Recover the whole original fixed mark by effective descent. -/
def polynomialFixedEndpointCarrierRecovery
    (compatible : PolynomialFixedEndpointCompatible E rank d cover D F a L) (s : sig.SortType) :=
  @polynomialEndpointMarkRecovery sig _ _ I E rank d X cover D s
    (polynomialFixedEndpointTargetModule F (a.onSort s))
    (polynomialFixedEndpointTargetMark E rank d cover D F a L s)
    (polynomialFixedEndpointTargetModuleQC F (a.onSort s))
    (@polynomialFixedEndpointTargetMarkCompatible sig _ _ I E rank d X cover D
      U _ _ fixedRank fixedBounds F a L compatible s)

end SHIGURE.PolynomialRealizations
