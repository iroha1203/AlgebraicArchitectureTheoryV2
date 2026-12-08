import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSharedCarrierPolynomialCounit
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedDescent

/-! # Exact module-mark recovery for arbitrary original polynomial data -/

universe u v

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
    (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (V : FppfPolynomialDescentData (equationTheory E) rank d cover) (s : sig.SortType)
    (F : X.Modules) (hF : IsQuasiCoherentModule F)
    (mark : ∀ r, (V.obj r).str.carrier s ≅ (Scheme.Modules.pullback (cover.f r)).obj F)

/-- The specified original marks recover through the native polynomial
counit at every member of the original datum. -/
theorem polynomialCarrierMark_exists (compatible : PolynomialFixedMarkCompatible E rank d cover V s F hF mark) :
    ∃ e : (polynomialDescendedModel E rank d cover V).str.carrier s ≅ F, ∀ r,
      (Scheme.Modules.pullback (cover.f r)).mapIso e =
        polynomialDescendedLocalCarrierIso E rank d cover V r s ≪≫ mark r :=
  carrierMark_exists cover (polynomialDescendedCarrier_rank E rank d cover V s).1.quasiCoherent hF
    (polynomialCarrierDescentData (equationTheory E) rank d cover V s)
    (fun r => polynomialDescendedLocalCarrierIso E rank d cover V r s) mark
    (polynomialCarrierCounit_compatible E rank d cover V s) compatible

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
