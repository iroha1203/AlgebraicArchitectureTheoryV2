import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedDescent

/-! # Constructed carrier and readout for the original fixed mark ## Implementation notes

The opaque construction keeps downstream elaboration on the recovered
isomorphism and its locality equation. Both fields are instantiated by the
existing mixed fixed-mark descent.

-/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  (s : sig.SortType) (M : X.Modules)
  (mark : ∀ r, (D.obj r).str.carrier s ≅ (Scheme.Modules.pullback (cover.f r)).obj M)

/-- The actual descended carrier iso together with its whole local readout. -/
structure PolynomialEndpointMarkRecovery where
  /-- The global isomorphism to the original fixed carrier. -/
  globalIso : (polynomialDescendedModel E rank d cover D).str.carrier s ≅ M
  /-- The local readout uses the original mark and source counit. -/
  recovers (r : cover.I₀) :
    (Scheme.Modules.pullback (cover.f r)).mapIso globalIso =
      polynomialDescendedLocalCarrierIso E rank d cover D r s ≪≫ mark r

/-- The existing effective fixed-mark descent constructs both fields. -/
opaque polynomialEndpointMarkRecovery
    (qc : IsQuasiCoherentModule M)
    (compatible : PolynomialFixedMarkCompatible E rank d cover D s M qc mark) :
    PolynomialEndpointMarkRecovery E rank d cover D s M mark :=
  ⟨polynomialMixedFixedCarrierMark E rank d cover D s M qc mark compatible,
    polynomialMixedFixedCarrierMark_recovers E rank d cover D s M qc mark compatible⟩

end SHIGURE.PolynomialRealizations
