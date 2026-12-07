import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointCarrierQC

/-! # Actual target module of a fixed endpoint -/

universe u

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry SchemeDescent

variable {X : Scheme.{u}} {U : Theory.{u}}
  [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {fixedRank : U.signature.SortType → ℕ} {fixedBounds : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U fixedRank fixedBounds) (t : U.signature.SortType)

/-- The carrier of the prescribed fixed model at the interpreted sort. -/
abbrev polynomialFixedEndpointTargetModule : X.Modules :=
  F.str.carrier t

/-- Quasi-coherence comes from the prescribed fixed model. -/
theorem polynomialFixedEndpointTargetModuleQC :
    IsQuasiCoherentModule (polynomialFixedEndpointTargetModule F t) :=
  polynomialEndpointTargetQC F t

end SHIGURE.PolynomialRealizations
