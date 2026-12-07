import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialStructures

/-! # Quasi-coherence of the original fixed endpoint carrier -/

universe u

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry SchemeDescent

/-- The fixed model supplies its own carrier's quasi-coherence at each
actual sort before inserting any source descent datum. -/
theorem polynomialEndpointTargetQC {X : Scheme.{u}} {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {n : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (B : SheafPolynomialModel X T n d) (s : T.signature.SortType) :
    IsQuasiCoherentModule (B.str.carrier s) :=
  (B.carrierRank s).1.quasiCoherent

end SHIGURE.PolynomialRealizations
