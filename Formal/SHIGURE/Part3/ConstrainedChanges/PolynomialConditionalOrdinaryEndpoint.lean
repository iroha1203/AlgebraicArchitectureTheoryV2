import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangeComparisons

/-! # Ordinary model isomorphisms as complete external identifications -/

noncomputable section

universe u

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SemanticChanges

section Ordinary

variable {X : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {n : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
  {A B : SheafPolynomialModel X T n d}

/-- An ordinary model isomorphism gives its whole external identification for the identity interpretation. -/
def polynomialOrdinaryEndpoint (e : A ≅ B) :
    SheafPolynomialEndpointIso (Interpretation.identity T) A B where
  onSort s := (sheafPolynomialCarrier s).mapIso e
  preserves := e.hom.toIdentityChange.preserves

/-- Both carrier arrows are those of the original model isomorphism. -/
theorem polynomialOrdinaryEndpoint_onSort (e : A ≅ B) (s : T.signature.SortType) :
    (polynomialOrdinaryEndpoint e).onSort s = (sheafPolynomialCarrier s).mapIso e := rfl

end Ordinary

end SHIGURE.PolynomialRealizations
