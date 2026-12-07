import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOrdinaryEndpoint

/-! # The ordinary external carrier over its specified pulled-back model -/

noncomputable section

universe u

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory

variable {X Y : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {n : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
  {A : SheafPolynomialModel Y T n d} {F : SheafPolynomialModel X T n d}
  {g : Y ⟶ X} (e : A ≅ F.pullback g) (s : T.signature.SortType)

/-- Read an ordinary model isomorphism on the specified original carrier. -/
def polynomialOrdinaryPulledMark :
    A.str.carrier s ≅ (Scheme.Modules.pullback g).obj (F.str.carrier s) :=
  (sheafPolynomialCarrier (X := Y) (T := T) (n := n) (d := d) s).mapIso e

/-- Its forward arrow is the actual ordinary model arrow on this sort. -/
theorem polynomialOrdinaryPulledMark_hom :
    (polynomialOrdinaryPulledMark e s).hom = e.hom.onSort s := rfl

/-- The whole original alpha reads this same mark, including the inverse. -/
theorem polynomialOrdinaryEndpoint_onSort_pulled :
    (polynomialOrdinaryEndpoint e).onSort s = polynomialOrdinaryPulledMark e s := rfl

end SHIGURE.PolynomialRealizations
