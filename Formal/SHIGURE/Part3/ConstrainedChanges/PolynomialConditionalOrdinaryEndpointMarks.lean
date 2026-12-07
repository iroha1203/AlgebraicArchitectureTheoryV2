import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOrdinaryPulledMark
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOrdinaryEndpointCarrierSquare
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialMixedDescent
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescentComparison

/-! # Compatibility read from an ordinary descent isomorphism -/

noncomputable section

universe u v

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor
open Opposite SchemeDescent SemanticChanges

section Compatible

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  {D : FppfPolynomialDescentData (equationTheory E) rank d cover}
  {F : SheafPolynomialModel X (equationTheory E) rank d}
  (m : D ⟶ (fppfPolynomialComparison (equationTheory E) rank d cover).obj F)
  (e : ∀ r, D.obj r ≅ F.pullback (cover.f r))

/-- Read compatible ordinary carrier isomorphisms from the given descent isomorphism. -/
theorem polynomialOrdinaryEndpointMarks_compatible (readout : ∀ r, m.hom r = (e r).hom) :
    ∀ s : sig.SortType, PolynomialFixedMarkCompatible E rank d cover D s
      (F.str.carrier s) (F.carrierRank s).1.quasiCoherent
      (fun r => polynomialOrdinaryPulledMark (e r) s) := by
  intro s Y q r l p v hp hv
  let T := equationTheory E
  let B := (fppfPolynomialComparison T rank d cover).obj F
  have square := @polynomialOrdinaryCarrierSquare T _ _ rank d X cover D B m s Y q r l p v hp hv
  rw [polynomialCarrierDescentData_hom T rank d cover B q p v hp hv s,
    polynomialComparison_hom_onSort T rank d cover F q p v hp hv s, readout r, readout l] at square
  rw [polynomialOrdinaryPulledMark_hom (e r) s, polynomialOrdinaryPulledMark_hom (e l) s]
  exact square

end Compatible
end SHIGURE.PolynomialRealizations
