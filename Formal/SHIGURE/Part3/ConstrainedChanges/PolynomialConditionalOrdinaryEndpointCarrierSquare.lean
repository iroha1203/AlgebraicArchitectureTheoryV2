import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescentCarrierComparison

/-! # Read the original square of a polynomial descent arrow at a carrier -/

noncomputable section

universe u v

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  (rank : T.signature.SortType → ℕ) (d : SheafPolynomialDegreeBounds T.signature)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  {D B : FppfPolynomialDescentData T rank d cover} (m : D ⟶ B)

/-- Map the original descent arrow to its exact native carrier square. -/
theorem polynomialOrdinaryCarrierSquare (s : T.signature.SortType) {Y : Scheme.{u}}
    (q : Y ⟶ X) {r l : cover.I₀} (p : Y ⟶ cover.X r) (v : Y ⟶ cover.X l)
    (hp : p ≫ cover.f r = q) (hv : v ≫ cover.f l = q) :
    (Scheme.Modules.pullback p).map ((m.hom r).onSort s) ≫
        ((polynomialCarrierDescentData T rank d cover B s).hom q p v hp hv).hom =
      ((polynomialCarrierDescentData T rank d cover D s).hom q p v hp hv).hom ≫
        (Scheme.Modules.pullback v).map ((m.hom l).onSort s) := by
  let A := polynomialCarrierDescentData T rank d cover D s
  let C := polynomialCarrierDescentData T rank d cover B s
  let f : A ⟶ C := (strongTransDescentFunctor (polynomialCarrierStrongTrans T rank d s) cover.f).map m
  have component (i : cover.I₀) : ((f.hom i).hom) = (m.hom i).onSort s := rfl
  have square := @moduleDatumMap_comm X cover A C f Y q r l p v hp hv
  rw [component r, component l] at square
  exact square

end SHIGURE.PolynomialRealizations
