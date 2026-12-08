import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointCarrierSquareOfGeometric

/-! # Read the original fixed local endpoint square on an arbitrary test -/

universe u v

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent SemanticChanges RealizationFamilies

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e) (a : Interpretation (equationTheory E) U)
  (L : ∀ i, SheafPolynomialEndpointIso a (D.obj i) (F.pullback (cover.f i)))

/-- The source carrier comparison recovers the actual original model
transition on each arbitrary test, with the same fixed target. -/
theorem polynomialFixedEndpointSquare_of_geometric
    (checks : PolynomialFixedEndpointPairwiseCompatible E rank d cover D F a L)
    (s : sig.SortType) {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
    (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (Scheme.Modules.pullback p).map ((L i).onSort s).hom ≫
          canonicalModuleTransition cover (F.str.carrier (a.onSort s))
            (F.carrierRank (a.onSort s)).1.quasiCoherent q p r hp hr =
      (D.hom q p r hp hr).onSort s ≫ (Scheme.Modules.pullback r).map ((L j).onSort s).hom := by
  have square := polynomialFixedEndpointCarrierSquare_of_geometric E rank d cover D F a L checks s
    (Y := Y) q (r := i) (l := j) p r hp hr
  exact square.trans
    (congrArg (fun h => h ≫ (Scheme.Modules.pullback r).map ((L j).onSort s).hom)
      (polynomialCarrierDescentData_hom (equationTheory E) rank d cover D q p r hp hr s))

end SHIGURE.PolynomialRealizations
