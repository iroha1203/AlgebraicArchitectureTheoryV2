import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointPairwise

/-! # Extend the actual native carrier datum to every test -/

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

/-- The native geometric datum supplies the same mark condition on all tests. -/
theorem polynomialFixedEndpointCarrierSquare_of_geometric
    (checks : PolynomialFixedEndpointPairwiseCompatible E rank d cover D F a L)
    (s : sig.SortType) :
    PolynomialFixedMarkCompatible E rank d cover D s (F.str.carrier (a.onSort s))
      (F.carrierRank (a.onSort s)).1.quasiCoherent (fun i => (L i).onSort s) :=
  fun {Y} q {i j} p r hp hr =>
    @polynomialModuleMarks_comm_of_pullbacks X cover
      (polynomialCarrierDescentData (equationTheory E) rank d cover D s)
      ((fppfModuleComparison cover).obj
        ⟨F.str.carrier (a.onSort s), (F.carrierRank (a.onSort s)).1.quasiCoherent⟩)
      (fun i => ((L i).onSort s).hom) (checks.onSort s) Y q i j p r hp hr

end SHIGURE.PolynomialRealizations
