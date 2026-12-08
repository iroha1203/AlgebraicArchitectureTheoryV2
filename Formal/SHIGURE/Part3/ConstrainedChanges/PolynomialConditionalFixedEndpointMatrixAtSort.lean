import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointMatrixInput

/-! # The original endpoint matrix condition on the actual geometric overlaps -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeDescent RealizationFamilies SemanticChanges

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {fixedRank : U.signature.SortType → ℕ} {fixedBounds : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U fixedRank fixedBounds)
  (a : Interpretation (equationTheory E) U)
  (L : ∀ i, SheafPolynomialEndpointIso a (D.obj i) (F.pullback (cover.f i)))
  (source : ∀ i s, Marked.freeModuleSheaf (cover.X i) (rank s) ≅ (D.obj i).str.carrier s)
  (target : ∀ i s, Marked.freeModuleSheaf (cover.X i) (fixedRank s) ≅
    (F.pullback (cover.f i)).str.carrier s)

/-- Both descriptions use the same two native transitions, two mark maps,
and four pulled frames at the given sort. -/
theorem polynomialFixedEndpointMatrixAtSort_iff (s : sig.SortType) :
    PolynomialFixedEndpointMatrixAtSort E rank d cover D F a L source target s ↔
      PolynomialModuleMarksPairwise cover
        (polynomialCarrierDescentData (equationTheory E) rank d cover D s)
        ((fppfModuleComparison cover).obj
          ⟨F.str.carrier (a.onSort s), (F.carrierRank (a.onSort s)).1.quasiCoherent⟩)
        (fun i => ((L i).onSort s).hom) := by
  unfold PolynomialFixedEndpointMatrixAtSort
  apply polynomialModuleMarksMatrixPairwise_iff

end SHIGURE.PolynomialRealizations
