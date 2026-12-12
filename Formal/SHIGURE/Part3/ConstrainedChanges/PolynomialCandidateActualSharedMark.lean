import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedCharts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateActualCoverMapCompatibility

/-! # Comparison on the inverse of a global shared frame

## Implementation notes

The common frame in each chart comes from one global frame. Taking
its inverse in the pulled module removes the free basis adjustment,
so the ordinary canonical transition square applies.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open PolynomialCandidatePointPairwise.RawPairwiseGL
open SemanticChanges SemanticChanges.CompletionCandidates

/-- Restricting a global free marking gives the required compatibility
on the comparison datum, for arbitrary local presentations of the mark. -/
theorem actualMark_compatible {X : Scheme.{u}} (V : FppfCover.{u,u} X)
    {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
    (d : SheafPolynomialDegreeBounds sig) (M : SheafPolynomialModel X (equationTheory E) rank d)
    (s : sig.SortType) (H : M.str.carrier s ⟶ Marked.freeModuleSheaf X (rank s))
    (mark : ∀ r, ((M.pullback (V.f r)).str.carrier s) ≅
      (Scheme.Modules.pullback (V.f r)).obj (Marked.freeModuleSheaf X (rank s)))
    (read : ∀ r, (mark r).hom = (Scheme.Modules.pullback (V.f r)).map H) :
    PolynomialFixedMarkCompatible E rank d V ((fppfPolynomialComparison (equationTheory E) rank d V).obj M)
      s (Marked.freeModuleSheaf X (rank s)) (freeModuleSheaf_quasiCoherent X (rank s)) mark := by
  intro Y q i j a b ha hb
  let D := (fppfPolynomialComparison (equationTheory E) rank d V).obj M
  have target := (polynomialCarrierDescentData_hom (equationTheory E) rank d V D q a b ha hb s).trans
    (polynomialComparison_hom_onSort (equationTheory E) rank d V M q a b ha hb s)
  have left := congrArg (fun H => (Scheme.Modules.pullback a).map H ≫
      canonicalModuleTransition V (Marked.freeModuleSheaf X (rank s))
        (freeModuleSheaf_quasiCoherent X (rank s)) q a b ha hb) (read i)
  refine left.trans ?_
  refine Eq.trans ?_ (congrArg (fun h => ((polynomialCarrierDescentData (equationTheory E)
    rank d V D s).hom q a b ha hb).hom ≫ (Scheme.Modules.pullback b).map h) (read j).symm)
  exact (actualCoverModuleMap_comm V (M.carrierRank s).1.quasiCoherent
    (freeModuleSheaf_quasiCoherent X (rank s)) H q a b ha hb).trans
    (congrArg (fun t => t ≫ (Scheme.Modules.pullback b).map
      ((Scheme.Modules.pullback (V.f j)).map H)) target.symm)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
