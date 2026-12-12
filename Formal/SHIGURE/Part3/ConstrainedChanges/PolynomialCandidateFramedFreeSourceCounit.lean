import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalRegluedDiagram

/-! # Faithful recovery of the free-source marks on the original base

## Implementation notes

Shared frames and retained sections both have free source. The actual
C2 counit identifies the target of either local map. Faithfulness over
the covering family now detects the global equation.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

/-- The pullbacks of a map on the descended carrier can be checked in
the free frames of the original cover. -/
theorem recoverFreeSourceMark {X : Scheme.{u}} {sig : Signature.{u}}
    [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
    (V : FppfCover.{u,u} X) (M : SheafPolynomialModel X (equationTheory E) rank d)
    (s : sig.SortType) (n : ℕ)
    (H : Marked.freeModuleSheaf X n ⟶ (actualC2Model E rank d V M).str.carrier s)
    (K : Marked.freeModuleSheaf X n ⟶ M.str.carrier s)
    (read : ∀ r, (freeModuleSheafPullbackIso (V.f r) n).inv ≫
      (Scheme.Modules.pullback (V.f r)).map H ≫
        (polynomialDescendedLocalCarrierIso E rank d V (actualVertexDatum E rank d V M) r s).hom =
      (freeModuleSheafPullbackIso (V.f r) n).inv ≫ (Scheme.Modules.pullback (V.f r)).map K) :
    H ≫ (actualC2Counit E rank d V M).hom.onSort s = K := by
  apply quasiCoherentMap_eq_of_fppf V (freeModuleSheaf_quasiCoherent X n) (M.carrierRank s).1.quasiCoherent
  intro r
  let D := actualVertexDatum E rank d V M
  have h := congrArg (fun e => e.hom.onSort s) (actualC2Counit_pullback E rank d V M r)
  change (Scheme.Modules.pullback (V.f r)).map ((actualC2Counit E rank d V M).hom.onSort s) =
    (polynomialDescendedLocalModelIso E rank d V D r).hom.onSort s at h
  have h' := h.trans (polynomialDescendedLocalModelIso_onSort E rank d V D r s)
  rw [Functor.map_comp, h']
  exact (cancel_epi (freeModuleSheafPullbackIso (V.f r) n).inv).1 (read r)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
