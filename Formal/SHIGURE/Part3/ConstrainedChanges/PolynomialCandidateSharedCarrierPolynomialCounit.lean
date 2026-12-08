import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSharedCarrierCounitMark
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescendedModels

/-! # The ordinary original C2 counit on a shared carrier -/

universe u v

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
    (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (V : FppfPolynomialDescentData (equationTheory E) rank d cover) (s : sig.SortType)

/-- At any original sort, the actual C2 module counit carries the canonical
transition to the corresponding component of the original polynomial datum. -/
theorem polynomialCarrierCounit_compatible :
    CarrierCounitCompatible cover ((polynomialDescendedCarrier_rank E rank d cover V s).1.quasiCoherent)
      (polynomialCarrierDescentData (equationTheory E) rank d cover V s)
      (fun r => polynomialDescendedLocalCarrierIso E rank d cover V r s) := by
  intro Y q r l a b ha hb
  let M := polynomialDescendedCarrier E rank d cover V s
  let εr := polynomialDescendedLocalCarrierIso E rank d cover V r s
  let εl := polynomialDescendedLocalCarrierIso E rank d cover V l s
  have hDatum := polynomialCarrierDescentData_hom (equationTheory E) rank d cover V q a b ha hb s
  have hCanon := canonicalModuleTransition_eq_composition cover M
    (polynomialDescendedCarrier_rank E rank d cover V s).1.quasiCoherent q a b ha hb
  exact (congrArg (fun h => (Scheme.Modules.pullback a).map εr.hom ≫ h) hDatum).trans
    ((polynomialDescendedLocalCarrierIso_comm E rank d cover V q a b ha hb s).trans
      (congrArg (fun h => h ≫ (Scheme.Modules.pullback b).map εl.hom) hCanon.symm))

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
