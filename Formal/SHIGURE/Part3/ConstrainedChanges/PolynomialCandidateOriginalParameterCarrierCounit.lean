import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescendedModels

/-! # The whole C2 comparison on a parameter target carrier -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent PolynomialRealizations

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
    (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
    (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (V : FppfPolynomialDescentData (equationTheory E) rank d cover) (s : sig.SortType)

/-- Regard the actual generated target carrier as a quasi-coherent module. -/
noncomputable abbrev polynomialParameterCarrierQC :
    quasiCoherentModulesPseudofunctor.obj (.mk (op X)) :=
  ⟨polynomialDescendedCarrier E rank d cover V s,
    (polynomialDescendedCarrier_rank E rank d cover V s).1.quasiCoherent⟩

/-- The actual C2 module counit recovers the whole original target datum at
the prescribed sort. -/
noncomputable def polynomialParameterCarrierCounit :
    (fppfModuleComparison cover).obj (polynomialParameterCarrierQC E rank d cover V s) ≅
      polynomialCarrierDescentData (equationTheory E) rank d cover V s :=
  descendedPolynomialCarrierComparisonIso cover rank
    (polynomialCarrierDescentData (equationTheory E) rank d cover V)
    (polynomialCarrierDescentData_rank (equationTheory E) rank d cover V) s

/-- Its native local component is the same actual C2 carrier counit. -/
theorem polynomialParameterCarrierCounit_on_member (r : cover.I₀) :
    ((polynomialParameterCarrierCounit E rank d cover V s).hom.hom r).hom =
      (polynomialDescendedLocalCarrierIso E rank d cover V r s).hom :=
  (descendedPolynomialCarrierIso_hom cover rank
    (polynomialCarrierDescentData (equationTheory E) rank d cover V)
    (polynomialCarrierDescentData_rank (equationTheory E) rank d cover V) r s).symm

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
