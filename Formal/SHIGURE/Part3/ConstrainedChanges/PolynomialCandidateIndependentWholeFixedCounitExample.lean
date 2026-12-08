import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentWholeFixedCounit
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExample

/-! # Both proper fixed marks survive the same whole C2 counit on D(2) and D(3) -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open PolynomialCandidatePointPairwise PolynomialCandidateComparisonFrames
open ActualModelExamples

attribute [local instance] diagramFixedRelEmpty diagramFixedPartialEmpty

private noncomputable def generatedFixed (f : spec.FixedBlock) :=
  (diagram.affineNamedFixedC2_existsUnique f).exists.choose

private noncomputable def recoveredFixed (f : spec.FixedBlock) :=
  SheafPolynomialEndpointIso.conjugateByModelIso (Iso.refl (originalFixedSource spec integral f))
    (diagram.actualHomAtlas_modelIso diagram.affineFppfCover (spec.fixedVertex f)).symm (generatedFixed f)

/-- Both named C2 fixed marks return exactly the original fixed arrows,
including their inverses, through the actual whole Execution counit. -/
theorem recoveredFixed_eq (f : spec.FixedBlock) : recoveredFixed f = diagram.fixedMark f := by
  apply SheafPolynomialEndpointIso.ext
  funext s
  apply Iso.ext
  simp only [recoveredFixed, SheafPolynomialEndpointIso.conjugateByModelIso_onSort,
    Functor.mapIso_refl, Functor.mapIso_symm, Iso.refl_trans, Iso.symm_symm_eq, Iso.trans_hom]
  exact diagram.affineNamedFixedC2_wholeCounit f (generatedFixed f)
    ((diagram.affineNamedFixedC2_existsUnique f).exists.choose_spec) s

private noncomputable def recoveredLeft (f : spec.FixedBlock) :=
  Matrix.GeneralLinearGroup.map (diagram.chartLegCoefficients (diagram.chartOverlapLeft two three))
    ((diagram.affineFixedIdentificationEquiv two f ((recoveredFixed f).pullback two.map)).matrices ())

private noncomputable def recoveredRight (f : spec.FixedBlock) :=
  Matrix.GeneralLinearGroup.map (diagram.chartLegCoefficients (diagram.chartOverlapRight two three))
    ((diagram.affineFixedIdentificationEquiv three f ((recoveredFixed f).pullback three.map)).matrices ())

private theorem recoveredLeft_eq (f : spec.FixedBlock) : recoveredLeft f = leftMatrix f := by
  unfold recoveredLeft
  rw [recoveredFixed_eq]
  rfl

private theorem recoveredRight_eq (f : spec.FixedBlock) : recoveredRight f = rightMatrix f := by
  unfold recoveredRight
  rw [recoveredFixed_eq]
  rfl

private noncomputable abbrev transition (f : spec.FixedBlock) :=
  rankCastGL (spec.fixedRanks f ())
    (diagram.chartOverlapTransitionGL two three (spec.fixedVertex f) ((spec.fixedNames f).val.onSort ()))

/-- Each recovered named mark obeys both actual D(2)/D(3) overlap products. -/
theorem recoveredFixed_geometric (f : spec.FixedBlock) :
    transition f * recoveredLeft f = recoveredRight f ∧
      (recoveredRight f)⁻¹ * transition f = (recoveredLeft f)⁻¹ := by
  rw [recoveredLeft_eq, recoveredRight_eq]
  exact namedFixed_geometric_overlap f

/-- The same C2 recovered first mark fails the same overlap equation when
matched on D(3) to the other original proper mark at the same sort. -/
theorem recoveredFixed_rejects_wrong_name :
    transition .positive * recoveredLeft .positive ≠ recoveredRight .negative := by
  rw [recoveredLeft_eq, recoveredRight_eq]
  exact namedFixed_geometric_overlap_wrong_mark

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
