import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeAxis
import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeDerived
import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeHoriz
import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeNormal
import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeRow
import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeTransport
import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeVert
import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeZero

/-! # Kernel audit for the right vertex of the C.1 transitivity triangle -/

namespace SHIGURE.AxiomAudit.Part4Relative

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transitivity.axisTower,
  SHIGURE.Transitivity.axisMap,
  SHIGURE.Transitivity.axisChainMap,
  SHIGURE.Transitivity.relativeEdge,
  SHIGURE.Transitivity.relativeEdge_v,
  SHIGURE.Transitivity.relativeComparison,
  SHIGURE.Transitivity.relativeComparison_quasiIso,
  SHIGURE.Transitivity.relativeDerivedIso,
  SHIGURE.Transitivity.relativeComparison_not_injective,
  SHIGURE.Transitivity.relativeBasis,
  SHIGURE.Transitivity.relativeBasis_apply,
  SHIGURE.Transitivity.onRelative,
  SHIGURE.Transitivity.onRelative_basis,
  SHIGURE.Transitivity.overBase,
  SHIGURE.Transitivity.firstAug_zero,
  SHIGURE.Transitivity.relativeFormsIso,
  SHIGURE.Transitivity.relativeGrid,
  SHIGURE.Transitivity.relative_coordinates,
  SHIGURE.Transitivity.coordinatesIso,
  SHIGURE.Transitivity.coordinates_natural,
  SHIGURE.Transitivity.assembleRow,
  SHIGURE.Transitivity.relativeRowIso,
  SHIGURE.Transitivity.relativeChainIso,
  SHIGURE.Transitivity.relativeRepr,
  SHIGURE.Transitivity.relative_horizontal,
  SHIGURE.Transitivity.relative_positive,
  SHIGURE.Transitivity.adjust,
  SHIGURE.Transitivity.adjust_apply,
  SHIGURE.Transitivity.relativeColumn,
  SHIGURE.Transitivity.relativeColumn_apply,
  SHIGURE.Transitivity.relativeColumn_natural,
  SHIGURE.Transitivity.relativeTarget,
  SHIGURE.Transitivity.relativeTargetRepr,
  SHIGURE.Transitivity.relative_aug,
  SHIGURE.Transitivity.relative_zero,
  SHIGURE.Transitivity.relative_surjective,
  SHIGURE.Transitivity.relativeProjection,
  SHIGURE.Transitivity.relativeProjection_apply,
  SHIGURE.Transitivity.relativeProjection_quasiIso
]

end SHIGURE.AxiomAudit.Part4Relative

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Relative
