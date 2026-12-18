import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCorrectionTest
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCorrections
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCoset
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCosetTest
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDifference
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiDifferences
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLowerLaws
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLowerPoints
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiQuotient
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiShift
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTripleAdjust
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTripleExists
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTriplePoint
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTripleValue

/-! # Kernel audit for the triple obstruction of Theorem 12.16 -/

namespace SHIGURE.AxiomAudit.Part4MultiTriple

/-- The Theorem 12.16 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Mixed.Test.PairPoint.no_choices,
  SHIGURE.Mixed.Test.PairPoint.has_choices,
  SHIGURE.Mixed.Corrections,
  SHIGURE.Mixed.corrections_iff,
  SHIGURE.Mixed.ambiguity,
  SHIGURE.Mixed.attainable,
  SHIGURE.Mixed.mem_ambiguity,
  SHIGURE.Mixed.coset,
  SHIGURE.Mixed.Test.PairPoint.choices_differ,
  SHIGURE.Mixed.Corrections.shift_residual,
  SHIGURE.Mixed.Corrections.shift_class,
  SHIGURE.Mixed.ambiguity_differences,
  SHIGURE.Mixed.lower_laws,
  SHIGURE.Mixed.lower_points,
  SHIGURE.Mixed.lower_injective,
  SHIGURE.Mixed.finalClass,
  SHIGURE.Mixed.mem_attainable,
  SHIGURE.Mixed.independent,
  SHIGURE.Mixed.triple_iff,
  SHIGURE.Mixed.contains_zero,
  SHIGURE.Mixed.Corrections.adjust,
  SHIGURE.Mixed.Corrections.shift,
  SHIGURE.Mixed.Corrections.difference,
  SHIGURE.Mixed.Corrections.shift_onto,
  SHIGURE.Mixed.Corrections.point_iff_adjusted,
  SHIGURE.Mixed.Corrections.lift_iff,
  SHIGURE.Mixed.triple_exists,
  SHIGURE.Mixed.Corrections.lower_exists,
  SHIGURE.Mixed.Corrections.lower,
  SHIGURE.Mixed.Corrections.lower_apply,
  SHIGURE.Mixed.Corrections.residual,
  SHIGURE.Mixed.Corrections.residual_apply,
  SHIGURE.Mixed.Corrections.residual_class,
  SHIGURE.Mixed.Corrections.fixed_iff,
  SHIGURE.Mixed.Corrections.value,
  SHIGURE.Mixed.Corrections.inputs,
  SHIGURE.Mixed.Corrections.value_eq,
  SHIGURE.Mixed.Corrections.inputs_eq,
  SHIGURE.Mixed.Corrections.evaluate,
  SHIGURE.Mixed.Corrections.uncorrected
]

end SHIGURE.AxiomAudit.Part4MultiTriple

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MultiTriple
