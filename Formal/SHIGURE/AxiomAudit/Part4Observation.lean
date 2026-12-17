import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.ObserveFailureDiagonal
import Formal.SHIGURE.Part4.Ariadne.ObserveFailurePair
import Formal.SHIGURE.Part4.Ariadne.ObserveFailureRead
import Formal.SHIGURE.Part4.Ariadne.ObserveFailureSheaf
import Formal.SHIGURE.Part4.Ariadne.ObserveFailureShift
import Formal.SHIGURE.Part4.Ariadne.ObserveInputData
import Formal.SHIGURE.Part4.Ariadne.ObserveInputQuotient
import Formal.SHIGURE.Part4.Ariadne.ObserveInputRestriction
import Formal.SHIGURE.Part4.Ariadne.ObserveInputTest
import Formal.SHIGURE.Part4.Ariadne.ObserveLinearData
import Formal.SHIGURE.Part4.Ariadne.ObserveLinearGlobal
import Formal.SHIGURE.Part4.Ariadne.ObserveLinearImage
import Formal.SHIGURE.Part4.Ariadne.ObserveLinearPath
import Formal.SHIGURE.Part4.Ariadne.ObserveLinearPull
import Formal.SHIGURE.Part4.Ariadne.ObserveLinearSeparate

/-! # Kernel audit for the local obstruction and its witnesses in Theorem 11.24 -/

namespace SHIGURE.AxiomAudit.Part4Observation

/-- The Section 11.12 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Observation.Line.two,
  SHIGURE.Ariadne.Observation.Line.diagonal,
  SHIGURE.Ariadne.Observation.Line.not_surjective,
  SHIGURE.Ariadne.Observation.Line.minus,
  SHIGURE.Ariadne.Observation.Line.plus,
  SHIGURE.Ariadne.Observation.Line.split,
  SHIGURE.Ariadne.Observation.Line.pairs,
  SHIGURE.Ariadne.Observation.Line.onInterval,
  SHIGURE.Ariadne.Observation.Line.on_interval,
  SHIGURE.Ariadne.Observation.Line.whole,
  SHIGURE.Ariadne.Observation.Line.line,
  SHIGURE.Ariadne.Observation.Line.punctured,
  SHIGURE.Ariadne.Observation.Line.constant,
  SHIGURE.Ariadne.Observation.Line.Sections,
  SHIGURE.Ariadne.Observation.Line.sections,
  SHIGURE.Ariadne.Observation.Line.restriction,
  SHIGURE.Ariadne.Observation.Line.restriction_apply,
  SHIGURE.Ariadne.Observation.Missing.full_iff,
  SHIGURE.Ariadne.Observation.Missing.zero_one,
  SHIGURE.Ariadne.Observation.Missing.failure,
  SHIGURE.Ariadne.Observation.permitted,
  SHIGURE.Ariadne.Observation.localD,
  SHIGURE.Ariadne.Observation.read,
  SHIGURE.Ariadne.Observation.compatible_iff,
  SHIGURE.Ariadne.Observation.compatible,
  SHIGURE.Ariadne.Observation.restrictClass,
  SHIGURE.Ariadne.Observation.restrictClass_mk,
  SHIGURE.Ariadne.Observation.fullClass,
  SHIGURE.Ariadne.Observation.localClass,
  SHIGURE.Ariadne.Observation.restrictClass_fullClass,
  SHIGURE.Ariadne.Observation.fullClass_ne_zero_of_localClass_ne_zero,
  SHIGURE.Ariadne.Observation.r1,
  SHIGURE.Ariadne.Observation.r2,
  SHIGURE.Ariadne.Observation.commutes,
  SHIGURE.Ariadne.Observation.defect,
  SHIGURE.Ariadne.Observation.defect_val,
  SHIGURE.Ariadne.Observation.Missing.shiftOne,
  SHIGURE.Ariadne.Observation.Missing.common_allowed,
  SHIGURE.Ariadne.Observation.Missing.mismatch,
  SHIGURE.Ariadne.Observation.scale,
  SHIGURE.Ariadne.Observation.relativeSpace,
  SHIGURE.Ariadne.Observation.faceModule,
  SHIGURE.Ariadne.Observation.edgeModule,
  SHIGURE.Ariadne.Observation.linearRead,
  SHIGURE.Ariadne.Observation.linear,
  SHIGURE.Ariadne.Observation.multiply,
  SHIGURE.Ariadne.Observation.localD_multiply,
  SHIGURE.Ariadne.Observation.image,
  SHIGURE.Ariadne.Observation.path,
  SHIGURE.Ariadne.Observation.face,
  SHIGURE.Ariadne.Observation.pull,
  SHIGURE.Ariadne.Observation.additive,
  SHIGURE.Ariadne.Observation.separate,
  SHIGURE.Ariadne.Observation.witness
]

end SHIGURE.AxiomAudit.Part4Observation

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Observation
