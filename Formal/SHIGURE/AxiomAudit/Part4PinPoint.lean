import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.PinContextActual
import Formal.SHIGURE.Part4.Ariadne.PinContextAll
import Formal.SHIGURE.Part4.Ariadne.PinContextDetect
import Formal.SHIGURE.Part4.Ariadne.PinContextEmpty
import Formal.SHIGURE.Part4.Ariadne.PinContextFamily
import Formal.SHIGURE.Part4.Ariadne.PinContextGenerated
import Formal.SHIGURE.Part4.Ariadne.PinContextJoin
import Formal.SHIGURE.Part4.Ariadne.PinContextPin
import Formal.SHIGURE.Part4.Ariadne.PinContextRegion
import Formal.SHIGURE.Part4.Ariadne.PinContextRestrict
import Formal.SHIGURE.Part4.Ariadne.PinContextStrict
import Formal.SHIGURE.Part4.Ariadne.PinContextStrictTest
import Formal.SHIGURE.Part4.Ariadne.PinPointCriterion
import Formal.SHIGURE.Part4.Ariadne.PinPointExample
import Formal.SHIGURE.Part4.Ariadne.PinPointExtend
import Formal.SHIGURE.Part4.Ariadne.PinPointForcing
import Formal.SHIGURE.Part4.Ariadne.PinPointImage
import Formal.SHIGURE.Part4.Ariadne.PinPointRecover
import Formal.SHIGURE.Part4.Ariadne.PinPointRepair
import Formal.SHIGURE.Part4.Ariadne.PinPointValue

/-! # Kernel audit for singleton tests and contextual equivalence in Proposition 11.10 -/

namespace SHIGURE.AxiomAudit.Part4PinPoint

/-- The Section 11.6 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Pin.strict_actual,
  SHIGURE.Ariadne.Pin.strict_all,
  SHIGURE.Ariadne.Pin.detect,
  SHIGURE.Ariadne.Pin.pin_range,
  SHIGURE.Ariadne.Pin.Loops.constant_permitted,
  SHIGURE.Ariadne.Pin.Loops.empty_family_counterexample,
  SHIGURE.Ariadne.Pin.strict_points,
  SHIGURE.Ariadne.Pin.generated_image,
  SHIGURE.Ariadne.Pin.generated_test,
  SHIGURE.Ariadne.Pin.Join,
  SHIGURE.Ariadne.Pin.join_iff,
  SHIGURE.Ariadne.Pin.join_pin,
  SHIGURE.Ariadne.Pin.oldMap,
  SHIGURE.Ariadne.Pin.oldMap_path,
  SHIGURE.Ariadne.Pin.pinRegion,
  SHIGURE.Ariadne.Pin.pin_same,
  SHIGURE.Ariadne.Pin.link,
  SHIGURE.Ariadne.Pin.Law,
  SHIGURE.Ariadne.Pin.Region,
  SHIGURE.Ariadne.Pin.word_link,
  SHIGURE.Ariadne.Pin.candidateName,
  SHIGURE.Ariadne.Pin.shared_value,
  SHIGURE.Ariadne.Pin.strictJoin,
  SHIGURE.Ariadne.Pin.reading,
  SHIGURE.Ariadne.Pin.reading_map,
  SHIGURE.Ariadne.Pin.strict_reading_iff,
  SHIGURE.Ariadne.Pin.pinReading,
  SHIGURE.Ariadne.Pin.strict_pin,
  SHIGURE.Ariadne.Pin.image,
  SHIGURE.Ariadne.Pin.strict_test,
  SHIGURE.Ariadne.Pin.applyValue,
  SHIGURE.Ariadne.Pin.encode,
  SHIGURE.Ariadne.Pin.adjusted_encode,
  SHIGURE.Ariadne.Pin.value_injective,
  SHIGURE.Ariadne.Pin.value_laws,
  SHIGURE.Ariadne.Pin.Loops.unit,
  SHIGURE.Ariadne.Pin.Loops.chosen,
  SHIGURE.Ariadne.Pin.Loops.permitted,
  SHIGURE.Ariadne.Pin.Loops.distinguishes,
  SHIGURE.Ariadne.Pin.pin,
  SHIGURE.Ariadne.Pin.pairOp,
  SHIGURE.Ariadne.Pin.pair_path,
  SHIGURE.Ariadne.Pin.pair_law,
  SHIGURE.Ariadne.Pin.read,
  SHIGURE.Ariadne.Pin.parallel,
  SHIGURE.Ariadne.Pin.force,
  SHIGURE.Ariadne.Pin.output,
  SHIGURE.Ariadne.Pin.output_eq,
  SHIGURE.Ariadne.Pin.singleton,
  SHIGURE.Ariadne.Pin.mem_value_iff,
  SHIGURE.Ariadne.Pin.pairLift,
  SHIGURE.Ariadne.Pin.extend,
  SHIGURE.Ariadne.Pin.extend_old,
  SHIGURE.Ariadne.Pin.extend_lift,
  SHIGURE.Ariadne.Pin.operation,
  SHIGURE.Ariadne.Pin.value,
  SHIGURE.Ariadne.Pin.operation_eq,
  SHIGURE.Ariadne.Pin.value_fixed,
  SHIGURE.Ariadne.Pin.copy_operation
]

end SHIGURE.AxiomAudit.Part4PinPoint

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PinPoint
