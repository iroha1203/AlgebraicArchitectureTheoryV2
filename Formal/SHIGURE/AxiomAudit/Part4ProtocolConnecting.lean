import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientComplex
import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientData
import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientDescent
import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientExact
import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientLift
import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientOrigins
import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientProduct
import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientRepresentative
import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientSequence
import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientTransport
import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientValue

/-! # Kernel audit for the connecting map of Proposition 13.7 -/

namespace SHIGURE.AxiomAudit.Part4ProtocolConnecting

/-- The Proposition 13.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Coefficient.D,
  SHIGURE.Coefficient.changeMap,
  SHIGURE.Coefficient.source_map,
  SHIGURE.Coefficient.target_map,
  SHIGURE.Coefficient.outside,
  SHIGURE.Coefficient.Local,
  SHIGURE.Coefficient.diagonal,
  SHIGURE.Coefficient.gap,
  SHIGURE.Coefficient.exact_pair,
  SHIGURE.Coefficient.diagonal_mono,
  SHIGURE.Coefficient.gap_onto,
  SHIGURE.Coefficient.descend,
  SHIGURE.Coefficient.descend_apply,
  SHIGURE.Coefficient.unique,
  SHIGURE.Coefficient.injective,
  SHIGURE.Coefficient.trivial_term,
  SHIGURE.Coefficient.short_exact,
  SHIGURE.Coefficient.connecting,
  SHIGURE.Coefficient.cycle,
  SHIGURE.Coefficient.overlap,
  SHIGURE.Coefficient.overlap_eq,
  SHIGURE.Coefficient.lift_image,
  SHIGURE.Coefficient.lift_d,
  SHIGURE.Coefficient.pair,
  SHIGURE.Coefficient.image,
  SHIGURE.Coefficient.diagonal_value,
  SHIGURE.Coefficient.specified,
  SHIGURE.Coefficient.each,
  SHIGURE.Coefficient.comm,
  SHIGURE.Coefficient.exact_product,
  SHIGURE.Coefficient.each_mono,
  SHIGURE.Coefficient.each_onto,
  SHIGURE.Coefficient.lift,
  SHIGURE.Coefficient.right,
  SHIGURE.Coefficient.represents,
  SHIGURE.Coefficient.composite,
  SHIGURE.Coefficient.sequence,
  SHIGURE.Coefficient.term,
  SHIGURE.Coefficient.Test.diagonal_zero,
  SHIGURE.Coefficient.Test.nonzero,
  SHIGURE.Coefficient.Test.not_diagonal,
  SHIGURE.Coefficient.transport,
  SHIGURE.Coefficient.value,
  SHIGURE.Coefficient.negative
]

end SHIGURE.AxiomAudit.Part4ProtocolConnecting

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ProtocolConnecting
