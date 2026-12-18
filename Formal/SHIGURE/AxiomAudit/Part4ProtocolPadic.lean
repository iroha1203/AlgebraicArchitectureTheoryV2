import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryAdjust
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryAlternating
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryCohomology
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryCover
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryExpansion
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryInjection
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryInjectionTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryIntegral
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryIntersection
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryMarked
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryQuotient
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryRecursion
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryResidue
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinarySum
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryTest

/-! # Kernel audit for the 2-adic formula and the injection of Proposition 13.7 -/

namespace SHIGURE.AxiomAudit.Part4ProtocolPadic

/-- The Proposition 13.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Binary.Represents,
  SHIGURE.Binary.represents,
  SHIGURE.Binary.unique,
  SHIGURE.Binary.residue,
  SHIGURE.Binary.residue_eq,
  SHIGURE.Binary.periodic,
  SHIGURE.Binary.triple,
  SHIGURE.Binary.value,
  SHIGURE.Binary.nonzero,
  SHIGURE.Binary.cohomology,
  SHIGURE.Binary.cohomology_apply,
  SHIGURE.Binary.split,
  SHIGURE.Binary.digit,
  SHIGURE.Binary.step_exists,
  SHIGURE.Binary.tail,
  SHIGURE.Binary.expansion,
  SHIGURE.Binary.binary,
  SHIGURE.Binary.total_expansion,
  SHIGURE.Binary.onto,
  SHIGURE.Binary.inclusion,
  SHIGURE.Binary.inclusion_apply,
  SHIGURE.Binary.injective,
  SHIGURE.Binary.Test.same,
  SHIGURE.Binary.Test.zero,
  SHIGURE.Binary.Test.no_zero,
  SHIGURE.Binary.divisible,
  SHIGURE.Binary.primitive,
  SHIGURE.Binary.primitive_eq,
  SHIGURE.Binary.integral_iff,
  SHIGURE.Binary.intersection,
  SHIGURE.Binary.odd,
  SHIGURE.Binary.uncorrected,
  SHIGURE.Binary.agrees,
  SHIGURE.Binary.integers,
  SHIGURE.Binary.Classes,
  SHIGURE.Binary.project,
  SHIGURE.Binary.project_zero,
  SHIGURE.Binary.image,
  SHIGURE.Binary.relations,
  SHIGURE.Binary.surjective,
  SHIGURE.Binary.comparison,
  SHIGURE.Binary.comparison_apply,
  SHIGURE.Binary.partialSum,
  SHIGURE.Binary.remainder,
  SHIGURE.Binary.remainder_zero,
  SHIGURE.Binary.partialSum_succ,
  SHIGURE.Binary.recurrence,
  SHIGURE.Binary.telescope,
  SHIGURE.Binary.initial,
  SHIGURE.Binary.reduce,
  SHIGURE.Binary.reduce_zero,
  SHIGURE.Binary.converges,
  SHIGURE.Binary.total,
  SHIGURE.Binary.hasSum,
  SHIGURE.Binary.Test.ones,
  SHIGURE.Binary.Test.trivial,
  SHIGURE.Binary.Test.obstruction
]

end SHIGURE.AxiomAudit.Part4ProtocolPadic

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4ProtocolPadic
