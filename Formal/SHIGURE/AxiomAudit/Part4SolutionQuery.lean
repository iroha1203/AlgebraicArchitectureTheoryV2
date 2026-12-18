import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionArrow
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionClassTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionClasses
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionEndpoint
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionExhaustive
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionModel
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionMovingTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionParallelRecordsTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionRecordTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionRecords
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionSameTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionTogether

/-! # Kernel audit for queries and isomorphism classes in Theorem 13.3 -/

namespace SHIGURE.AxiomAudit.Part4SolutionQuery

/-- The Theorem 13.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Solutions.Records.map,
  SHIGURE.Solutions.lost_swap,
  SHIGURE.Solutions.classes,
  SHIGURE.Solutions.classes_loop,
  SHIGURE.Solutions.not_faithful,
  SHIGURE.Solutions.Endpoint,
  SHIGURE.Solutions.Endpoint.build,
  SHIGURE.Solutions.Endpoint.realizes,
  SHIGURE.Solutions.Records.exhaustive,
  SHIGURE.Solutions.Records.model,
  SHIGURE.Solutions.Moving.theory,
  SHIGURE.Solutions.Moving.diagram,
  SHIGURE.Solutions.Moving.point,
  SHIGURE.Solutions.Moving.images,
  SHIGURE.Solutions.Moving.constant,
  SHIGURE.Solutions.Test.parallel_conflict,
  SHIGURE.Solutions.Test.oneSheet,
  SHIGURE.Solutions.Test.recorded,
  SHIGURE.Solutions.Test.retained,
  SHIGURE.Solutions.Test.discarded,
  SHIGURE.Solutions.Records,
  SHIGURE.Solutions.Records.sheet,
  SHIGURE.Solutions.Records.stable,
  SHIGURE.Solutions.Records.agree,
  SHIGURE.Solutions.Moving.same,
  SHIGURE.Solutions.Moving.different,
  SHIGURE.Solutions.Moving.realized,
  SHIGURE.Solutions.together
]

end SHIGURE.AxiomAudit.Part4SolutionQuery

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SolutionQuery
