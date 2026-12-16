import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsCoherence
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsContext
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsData
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsDetection
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsExample
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsFamily
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsIdentity
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsIntersections
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsReflect
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsStep
import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsTransport

/-! # Kernel audit for unit and triple equations in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4EdgeTests

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transition.Edge.Exchange,
  SHIGURE.Transition.Edge.Exchange.square,
  SHIGURE.Inclusion.Nerve.vertices,
  SHIGURE.Inclusion.Nerve.testEdge,
  SHIGURE.Inclusion.Nerve.testEdge_pull,
  SHIGURE.Transition.Edge,
  SHIGURE.Transition.Edge.pull,
  SHIGURE.Transition.Tests,
  SHIGURE.Transition.Tests.valid,
  SHIGURE.Transition.Tests.Exchange,
  SHIGURE.Transition.Tests.Exchange.detect,
  SHIGURE.Transition.Tests.Example.both,
  SHIGURE.Transition.Tests.Example.probes,
  SHIGURE.Transition.Tests.Example.datum,
  SHIGURE.Transition.Tests.Example.valid_iff,
  SHIGURE.Transition.Tests.Example.contrast,
  SHIGURE.Transition.Tests.Example.changed,
  SHIGURE.Transition.Tests.Example.no_exchange,
  SHIGURE.Transition.Tests.Example.no_changed_tests,
  SHIGURE.Transition.Face.residual_iff,
  SHIGURE.Transition.Face.addAxis,
  SHIGURE.Transition.Face.addAxis_equiv,
  SHIGURE.Transition.Change.identity,
  SHIGURE.Transition.Edge.identity,
  SHIGURE.Transition.Tests.identity,
  SHIGURE.Inclusion.Nerve.triples,
  SHIGURE.Inclusion.Nerve.equations,
  SHIGURE.Inclusion.Nerve.equations_iff,
  SHIGURE.Transition.Tests.unit_iff,
  SHIGURE.Transition.Tests.triple_iff,
  SHIGURE.Transition.Grid.detect_remaining,
  SHIGURE.Transition.Grid.step_equiv,
  SHIGURE.Transition.Edge.naturality,
  SHIGURE.Transition.Tests.transport
]

end SHIGURE.AxiomAudit.Part4EdgeTests

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4EdgeTests
