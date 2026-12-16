import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderAgreement
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderChain
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderComparison
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderData
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderEnumeration
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderExample
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderMarkedExample
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderRecovery
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderSequence
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderStep
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderSystem
import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderUniqueness

/-! # Kernel audit for finite orders of descent in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4FiniteOrder

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transition.FiniteOrder.Diagram.Agreement,
  SHIGURE.Transition.FiniteOrder.Diagram.Agreement.iso,
  SHIGURE.Transition.FiniteOrder.Diagram.Agreement.iso_app,
  SHIGURE.Transition.FiniteOrder.Diagram.emptyAgreement,
  SHIGURE.Transition.FiniteOrder.via,
  SHIGURE.Transition.FiniteOrder.via_eq,
  SHIGURE.Transition.FiniteOrder.via_eq_via,
  SHIGURE.Transition.FiniteOrder.Step.extend,
  SHIGURE.Transition.FiniteOrder.Step.extend_map,
  SHIGURE.Transition.FiniteOrder.Step.extend_equiv,
  SHIGURE.Transition.FiniteOrder.Diagram,
  SHIGURE.Transition.FiniteOrder.Diagram.Local,
  SHIGURE.Transition.FiniteOrder.Diagram.chartsOf,
  SHIGURE.Transition.FiniteOrder.Diagram.chartsOfFaithful,
  SHIGURE.Transition.FiniteOrder.Diagram.through,
  SHIGURE.Transition.FiniteOrder.Sequence,
  SHIGURE.Transition.FiniteOrder.Example.State,
  SHIGURE.Transition.FiniteOrder.Sequence.ofEquiv,
  SHIGURE.Transition.FiniteOrder.Sequence.toList,
  SHIGURE.Transition.FiniteOrder.Sequence.toList_ofEquiv,
  SHIGURE.Transition.FiniteOrder.Sequence.nonempty,
  SHIGURE.Transition.FiniteOrder.Example.edge,
  SHIGURE.Transition.FiniteOrder.Example.test,
  SHIGURE.Transition.FiniteOrder.Example.unit_iff,
  SHIGURE.Transition.FiniteOrder.Example.diagram,
  SHIGURE.Transition.FiniteOrder.Example.insert,
  SHIGURE.Transition.FiniteOrder.Example.insert_equiv,
  SHIGURE.Transition.FiniteOrder.Example.emptyRest,
  SHIGURE.Transition.FiniteOrder.Example.step,
  SHIGURE.Transition.FiniteOrder.Example.effective,
  SHIGURE.Transition.FiniteOrder.Example.contrast,
  SHIGURE.Transition.FiniteOrder.Example.remove,
  SHIGURE.Transition.FiniteOrder.Example.last,
  SHIGURE.Transition.FiniteOrder.Example.restriction,
  SHIGURE.Transition.FiniteOrder.Example.system,
  SHIGURE.Transition.FiniteOrder.Example.order,
  SHIGURE.Transition.FiniteOrder.Example.marked,
  SHIGURE.Transition.FiniteOrder.Example.marked_contrast,
  SHIGURE.Transition.FiniteOrder.System.recover,
  SHIGURE.Transition.FiniteOrder.Step,
  SHIGURE.Transition.FiniteOrder.Step.Effective,
  SHIGURE.Transition.FiniteOrder.System,
  SHIGURE.Transition.FiniteOrder.System.restrict_equiv,
  SHIGURE.Transition.FiniteOrder.System.isEquivalence,
  SHIGURE.Transition.FiniteOrder.System.unique,
  SHIGURE.Transition.FiniteOrder.System.compare,
  SHIGURE.Transition.FiniteOrder.System.formula,
  SHIGURE.Transition.FiniteOrder.System.fixed,
  SHIGURE.Transition.FiniteOrder.System.independent
]

end SHIGURE.AxiomAudit.Part4FiniteOrder

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FiniteOrder
