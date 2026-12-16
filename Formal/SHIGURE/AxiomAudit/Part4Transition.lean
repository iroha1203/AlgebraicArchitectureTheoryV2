import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.TransitionChange
import Formal.SHIGURE.Part4.DoubleDescent.TransitionData
import Formal.SHIGURE.Part4.DoubleDescent.TransitionEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.TransitionEssential
import Formal.SHIGURE.Part4.DoubleDescent.TransitionExample
import Formal.SHIGURE.Part4.DoubleDescent.TransitionFull
import Formal.SHIGURE.Part4.DoubleDescent.TransitionTransportExample

/-! # Kernel audit for transport of transition isomorphisms in Theorem 10.6 -/

namespace SHIGURE.AxiomAudit.Part4Transition

/-- The Section 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transition.Change,
  SHIGURE.Transition.Change.move,
  SHIGURE.Transition.Change.square,
  SHIGURE.Transition.Change.apply,
  SHIGURE.Transition.Change.apply_obj,
  SHIGURE.Transition.Change.move_obj,
  SHIGURE.Transition.Change.move_iso_hom,
  SHIGURE.Transition.Change.apply_app,
  SHIGURE.Transition.Data,
  SHIGURE.Transition.Hom,
  SHIGURE.Transition.hom_ext,
  SHIGURE.Transition.category,
  SHIGURE.Transition.forget,
  SHIGURE.Transition.forgetFaithful,
  SHIGURE.Transition.arrow,
  SHIGURE.Transition.isoMk,
  SHIGURE.Transition.Change.isEquivalence,
  SHIGURE.Transition.Change.checked,
  SHIGURE.Transition.Change.essSurj,
  SHIGURE.Transition.Example.label,
  SHIGURE.Transition.Example.lift_iff,
  SHIGURE.Transition.Example.contrast,
  SHIGURE.Transition.Example.collapse,
  SHIGURE.Transition.Example.not_isIso,
  SHIGURE.Transition.Change.faithful,
  SHIGURE.Transition.Change.full,
  SHIGURE.Transition.TransportExample.edge,
  SHIGURE.Transition.TransportExample.comparison,
  SHIGURE.Transition.TransportExample.prescribed,
  SHIGURE.Transition.TransportExample.detect,
  SHIGURE.Transition.TransportExample.distinct,
  SHIGURE.Transition.TransportExample.equivalence
]

end SHIGURE.AxiomAudit.Part4Transition

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Transition
