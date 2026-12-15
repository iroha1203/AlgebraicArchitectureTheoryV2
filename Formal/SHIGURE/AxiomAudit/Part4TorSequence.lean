import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.TorChange
import Formal.SHIGURE.Part4.HomologicalFoundations.TorExact
import Formal.SHIGURE.Part4.HomologicalFoundations.TorExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.TorLow
import Formal.SHIGURE.Part4.HomologicalFoundations.TorRepresentative
import Formal.SHIGURE.Part4.HomologicalFoundations.TorSequence
import Formal.SHIGURE.Part4.HomologicalFoundations.TorZero

/-! # Kernel audit for the Tor sequence in Appendices C.3 and C.8 -/

namespace SHIGURE.AxiomAudit.Part4TorSequence

/-- The C.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.DerivedTensor.changeSequence,
  SHIGURE.DerivedTensor.delta_first,
  SHIGURE.DerivedTensor.delta_independent,
  SHIGURE.DerivedTensor.transfer,
  SHIGURE.DerivedTensor.torMap,
  SHIGURE.DerivedTensor.delta,
  SHIGURE.DerivedTensor.delta_hom,
  SHIGURE.DerivedTensor.exact_middle,
  SHIGURE.DerivedTensor.exact_before,
  SHIGURE.DerivedTensor.exact_after,
  SHIGURE.DerivedTensor.delta_natural,
  SHIGURE.DerivedTensor.modTwoSequence,
  SHIGURE.DerivedTensor.modTwoSequence_shortExact,
  SHIGURE.DerivedTensor.connecting_modTwo_ne_zero,
  SHIGURE.DerivedTensor.connecting_int_eq_zero,
  SHIGURE.DerivedTensor.torZeroIso,
  SHIGURE.DerivedTensor.torZeroIso_natural,
  SHIGURE.DerivedTensor.connecting,
  SHIGURE.DerivedTensor.connecting_eq,
  SHIGURE.DerivedTensor.exact_to_connecting,
  SHIGURE.DerivedTensor.exact_connecting,
  SHIGURE.DerivedTensor.connecting_natural,
  SHIGURE.DerivedTensor.connecting_eq_zero_of_flat,
  SHIGURE.DerivedTensor.torZero_surjective,
  SHIGURE.DerivedTensor.connecting_lift,
  SHIGURE.DerivedTensor.sequence,
  SHIGURE.DerivedTensor.sequence_exact,
  SHIGURE.DerivedTensor.sequenceMap,
  SHIGURE.DerivedTensor.boundary,
  SHIGURE.DerivedTensor.boundary_natural,
  SHIGURE.DerivedTensor.tor_flat,
  SHIGURE.DerivedTensor.zeroIso,
  SHIGURE.DerivedTensor.zeroIso_natural
]

end SHIGURE.AxiomAudit.Part4TorSequence

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TorSequence
