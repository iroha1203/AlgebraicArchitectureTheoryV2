import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatBoundary
import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatCycle
import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatExamples
import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatLift
import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatLow
import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatOrdinary
import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatSequence
import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatWitness
import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatZero

/-! # Kernel audit for flat extension of the connecting map in Theorem 12.9 -/

namespace SHIGURE.AxiomAudit.Part4DeltaFlat

/-- The Theorem 12.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.DerivedTensor.FlatChange.imageExact,
  SHIGURE.DerivedTensor.FlatChange.boundary_natural,
  SHIGURE.DerivedTensor.FlatChange.map_class,
  SHIGURE.DerivedTensor.FlatChange.rational_boundary,
  SHIGURE.DerivedTensor.FlatChange.extend_class,
  SHIGURE.DerivedTensor.FlatChange.low,
  SHIGURE.DerivedTensor.FlatChange.imageLow,
  SHIGURE.DerivedTensor.FlatChange.torChange_connecting,
  SHIGURE.DerivedTensor.FlatChange.cycle_zero,
  SHIGURE.DerivedTensor.FlatChange.ordinary_square,
  SHIGURE.DerivedTensor.FlatChange.torChange_zero,
  SHIGURE.DerivedTensor.FlatChange.extendExact,
  SHIGURE.DerivedTensor.FlatChange.sequenceHom,
  SHIGURE.DerivedTensor.FlatChange.torChange_delta,
  SHIGURE.DerivedTensor.FlatChange.representatives,
  SHIGURE.DerivedTensor.FlatChange.zero_on_cycles,
  SHIGURE.DerivedTensor.FlatChange.zero_lift,
  SHIGURE.DerivedTensor.FlatChange.zero_any
]

end SHIGURE.AxiomAudit.Part4DeltaFlat

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4DeltaFlat
