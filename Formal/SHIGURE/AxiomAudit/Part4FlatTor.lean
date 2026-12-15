import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorComplex
import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorExamples
import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorFirst
import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorHomology
import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorProduct
import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorResolution
import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorSecond

/-! # Kernel audit for flat base change of Tor in Theorem 12.9 -/

namespace SHIGURE.AxiomAudit.Part4FlatTor

/-- The Theorem 12.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.DerivedTensor.FlatChange.complexIso,
  SHIGURE.DerivedTensor.FlatChange.complexIso_hom,
  SHIGURE.DerivedTensor.FlatChange.homologyIso,
  SHIGURE.DerivedTensor.FlatChange.torChange,
  SHIGURE.DerivedTensor.FlatChange.rational_example,
  SHIGURE.DerivedTensor.FlatChange.complexIso_first,
  SHIGURE.DerivedTensor.FlatChange.torChange_first,
  SHIGURE.DerivedTensor.FlatChange.torChange_independent,
  SHIGURE.DerivedTensor.FlatChange.homologyIso_natural,
  SHIGURE.DerivedTensor.FlatChange.distribute,
  SHIGURE.DerivedTensor.FlatChange.pure,
  SHIGURE.DerivedTensor.FlatChange.distribute_tmul,
  SHIGURE.DerivedTensor.FlatChange.distribute_first,
  SHIGURE.DerivedTensor.FlatChange.extend,
  SHIGURE.DerivedTensor.FlatChange.projectives,
  SHIGURE.DerivedTensor.FlatChange.finiteLimits,
  SHIGURE.DerivedTensor.FlatChange.resolved,
  SHIGURE.DerivedTensor.FlatChange.resolved_complex,
  SHIGURE.DerivedTensor.FlatChange.resolved_zero,
  SHIGURE.DerivedTensor.FlatChange.distribute_second,
  SHIGURE.DerivedTensor.FlatChange.complexIso_second,
  SHIGURE.DerivedTensor.FlatChange.torChange_second
]

end SHIGURE.AxiomAudit.Part4FlatTor

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4FlatTor
