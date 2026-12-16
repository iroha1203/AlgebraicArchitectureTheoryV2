import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoCokernel
import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoExample
import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoFlat
import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoLaws
import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoQuotient
import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoReflection
import Formal.SHIGURE.Part4.DoubleDescent.TensorMonoSections

/-! # Kernel audit for flat pullbacks and inclusions in Theorem 10.3 -/

namespace SHIGURE.AxiomAudit.Part4TensorMono

/-- The Theorem 10.3 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.TensorMono.pullback_comp_π,
  SHIGURE.TensorMono.pullback_quotient_iff,
  SHIGURE.TensorMono.quotient_iff,
  SHIGURE.TensorMono.Example.line,
  SHIGURE.TensorMono.Example.nonzero,
  SHIGURE.TensorMono.Example.mono_contrast,
  SHIGURE.TensorMono.Example.inclusion_contrast,
  SHIGURE.TensorMono.Example.local_mono_contrast,
  SHIGURE.TensorMono.Example.local_inclusion_contrast,
  SHIGURE.TensorMono.flat_mono,
  SHIGURE.TensorMono.localSubobject,
  SHIGURE.TensorMono.factor_iff_cover,
  SHIGURE.TensorMono.subobject_iff_cover,
  SHIGURE.TensorMono.zariski_mono,
  SHIGURE.TensorMono.zariski_subobject,
  SHIGURE.TensorMono.factor_iff,
  SHIGURE.TensorMono.subobject_iff,
  SHIGURE.TensorMono.mono_iff,
  SHIGURE.TensorMono.sections_injective,
  SHIGURE.TensorMono.flat_sections
]

end SHIGURE.AxiomAudit.Part4TensorMono

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4TensorMono
