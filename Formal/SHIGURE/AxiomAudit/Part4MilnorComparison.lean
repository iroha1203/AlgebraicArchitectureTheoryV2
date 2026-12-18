import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorColumnTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorColumns
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorCycles
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorDifference
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorInjective
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorKernel
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorLinear
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorMap
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorNatural
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorNormalize
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorOriginal
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorQuasi
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorRelative
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorRepresentatives
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorSurjective

/-! # Kernel audit for the derived comparison in Theorem 13.5 -/

namespace SHIGURE.AxiomAudit.Part4MilnorComparison

/-- The Theorem 13.5 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Milnor.Test.integers,
  SHIGURE.Milnor.Test.levels,
  SHIGURE.Milnor.Test.stay,
  SHIGURE.Milnor.Test.differential,
  SHIGURE.Milnor.Test.contrast,
  SHIGURE.Milnor.Terms,
  SHIGURE.Milnor.second,
  SHIGURE.Milnor.reindex_zero,
  SHIGURE.Milnor.closed_iff,
  SHIGURE.Milnor.Closed,
  SHIGURE.Milnor.cycle,
  SHIGURE.Milnor.cycle_val,
  SHIGURE.Milnor.project,
  SHIGURE.Milnor.differential_iff,
  SHIGURE.Milnor.compatible_primitive,
  SHIGURE.Milnor.comparison_injective,
  SHIGURE.Milnor.kernel_closed,
  SHIGURE.Milnor.kernel_d,
  SHIGURE.Milnor.phi_onto,
  SHIGURE.Milnor.equation_quasi,
  SHIGURE.Milnor.onCycles,
  SHIGURE.Milnor.project_map,
  SHIGURE.Milnor.natural,
  SHIGURE.Milnor.normalize,
  SHIGURE.Milnor.toTotal,
  SHIGURE.Milnor.toTotal_apply,
  SHIGURE.Milnor.original_quasi,
  SHIGURE.Milnor.quasi,
  SHIGURE.Milnor.cohomologyIso,
  SHIGURE.Milnor.relative_quasi,
  SHIGURE.Milnor.project_onto,
  SHIGURE.Milnor.project_zero,
  SHIGURE.Milnor.project_eq,
  SHIGURE.Milnor.comparison_surjective
]

end SHIGURE.AxiomAudit.Part4MilnorComparison

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4MilnorComparison
