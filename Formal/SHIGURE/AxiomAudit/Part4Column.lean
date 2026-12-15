import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.ColumnEdges
import Formal.SHIGURE.Part4.HomologicalFoundations.ColumnExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.ColumnFill
import Formal.SHIGURE.Part4.HomologicalFoundations.ColumnFunctor
import Formal.SHIGURE.Part4.HomologicalFoundations.ColumnKernel

/-! # Kernel audit for the column comparison of absolute forms in C.1 -/

namespace SHIGURE.AxiomAudit.Part4Column

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transitivity.Grid.augment_surjective,
  SHIGURE.Transitivity.Grid.rowAugment_surjective,
  SHIGURE.Transitivity.Grid.augment_not_injective,
  SHIGURE.Transitivity.Grid.rowAugment_not_injective,
  SHIGURE.Transitivity.lowerProjection_surjective,
  SHIGURE.Transitivity.relativeProjection_surjective,
  SHIGURE.Transitivity.lower_constant_comparison,
  SHIGURE.Transitivity.relative_constant_comparison,
  SHIGURE.Transitivity.Grid.correction_kernel,
  SHIGURE.Transitivity.Grid.column_primitive,
  SHIGURE.Transitivity.Grid.column_fill,
  SHIGURE.Transitivity.Grid.totalMap_quasiIso,
  SHIGURE.Transitivity.Grid.assemble,
  SHIGURE.Transitivity.Grid.assemble_component,
  SHIGURE.Transitivity.Grid.assemble_quasiIso,
  SHIGURE.Transitivity.Grid.acyclic_left_of_quasiIso,
  SHIGURE.Transitivity.Grid.lift_in_kernel
]

end SHIGURE.AxiomAudit.Part4Column

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Column
