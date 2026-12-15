import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyAugment
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyCollapse
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyConstant
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyEdge
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyFill
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyFlip
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyKernel
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyLift
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyLower
import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyStep

/-! # Kernel audit for the augmented assembly lemma in C.1 -/

namespace SHIGURE.AxiomAudit.Part4Assembly

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transitivity.Grid.quasiIso_augment,
  SHIGURE.Transitivity.Grid.rowAugment,
  SHIGURE.Transitivity.Grid.rowAugment_apply,
  SHIGURE.Transitivity.Grid.quasiIso_rowAugment,
  SHIGURE.Transitivity.Grid.axis_exact,
  SHIGURE.Transitivity.Grid.above_axis_exact,
  SHIGURE.Transitivity.Grid.collapse,
  SHIGURE.Transitivity.Grid.collapse_quasiIso,
  SHIGURE.Transitivity.Grid.constant_zero,
  SHIGURE.Transitivity.Grid.constant_contraction,
  SHIGURE.Transitivity.Grid.constant_exact,
  SHIGURE.Transitivity.Grid.edge,
  SHIGURE.Transitivity.Grid.edge_d,
  SHIGURE.Transitivity.Grid.augment,
  SHIGURE.Transitivity.Grid.edge_surjective,
  SHIGURE.Transitivity.lower_nonzero,
  SHIGURE.Transitivity.lowerProjection_not_injective,
  SHIGURE.Transitivity.Grid.below_after_step,
  SHIGURE.Transitivity.Grid.fill_columns,
  SHIGURE.Transitivity.Grid.flip,
  SHIGURE.Transitivity.Grid.transposeDiagonal,
  SHIGURE.Transitivity.Grid.transposeDiagonal_apply,
  SHIGURE.Transitivity.Grid.transposeDiagonal_transposeDiagonal,
  SHIGURE.Transitivity.Grid.transposeDiagonal_d,
  SHIGURE.Transitivity.Grid.transpose,
  SHIGURE.Transitivity.Grid.transpose_hom_f,
  SHIGURE.Transitivity.Grid.transpose_apply,
  SHIGURE.Transitivity.Grid.transpose_transpose,
  SHIGURE.Transitivity.Grid.quasiIso_of_kernel,
  SHIGURE.Transitivity.Grid.vertical_cycle,
  SHIGURE.Transitivity.Grid.last_lift,
  SHIGURE.Transitivity.lower_parallel,
  SHIGURE.Transitivity.lowerAxis,
  SHIGURE.Transitivity.lowerProjection,
  SHIGURE.Transitivity.lowerProjection_quasiIso,
  SHIGURE.Transitivity.Grid.correction,
  SHIGURE.Transitivity.Grid.correction_edge,
  SHIGURE.Transitivity.Grid.correction_at,
  SHIGURE.Transitivity.Grid.correction_right
]

end SHIGURE.AxiomAudit.Part4Assembly

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4Assembly
