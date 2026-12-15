import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinBasic
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinCancel
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinExact
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinExamples
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinHorizontal
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinRows
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinSection
import Formal.SHIGURE.Part4.HomologicalFoundations.PrismLinSweep

/-! # Kernel audit for linearization of the horizontal contraction in C.1 -/

namespace SHIGURE.AxiomAudit.Part4PrismLin

/-- The C.1 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transitivity.Prism.push,
  SHIGURE.Transitivity.Prism.push_single,
  SHIGURE.Transitivity.Prism.push_push,
  SHIGURE.Transitivity.Prism.push_id,
  SHIGURE.Transitivity.Prism.boundary,
  SHIGURE.Transitivity.Prism.boundary_apply,
  SHIGURE.Transitivity.Prism.boundary_zero,
  SHIGURE.Transitivity.Prism.sweep,
  SHIGURE.Transitivity.Prism.sweep_apply,
  SHIGURE.Transitivity.Prism.sweep_zero,
  SHIGURE.Transitivity.Prism.cancel_rows,
  SHIGURE.Transitivity.Prism.exact_vertex,
  SHIGURE.Transitivity.Prism.fill_cycle,
  SHIGURE.Transitivity.Prism.exact_positive,
  SHIGURE.Transitivity.Prism.row_separates,
  SHIGURE.Transitivity.Prism.labelModule,
  SHIGURE.Transitivity.Prism.boundary_eq,
  SHIGURE.Transitivity.Prism.boundary_sq,
  SHIGURE.Transitivity.Prism.row_surjective,
  SHIGURE.Transitivity.Prism.row_exact_zero,
  SHIGURE.Transitivity.Prism.row_exact_succ,
  SHIGURE.Transitivity.Prism.push_aug_section,
  SHIGURE.Transitivity.Prism.push_aug_surjective,
  SHIGURE.Transitivity.Prism.push_aug_boundary,
  SHIGURE.Transitivity.Prism.push_aug_boundary_zero,
  SHIGURE.Transitivity.Prism.boundary_push_section,
  SHIGURE.Transitivity.Prism.section_boundary,
  SHIGURE.Transitivity.Prism.outerTerm,
  SHIGURE.Transitivity.Prism.innerTerm,
  SHIGURE.Transitivity.Prism.ends,
  SHIGURE.Transitivity.Prism.signed_cancel,
  SHIGURE.Transitivity.Prism.boundary_sweep,
  SHIGURE.Transitivity.Prism.sweep_boundary,
  SHIGURE.Transitivity.Prism.sweep_succ,
  SHIGURE.Transitivity.Prism.path_primitive
]

end SHIGURE.AxiomAudit.Part4PrismLin

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4PrismLin
