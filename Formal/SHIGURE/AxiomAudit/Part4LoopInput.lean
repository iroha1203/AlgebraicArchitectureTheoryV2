import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.LoopInputClasses
import Formal.SHIGURE.Part4.Ariadne.LoopInputData
import Formal.SHIGURE.Part4.Ariadne.LoopInputDiff
import Formal.SHIGURE.Part4.Ariadne.LoopInputLayout
import Formal.SHIGURE.Part4.Ariadne.LoopInputOps
import Formal.SHIGURE.Part4.Ariadne.LoopInputRepair

/-! # Kernel audit for the original loop in Example 11.17 -/

namespace SHIGURE.AxiomAudit.Part4LoopInput

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.DoubleLoop.hom_subsingleton,
  SHIGURE.Ariadne.DoubleLoop.nonempty_hom_iff_eq,
  SHIGURE.Ariadne.DoubleLoop.uniqueAut,
  SHIGURE.Ariadne.DoubleLoop.componentsEquiv,
  SHIGURE.Ariadne.DoubleLoop.object_counts,
  SHIGURE.Ariadne.DoubleLoop.class_counts,
  SHIGURE.Ariadne.DoubleLoop.Name,
  SHIGURE.Ariadne.DoubleLoop.p,
  SHIGURE.Ariadne.DoubleLoop.loop,
  SHIGURE.Ariadne.DoubleLoop.edges,
  SHIGURE.Ariadne.DoubleLoop.cells,
  SHIGURE.Ariadne.DoubleLoop.finite_cells,
  SHIGURE.Ariadne.DoubleLoop.defect,
  SHIGURE.Ariadne.DoubleLoop.degree_zero,
  SHIGURE.Ariadne.DoubleLoop.degree_one,
  SHIGURE.Ariadne.DoubleLoop.face_iff,
  SHIGURE.Ariadne.DoubleLoop.fixed,
  SHIGURE.Ariadne.DoubleLoop.design,
  SHIGURE.Ariadne.DoubleLoop.b,
  SHIGURE.Ariadne.DoubleLoop.candidate_only,
  SHIGURE.Ariadne.DoubleLoop.scopes,
  SHIGURE.Ariadne.DoubleLoop.eligible,
  SHIGURE.Ariadne.DoubleLoop.F,
  SHIGURE.Ariadne.DoubleLoop.ops,
  SHIGURE.Ariadne.DoubleLoop.aligned,
  SHIGURE.Ariadne.DoubleLoop.diagram,
  SHIGURE.Ariadne.DoubleLoop.compare_shift,
  SHIGURE.Ariadne.DoubleLoop.law,
  SHIGURE.Ariadne.DoubleLoop.Repairs,
  SHIGURE.Ariadne.DoubleLoop.values,
  SHIGURE.Ariadne.DoubleLoop.values_read,
  SHIGURE.Ariadne.DoubleLoop.required,
  SHIGURE.Ariadne.DoubleLoop.empty,
  SHIGURE.Ariadne.DoubleLoop.freeRow,
  SHIGURE.Ariadne.DoubleLoop.answers,
  SHIGURE.Ariadne.DoubleLoop.restored
]

end SHIGURE.AxiomAudit.Part4LoopInput

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4LoopInput
