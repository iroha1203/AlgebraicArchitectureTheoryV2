import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.LoopDivideClasses
import Formal.SHIGURE.Part4.Ariadne.LoopDivideData
import Formal.SHIGURE.Part4.Ariadne.LoopDivideDiff
import Formal.SHIGURE.Part4.Ariadne.LoopDivideOperations
import Formal.SHIGURE.Part4.Ariadne.LoopDivideRead
import Formal.SHIGURE.Part4.Ariadne.LoopDivideRecovery

/-! # Kernel audit for the free subdivision in Example 11.17 -/

namespace SHIGURE.AxiomAudit.Part4LoopDivide

/-- The Section 11.9 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.DoubleLoop.expandedUniqueAut,
  SHIGURE.Ariadne.DoubleLoop.expanded_iso_iff,
  SHIGURE.Ariadne.DoubleLoop.expandedComponentsEquiv,
  SHIGURE.Ariadne.DoubleLoop.expanded_counts,
  SHIGURE.Ariadne.DoubleLoop.expanded_class_counts,
  SHIGURE.Ariadne.DoubleLoop.repeated,
  SHIGURE.Ariadne.DoubleLoop.firstOp,
  SHIGURE.Ariadne.DoubleLoop.secondOp,
  SHIGURE.Ariadne.DoubleLoop.factors,
  SHIGURE.Ariadne.DoubleLoop.division,
  SHIGURE.Ariadne.DoubleLoop.Expanded,
  SHIGURE.Ariadne.DoubleLoop.contract,
  SHIGURE.Ariadne.DoubleLoop.contractHom,
  SHIGURE.Ariadne.DoubleLoop.split_zero,
  SHIGURE.Ariadne.DoubleLoop.old_face,
  SHIGURE.Ariadne.DoubleLoop.split_one,
  SHIGURE.Ariadne.DoubleLoop.repeated_path,
  SHIGURE.Ariadne.DoubleLoop.pair_operations,
  SHIGURE.Ariadne.DoubleLoop.kept,
  SHIGURE.Ariadne.DoubleLoop.triple,
  SHIGURE.Ariadne.DoubleLoop.collapse_a,
  SHIGURE.Ariadne.DoubleLoop.collapse_b,
  SHIGURE.Ariadne.DoubleLoop.triple_onto,
  SHIGURE.Ariadne.DoubleLoop.contraction,
  SHIGURE.Ariadne.DoubleLoop.expansion
]

end SHIGURE.AxiomAudit.Part4LoopDivide

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4LoopDivide
