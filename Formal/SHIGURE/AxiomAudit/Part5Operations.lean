import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Operations.Primitive
import Formal.SHIGURE.Part5.Operations.PrimitiveAction
import Formal.SHIGURE.Part5.Operations.PrimitiveBasis
import Formal.SHIGURE.Part5.Operations.PrimitiveEquiv
import Formal.SHIGURE.Part5.Operations.PrimitiveInjective
import Formal.SHIGURE.Part5.Operations.PrimitiveLabel
import Formal.SHIGURE.Part5.Operations.PrimitiveRead
import Formal.SHIGURE.Part5.Operations.PrimitiveRestore
import Formal.SHIGURE.Part5.Operations.PrimitiveTest

/-! # 構成16.12 と定理16.13 の原始操作の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Operations

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Operation.label,
  SHIGURE.Diagnostic.Operation.label_surjective,
  SHIGURE.Diagnostic.Operation.Preserves,
  SHIGURE.Diagnostic.Operation.Complete,
  SHIGURE.Diagnostic.Operation.differences,
  SHIGURE.Diagnostic.Operation.Moves,
  SHIGURE.Diagnostic.Operation.step,
  SHIGURE.Diagnostic.Operation.step_eq,
  SHIGURE.Diagnostic.Operation.act,
  SHIGURE.Diagnostic.Operation.act_single,
  SHIGURE.Diagnostic.Operation.moves_ext,
  SHIGURE.Diagnostic.Operation.componentEquiv,
  SHIGURE.Diagnostic.Operation.componentEquiv_step,
  SHIGURE.Diagnostic.Operation.componentEquiv_symm_single,
  SHIGURE.Diagnostic.Operation.exists_unit,
  SHIGURE.Diagnostic.Operation.readEquiv,
  SHIGURE.Diagnostic.Operation.readEquiv_map,
  SHIGURE.Diagnostic.Operation.readout_symm,
  SHIGURE.Diagnostic.Operation.step_eq_iff,
  SHIGURE.Diagnostic.Operation.complete_of_injective,
  SHIGURE.Diagnostic.Operation.readout_injective_iff,
  SHIGURE.Diagnostic.Operation.componentLabel,
  SHIGURE.Diagnostic.Operation.componentLabel_mk,
  SHIGURE.Diagnostic.Operation.componentLabel_surjective,
  SHIGURE.Diagnostic.Operation.componentLabel_injective_iff,
  SHIGURE.Diagnostic.Operation.labelEquiv,
  SHIGURE.Diagnostic.Operation.labelEquiv_mk,
  SHIGURE.Diagnostic.Operation.labelEquiv_symm_label,
  SHIGURE.Diagnostic.Operation.extend,
  SHIGURE.Diagnostic.Operation.extend_step,
  SHIGURE.Diagnostic.Operation.readout,
  SHIGURE.Diagnostic.Operation.readout_step,
  SHIGURE.Diagnostic.Operation.act_zero,
  SHIGURE.Diagnostic.Operation.act_add,
  SHIGURE.Diagnostic.Operation.act_neg_cancel,
  SHIGURE.Diagnostic.Operation.mkQ_single,
  SHIGURE.Diagnostic.Operation.act_eq_sum,
  SHIGURE.Diagnostic.Operation.act_eq_foldl,
  SHIGURE.Diagnostic.Operation.restore,
  SHIGURE.Diagnostic.Operation.mkQ_restore,
  SHIGURE.Diagnostic.Operation.act_restore,
  SHIGURE.Diagnostic.Operation.foldl_restore,
  SHIGURE.Diagnostic.Operation.equalData,
  SHIGURE.Diagnostic.Operation.splitData,
  SHIGURE.Diagnostic.Operation.all_preserves,
  SHIGURE.Diagnostic.Operation.all_not_preserves,
  SHIGURE.Diagnostic.Operation.all_complete,
  SHIGURE.Diagnostic.Operation.empty_not_complete,
  SHIGURE.Diagnostic.Operation.empty_preserves,
  SHIGURE.Diagnostic.Operation.difference_invisible,
  SHIGURE.Diagnostic.Operation.triangle_step,
  SHIGURE.Diagnostic.Operation.difference_moves
]

end SHIGURE.AxiomAudit.Part5Operations

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Operations
