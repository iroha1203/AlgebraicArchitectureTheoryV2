import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberData
import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberExample
import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberGroupoid
import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberInsert
import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberInverse
import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberLayerTest
import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberMove
import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberPoint
import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberSlice
import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberUpdate

/-! # Kernel audit for symbolic local systems in Theorem 11.11 -/

namespace SHIGURE.AxiomAudit.Part4SymbolicFiber

/-- The Section 11.7 audit namespace includes a kernel-checked proposition. -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.Symbolic.atValue,
  SHIGURE.Ariadne.Symbolic.generate,
  SHIGURE.Ariadne.Symbolic.residual_eq,
  SHIGURE.Ariadne.Symbolic.relation_iff,
  SHIGURE.Ariadne.Symbolic.equation_iff,
  SHIGURE.Ariadne.Symbolic.atValue_eq,
  SHIGURE.Ariadne.Symbolic.frozen_eval,
  SHIGURE.Ariadne.Symbolic.frozen_fiber,
  SHIGURE.Ariadne.Symbolic.over,
  SHIGURE.Ariadne.Symbolic.Layer,
  SHIGURE.Ariadne.Symbolic.layerGroupoid,
  SHIGURE.Ariadne.Symbolic.record,
  SHIGURE.Ariadne.Symbolic.evaluate,
  SHIGURE.Ariadne.Symbolic.evaluate_label,
  SHIGURE.Ariadne.Symbolic.record_label,
  SHIGURE.Ariadne.Symbolic.insert,
  SHIGURE.Ariadne.Symbolic.place,
  SHIGURE.Ariadne.Symbolic.recover_insert,
  SHIGURE.Ariadne.Symbolic.coord_place,
  SHIGURE.Ariadne.Symbolic.record_evaluate,
  SHIGURE.Ariadne.Symbolic.restore,
  SHIGURE.Ariadne.Symbolic.change_label,
  SHIGURE.Ariadne.Symbolic.evaluate_record,
  SHIGURE.Ariadne.Symbolic.frozen_section,
  SHIGURE.Ariadne.Symbolic.frozen_layers,
  SHIGURE.Ariadne.Symbolic.empty_parameters,
  SHIGURE.Ariadne.Symbolic.gamma_eq,
  SHIGURE.Ariadne.Symbolic.parameter_move,
  SHIGURE.Ariadne.Symbolic.insert_move,
  SHIGURE.Ariadne.Symbolic.move_iff,
  SHIGURE.Ariadne.Symbolic.dropAt,
  SHIGURE.Ariadne.Symbolic.drop_insert,
  SHIGURE.Ariadne.Symbolic.insert_drop,
  SHIGURE.Ariadne.Symbolic.insert_injective,
  SHIGURE.Ariadne.Symbolic.points,
  SHIGURE.Ariadne.Symbolic.solutionSliceEquiv,
  SHIGURE.Ariadne.Symbolic.admissibleSolutionEquiv,
  SHIGURE.Ariadne.Symbolic.exists_private_iff,
  SHIGURE.Ariadne.Symbolic.solvable_with_iff,
  SHIGURE.Ariadne.Symbolic.solvable_iff,
  SHIGURE.Ariadne.Symbolic.rhs_difference,
  SHIGURE.Ariadne.Symbolic.public_rhs_difference,
  SHIGURE.Ariadne.Symbolic.residual_difference,
  SHIGURE.Ariadne.Symbolic.section_update,
  SHIGURE.Ariadne.Symbolic.reconstruction_update,
  SHIGURE.Ariadne.Symbolic.exists_reconstruction_formula,
  SHIGURE.Ariadne.Symbolic.update_mem_range,
  SHIGURE.Ariadne.Symbolic.recov_update
]

end SHIGURE.AxiomAudit.Part4SymbolicFiber

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part4SymbolicFiber
