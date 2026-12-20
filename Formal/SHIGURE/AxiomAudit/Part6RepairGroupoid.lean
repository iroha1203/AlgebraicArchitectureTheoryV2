import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part6.RepairObservation.Network.Conditional
import Formal.SHIGURE.Part6.RepairObservation.Network.Differentials
import Formal.SHIGURE.Part6.RepairObservation.Network.Equation
import Formal.SHIGURE.Part6.RepairObservation.Network.Equivalence
import Formal.SHIGURE.Part6.RepairObservation.Network.GeneratedRepair
import Formal.SHIGURE.Part6.RepairObservation.Network.Linear
import Formal.SHIGURE.Part6.RepairObservation.Network.Paths
import Formal.SHIGURE.Part6.RepairObservation.Network.Realization
import Formal.SHIGURE.Part6.RepairObservation.Network.Recovery
import Formal.SHIGURE.Part6.RepairObservation.Network.Reidentification
import Formal.SHIGURE.Part6.RepairObservation.Network.Restriction
import Formal.SHIGURE.Part6.RepairObservation.Network.Restrictions
import Formal.SHIGURE.Part6.RepairObservation.Network.Scope
import Formal.SHIGURE.Part6.RepairObservation.Network.Solutions
import Formal.SHIGURE.Part6.RepairObservation.Network.Spaces
import Formal.SHIGURE.Part6.RepairObservation.Network.Transport

/-! # Kernel audit for the action groupoid of actual repairs -/

namespace SHIGURE.AxiomAudit.Part6RepairGroupoid

/-- Proposition 21.2. The solution action has the prescribed fiber. -/
theorem check_equation {k B H Y : Type} [Field k]
    [AddCommGroup B] [Module k B] [AddCommGroup H] [Module k H]
    [AddCommGroup Y] [Module k Y] (D : H →ₗ[k] Y) (d : B →ₗ[k] H)
    (hd : ∀ b, D (d b) = 0) (r : Y) (x : Ariadne.EquationAction.Fiber D d hd r) :
    D (Ariadne.EquationAction.value x) = r :=
  Ariadne.EquationAction.equation x

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.InputFamily.conditional,
  SHIGURE.Ariadne.InputFamily.strict_read,
  SHIGURE.Ariadne.InputFamily.conditional_restore,
  SHIGURE.Ariadne.InputFamily.conditional_label,
  SHIGURE.Ariadne.InputFamily.conditional_toRepairs,
  SHIGURE.Ariadne.InputFamily.recorded_edge,
  SHIGURE.Ariadne.InputFamily.recorded_label,
  SHIGURE.Ariadne.InputFamily.vertex_eq,
  SHIGURE.Ariadne.InputFamily.mem_vertices_iff,
  SHIGURE.Ariadne.InputFamily.transport,
  SHIGURE.Ariadne.InputFamily.transport_apply,
  SHIGURE.Ariadne.InputFamily.coefficient_mem,
  SHIGURE.Ariadne.InputFamily.baseTerm,
  SHIGURE.Ariadne.InputFamily.inputMap,
  SHIGURE.Ariadne.InputFamily.rhs,
  SHIGURE.Ariadne.InputFamily.inputMap_val,
  SHIGURE.Ariadne.InputFamily.rhs_val,
  SHIGURE.Ariadne.InputFamily.mem_corrections,
  SHIGURE.Ariadne.InputFamily.mem_reidentifications,
  SHIGURE.Ariadne.InputFamily.differential_apply,
  SHIGURE.Ariadne.InputFamily.differential_vertex,
  SHIGURE.Ariadne.InputFamily.projection,
  SHIGURE.Ariadne.InputFamily.projection_ker,
  SHIGURE.Ariadne.InputFamily.equation_iff,
  SHIGURE.Ariadne.InputFamily.actual_iff,
  SHIGURE.Ariadne.InputFamily.equivalence,
  SHIGURE.Ariadne.InputFamily.equivalence_obj,
  SHIGURE.Ariadne.InputFamily.equivalence_inverse_value,
  SHIGURE.Ariadne.InputFamily.equivalence_app,
  SHIGURE.Ariadne.InputFamily.equivalence_inverse_label,
  SHIGURE.Ariadne.InputFamily.equivalence_forward_inverse,
  SHIGURE.Ariadne.InputFamily.equivalence_inverse_forward,
  SHIGURE.Ariadne.InputFamily.equivalence_hom_bijective,
  SHIGURE.Ariadne.Network.Primitives.solutions,
  SHIGURE.Ariadne.Network.Primitives.actualEquivalence,
  SHIGURE.Ariadne.Network.Primitives.solution_value,
  SHIGURE.Ariadne.Network.Primitives.realized_edge,
  SHIGURE.Ariadne.EquationAction.shifts,
  SHIGURE.Ariadne.EquationAction.Fiber,
  SHIGURE.Ariadne.EquationAction.points,
  SHIGURE.Ariadne.EquationAction.value,
  SHIGURE.Ariadne.EquationAction.points_value,
  SHIGURE.Ariadne.EquationAction.equation,
  SHIGURE.Ariadne.EquationAction.value_injective,
  SHIGURE.Ariadne.EquationAction.label,
  SHIGURE.Ariadne.EquationAction.target,
  SHIGURE.Ariadne.EquationAction.move,
  SHIGURE.Ariadne.EquationAction.label_move,
  SHIGURE.Ariadne.EquationAction.hom_ext,
  SHIGURE.Ariadne.EquationAction.label_id,
  SHIGURE.Ariadne.EquationAction.label_comp,
  SHIGURE.Ariadne.EquationAction.label_eqToHom,
  SHIGURE.Ariadne.InputFamily.correction_eq,
  SHIGURE.Ariadne.InputFamily.edge_eq,
  SHIGURE.Ariadne.InputFamily.native_read,
  SHIGURE.Ariadne.InputFamily.read_native,
  SHIGURE.Ariadne.InputFamily.nativeEquivalence,
  SHIGURE.Ariadne.InputFamily.readLabel,
  SHIGURE.Ariadne.InputFamily.read_target,
  SHIGURE.Ariadne.InputFamily.readArrow,
  SHIGURE.Ariadne.InputFamily.readArrow_label,
  SHIGURE.Ariadne.InputFamily.readNative,
  SHIGURE.Ariadne.InputFamily.squares_iff,
  SHIGURE.Ariadne.InputFamily.native,
  SHIGURE.Ariadne.InputFamily.restrict_value,
  SHIGURE.Ariadne.InputFamily.restrict_label,
  SHIGURE.Ariadne.InputFamily.equivalence_restrict,
  SHIGURE.Ariadne.InputFamily.equivalence_restrict_inverse,
  SHIGURE.Ariadne.InputFamily.restrictRepairs,
  SHIGURE.Ariadne.InputFamily.restrictRepairs_allowed,
  SHIGURE.Ariadne.InputFamily.local_allowed_iff,
  SHIGURE.Ariadne.InputFamily.local_allowed_labels,
  SHIGURE.Ariadne.InputFamily.restrictSolutions,
  SHIGURE.Ariadne.InputFamily.solve_restrict,
  SHIGURE.Ariadne.InputFamily.restrictRepairs_comp,
  SHIGURE.Ariadne.InputFamily.restrictRepairs_scope,
  SHIGURE.Ariadne.InputFamily.restrictSolutions_scope,
  SHIGURE.Ariadne.InputFamily.widen,
  SHIGURE.Ariadne.InputFamily.widen_value,
  SHIGURE.Ariadne.InputFamily.widen_label,
  SHIGURE.Ariadne.InputFamily.widen_id,
  SHIGURE.Ariadne.InputFamily.widen_comp,
  SHIGURE.Ariadne.InputFamily.equivalence_widen,
  SHIGURE.Ariadne.InputFamily.equivalence_widen_inverse,
  SHIGURE.Ariadne.InputFamily.Solutions,
  SHIGURE.Ariadne.InputFamily.solutionsEquiv,
  SHIGURE.Ariadne.InputFamily.solutionsEquiv_h,
  SHIGURE.Ariadne.InputFamily.solutionsEquiv_symm_value,
  SHIGURE.Ariadne.InputFamily.repairObjects,
  SHIGURE.Ariadne.InputFamily.repairObjects_op,
  SHIGURE.Ariadne.InputFamily.repairObjects_ratio,
  SHIGURE.Ariadne.InputFamily.repairObjects_unique,
  SHIGURE.Ariadne.InputFamily.repairObjects_eq_base_iff,
  SHIGURE.Ariadne.InputFamily.projection_eq_zero_iff,
  SHIGURE.Ariadne.Network.Primitives.rhs_label,
  SHIGURE.Ariadne.Network.Primitives.edgeD_label,
  SHIGURE.Ariadne.Network.Primitives.generated_equation_iff,
  SHIGURE.Ariadne.InputFamily.onVertices,
  SHIGURE.Ariadne.InputFamily.fromVertices,
  SHIGURE.Ariadne.InputFamily.onVertices_d0,
  SHIGURE.Ariadne.InputFamily.fromVertices_d0
]

end SHIGURE.AxiomAudit.Part6RepairGroupoid

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part6RepairGroupoid
