import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.ConstraintTensor
import Formal.SHIGURE.Part5.Transport.ConstraintTensorApplied
import Formal.SHIGURE.Part5.Transport.ConstraintTensorCancel
import Formal.SHIGURE.Part5.Transport.ConstraintTensorCriterion
import Formal.SHIGURE.Part5.Transport.ConstraintTensorCut
import Formal.SHIGURE.Part5.Transport.ConstraintTensorDiagram
import Formal.SHIGURE.Part5.Transport.ConstraintTensorDiagramNatural
import Formal.SHIGURE.Part5.Transport.ConstraintTensorEndpoints
import Formal.SHIGURE.Part5.Transport.ConstraintTensorEvaluation
import Formal.SHIGURE.Part5.Transport.ConstraintTensorExample
import Formal.SHIGURE.Part5.Transport.ConstraintTensorFixed
import Formal.SHIGURE.Part5.Transport.ConstraintTensorForget
import Formal.SHIGURE.Part5.Transport.ConstraintTensorFull
import Formal.SHIGURE.Part5.Transport.ConstraintTensorInput
import Formal.SHIGURE.Part5.Transport.ConstraintTensorLabel
import Formal.SHIGURE.Part5.Transport.ConstraintTensorMatches
import Formal.SHIGURE.Part5.Transport.ConstraintTensorModel
import Formal.SHIGURE.Part5.Transport.ConstraintTensorNormal
import Formal.SHIGURE.Part5.Transport.ConstraintTensorPins
import Formal.SHIGURE.Part5.Transport.ConstraintTensorPrimitive
import Formal.SHIGURE.Part5.Transport.ConstraintTensorRaw
import Formal.SHIGURE.Part5.Transport.ConstraintTensorRawMatches
import Formal.SHIGURE.Part5.Transport.ConstraintTensorRawSquare
import Formal.SHIGURE.Part5.Transport.ConstraintTensorRecovery
import Formal.SHIGURE.Part5.Transport.ConstraintTensorRepeated
import Formal.SHIGURE.Part5.Transport.ConstraintTensorSelect
import Formal.SHIGURE.Part5.Transport.ConstraintTensorSelectSquare
import Formal.SHIGURE.Part5.Transport.ConstraintTensorSelected
import Formal.SHIGURE.Part5.Transport.ConstraintTensorShape
import Formal.SHIGURE.Part5.Transport.ConstraintTensorSolutions
import Formal.SHIGURE.Part5.Transport.ConstraintTensorSquare
import Formal.SHIGURE.Part5.Transport.ConstraintTensorTest
import Formal.SHIGURE.Part5.Transport.ConstraintTensorValues

/-! # 第14章 §14.5　有限自由テンソル記録の係数変更の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5ConstraintTensor

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Constraint.Tensor.OnePerInput,
  SHIGURE.Transport.Constraint.Tensor.Allowed,
  SHIGURE.Transport.Constraint.Tensor.IsTensor,
  SHIGURE.Transport.Constraint.Tensor.spec,
  SHIGURE.Transport.Constraint.Tensor.packData,
  SHIGURE.Transport.Constraint.Tensor.pack_coordinates,
  SHIGURE.Transport.Constraint.Tensor.forgetData,
  SHIGURE.Transport.Constraint.Tensor.forget_coordinates,
  SHIGURE.Transport.Constraint.Tensor.spec_iff,
  SHIGURE.Transport.Constraint.Tensor.IsTensor.mapCoefficients,
  SHIGURE.Transport.Constraint.Tensor.forget,
  SHIGURE.Transport.Constraint.Tensor.forget_isTensor,
  SHIGURE.Transport.Constraint.Tensor.pack,
  SHIGURE.Transport.Constraint.Tensor.candidateEquiv,
  SHIGURE.Transport.Constraint.Tensor.candidateEquiv_mapCoefficients,
  SHIGURE.Transport.Constraint.Tensor.Example.row,
  SHIGURE.Transport.Constraint.Tensor.Example.actual,
  SHIGURE.Transport.Constraint.Tensor.Example.fails,
  SHIGURE.Transport.Constraint.Tensor.Example.image,
  SHIGURE.Transport.Constraint.Tensor.inclusion_cancel,
  SHIGURE.Transport.Constraint.Tensor.support_iff_multilinear,
  SHIGURE.Transport.Constraint.Tensor.rawCut_tensor,
  SHIGURE.Transport.Constraint.Tensor.select_tensor,
  SHIGURE.Transport.Constraint.Tensor.run_forget,
  SHIGURE.Transport.Constraint.Tensor.diagram_underlying,
  SHIGURE.Transport.Constraint.Tensor.diagram_underlying_naturality,
  SHIGURE.Transport.Constraint.Tensor.endpoint_plan,
  SHIGURE.Transport.Constraint.Tensor.OnePerInput.single,
  SHIGURE.Transport.Constraint.Tensor.exists_multilinear,
  SHIGURE.Transport.Constraint.Tensor.IsTensor.total_support,
  SHIGURE.Transport.Constraint.Tensor.IsTensor.quantity_support,
  SHIGURE.Transport.Constraint.Tensor.IsTensor.realization,
  SHIGURE.Transport.Constraint.Tensor.IsTensor.realization_total,
  SHIGURE.Transport.Constraint.Tensor.IsTensor.realization_quantity,
  SHIGURE.Transport.Constraint.Tensor.Example.bare,
  SHIGURE.Transport.Constraint.Tensor.Example.slot,
  SHIGURE.Transport.Constraint.Tensor.Example.candidate,
  SHIGURE.Transport.Constraint.Tensor.onUnderlying,
  SHIGURE.Transport.Constraint.Tensor.onUnderlying_eq,
  SHIGURE.Transport.Constraint.Tensor.fixed_source,
  SHIGURE.Transport.Constraint.Tensor.fixed_image,
  SHIGURE.Transport.Constraint.Tensor.underlying,
  SHIGURE.Transport.Constraint.Tensor.underlying_tensor,
  SHIGURE.Transport.Constraint.Tensor.lift,
  SHIGURE.Transport.Constraint.Tensor.underlying_lift,
  SHIGURE.Transport.Constraint.Tensor.lift_underlying,
  SHIGURE.Transport.Constraint.Tensor.wrap_underlying,
  SHIGURE.Transport.Constraint.Tensor.forgetHom,
  SHIGURE.Transport.Constraint.Tensor.forget_label,
  SHIGURE.Transport.Constraint.Tensor.homEquiv,
  SHIGURE.Transport.Constraint.Tensor.inclusion,
  SHIGURE.Transport.Constraint.Tensor.fullyFaithful,
  SHIGURE.Transport.Constraint.Tensor.input,
  SHIGURE.Transport.Constraint.Tensor.wrap,
  SHIGURE.Transport.Constraint.Tensor.rawEquiv,
  SHIGURE.Transport.Constraint.Tensor.wrap_map,
  SHIGURE.Transport.Constraint.Tensor.valid_iff,
  SHIGURE.Transport.Constraint.Tensor.terms,
  SHIGURE.Transport.Constraint.Tensor.chosen,
  SHIGURE.Transport.Constraint.Tensor.labels,
  SHIGURE.Transport.Constraint.Tensor.labels_symm,
  SHIGURE.Transport.Constraint.Tensor.labels_id,
  SHIGURE.Transport.Constraint.Tensor.labels_trans,
  SHIGURE.Transport.Constraint.Tensor.labels_map,
  SHIGURE.Transport.Constraint.Tensor.forward_iff,
  SHIGURE.Transport.Constraint.Tensor.matches_iff,
  SHIGURE.Transport.Constraint.Tensor.isTensor_iff,
  SHIGURE.Transport.Constraint.Tensor.normal_select,
  SHIGURE.Transport.Constraint.Tensor.specified_normal,
  SHIGURE.Transport.Constraint.Tensor.source_iff,
  SHIGURE.Transport.Constraint.Tensor.target_iff,
  SHIGURE.Transport.Constraint.Tensor.fixed_iff,
  SHIGURE.Transport.Constraint.Tensor.labels_act,
  SHIGURE.Transport.Constraint.Tensor.primitive_iff,
  SHIGURE.Transport.Constraint.Tensor.along,
  SHIGURE.Transport.Constraint.Tensor.along_eq,
  SHIGURE.Transport.Constraint.Tensor.step_iff,
  SHIGURE.Transport.Constraint.Tensor.value_iff,
  SHIGURE.Transport.Constraint.Tensor.rawSelect,
  SHIGURE.Transport.Constraint.Tensor.rawSelect_change,
  SHIGURE.Transport.Constraint.Tensor.valid_select,
  SHIGURE.Transport.Constraint.Tensor.labelSelect,
  SHIGURE.Transport.Constraint.Tensor.labelSelect_map,
  SHIGURE.Transport.Constraint.Tensor.labelSelect_identity,
  SHIGURE.Transport.Constraint.Tensor.labelSelect_trans,
  SHIGURE.Transport.Constraint.Tensor.labelSelect_symm,
  SHIGURE.Transport.Constraint.Tensor.coherent,
  SHIGURE.Transport.Constraint.Tensor.structural,
  SHIGURE.Transport.Constraint.Tensor.restrictAll,
  SHIGURE.Transport.Constraint.Tensor.units_wrap,
  SHIGURE.Transport.Constraint.Tensor.units_select,
  SHIGURE.Transport.Constraint.Tensor.all_square,
  SHIGURE.Transport.Constraint.Tensor.specified_square,
  SHIGURE.Transport.Constraint.Tensor.normal_matches,
  SHIGURE.Transport.Constraint.Tensor.forget_exists,
  SHIGURE.Transport.Constraint.Tensor.lift_exists,
  SHIGURE.Transport.Constraint.Tensor.Example.powerAt,
  SHIGURE.Transport.Constraint.Tensor.Example.once_each,
  SHIGURE.Transport.Constraint.Tensor.Example.twice_first,
  SHIGURE.Transport.Constraint.Tensor.Example.allowed_linear,
  SHIGURE.Transport.Constraint.Tensor.Example.excluded_quadratic,
  SHIGURE.Transport.Constraint.Tensor.selected,
  SHIGURE.Transport.Constraint.Tensor.select,
  SHIGURE.Transport.Constraint.Tensor.select_inclusion,
  SHIGURE.Transport.Constraint.Tensor.select_square,
  SHIGURE.Transport.Constraint.Tensor.normalLabel_select,
  SHIGURE.Transport.Constraint.Tensor.unmark,
  SHIGURE.Transport.Constraint.Tensor.reduced,
  SHIGURE.Transport.Constraint.Tensor.full_diagram,
  SHIGURE.Transport.Constraint.Tensor.reduced_diagram,
  SHIGURE.Transport.Constraint.Tensor.chosen_diagram,
  SHIGURE.Transport.Constraint.Tensor.chosen_reduced,
  SHIGURE.Transport.Constraint.Tensor.shape_vertex,
  SHIGURE.Transport.Constraint.Tensor.shape_step,
  SHIGURE.Transport.Constraint.Tensor.shape_value,
  SHIGURE.Transport.Constraint.Tensor.raw_admitted,
  SHIGURE.Transport.Constraint.Tensor.solution_image,
  SHIGURE.Transport.Constraint.Tensor.underlying_change,
  SHIGURE.Transport.Constraint.Tensor.inclusion_change,
  SHIGURE.Transport.Constraint.Tensor.underlying_injective,
  SHIGURE.Transport.Constraint.Tensor.Example.exponent,
  SHIGURE.Transport.Constraint.Tensor.Example.entry,
  SHIGURE.Transport.Constraint.Tensor.Example.linear,
  SHIGURE.Transport.Constraint.Tensor.Example.quadratic,
  SHIGURE.Transport.Constraint.Tensor.read_underlying,
  SHIGURE.Transport.Constraint.Tensor.read_pull,
  SHIGURE.Transport.Constraint.Tensor.pullObservation,
  SHIGURE.Transport.Constraint.Tensor.read_select_map,
  SHIGURE.Transport.Constraint.Tensor.output_select_region
]

end SHIGURE.AxiomAudit.Part5ConstraintTensor

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5ConstraintTensor
