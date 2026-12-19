import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Arithmetic.IntegerAffine
import Formal.SHIGURE.Part5.Arithmetic.IntegerAffineDouble
import Formal.SHIGURE.Part5.Arithmetic.IntegerAffineKernel
import Formal.SHIGURE.Part5.Arithmetic.IntegerComparison
import Formal.SHIGURE.Part5.Arithmetic.IntegerCoordinates
import Formal.SHIGURE.Part5.Arithmetic.IntegerDifferential
import Formal.SHIGURE.Part5.Arithmetic.IntegerDoubleMap
import Formal.SHIGURE.Part5.Arithmetic.IntegerFrame
import Formal.SHIGURE.Part5.Arithmetic.IntegerLaw
import Formal.SHIGURE.Part5.Arithmetic.IntegerLayout
import Formal.SHIGURE.Part5.Arithmetic.IntegerLoops
import Formal.SHIGURE.Part5.Arithmetic.IntegerSolution
import Formal.SHIGURE.Part5.Arithmetic.IntegerTransport

/-! # 例16.30 の整数アフィン群の塔と二倍比較の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5IntegerAffine

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.IntegerAffine.signAction,
  SHIGURE.Ariadne.IntegerAffine.Aff,
  SHIGURE.Ariadne.IntegerAffine.affine,
  SHIGURE.Ariadne.IntegerAffine.affine_mul,
  SHIGURE.Ariadne.IntegerAffine.linear,
  SHIGURE.Ariadne.IntegerAffine.terminal,
  SHIGURE.Ariadne.IntegerAffine.point,
  SHIGURE.Ariadne.IntegerAffine.linear_map,
  SHIGURE.Ariadne.IntegerAffine.strong,
  SHIGURE.Ariadne.IntegerAffine.strong_total,
  SHIGURE.Ariadne.IntegerAffine.translate,
  SHIGURE.Ariadne.IntegerAffine.arrow_translate,
  SHIGURE.Ariadne.IntegerAffine.projection_test,
  SHIGURE.Ariadne.IntegerAffine.double,
  SHIGURE.Ariadne.IntegerAffine.double_affine,
  SHIGURE.Ariadne.IntegerAffine.doubleFunctor,
  SHIGURE.Ariadne.IntegerAffine.doubleFunctor_map,
  SHIGURE.Ariadne.IntegerAffine.double_linear,
  SHIGURE.Ariadne.IntegerAffine.vector,
  SHIGURE.Ariadne.IntegerAffine.vector_translate,
  SHIGURE.Ariadne.IntegerAffine.translate_vector,
  SHIGURE.Ariadne.IntegerAffine.kernel,
  SHIGURE.Ariadne.IntegerAffine.kernel_apply,
  SHIGURE.Ariadne.IntegerAffine.comm,
  SHIGURE.Ariadne.IntegerAffine.triple,
  SHIGURE.Ariadne.IntegerAffine.send_affine,
  SHIGURE.Ariadne.IntegerAffine.preserves,
  SHIGURE.Ariadne.IntegerAffine.comparison,
  SHIGURE.Ariadne.IntegerAffine.edgeEquiv,
  SHIGURE.Ariadne.IntegerAffine.edgeEquiv_apply,
  SHIGURE.Ariadne.IntegerAffine.faceEquiv,
  SHIGURE.Ariadne.IntegerAffine.faceEquiv_apply,
  SHIGURE.Ariadne.IntegerAffine.T_left,
  SHIGURE.Ariadne.IntegerAffine.T_right,
  SHIGURE.Ariadne.IntegerAffine.d1_entry,
  SHIGURE.Ariadne.IntegerAffine.phi_entry,
  SHIGURE.Ariadne.IntegerAffine.comparison_one,
  SHIGURE.Ariadne.IntegerAffine.comparison_two,
  SHIGURE.Ariadne.IntegerAffine.path_left,
  SHIGURE.Ariadne.IntegerAffine.path_right,
  SHIGURE.Ariadne.IntegerAffine.diagram,
  SHIGURE.Ariadne.IntegerAffine.diagram_compare,
  SHIGURE.Ariadne.IntegerAffine.delta,
  SHIGURE.Ariadne.IntegerAffine.adjusted_left,
  SHIGURE.Ariadne.IntegerAffine.adjusted_right,
  SHIGURE.Ariadne.IntegerAffine.d1_edgeEquiv,
  SHIGURE.Ariadne.IntegerAffine.defect_eq,
  SHIGURE.Ariadne.IntegerAffine.equation_iff,
  SHIGURE.Ariadne.IntegerAffine.targetRepair,
  SHIGURE.Ariadne.IntegerAffine.targetRepair_op,
  SHIGURE.Ariadne.IntegerAffine.fixed,
  SHIGURE.Ariadne.IntegerAffine.fixed_iff,
  SHIGURE.Ariadne.IntegerAffine.design,
  SHIGURE.Ariadne.IntegerAffine.candidate_iff,
  SHIGURE.Ariadne.IntegerAffine.always_empty,
  SHIGURE.Ariadne.IntegerAffine.fixed_frame,
  SHIGURE.Ariadne.IntegerAffine.C0_eq_bot,
  SHIGURE.Ariadne.IntegerAffine.mem_C1_iff,
  SHIGURE.Ariadne.IntegerAffine.C2_eq_top,
  SHIGURE.Ariadne.IntegerAffine.Name,
  SHIGURE.Ariadne.IntegerAffine.vertex,
  SHIGURE.Ariadne.IntegerAffine.loop,
  SHIGURE.Ariadne.IntegerAffine.edges,
  SHIGURE.Ariadne.IntegerAffine.cells,
  SHIGURE.Ariadne.IntegerAffine.finite_cells,
  SHIGURE.Ariadne.IntegerAffine.ops,
  SHIGURE.Ariadne.IntegerAffine.choice,
  SHIGURE.Ariadne.IntegerAffine.choice_base,
  SHIGURE.Ariadne.IntegerAffine.coherent,
  SHIGURE.Ariadne.IntegerAffine.C3_eq_bot,
  SHIGURE.Ariadne.IntegerAffine.transport,
  SHIGURE.Ariadne.IntegerAffine.transport_agrees,
  SHIGURE.Ariadne.IntegerAffine.repair_iff,
  SHIGURE.Ariadne.IntegerAffine.repair_test,
  SHIGURE.Ariadne.IntegerAffine.entry,
  SHIGURE.Ariadne.IntegerAffine.act_entry,
  SHIGURE.Ariadne.IntegerAffine.edgeRho_entry,
  SHIGURE.Ariadne.IntegerAffine.edge_bijective
]

end SHIGURE.AxiomAudit.Part5IntegerAffine

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5IntegerAffine
