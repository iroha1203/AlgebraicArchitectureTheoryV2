import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Diagnostics.PointActual
import Formal.SHIGURE.Part5.Diagnostics.PointComplex
import Formal.SHIGURE.Part5.Diagnostics.PointPeriod
import Formal.SHIGURE.Part5.Diagnostics.PointResidual
import Formal.SHIGURE.Part5.Diagnostics.PointSummary
import Formal.SHIGURE.Part5.Diagnostics.TransApplication
import Formal.SHIGURE.Part5.Diagnostics.TransBalance
import Formal.SHIGURE.Part5.Diagnostics.TransBase
import Formal.SHIGURE.Part5.Diagnostics.TransChoice
import Formal.SHIGURE.Part5.Diagnostics.TransCoker
import Formal.SHIGURE.Part5.Diagnostics.TransCompare
import Formal.SHIGURE.Part5.Diagnostics.TransCorrection
import Formal.SHIGURE.Part5.Diagnostics.TransDelta
import Formal.SHIGURE.Part5.Diagnostics.TransDifferential
import Formal.SHIGURE.Part5.Diagnostics.TransDimension
import Formal.SHIGURE.Part5.Diagnostics.TransExact
import Formal.SHIGURE.Part5.Diagnostics.TransFormula
import Formal.SHIGURE.Part5.Diagnostics.TransIso
import Formal.SHIGURE.Part5.Diagnostics.TransLift
import Formal.SHIGURE.Part5.Diagnostics.TransNatural
import Formal.SHIGURE.Part5.Diagnostics.TransRep
import Formal.SHIGURE.Part5.Diagnostics.TransSufficient
import Formal.SHIGURE.Part5.Diagnostics.TransTest

/-! # 定理16.6 の連結射と例16.7の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Transgression

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Diagnostic.Image.Point.edge_visible_iff,
  SHIGURE.Diagnostic.Image.Point.labelMap_edge,
  SHIGURE.Diagnostic.Image.Point.coarse_diagnostic_H,
  SHIGURE.Diagnostic.Image.Point.fineEquiv,
  SHIGURE.Diagnostic.Image.Point.fineEquiv_apply,
  SHIGURE.Diagnostic.Image.Point.comparison_range,
  SHIGURE.Diagnostic.Image.Point.comparisonDefectEquiv,
  SHIGURE.Diagnostic.Image.Point.comparisonDefectEquiv_apply,
  SHIGURE.Diagnostic.Image.Point.comparisonDefectEquiv_period,
  SHIGURE.Diagnostic.Image.Point.constants,
  SHIGURE.Diagnostic.Image.Point.constants_apply,
  SHIGURE.Diagnostic.Image.Point.coarse_one,
  SHIGURE.Diagnostic.Image.Point.direct_one,
  SHIGURE.Diagnostic.Image.Point.direct_two,
  SHIGURE.Diagnostic.Image.Point.coarse_H,
  SHIGURE.Diagnostic.Image.Point.direct_H₁,
  SHIGURE.Diagnostic.Image.Point.direct_H₂,
  SHIGURE.Diagnostic.Image.Point.cycleClosed,
  SHIGURE.Diagnostic.Image.Point.cycleEquiv,
  SHIGURE.Diagnostic.Image.Point.cycleEquiv_apply,
  SHIGURE.Diagnostic.Image.Point.τ_zero,
  SHIGURE.Diagnostic.Image.Point.toR_bijective,
  SHIGURE.Diagnostic.Image.Point.residualPeriod,
  SHIGURE.Diagnostic.Image.Point.residualPeriod_apply,
  SHIGURE.Diagnostic.Image.Point.defectEquiv,
  SHIGURE.Diagnostic.Image.Point.defectEquiv_apply,
  SHIGURE.Diagnostic.Image.Point.fiberEdges,
  SHIGURE.Diagnostic.Image.Point.fiber_triangle,
  SHIGURE.Diagnostic.Image.Point.kernelPeriod,
  SHIGURE.Diagnostic.Image.Point.kernelPeriod_apply,
  SHIGURE.Diagnostic.Image.Point.kernelPeriod_defect,
  SHIGURE.Diagnostic.Input.component_defect,
  SHIGURE.Diagnostic.Input.restrict_defect,
  SHIGURE.Diagnostic.Image.represents_D_zero,
  SHIGURE.Diagnostic.Image.exists_balance,
  SHIGURE.Diagnostic.Image.balance_add,
  SHIGURE.Diagnostic.Image.balance_add_comp_H,
  SHIGURE.Diagnostic.Image.balance_sub_B,
  SHIGURE.Diagnostic.Image.Represents,
  SHIGURE.Diagnostic.Image.Balances,
  SHIGURE.Diagnostic.Image.τ,
  SHIGURE.Diagnostic.Image.τ_relation,
  SHIGURE.Diagnostic.Image.toR,
  SHIGURE.Diagnostic.Image.toR_apply,
  SHIGURE.Diagnostic.Image.lift_difference,
  SHIGURE.Diagnostic.Image.face_difference,
  SHIGURE.Diagnostic.Image.face_shift,
  SHIGURE.Diagnostic.Image.τ_independent,
  SHIGURE.Diagnostic.Image.cokerPush,
  SHIGURE.Diagnostic.Image.cokerProject,
  SHIGURE.Diagnostic.Image.cokerPush_apply,
  SHIGURE.Diagnostic.Image.cokerProject_apply,
  SHIGURE.Diagnostic.Image.cokerPush_injective,
  SHIGURE.Diagnostic.Image.range_cokerPush_eq_ker_cokerProject,
  SHIGURE.Diagnostic.Image.cokerProject_surjective,
  SHIGURE.Diagnostic.Image.cokerSequence,
  SHIGURE.Diagnostic.Image.cokerSequence_f,
  SHIGURE.Diagnostic.Image.cokerSequence_g,
  SHIGURE.Diagnostic.Image.cokerSequence_shortExact,
  SHIGURE.Diagnostic.Image.a,
  SHIGURE.Diagnostic.Image.T,
  SHIGURE.Diagnostic.Image.T_eq,
  SHIGURE.Diagnostic.Image.ker_T,
  SHIGURE.Diagnostic.Image.τ_zero_iff,
  SHIGURE.Diagnostic.Image.corrected,
  SHIGURE.Diagnostic.Image.closed_two,
  SHIGURE.Diagnostic.Image.connect_class,
  SHIGURE.Diagnostic.Image.edgeLift_none,
  SHIGURE.Diagnostic.Image.edgeLift_some,
  SHIGURE.Diagnostic.Image.eps_faceValue,
  SHIGURE.Diagnostic.Image.finrank_ker_T,
  SHIGURE.Diagnostic.Image.finrank_coker_T,
  SHIGURE.Diagnostic.Image.range_b_eq_ker_toR,
  SHIGURE.Diagnostic.Image.range_toR_eq_ker_τ,
  SHIGURE.Diagnostic.Image.range_τ_eq_ker_evalH₂,
  SHIGURE.Diagnostic.Image.five_term_exact,
  SHIGURE.Diagnostic.Image.cokerBEquiv,
  SHIGURE.Diagnostic.Image.cokerBEquiv_apply,
  SHIGURE.Diagnostic.Image.b_surjective_iff_τ_injective,
  SHIGURE.Diagnostic.Image.edgeLift_closed,
  SHIGURE.Diagnostic.Image.edgeLift_relation,
  SHIGURE.Diagnostic.Image.τ_formula,
  SHIGURE.Diagnostic.Image.τ_computable,
  SHIGURE.Diagnostic.Image.T_bijective_iff,
  SHIGURE.Diagnostic.Image.eta_iso,
  SHIGURE.Diagnostic.Image.edgeLift,
  SHIGURE.Diagnostic.Image.edgeLift_join,
  SHIGURE.Diagnostic.Image.edgeLift_restrict,
  SHIGURE.Diagnostic.Image.edgeLift_d,
  SHIGURE.Diagnostic.Image.edgeLift_horizontal,
  SHIGURE.Diagnostic.Image.faceValue,
  SHIGURE.Diagnostic.Image.faceValue_apply,
  SHIGURE.Diagnostic.Image.T_square,
  SHIGURE.Diagnostic.Image.cokerSequence_natural,
  SHIGURE.Diagnostic.Image.exists_representative,
  SHIGURE.Diagnostic.Image.represents_iff_shift,
  SHIGURE.Diagnostic.Image.R_zero,
  SHIGURE.Diagnostic.Image.T_bijective,
  SHIGURE.Diagnostic.Image.Point.unitVertical,
  SHIGURE.Diagnostic.Image.Point.unit_represents,
  SHIGURE.Diagnostic.Image.Point.zero_not_represents,
  SHIGURE.Diagnostic.Image.Point.τ_unit,
  SHIGURE.Diagnostic.Image.MixedExample.zero_balances,
  SHIGURE.Diagnostic.Image.MixedExample.one_not_balances
]

end SHIGURE.AxiomAudit.Part5Transgression

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Transgression
