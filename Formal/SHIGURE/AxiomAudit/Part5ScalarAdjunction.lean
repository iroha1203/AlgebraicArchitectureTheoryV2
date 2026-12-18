import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.ScalarAdjunction
import Formal.SHIGURE.Part5.Transport.ScalarConstant
import Formal.SHIGURE.Part5.Transport.ScalarHom
import Formal.SHIGURE.Part5.Transport.ScalarLaws
import Formal.SHIGURE.Part5.Transport.ScalarLift
import Formal.SHIGURE.Part5.Transport.ScalarQuantity
import Formal.SHIGURE.Part5.Transport.ScalarRestriction
import Formal.SHIGURE.Part5.Transport.ScalarShape
import Formal.SHIGURE.Part5.Transport.ScalarSwap
import Formal.SHIGURE.Part5.Transport.ScalarTest
import Formal.SHIGURE.Part5.Transport.ScalarUnit

/-! # 第14章 §14.3　係数拡張とスカラー制限の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5ScalarAdjunction

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Multilinear.raise_pre,
  SHIGURE.Transport.Multilinear.lower_post,
  SHIGURE.Transport.Multilinear.modelHom,
  SHIGURE.Transport.Multilinear.adjunction,
  SHIGURE.Transport.Multilinear.Constant.integers,
  SHIGURE.Transport.Multilinear.Constant.allowed,
  SHIGURE.Transport.Multilinear.Constant.original,
  SHIGURE.Transport.Multilinear.Constant.restricted,
  SHIGURE.Transport.Multilinear.Constant.designated,
  SHIGURE.Transport.Multilinear.Constant.exchanged,
  SHIGURE.Transport.Multilinear.Constant.excluded,
  SHIGURE.Transport.Multilinear.Constant.rational,
  SHIGURE.Transport.Multilinear.Constant.exchange,
  SHIGURE.Transport.Multilinear.lower,
  SHIGURE.Transport.Multilinear.raise,
  SHIGURE.Transport.Multilinear.hom,
  SHIGURE.Transport.Multilinear.collapse,
  SHIGURE.Transport.Multilinear.collapse_tmul,
  SHIGURE.Transport.Multilinear.eval_compare,
  SHIGURE.Transport.Multilinear.holds_restrict,
  SHIGURE.Transport.Multilinear.laws,
  SHIGURE.Transport.Multilinear.restriction,
  SHIGURE.Transport.Multilinear.restriction_obj_obj,
  SHIGURE.Transport.Multilinear.restriction_map_hom,
  SHIGURE.Transport.Multilinear.linear,
  SHIGURE.Transport.Multilinear.linear_apply,
  SHIGURE.Transport.Multilinear.linear_symm,
  SHIGURE.Transport.Multilinear.operation_iff,
  SHIGURE.Transport.Multilinear.rationalQuantity,
  SHIGURE.Transport.Multilinear.restrict_rational_quantity_apply,
  SHIGURE.Transport.Multilinear.restrict_rational_quantity_mem_range_iff,
  SHIGURE.Transport.Multilinear.restrict_rational_quantity_int_mem_range,
  SHIGURE.Transport.Multilinear.restrict_rational_quantity_half_not_mem_range,
  SHIGURE.Transport.Multilinear.restrict_rational_quantity_no_integer_lift,
  SHIGURE.Transport.Multilinear.SingleOutput,
  SHIGURE.Transport.Multilinear.carrier,
  SHIGURE.Transport.Multilinear.tower,
  SHIGURE.Transport.Multilinear.operation,
  SHIGURE.Transport.Multilinear.restrict,
  SHIGURE.Transport.Multilinear.restrictMap,
  SHIGURE.Transport.Multilinear.forgetScalars,
  SHIGURE.Transport.Multilinear.compare,
  SHIGURE.Transport.Multilinear.compare_apply,
  SHIGURE.Transport.Multilinear.compare_unit,
  SHIGURE.Transport.Multilinear.compare_sort,
  SHIGURE.Transport.Multilinear.compare_arguments,
  SHIGURE.Transport.Multilinear.compare_tensor,
  SHIGURE.Transport.Multilinear.Constant.complexModel,
  SHIGURE.Transport.Multilinear.Constant.one_tmul_I_ne_I_tmul_one,
  SHIGURE.Transport.Multilinear.Constant.swap_fails_after_restriction,
  SHIGURE.Transport.Multilinear.Constant.excluded_model,
  SHIGURE.Transport.Multilinear.Constant.restrict_one,
  SHIGURE.Transport.Multilinear.Constant.counit_half,
  SHIGURE.Transport.Multilinear.unit_apply,
  SHIGURE.Transport.Multilinear.counit_apply,
  SHIGURE.Transport.Multilinear.triangles
]

end SHIGURE.AxiomAudit.Part5ScalarAdjunction

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5ScalarAdjunction
