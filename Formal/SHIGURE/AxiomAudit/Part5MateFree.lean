import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Transport.MateFree
import Formal.SHIGURE.Part5.Transport.MateFreeAdj
import Formal.SHIGURE.Part5.Transport.MateFreeBase
import Formal.SHIGURE.Part5.Transport.MateFreeChoices
import Formal.SHIGURE.Part5.Transport.MateFreeConstant
import Formal.SHIGURE.Part5.Transport.MateFreeCriterion
import Formal.SHIGURE.Part5.Transport.MateFreeGenerator
import Formal.SHIGURE.Part5.Transport.MateFreeGrading
import Formal.SHIGURE.Part5.Transport.MateFreeRelations
import Formal.SHIGURE.Part5.Transport.MateFreeRestrict
import Formal.SHIGURE.Part5.Transport.MateFreeScalar
import Formal.SHIGURE.Part5.Transport.MateFreeSigma
import Formal.SHIGURE.Part5.Transport.MateFreeSquare
import Formal.SHIGURE.Part5.Transport.MateFreeWords
import Formal.SHIGURE.Part5.Transport.MateFreeZero

/-! # 第15章 例15.2a　自由代数の比較の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5MateFree

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Transport.Beck.Free.underlying,
  SHIGURE.Transport.Beck.Free.tensor,
  SHIGURE.Transport.Beck.Free.freeHom,
  SHIGURE.Transport.Beck.Free.free_natural,
  SHIGURE.Transport.Beck.Free.extend,
  SHIGURE.Transport.Beck.Free.adj,
  SHIGURE.Transport.Beck.Free.unit_apply,
  SHIGURE.Transport.Beck.Free.specialize_prolong,
  SHIGURE.Transport.Beck.Free.prolong_specialize,
  SHIGURE.Transport.Beck.Free.baseHom,
  SHIGURE.Transport.Beck.Free.base_natural,
  SHIGURE.Transport.Beck.Free.change,
  SHIGURE.Transport.Beck.Free.changeAdj,
  SHIGURE.Transport.Beck.Free.base,
  SHIGURE.Transport.Beck.Free.prolong,
  SHIGURE.Transport.Beck.Free.specialize,
  SHIGURE.Transport.Beck.Free.prolong_apply,
  SHIGURE.Transport.Beck.Free.specialize_apply,
  SHIGURE.Transport.Beck.Free.alpha_choice,
  SHIGURE.Transport.Beck.Free.chosen_generator,
  SHIGURE.Transport.Beck.Free.alpha_scalar,
  SHIGURE.Transport.Beck.Free.zeroSpace,
  SHIGURE.Transport.Beck.Free.inclusion,
  SHIGURE.Transport.Beck.Free.alpha_one,
  SHIGURE.Transport.Beck.Free.alpha_noniso,
  SHIGURE.Transport.Beck.Free.alpha_zero_isIso_iff,
  SHIGURE.Transport.Beck.Free.alpha_id_zeroSpace_isIso,
  SHIGURE.Transport.Beck.Free.alpha_inclusion_zero_noniso,
  SHIGURE.Transport.Beck.Free.sigma_generator,
  SHIGURE.Transport.Beck.Free.map_generator,
  SHIGURE.Transport.Beck.Free.alpha_generator,
  SHIGURE.Transport.Beck.Free.grading,
  SHIGURE.Transport.Beck.Free.grading_symm_of_tprod,
  SHIGURE.Transport.Beck.Free.freeHom_symm_of_tprod,
  SHIGURE.Transport.Beck.Free.grading_alpha_of_tprod,
  SHIGURE.Transport.Beck.Free.respects_rel_iff,
  SHIGURE.Transport.Beck.Free.relationHom,
  SHIGURE.Transport.Beck.Free.relationHom_apply,
  SHIGURE.Transport.Beck.Free.relationHom_zero,
  SHIGURE.Transport.Beck.Free.relationHom_symm_freeHom,
  SHIGURE.Transport.Beck.Free.relationHom_symm_alpha,
  SHIGURE.Transport.Beck.Free.restrictObj,
  SHIGURE.Transport.Beck.Free.restrictMap,
  SHIGURE.Transport.Beck.Free.restrict,
  SHIGURE.Transport.Beck.Free.square,
  SHIGURE.Transport.Beck.Free.restrict_obj_algebraMap,
  SHIGURE.Transport.Beck.Free.restrict_obj_smul,
  SHIGURE.Transport.Beck.Free.restrict_map_apply,
  SHIGURE.Transport.Beck.Free.module_unit_apply,
  SHIGURE.Transport.Beck.Free.module_counit_tmul,
  SHIGURE.Transport.Beck.Free.change_unit_apply,
  SHIGURE.Transport.Beck.Free.change_counit_tmul,
  SHIGURE.Transport.Beck.Free.sigma_tmul_generator,
  SHIGURE.Transport.Beck.Free.sigma_tmul_prod,
  SHIGURE.Transport.Beck.Free.sigma_inv_prod_tmul,
  SHIGURE.Transport.Beck.Free.sigma,
  SHIGURE.Transport.Beck.Free.alpha,
  SHIGURE.Transport.Beck.Free.alpha_app,
  SHIGURE.Transport.Beck.Free.eq_freeHom_symm_iff,
  SHIGURE.Transport.Beck.Free.freeHom_symm_prod_ι,
  SHIGURE.Transport.Beck.Free.alpha_eq_freeHom_symm,
  SHIGURE.Transport.Beck.Free.alpha_prod_ι,
  SHIGURE.Transport.Beck.Free.zeroEquiv,
  SHIGURE.Transport.Beck.Free.zeroEquiv_apply,
  SHIGURE.Transport.Beck.Free.zeroEquiv_symm_apply,
  SHIGURE.Transport.Beck.Free.alpha_zero_eq,
  SHIGURE.Transport.Beck.Free.alpha_zeroSpace_eq,
  SHIGURE.Transport.Beck.Free.alpha_zeroSpace_injective,
  SHIGURE.Transport.Beck.Free.alpha_zeroSpace_not_surjective
]

end SHIGURE.AxiomAudit.Part5MateFree

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5MateFree
