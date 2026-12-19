import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Arithmetic.Based
import Formal.SHIGURE.Part5.Arithmetic.BasedBound
import Formal.SHIGURE.Part5.Arithmetic.BasedChange
import Formal.SHIGURE.Part5.Arithmetic.BasedHarmonic
import Formal.SHIGURE.Part5.Arithmetic.BasedMinimum
import Formal.SHIGURE.Part5.Arithmetic.BasedRepair
import Formal.SHIGURE.Part5.Arithmetic.BasedTensor
import Formal.SHIGURE.Part5.Arithmetic.BasedTest
import Formal.SHIGURE.Part5.Arithmetic.BasedTorsion
import Formal.SHIGURE.Part5.Arithmetic.RepairMinimum
import Formal.SHIGURE.Part5.Arithmetic.RepairPair
import Formal.SHIGURE.Part5.Arithmetic.RepairRank
import Formal.SHIGURE.Part5.Arithmetic.RepairSign
import Formal.SHIGURE.Part5.Arithmetic.RepairSpectrum
import Formal.SHIGURE.Part5.Arithmetic.RepairTranspose

/-! # 補題C.4 の実係数と整数基底の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Integral

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.IntegerRegulator.differential,
  SHIGURE.IntegerRegulator.differential_apply,
  SHIGURE.IntegerRegulator.differential_mulVec,
  SHIGURE.IntegerRegulator.differential_solve,
  SHIGURE.IntegerRegulator.range_iff_matrix,
  SHIGURE.IntegerRegulator.class_zero_iff_matrix,
  SHIGURE.IntegerRegulator.repair_of_harmonic,
  SHIGURE.IntegerRegulator.changeRing_toMatrix,
  SHIGURE.IntegerRegulator.changeRing_mulVec,
  SHIGURE.IntegerRegulator.extendCycle_equivFun,
  SHIGURE.IntegerRegulator.extendCycle_zero_iff,
  SHIGURE.IntegerRegulator.harmonicPart,
  SHIGURE.IntegerRegulator.harmonicPart_zero_iff,
  SHIGURE.IntegerRegulator.harmonicPart_zero_iff_range,
  SHIGURE.IntegerRegulator.harmonicPart_zero_iff_torsion,
  SHIGURE.IntegerRegulator.realRepairCochain,
  SHIGURE.IntegerRegulator.equivFun_realRepairCochain,
  SHIGURE.IntegerRegulator.realRepairCochain_eq_tmul,
  SHIGURE.IntegerRegulator.realRepairCochain_minimum,
  SHIGURE.IntegerRegulator.repairCochain,
  SHIGURE.IntegerRegulator.equivFun_repairCochain,
  SHIGURE.IntegerRegulator.d_repairCochain,
  SHIGURE.IntegerRegulator.rationalRepairCochain,
  SHIGURE.IntegerRegulator.equivFun_rationalRepairCochain,
  SHIGURE.IntegerRegulator.rationalRepairCochain_eq_tmul,
  SHIGURE.IntegerRegulator.d_rationalRepairCochain,
  SHIGURE.IntegerRegulator.rationalRepairCochain_den_dvd,
  SHIGURE.IntegerRegulator.changeRing,
  SHIGURE.IntegerRegulator.changeRing_d,
  SHIGURE.IntegerRegulator.changeRing_d_tmul,
  SHIGURE.IntegerRegulator.extendCycle,
  SHIGURE.IntegerRegulator.extendCycle_val,
  SHIGURE.IntegerRegulator.Example.row,
  SHIGURE.IntegerRegulator.Example.integral,
  SHIGURE.IntegerRegulator.Example.matrix_twice,
  SHIGURE.IntegerRegulator.Example.closed,
  SHIGURE.IntegerRegulator.Example.class_test,
  SHIGURE.IntegerRegulator.smul_class_zero_iff_matrix,
  SHIGURE.IntegerRegulator.modulus_smul_classOf_eq_zero_of_real_range,
  SHIGURE.IntegerRegulator.classOf_mem_torsion_iff_real_range,
  SHIGURE.IntegerRegulator.modulus_smul_eq_zero_of_mem_torsion,
  SHIGURE.IntegerRegulator.rationalRepair_cast,
  SHIGURE.IntegerRegulator.rationalRepair_mem_range_transpose,
  SHIGURE.IntegerRegulator.rationalRepair_inner_eq_zero,
  SHIGURE.IntegerRegulator.rationalRepair_cast_of_range,
  SHIGURE.IntegerRegulator.rationalRepair_norm_sq,
  SHIGURE.IntegerRegulator.rationalRepair_minimum,
  SHIGURE.IntegerRegulator.gramEigenspaceEquiv,
  SHIGURE.IntegerRegulator.gramEigenspaceEquiv_apply,
  SHIGURE.IntegerRegulator.gramEigenspaceEquiv_symm_apply,
  SHIGURE.IntegerRegulator.reduced_monic,
  SHIGURE.IntegerRegulator.rank_add_rootMultiplicity_gram,
  SHIGURE.IntegerRegulator.natDegree_reduced_gram,
  SHIGURE.IntegerRegulator.charpoly_gram,
  SHIGURE.IntegerRegulator.gram_posSemidef,
  SHIGURE.IntegerRegulator.transpose_mul_self_posSemidef,
  SHIGURE.IntegerRegulator.cast_constantTerm_eq_pow_mul_detPrime,
  SHIGURE.IntegerRegulator.modulus_eq_detPrime,
  SHIGURE.IntegerRegulator.constantTerm_eq_pow_mul_modulus,
  SHIGURE.IntegerRegulator.sign_constantTerm_eq_pow,
  SHIGURE.IntegerRegulator.correction_eq_pow_mul_divX,
  SHIGURE.IntegerRegulator.detPrime,
  SHIGURE.IntegerRegulator.detPrime_eq,
  SHIGURE.IntegerRegulator.detPrime_pos,
  SHIGURE.IntegerRegulator.charpoly_remove_zero,
  SHIGURE.IntegerRegulator.charpoly_constant,
  SHIGURE.IntegerRegulator.reduced_gram,
  SHIGURE.IntegerRegulator.map_reduced_real
]

end SHIGURE.AxiomAudit.Part5Integral

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Integral
