import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Arithmetic.Repair
import Formal.SHIGURE.Part5.Arithmetic.RepairAnnihilate
import Formal.SHIGURE.Part5.Arithmetic.RepairChange
import Formal.SHIGURE.Part5.Arithmetic.RepairEmpty
import Formal.SHIGURE.Part5.Arithmetic.RepairIdentity
import Formal.SHIGURE.Part5.Arithmetic.RepairPolynomial
import Formal.SHIGURE.Part5.Arithmetic.RepairRational
import Formal.SHIGURE.Part5.Arithmetic.RepairSolution
import Formal.SHIGURE.Part5.Arithmetic.RepairTest

/-! # 付録C §C.5　整数多項式と修復行列の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Repair

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.IntegerRegulator.gram,
  SHIGURE.IntegerRegulator.reduced,
  SHIGURE.IntegerRegulator.constantTerm,
  SHIGURE.IntegerRegulator.modulus,
  SHIGURE.IntegerRegulator.correction,
  SHIGURE.IntegerRegulator.repairMatrix,
  SHIGURE.IntegerRegulator.repair,
  SHIGURE.IntegerRegulator.gram_eq,
  SHIGURE.IntegerRegulator.reduced_eq,
  SHIGURE.IntegerRegulator.constantTerm_eq,
  SHIGURE.IntegerRegulator.modulus_eq,
  SHIGURE.IntegerRegulator.correction_eq,
  SHIGURE.IntegerRegulator.repairMatrix_eq,
  SHIGURE.IntegerRegulator.repair_eq,
  SHIGURE.IntegerRegulator.reduced_mul_X_pow,
  SHIGURE.IntegerRegulator.mul_gram_pow_succ_eq_zero_iff,
  SHIGURE.IntegerRegulator.annihilate,
  SHIGURE.IntegerRegulator.map_repairMatrix_mul,
  SHIGURE.IntegerRegulator.repair_of_range,
  SHIGURE.IntegerRegulator.repair_div_modulus,
  SHIGURE.IntegerRegulator.range_iff_repair,
  SHIGURE.IntegerRegulator.reduced_gram_zero,
  SHIGURE.IntegerRegulator.modulus_zero,
  SHIGURE.IntegerRegulator.correction_zero,
  SHIGURE.IntegerRegulator.repair_zero,
  SHIGURE.IntegerRegulator.zero_has_solution_iff,
  SHIGURE.IntegerRegulator.repair_empty_rows,
  SHIGURE.IntegerRegulator.repair_empty_cols,
  SHIGURE.IntegerRegulator.reduced_gram_one,
  SHIGURE.IntegerRegulator.modulus_one,
  SHIGURE.IntegerRegulator.repair_one,
  SHIGURE.IntegerRegulator.gram_correction,
  SHIGURE.IntegerRegulator.repairMatrix_mul,
  SHIGURE.IntegerRegulator.repair_image,
  SHIGURE.IntegerRegulator.reduced_coeff_zero_ne_zero,
  SHIGURE.IntegerRegulator.constantTerm_ne_zero,
  SHIGURE.IntegerRegulator.modulus_pos,
  SHIGURE.IntegerRegulator.sign_mul_constantTerm,
  SHIGURE.IntegerRegulator.X_mul_correction,
  SHIGURE.IntegerRegulator.rationalRepair,
  SHIGURE.IntegerRegulator.rationalRepair_eq_inv_smul,
  SHIGURE.IntegerRegulator.rationalRepair_den_dvd,
  SHIGURE.IntegerRegulator.rationalRepair_spec_iff,
  SHIGURE.IntegerRegulator.rationalRepair_of_range,
  SHIGURE.IntegerRegulator.Example.twice,
  SHIGURE.IntegerRegulator.Example.gram_twice,
  SHIGURE.IntegerRegulator.Example.poly_twice,
  SHIGURE.IntegerRegulator.Example.modulus_twice,
  SHIGURE.IntegerRegulator.Example.has_solution,
  SHIGURE.IntegerRegulator.Example.no_solution,
  SHIGURE.IntegerRegulator.Example.correction_twice,
  SHIGURE.IntegerRegulator.Example.scaled_solution,
  SHIGURE.IntegerRegulator.Example.half,
  SHIGURE.IntegerRegulator.Example.half_den,
  SHIGURE.IntegerRegulator.modulus_one_solution_contrast
]

end SHIGURE.AxiomAudit.Part5Repair

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Repair
