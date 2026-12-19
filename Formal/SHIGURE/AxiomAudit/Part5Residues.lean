import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Arithmetic.BasedColumn
import Formal.SHIGURE.Part5.Arithmetic.BasedCorrect
import Formal.SHIGURE.Part5.Arithmetic.BasedCriterion
import Formal.SHIGURE.Part5.Arithmetic.BasedError
import Formal.SHIGURE.Part5.Arithmetic.BasedRecover
import Formal.SHIGURE.Part5.Arithmetic.BasedResidue
import Formal.SHIGURE.Part5.Arithmetic.Residue
import Formal.SHIGURE.Part5.Arithmetic.ResidueColumn
import Formal.SHIGURE.Part5.Arithmetic.ResidueCorrection
import Formal.SHIGURE.Part5.Arithmetic.ResidueCriterion
import Formal.SHIGURE.Part5.Arithmetic.ResidueDifference
import Formal.SHIGURE.Part5.Arithmetic.ResiduePrimes
import Formal.SHIGURE.Part5.Arithmetic.ResidueRecover
import Formal.SHIGURE.Part5.Arithmetic.ResidueTest

/-! # 定理C.5 の有限算術判定と整数解の復元の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5Residues

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.IntegerRegulator.Example.columnRow,
  SHIGURE.IntegerRegulator.Example.columnComplex,
  SHIGURE.IntegerRegulator.Example.matrix_column,
  SHIGURE.IntegerRegulator.Example.column_modulus_and_isTorsionFree,
  SHIGURE.IntegerRegulator.correction_of_harmonic,
  SHIGURE.IntegerRegulator.integral_iff_harmonic_and_residues,
  SHIGURE.IntegerRegulator.integral_iff_harmonic_of_one,
  SHIGURE.IntegerRegulator.recover_of_harmonic,
  SHIGURE.IntegerRegulator.crtCochain,
  SHIGURE.IntegerRegulator.errorCochain,
  SHIGURE.IntegerRegulator.errorCochain_eq,
  SHIGURE.IntegerRegulator.errorCochain_closed,
  SHIGURE.IntegerRegulator.errorCochain_real,
  SHIGURE.IntegerRegulator.recoverCochain_eq,
  SHIGURE.IntegerRegulator.residueCoordinates,
  SHIGURE.IntegerRegulator.residueCoordinates_spec,
  SHIGURE.IntegerRegulator.recoverCochain,
  SHIGURE.IntegerRegulator.recoverCochain_equivFun,
  SHIGURE.IntegerRegulator.recoverCochain_spec,
  SHIGURE.IntegerRegulator.class_zero_iff_real_and_prime_powers,
  SHIGURE.IntegerRegulator.class_zero_iff_real_of_modulus_one,
  SHIGURE.IntegerRegulator.primePart,
  SHIGURE.IntegerRegulator.Residues,
  SHIGURE.IntegerRegulator.crtLift,
  SHIGURE.IntegerRegulator.crtLift_cast,
  SHIGURE.IntegerRegulator.crtLift_spec,
  SHIGURE.IntegerRegulator.Example.column,
  SHIGURE.IntegerRegulator.Example.charpoly_gram_column,
  SHIGURE.IntegerRegulator.Example.modulus_column,
  SHIGURE.IntegerRegulator.Example.mem_range_column_iff,
  SHIGURE.IntegerRegulator.Example.column_range_saturated,
  SHIGURE.IntegerRegulator.Example.columnCoker,
  SHIGURE.IntegerRegulator.Example.columnCoker_mk,
  SHIGURE.IntegerRegulator.Example.columnCoker_free,
  SHIGURE.IntegerRegulator.Example.columnCoker_isTorsionFree,
  SHIGURE.IntegerRegulator.residual_closed,
  SHIGURE.IntegerRegulator.residual_in_range,
  SHIGURE.IntegerRegulator.correction_spec,
  SHIGURE.IntegerRegulator.reduce_solution,
  SHIGURE.IntegerRegulator.repair_iff_finite,
  SHIGURE.IntegerRegulator.repair_iff_prime_powers,
  SHIGURE.IntegerRegulator.repair_iff_of_one,
  SHIGURE.IntegerRegulator.crt_difference,
  SHIGURE.IntegerRegulator.primePart_iff,
  SHIGURE.IntegerRegulator.forall_primePart_one,
  SHIGURE.IntegerRegulator.representative,
  SHIGURE.IntegerRegulator.errorQuotient,
  SHIGURE.IntegerRegulator.errorQuotient_spec,
  SHIGURE.IntegerRegulator.recover,
  SHIGURE.IntegerRegulator.recover_eq,
  SHIGURE.IntegerRegulator.recover_spec,
  SHIGURE.IntegerRegulator.Example.two_mod_four,
  SHIGURE.IntegerRegulator.Example.one_mod_four,
  SHIGURE.IntegerRegulator.Example.two_lift,
  SHIGURE.IntegerRegulator.Example.one_lift
]

end SHIGURE.AxiomAudit.Part5Residues

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5Residues
