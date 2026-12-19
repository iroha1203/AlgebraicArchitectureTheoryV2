import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Arithmetic.PeriodBasis
import Formal.SHIGURE.Part5.Arithmetic.PeriodBound
import Formal.SHIGURE.Part5.Arithmetic.PeriodCases
import Formal.SHIGURE.Part5.Arithmetic.PeriodCircuit
import Formal.SHIGURE.Part5.Arithmetic.PeriodCircuitNorm
import Formal.SHIGURE.Part5.Arithmetic.PeriodFree
import Formal.SHIGURE.Part5.Arithmetic.PeriodHarmonic
import Formal.SHIGURE.Part5.Arithmetic.PeriodReal
import Formal.SHIGURE.Part5.Arithmetic.PeriodSeparate
import Formal.SHIGURE.Part5.Arithmetic.PeriodTest
import Formal.SHIGURE.Part5.Arithmetic.PeriodTriangleBound

/-! # 命題C.9 と例16.30 の整数周期下界の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5IntegerPeriod

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.IntegerRegulator.Period.exists_cycle_basis,
  SHIGURE.IntegerRegulator.Period.exists_basis_period,
  SHIGURE.IntegerRegulator.Period.maxNorm,
  SHIGURE.IntegerRegulator.Period.norm_le_maxNorm,
  SHIGURE.IntegerRegulator.Period.separation,
  SHIGURE.IntegerRegulator.Period.vanished,
  SHIGURE.IntegerRegulator.Period.maxNorm_pos,
  SHIGURE.IntegerRegulator.Period.harmonic_eq_bot,
  SHIGURE.IntegerRegulator.Period.cycle_eq_smul_circuit,
  SHIGURE.IntegerRegulator.Period.circuitBasis,
  SHIGURE.IntegerRegulator.Period.circuitBasis_apply,
  SHIGURE.IntegerRegulator.Period.form_eq_of_embed,
  SHIGURE.IntegerRegulator.Period.form_circuit,
  SHIGURE.IntegerRegulator.Period.norm_circuit,
  SHIGURE.IntegerRegulator.Period.FreePart,
  SHIGURE.IntegerRegulator.Period.freeClass,
  SHIGURE.IntegerRegulator.Period.onFree,
  SHIGURE.IntegerRegulator.Period.onFree_apply,
  SHIGURE.IntegerRegulator.Period.form_harmonic,
  SHIGURE.IntegerRegulator.Period.one_le_norm_mul,
  SHIGURE.IntegerRegulator.Period.realCycle,
  SHIGURE.IntegerRegulator.Period.realCycle_apply,
  SHIGURE.IntegerRegulator.Period.form,
  SHIGURE.IntegerRegulator.Period.form_apply,
  SHIGURE.IntegerRegulator.Period.exists_cycle,
  SHIGURE.IntegerRegulator.Period.circuit,
  SHIGURE.IntegerRegulator.Period.circuit_apply,
  SHIGURE.IntegerRegulator.Period.edge,
  SHIGURE.IntegerRegulator.Period.circuit_test,
  SHIGURE.IntegerRegulator.Period.maxNorm_circuit,
  SHIGURE.IntegerRegulator.Period.triangle_bound,
  SHIGURE.IntegerRegulator.Period.triangle_attained
]

end SHIGURE.AxiomAudit.Part5IntegerPeriod

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5IntegerPeriod
