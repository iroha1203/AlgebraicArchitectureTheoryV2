import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Arithmetic.Reflection
import Formal.SHIGURE.Part5.Arithmetic.ReflectionBasis
import Formal.SHIGURE.Part5.Arithmetic.ReflectionCone
import Formal.SHIGURE.Part5.Arithmetic.ReflectionCriterion
import Formal.SHIGURE.Part5.Arithmetic.ReflectionFinite
import Formal.SHIGURE.Part5.Arithmetic.ReflectionFiniteTest
import Formal.SHIGURE.Part5.Arithmetic.ReflectionImage
import Formal.SHIGURE.Part5.Arithmetic.ReflectionMatrix
import Formal.SHIGURE.Part5.Arithmetic.ReflectionProjection
import Formal.SHIGURE.Part5.Arithmetic.ReflectionTest

/-! # 定理16.29 の整数核基底による有限検査の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5IntegerReflection

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.IntegerRegulator.Reflection.block,
  SHIGURE.IntegerRegulator.Reflection.block_apply,
  SHIGURE.IntegerRegulator.Reflection.mem_ker_block,
  SHIGURE.IntegerRegulator.Reflection.first,
  SHIGURE.IntegerRegulator.Reflection.first_val,
  SHIGURE.IntegerRegulator.Reflection.obstruction,
  SHIGURE.IntegerRegulator.Reflection.obstruction_apply,
  SHIGURE.IntegerRegulator.Reflection.Reflects,
  SHIGURE.IntegerRegulator.Reflection.kernelBasis,
  SHIGURE.IntegerRegulator.Reflection.finite_ker_block,
  SHIGURE.IntegerRegulator.Reflection.kernelBasis_sum_repr,
  SHIGURE.IntegerRegulator.Reflection.obstruction_sum_repr,
  SHIGURE.IntegerRegulator.Reflection.pair_iff_existsUnique,
  SHIGURE.IntegerRegulator.Reflection.integer_pair_iff_existsUnique,
  SHIGURE.IntegerRegulator.Reflection.coneEquiv,
  SHIGURE.IntegerRegulator.Reflection.coneEquiv_apply,
  SHIGURE.IntegerRegulator.Reflection.proj_coneEquiv,
  SHIGURE.IntegerRegulator.Reflection.PairBasis,
  SHIGURE.IntegerRegulator.Reflection.basis_iff_checks,
  SHIGURE.IntegerRegulator.Reflection.reflects_iff_checks,
  SHIGURE.IntegerRegulator.Reflection.reflects_iff_finite_checks,
  SHIGURE.IntegerRegulator.Reflection.reflects_iff_finite_range,
  SHIGURE.IntegerRegulator.Reflection.identity_basis_test,
  SHIGURE.IntegerRegulator.Reflection.twice_basis_test,
  SHIGURE.IntegerRegulator.Reflection.empty_basis_test,
  SHIGURE.IntegerRegulator.Reflection.range_obstruction,
  SHIGURE.IntegerRegulator.Reflection.reflects_iff_obstruction,
  SHIGURE.IntegerRegulator.Reflection.reflects_iff_basis,
  SHIGURE.IntegerRegulator.Reflection.toMatrix_block,
  SHIGURE.IntegerRegulator.Reflection.fromBlocks_mulVec,
  SHIGURE.IntegerRegulator.Reflection.mem_ker_block_iff_mulVec_eq_zero,
  SHIGURE.IntegerRegulator.Reflection.map_ker_block,
  SHIGURE.IntegerRegulator.Reflection.projection,
  SHIGURE.IntegerRegulator.Reflection.projection_range,
  SHIGURE.IntegerRegulator.Reflection.reflects_iff_projection,
  SHIGURE.IntegerRegulator.Reflection.identity_reflects,
  SHIGURE.IntegerRegulator.Reflection.twiceMap,
  SHIGURE.IntegerRegulator.Reflection.pair,
  SHIGURE.IntegerRegulator.Reflection.obstruction_ne,
  SHIGURE.IntegerRegulator.Reflection.twice_not_reflects
]

end SHIGURE.AxiomAudit.Part5IntegerReflection

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5IntegerReflection
