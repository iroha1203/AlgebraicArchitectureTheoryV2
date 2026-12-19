import Formal.SHIGURE.AssertStandardAxioms
import Formal.SHIGURE.Part5.Arithmetic.AffineClass
import Formal.SHIGURE.Part5.Arithmetic.AffineDegree
import Formal.SHIGURE.Part5.Arithmetic.AffineDetection
import Formal.SHIGURE.Part5.Arithmetic.AffineMatrix
import Formal.SHIGURE.Part5.Arithmetic.AffinePair
import Formal.SHIGURE.Part5.Arithmetic.AffineReal
import Formal.SHIGURE.Part5.Arithmetic.AffineReflection
import Formal.SHIGURE.Part5.Arithmetic.AffineResidue

/-! # 例16.30 の整数障害と比較の失敗の公理監査 -/

namespace SHIGURE.AxiomAudit.Part5AffineDetection

/-- 監査名前空間内で検査する命題。 -/
theorem check_nonempty (p : Prop) : (p ∧ True) = p :=
  propext ⟨And.left, fun h => ⟨h, True.intro⟩⟩

#shigure_assert_standard_axioms_of [
  SHIGURE.Ariadne.IntegerAffine.mem_range_d_iff,
  SHIGURE.Ariadne.IntegerAffine.faceResidue,
  SHIGURE.Ariadne.IntegerAffine.faceResidue_surjective,
  SHIGURE.Ariadne.IntegerAffine.ker_classOf_eq_ker_faceResidue,
  SHIGURE.Ariadne.IntegerAffine.faceClassEquiv,
  SHIGURE.Ariadne.IntegerAffine.faceClassEquiv_classOf,
  SHIGURE.Ariadne.IntegerAffine.faceClassEquiv_exampleTarget,
  SHIGURE.Ariadne.IntegerAffine.exampleTarget_class_ne_zero,
  SHIGURE.Ariadne.IntegerAffine.integral,
  SHIGURE.Ariadne.IntegerAffine.oneCoord,
  SHIGURE.Ariadne.IntegerAffine.twoCoord,
  SHIGURE.Ariadne.IntegerAffine.d_oneCoord,
  SHIGURE.Ariadne.IntegerAffine.exampleTarget_val,
  SHIGURE.Ariadne.IntegerAffine.three_trivial,
  SHIGURE.Ariadne.IntegerAffine.geometry,
  SHIGURE.Ariadne.IntegerAffine.pairBasis_harmonic,
  SHIGURE.Ariadne.IntegerAffine.not_reflects_of_residue,
  SHIGURE.Ariadne.IntegerAffine.oneBasis,
  SHIGURE.Ariadne.IntegerAffine.twoBasis,
  SHIGURE.Ariadne.IntegerAffine.oneBasis_apply,
  SHIGURE.Ariadne.IntegerAffine.twoBasis_repr_twoCoord,
  SHIGURE.Ariadne.IntegerAffine.differential_eq_twice,
  SHIGURE.Ariadne.IntegerAffine.modulus_differential,
  SHIGURE.Ariadne.IntegerAffine.twoBasis_equivFun_exampleTarget,
  SHIGURE.Ariadne.IntegerAffine.pair_second,
  SHIGURE.Ariadne.IntegerAffine.pairBasis,
  SHIGURE.Ariadne.IntegerAffine.pairBasis_apply,
  SHIGURE.Ariadne.IntegerAffine.d_real_repair,
  SHIGURE.Ariadne.IntegerAffine.exampleTarget_mem_real_range,
  SHIGURE.Ariadne.IntegerAffine.integralComparison,
  SHIGURE.Ariadne.IntegerAffine.integralComparison_one,
  SHIGURE.Ariadne.IntegerAffine.integralComparison_two,
  SHIGURE.Ariadne.IntegerAffine.integralComparison_target,
  SHIGURE.Ariadne.IntegerAffine.integralComparison_two_eq_d,
  SHIGURE.Ariadne.IntegerAffine.homologyMap_integralComparison,
  SHIGURE.Ariadne.IntegerAffine.reflectionPair,
  SHIGURE.Ariadne.IntegerAffine.reflectionPair_val,
  SHIGURE.Ariadne.IntegerAffine.first_reflectionPair,
  SHIGURE.Ariadne.IntegerAffine.obstruction_reflectionPair_ne,
  SHIGURE.Ariadne.IntegerAffine.integralComparison_not_reflects,
  SHIGURE.Ariadne.IntegerAffine.harmonic_zero,
  SHIGURE.Ariadne.IntegerAffine.residue_ne_zero,
  SHIGURE.Ariadne.IntegerAffine.reflectionPair_detected
]

end SHIGURE.AxiomAudit.Part5AffineDetection

#shigure_assert_standard_axioms_only SHIGURE.AxiomAudit.Part5AffineDetection
