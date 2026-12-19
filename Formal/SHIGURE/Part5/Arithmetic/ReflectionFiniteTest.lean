import Formal.SHIGURE.Part5.Arithmetic.ReflectionFinite
import Formal.SHIGURE.Part5.Arithmetic.ReflectionTest

/-!
# 定理16.29　有限基底での検査例

## Implementation notes

同じ有限自由整数複体の恒等比較と二倍比較に対し、構成した核基底そのもので検査の成否を示す。核の基底を明示的に選び直すと、指定の構成への接続を確認できない。
-/

open Matrix CategoryTheory
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator.Reflection
open SHIGURE.Diagnostic

open SHIGURE.IntegerRegulator.Example

/-- 定理16.29 の恒等比較では構成した核基底の全ての第一成分が整数微分像に入る。 -/
theorem identity_basis_test :
    let b := Pi.basisFun ℤ (Fin 1)
    ∀ l, (kernelBasis (𝟙 integral) 1 b b l).val.1 ∈
      LinearMap.range (integral.d 0 1).hom :=
  (reflects_iff_finite_range (𝟙 integral) 1 _ _).mp identity_reflects

/-- 定理16.29 の二倍比較では同じ基底構成により整数微分像に入らない第一成分が得られる。 -/
theorem twice_basis_test :
    let b := Pi.basisFun ℤ (Fin 1)
    ∃ l, (kernelBasis twiceMap 1 b b l).val.1 ∉
      LinearMap.range (integral.d 0 1).hom := by
  let b := Pi.basisFun ℤ (Fin 1)
  exact not_forall.mp ((reflects_iff_finite_range twiceMap 1 b b).not.mp twice_not_reflects)

/-- 定理16.29 の空基底の場合。核に空基底があれば検査に失敗する元はない。 -/
theorem empty_basis_test {C D : CochainComplex (ModuleCat.{0} ℤ) ℤ}
    (F : C ⟶ D) (n : ℤ) (e : PairBasis F n Empty) : Reflects F n :=
  (reflects_iff_basis F n e).mpr fun l => nomatch l

end SHIGURE.IntegerRegulator.Reflection
