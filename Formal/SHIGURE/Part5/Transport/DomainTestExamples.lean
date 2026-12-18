import Formal.SHIGURE.Part5.Transport.DomainTests
import Formal.SHIGURE.Part5.Transport.CoefficientExamples

/-!
# 定理14.2　同じ部分加群を与える二つの翻訳

## Implementation notes

例14.3 の核を名前で読む場合と、2 倍写像の核として係数変更後に
再計算する場合を分ける。式に課す条件が元の解集合だけでは決まらない。
-/

namespace SHIGURE.LinearDomain.Formula
open MinimalRing.IntegerExample

/-- 例14.3 の整数上の式。 -/
private noncomputable def test : Formula (ModuleCat.of ℤ ℤ) :=
  .equal (N := ModuleCat.of ℤ ℤ) twice 0

/-- 二元体への変更では、零部分加群の指定と2倍写像の核の再計算が異なる。 -/
theorem kernel_tests :
    test.solutions = (named (M := ModuleCat.of ℤ ℤ) (LinearMap.ker twice)).solutions ∧
      Compatible (ZMod 2) (named (M := ModuleCat.of ℤ ℤ) (LinearMap.ker twice)) ∧
      ¬ Compatible (ZMod 2) test := by
  refine ⟨?_, compatible_named _ _, ?_⟩
  · rw [test, solutions, sub_zero, solutions_named]
  · rw [test, Compatible, sub_zero]
    exact twice_kernel_change.2.2

end SHIGURE.LinearDomain.Formula
