import Formal.SHIGURE.Part5.Arithmetic.ScopedRepair
import Formal.SHIGURE.Part5.Arithmetic.IntegerSolution

/-!
# 構成16.28　整数次数の許可複体での正負例

## Implementation notes

例16.30 の同じ操作と比較で修復方程式を検査する。二つの次数を別の短複体に移すと固定部分との関係が失われるので、第11章の実際の修復を使って同値の両方向を調べる。
-/

open CategoryTheory Module
universe u v w t i j m n s r
noncomputable section
namespace SHIGURE.Ariadne.Integral
open SHIGURE.Exhaustion


open SHIGURE.Ariadne.IntegerAffine

/-- 例16.30 における構成16.28 の整数コサイクル。 -/
abbrev exampleTarget (t : ℤ) :=
  target design (diagram t) Set.univ (fixed_frame _) (coherent t)

/-- 例16.30 の元の塔と比較先での整数微分像の正負例。 -/
theorem example_target_test :
    (¬ ∃ x, ((complex design (diagram 1) Set.univ).d 1 2).hom x = (exampleTarget 1).val) ∧
    (∃ x, ((complex design (diagram 2) Set.univ).d 1 2).hom x = (exampleTarget 2).val) :=
  ⟨fun h => repair_test.1 ((repair_iff design (diagram 1) Set.univ (fixed_frame _) (coherent 1)).mpr h),
    (repair_iff design (diagram 2) Set.univ (fixed_frame _) (coherent 2)).mp ⟨targetRepair⟩⟩

/-- 例16.30 の許可複体の解は実際の修復に戻る。比較先の方程式は example_target_test で可解。 -/
theorem example_target_recovered (x : (complex design (diagram 2) Set.univ).X 1)
    (hx : ((complex design (diagram 2) Set.univ).d 1 2).hom x = (exampleTarget 2).val) :
    (realize design (diagram 2) Set.univ (fixed_frame _) (coherent 2) x hx).op (loop .e) =
      (choice 2).base (loop .e) ≫ (choice 2).act
        ((edges design (diagram 2) Set.univ x).val (loop .e)) :=
  realize_op _ _ _ _ _ x hx _

end SHIGURE.Ariadne.Integral
