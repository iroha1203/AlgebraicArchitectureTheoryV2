import Formal.SHIGURE.Part5.Arithmetic.PrimitiveNative
import Formal.SHIGURE.Part5.Arithmetic.AffineDetection

/-!
# 定理16.29　例16.30 の指定比較での検証

## Implementation notes

辺写像から生成した比較と二倍関手から得た比較を同定し、同じ有限検査の反例を適用する。同じ塔で恒等比較についても全閉元の条件を確認する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Ariadne.Integral
open IntegerAffine TowerMap SHIGURE.IntegerRegulator.Reflection

/-- 例16.30 の二倍写像を定理16.29 に渡す。 -/
abbrev generatedDouble : integral 1 ⟶ integral (2*1) :=
  inducedMap (phi triple (choice 1) (choice (2*1)))
  (base_edge (preserves 1).base) design Set.univ (diagram 1) (diagram (2*1))

/-- 例16.30 の二倍比較は、定理16.29 の輸送からの生成により得られる。 -/
theorem induced_double : generatedDouble = integralComparison 1 :=
  inducedMap_eq design Set.univ (preserves 1)

/-- 定理16.29 の原始操作比較での正負例。恒等射は反映し、二倍比較は法4で失敗する。 -/
theorem induced_reflection_test :
    Reflects (𝟙 (integral 1)) 2 ∧ ¬ Reflects generatedDouble 2 := by
  rw [induced_double]
  refine ⟨fun z h => ?_, not_reflects_of_residue⟩
  rwa [HomologicalComplex.homologyMap_id, ModuleCat.hom_id, LinearMap.id_apply] at h

end SHIGURE.Ariadne.Integral
