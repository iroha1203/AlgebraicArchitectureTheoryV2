import Formal.SHIGURE.Part5.Arithmetic.AffineDegree
import Formal.SHIGURE.Part5.Arithmetic.ReflectionImage

/-!
# 例16.30　二倍準同型が誘導する整数比較と零性反映の失敗

## Implementation notes

原始操作を運ぶ関手との対応を保つため、構成16.28 の複体で第11章の比較を
そのまま整数次数に延長する。各次数に二倍の行列を別途指定すると、
同じ準同型から両成分が生成されることを確認できない。
定理16.29 の核の第一座標に実際の修復方程式の右辺を取り、
比較先での原始元も対の第二座標に残す。
-/

open CategoryTheory HomologicalComplex
noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine
open SHIGURE.Exhaustion SHIGURE.Diagnostic SHIGURE.IntegerRegulator.Reflection
open SHIGURE.Ariadne.Integral

/-- 例16.30 の比較。固定平行移動量を一般の整数 t とし、原始操作の保存は
`preserves t` から得る。本文の比較は t = 1。 -/
abbrev integralComparison (t : ℤ) : integral t ⟶ integral (2*t) :=
  regrade.map (comparison t)

/-- 例16.30 の座標計算に用いる `regrade` の API。非負次数の一致 h と
元の比較の値 e を `nonnegative_natural` により整数次数へ移す。 -/
private theorem transfer_value {C D : CochainComplex Ab ℕ} (f : C ⟶ D)
    {a : ℕ} {b : ℤ} (h : (ComplexShape.embeddingUpIntGE 0).f a = b)
    {x : C.X a} {y : D.X a} (e : f.f a x = y) :
    ((regrade.map f).f b).hom ((nonnegative C h).toLinearEquiv.symm x) =
      (nonnegative D h).toLinearEquiv.symm y := by
  apply (nonnegative D h).toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  refine (ConcreteCategory.congr_hom (nonnegative_natural f h) _).trans ?_
  change f.f a ((nonnegative C h).toLinearEquiv ((nonnegative C h).toLinearEquiv.symm x)) = y
  rw [LinearEquiv.apply_symm_apply, e]

/-- 例16.30 の一次比較。任意の固定量 t、補正量 m での値は `comparison_one` による。 -/
theorem integralComparison_one (t m : ℤ) :
    ((integralComparison t).f 1).hom (oneCoord t m) = oneCoord (2*t) (2*m) :=
  transfer_value (comparison t) (a := 1) (b := 1) rfl (comparison_one t m)

/-- 例16.30 の二次比較。任意の固定量 t、面座標 m での値は `comparison_two` による。 -/
theorem integralComparison_two (t m : ℤ) :
    ((integralComparison t).f 2).hom (twoCoord t m) = twoCoord (2*t) (2*m) :=
  transfer_value (comparison t) (a := 2) (b := 2) rfl (comparison_two t m)

/-- 例16.30 の比較は任意の固定量 t に対し修復方程式の右辺を運ぶ。
両辺の欠陥の値は `exampleTarget_val` で原始操作から計算する。 -/
theorem integralComparison_target (t : ℤ) :
    mapCocycle (integralComparison t) 2 (exampleTarget t) = exampleTarget (2*t) := by
  apply Subtype.ext
  rw [mapCocycle_val, exampleTarget_val, exampleTarget_val]
  exact integralComparison_two t t

/-- 例16.30 の任意の面座標 m の像には比較先で原始元 −m がある。
一次微分の符号は `d_oneCoord` から得る。 -/
theorem integralComparison_two_eq_d (t m : ℤ) :
    ((integralComparison t).f 2).hom (twoCoord t m) =
      ((integral (2*t)).d 1 2).hom (oneCoord (2*t) (-m)) := by
  rw [integralComparison_two, d_oneCoord, neg_mul_neg]

/-- 例16.30 の比較は二次コホモロジー上で零。任意の固定量 t に対し、
閉元の代表は `classOf_surjective` から取り、その面座標を使う。 -/
theorem homologyMap_integralComparison (t : ℤ) :
    homologyMap (integralComparison t) 2 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := classOf_surjective (integral t) 2 x
  change homologyMap (integralComparison t) 2 (classOf (integral t) 2 z) = 0
  rw [homologyMap_classOf, classOf_eq_zero_iff, mapCocycle_val]
  obtain ⟨m, hm⟩ := (twoCoord t).surjective z.val
  rw [← hm]
  exact ⟨oneCoord (2*t) (-m), (integralComparison_two_eq_d t m).symm⟩

-- 整数加群の積に、一般の係数環で定義した block と同じ成分ごとの作用を使う。
attribute [local instance high] Prod.instModule in
/-- 例16.30 の定理16.29 に対する整数核の元。閉性は `exampleTarget`、
比較先の原始元は `integralComparison_two_eq_d` から得る。 -/
def reflectionPair : (block (integralComparison 1) 2).ker := by
  refine ⟨((exampleTarget 1).val, oneCoord (2*1) (-1)),
    (mem_ker_block _ _ _).mpr ⟨(exampleTarget 1).property, ?_⟩⟩
  change ((integralComparison 1).f 2).hom (exampleTarget 1).val =
    ((integral (2*1)).d 1 2).hom (oneCoord (2*1) (-1))
  rw [exampleTarget_val, integralComparison_two_eq_d]

/-- 例16.30 の核の対の整数座標。第一座標の値は `exampleTarget_val` による。 -/
theorem reflectionPair_val :
    reflectionPair.val = (twoCoord 1 1, oneCoord (2*1) (-1)) :=
  Prod.ext (exampleTarget_val 1) rfl

/-- 例16.30 の有限検査に渡す閉元は元の修復方程式の右辺そのもの。 -/
theorem first_reflectionPair :
    first (integralComparison 1) 2 reflectionPair = exampleTarget 1 := rfl

/-- 例16.30 の対が定理16.29 で与える非零類。整数修復の不存在は
`example_target_test` により原始操作について解消済み。 -/
theorem obstruction_reflectionPair_ne :
    obstruction (integralComparison 1) 2 reflectionPair ≠ 0 := by
  rw [obstruction_apply, first_reflectionPair, Ne, classOf_eq_zero_iff]
  exact example_target_test.1

/-- 例16.30 の元の比較で定理16.29 の条件1が破れる。witnessは `reflectionPair`。 -/
theorem integralComparison_not_reflects : ¬ Reflects (integralComparison 1) 2 := by
  intro h
  exact obstruction_reflectionPair_ne
    (DFunLike.congr_fun ((reflects_iff_obstruction _ _).mp h) reflectionPair)

end SHIGURE.Ariadne.IntegerAffine
