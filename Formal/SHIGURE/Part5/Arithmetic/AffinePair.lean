import Formal.SHIGURE.Part5.Arithmetic.AffineReflection
import Formal.SHIGURE.Part5.Arithmetic.ReflectionCriterion

/-!
# 例16.30　定理16.29 の整数核の基底

## Implementation notes

例16.30 の対 (1,−1) を符号まで指定するため、整数核から第一座標を読み出し、
その逆を構成して整数の標準基底を運ぶ。自由加群の抽象的な基底を選ぶだけでは、
指定した対での素数冪検査と直結しない。直積と部分加群の係数作用は
`block` と `PairBasis` の定義で使うものを優先する。
-/

noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine
open Module SHIGURE.IntegerRegulator.Reflection

attribute [local instance high] Prod.instModule Submodule.module

/-- 例16.30 の核の任意の対で第二座標は第一座標の負。
定理16.29 の核の等式に `integralComparison_two` と `d_oneCoord` を適用する。 -/
theorem pair_second (p : (block (integralComparison 1) 2).ker) :
    p.val.2 = oneCoord (2*1) (-((twoCoord 1).symm p.val.1)) := by
  have h := ((mem_ker_block (integralComparison 1) 2 p.val).mp p.property).2
  change ((integralComparison 1).f 2).hom p.val.1 =
    ((integral (2*1)).d 1 2).hom p.val.2 at h
  obtain ⟨m, hm⟩ := (twoCoord 1).surjective p.val.1
  obtain ⟨k, hk⟩ := (oneCoord (2*1)).surjective p.val.2
  rw [← hm, ← hk, integralComparison_two, d_oneCoord] at h
  have e := (twoCoord (2*1)).injective h
  rw [← hm, ← hk, AddEquiv.symm_apply_apply]
  exact congrArg (oneCoord (2*1)) (show k = -m by omega)

/-- 例16.30 の整数核を面の整数座標で表示する。
閉性は 3 セルの不在により、逆写像の第二座標は `pair_second` により決まる。 -/
private def pairCoord : (block (integralComparison 1) 2).ker ≃+ ℤ where
  toFun p := (twoCoord 1).symm p.val.1
  invFun m := ⟨(twoCoord 1 m, oneCoord (2*1) (-m)),
    (mem_ker_block (integralComparison 1) 2 _).mpr
      ⟨(three_trivial 1).elim _ _, integralComparison_two_eq_d 1 m⟩⟩
  left_inv p := Subtype.ext (Prod.ext ((twoCoord 1).apply_symm_apply _) (pair_second p).symm)
  right_inv m := (twoCoord 1).symm_apply_apply m
  map_add' p q := map_add (twoCoord 1).symm p.val.1 q.val.1

/-- 例16.30 の比較に対する定理16.29 の整数核基底。
`pairCoord` で整数の基底を運ぶので、生成性も独立性も整数上で成立する。 -/
def pairBasis : PairBasis (integralComparison 1) 2 (Fin 1) :=
  (Basis.singleton (Fin 1) ℤ).map pairCoord.symm.toIntLinearEquiv

/-- 例16.30 の `pairBasis` の唯一の元は本文で指定した対。
座標の一致は `reflectionPair_val` から得る。 -/
theorem pairBasis_apply (i : Fin 1) : pairBasis i = reflectionPair := by
  rw [pairBasis, Basis.map_apply, Basis.singleton_apply]
  exact Subtype.ext reflectionPair_val.symm

end SHIGURE.Ariadne.IntegerAffine
