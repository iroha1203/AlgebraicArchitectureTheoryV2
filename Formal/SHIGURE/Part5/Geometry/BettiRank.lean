import Formal.SHIGURE.Part5.Geometry.BettiBlock

/-!
# 補題D.4　ブロック対角行列の階数

## Implementation notes

三項の自由加群は互いに異なる階数を取りうる。自己準同型に対する
`LinearMap.toMatrix_prodMap` は正方行列を扱うため、ここでは和型上の関数を
二つの関数に分ける線形同値を使い、長方形の行列について像を直積に移す。
-/

namespace SHIGURE.Diagnostic.Betti

variable {K : Type*} [Field K]

/-- 補題D.4 の `rank_block` で使う像の直積の次元。有限次元性は三項の有限階数に由来する。 -/
private theorem finrank_prod_submodule {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
    (p : Submodule K V) (q : Submodule K W) :
    Module.finrank K (p.prod q) = Module.finrank K p + Module.finrank K q := by
  have hi : Function.Injective (p.subtype.prodMap q.subtype) :=
    p.injective_subtype.prodMap q.injective_subtype
  have hr : LinearMap.range (p.subtype.prodMap q.subtype) = p.prod q := by
    rw [LinearMap.range_prodMap, Submodule.range_subtype, Submodule.range_subtype]
  rw [← hr, LinearMap.finrank_range_of_inj hi, Module.finrank_prod]

/-- 補題D.4 の `block` の階数公式。体 `K` は点の剰余体、有限添字は局所自由な三項の
基底、`A` と `B` は特殊化した微分に対応する。階数の加法性には合成零を要しない。 -/
theorem rank_block {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    (A : Matrix J I K) (B : Matrix L J K) : (block A B).rank = A.rank + B.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow I J K K
  let f := LinearEquiv.sumArrowLequivProdArrow J L K K
  have h : f.toLinearMap.comp (block A B).mulVecLin =
      (A.mulVecLin.prodMap B.mulVecLin).comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, block, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    rfl
  rw [Matrix.rank, ← f.finrank_map_eq, ← LinearMap.range_comp, h,
    LinearMap.range_comp_of_range_eq_top _ e.range, LinearMap.range_prodMap,
    finrank_prod_submodule]
  rfl

end SHIGURE.Diagnostic.Betti
