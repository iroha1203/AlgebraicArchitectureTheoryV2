import Formal.SHIGURE.Part5.Arithmetic.Reflection
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# 定理16.29　指定比較の行列と核の座標表示

## Implementation notes

定理16.29 の整数行列を得るには係数を ℤ に取る。座標表示には定義16.1 の可換環上で
関係する四項の有限基底だけを使う。列の添字の等号判定は `LinearMap.toMatrix` に必要で、
古典論理からも得られる。積基底の添字を直和のまま保つと、番号の付け替えを挟まずに
閉元と比較先の原始元をそれぞれの元の基底で読み取れる。
-/

open CategoryTheory Matrix
universe u v
noncomputable section
namespace SHIGURE.IntegerRegulator.Reflection

variable {R : Type v} [CommRing R] {C D : CochainComplex (ModuleCat.{u} R) ℤ}
    (F : C ⟶ D) (n : ℤ)
    {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J]
    (a : Module.Basis I R (C.X n)) (b : Module.Basis J R (D.X (n-1)))
    (c : Module.Basis K R (C.X (n+1))) (d : Module.Basis L R (D.X n))

/-- 定理16.29 の行列表示。指定比較と有限自由項の基底から左下の比較成分と
右下の負の微分を含む四つのブロックを計算する。 -/
theorem toMatrix_block :
    LinearMap.toMatrix (a.prod b) (c.prod d) (block F n) =
      Matrix.fromBlocks (LinearMap.toMatrix a c (C.d n (n+1)).hom) 0
        (LinearMap.toMatrix a d (F.f n).hom) (-LinearMap.toMatrix b d (D.d (n-1) n).hom) := by
  ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply, block_apply]

/-- 定理16.29 の `block` の計算補題。指定した四基底での行列の作用は
元の対への作用を積基底で読み取ったものに等しい。 -/
theorem fromBlocks_mulVec (x : C.X n × D.X (n-1)) :
    Matrix.fromBlocks (LinearMap.toMatrix a c (C.d n (n+1)).hom) 0
      (LinearMap.toMatrix a d (F.f n).hom) (-LinearMap.toMatrix b d (D.d (n-1) n).hom)
      *ᵥ (a.prod b).equivFun x = (c.prod d).equivFun (block F n x) := by
  rw [← toMatrix_block]
  exact LinearMap.toMatrix_mulVec_repr _ _ _ _

/-- 定理16.29 の核の元の判定。指定比較と有限基底を固定し、対の座標が
本文の行列を零にする条件を `mem_ker_block` に接続する。 -/
theorem mem_ker_block_iff_mulVec_eq_zero (x : C.X n × D.X (n-1)) :
    x ∈ (block F n).ker ↔
      Matrix.fromBlocks (LinearMap.toMatrix a c (C.d n (n+1)).hom) 0
        (LinearMap.toMatrix a d (F.f n).hom) (-LinearMap.toMatrix b d (D.d (n-1) n).hom)
        *ᵥ (a.prod b).equivFun x = 0 := by
  rw [LinearMap.mem_ker, fromBlocks_mulVec, map_eq_zero_iff _ (c.prod d).equivFun.injective]

/-- 定理16.29 の核基底に使う同定。四つの有限基底による座標変換で
対の核全体が指定比較の行列の核へ移るため、線形同値で基底を移せる。 -/
theorem map_ker_block :
    (block F n).ker.map (a.prod b).equivFun.toLinearMap =
      LinearMap.ker (Matrix.fromBlocks (LinearMap.toMatrix a c (C.d n (n+1)).hom) 0
        (LinearMap.toMatrix a d (F.f n).hom) (-LinearMap.toMatrix b d (D.d (n-1) n).hom)).mulVecLin := by
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  rw [Submodule.mem_comap, LinearEquiv.coe_coe, mem_ker_block_iff_mulVec_eq_zero F n a b c d,
    LinearEquiv.apply_symm_apply, LinearMap.mem_ker, Matrix.mulVecLin_apply]

end SHIGURE.IntegerRegulator.Reflection
