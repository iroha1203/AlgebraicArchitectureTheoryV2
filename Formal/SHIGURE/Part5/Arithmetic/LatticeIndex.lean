import Formal.SHIGURE.Part5.Arithmetic.LatticeVolume
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# 補題C.6　整数基底の体積と部分格子の指数

## Implementation notes

部分格子の実線形包が周囲の空間より小さい場合にも使えるように、
周囲の空間の基底を選ばず Gram 行列の合同変換で体積の倍率を求める。
整数の変換行列は内積の計算時に実数へ移し、指数の計算には
Mathlib の `AddSubgroup.relIndex_eq_natAbs_det` を使う。
-/

open Module Matrix
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype I] [DecidableEq I]

/-- 補題C.6 の `content` 用の計算補題。本文の実内積空間の有限族を
実正方行列の各列で線形結合すると、体積は行列式の絶対値倍になる。 -/
theorem content_sum_smul (v : I → E) (A : Matrix I I ℝ) :
    content (fun j => ∑ i, A i j • v i) = |A.det| * content v := by
  have hg : gram ℝ (fun j => ∑ i, A i j • v i) = Aᵀ * (gram ℝ v * A) := by
    ext i j
    rw [gram_apply, sum_inner]
    simp only [gram_apply, inner_sum, real_inner_smul_left, real_inner_smul_right,
      Matrix.mul_apply, transpose_apply, Finset.mul_sum, mul_comm, mul_left_comm]
  rw [content_eq, content_eq, hg, det_mul, det_mul, det_transpose,
    mul_comm (gram ℝ v).det, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- 補題C.6 の有限指数公式に使う `content` の補題。包含は本文の部分格子の条件で、
同じ階数の二つの整数基底を共通の有限集合で添字付ける。 -/
theorem content_eq_relIndex_mul {M L : Submodule ℤ E} (h : M ≤ L)
    (b : Basis I ℤ M) (c : Basis I ℤ L) :
    content (fun i => (b i : E)) =
      (M.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) * content (fun i => (c i : E)) := by
  let v : I → L := fun j => ⟨b j, h (b j).property⟩
  have hi : M.toAddSubgroup.relIndex L.toAddSubgroup = (c.det v).natAbs :=
    AddSubgroup.relIndex_eq_natAbs_det M.toAddSubgroup L.toAddSubgroup h b c
  rw [hi, Nat.cast_natAbs, Int.cast_abs, Basis.det_apply, Int.cast_det,
    ← content_sum_smul]
  apply congrArg content
  funext j
  simp only [Matrix.map_apply, Basis.toMatrix_apply, Int.cast_smul_eq_zsmul]
  simpa only [map_sum, map_smul] using congrArg L.subtype (c.sum_repr (v j)).symm

end SHIGURE.IntegerRegulator.Lattice
