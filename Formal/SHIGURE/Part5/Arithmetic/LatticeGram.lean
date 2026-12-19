import Formal.SHIGURE.Part5.Arithmetic.LatticeVolume
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# 補題C.6　直交射影による Gram 行列式の分解

## Implementation notes

本文のブロック三角分解を Gram 行列上で行う。延長した列から先頭の族の実線形結合を
引く列変形は行列式を保つ。変形後の右上は零、右下は直交射影像の Gram 行列となる。
正規直交基底を別に選ばず、先頭の族が実線形包を生成することだけを使うため、
従属な族と空の族にも同じ計算が使える。
-/

open Matrix Submodule
open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (W : Submodule ℝ E) (u : I → E) (v : J → E)

/-- 補題C.6 の基底体積の計算に用いる列変形。先頭の族が W に属することと
負の射影の係数表示は、本文の W が先頭の族の実線形包であることから得る。 -/
private theorem gram_mul_shear (hu : ∀ i, u i ∈ W) (A : Matrix I J ℝ)
    (hA : ∀ j, ∑ i, A i j • u i = -W.starProjection (v j)) :
    gram ℝ (Sum.elim u v) * fromBlocks 1 A 0 1 =
      fromBlocks (gram ℝ u) 0 (of fun j i => ⟪v j, u i⟫_ℝ)
        (gram ℝ fun j => Wᗮ.orthogonalProjection (v j)) := by
  have col (i : I ⊕ J) (j : J) :
      (gram ℝ (Sum.elim u v) * fromBlocks 1 A 0 1 :
        Matrix (I ⊕ J) (I ⊕ J) ℝ) i (.inr j) =
        ⟪Sum.elim u v i, Wᗮ.starProjection (v j)⟫_ℝ := by
    rw [mul_apply, Fintype.sum_sum_type, starProjection_orthogonal_val, sub_eq_add_neg,
      add_comm (v j), ← hA, inner_add_right, inner_sum]
    simp only [fromBlocks_apply₁₂, fromBlocks_apply₂₂, gram_apply, Sum.elim_inl,
      Sum.elim_inr, one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, real_inner_smul_right]
    simp only [mul_comm]
  ext i j
  cases j with
  | inl j => cases i <;> simp [mul_apply, Fintype.sum_sum_type, one_apply]
  | inr j =>
    rw [col]
    cases i with
    | inl i => exact (W.mem_orthogonal _).mp (Wᗮ.orthogonalProjection (v j)).property _ (hu i)
    | inr i => exact (inner_orthogonalProjection_eq_of_mem_right
        (Wᗮ.orthogonalProjection (v j)) (v i)).symm

/-- 補題C.6 の積公式のための Gram 行列式の分解。本文の部分格子の整数基底 u は
定義により W を実係数で生成する。延長部分 v には独立性を要しない。 -/
theorem det_gram_sum_elim (h : span ℝ (Set.range u) = W) :
    (gram ℝ (Sum.elim u v)).det = (gram ℝ u).det *
      (gram ℝ fun j => Wᗮ.orthogonalProjection (v j)).det := by
  have hu (i : I) : u i ∈ W := h ▸ subset_span (Set.mem_range_self i)
  have hcoeff (j : J) : ∃ c : I → ℝ, ∑ i, c i • u i = -W.starProjection (v j) := by
    rw [← mem_span_range_iff_exists_fun, h]
    exact W.neg_mem (W.orthogonalProjection (v j)).property
  choose c hc using hcoeff
  have e := congrArg det (gram_mul_shear W u v hu (of fun i j => c j i) hc)
  rwa [det_mul, det_fromBlocks_zero₂₁, det_one, det_one, one_mul, mul_one,
    det_fromBlocks_zero₁₂] at e

/-- 補題C.6 の基底体積の積公式。本文の有限次元実内積空間と W の実線形包表示から、
射影像を直交補の内積で測った体積が因子として現れる。 -/
theorem content_sum_elim (h : span ℝ (Set.range u) = W) :
    content (Sum.elim u v) = content u *
      content (fun j => Wᗮ.orthogonalProjection (v j)) := by
  rw [content_eq, content_eq, content_eq, det_gram_sum_elim W u v h,
    Real.sqrt_mul (posSemidef_gram ℝ u).det_nonneg]

end SHIGURE.IntegerRegulator.Lattice
