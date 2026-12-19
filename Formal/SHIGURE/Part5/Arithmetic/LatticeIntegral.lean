import Formal.SHIGURE.Part5.Arithmetic.LatticePositive

/-!
# 定理C.7　標準内積で測った部分格子の体積の二乗

## Implementation notes

正規直交な整数基底で部分格子の各基底ベクトルを列表示する。
周囲の格子と部分格子の階数が異なる場合も、長方形の整数行列 `A` から
正方行列 `Aᵀ * A` を作れば、その行列式で体積の二乗を計算できる。
-/

open Module Matrix
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
    (L : Submodule ℤ E) (b : Basis I ℤ L) (h : Orthonormal ℝ (fun i => (b i : E)))

include h in
/-- 定理C.7 の整数性の計算補題。本文の正規直交な整数基底を使うと、
格子内のベクトルの Gram 行列は整数座標の積から得られる。 -/
theorem gram_eq_map_transpose_mul {J : Type*} (v : J → L) :
    gram ℝ (fun j => (v j : E)) =
      ((b.toMatrix v)ᵀ * b.toMatrix v).map (fun z => (z : ℝ)) := by
  have hx (x : L) : (x : E) = ∑ i, (b.repr x i : ℝ) • (b i : E) := by
    simpa only [map_sum, map_smul, Int.cast_smul_eq_zsmul] using
      congrArg L.subtype (b.sum_repr x).symm
  ext i j
  rw [gram_apply, hx (v i), hx (v j), h.inner_sum]
  simp only [RCLike.conj_to_real, Matrix.map_apply, Matrix.mul_apply, transpose_apply,
    Basis.toMatrix_apply, Int.cast_sum, Int.cast_mul]

variable [FiniteDimensional ℝ E]

include h in
/-- 定理C.7 の標準内積の場合の整数性。本文の格子 `L` の指定整数基底が正規直交なら、
部分格子 `M` の体積の二乗は正の整数。有限次元性と `M` の離散性から整数基底と体積の正値性を得る。 -/
theorem exists_nat_volume_sq (M : Submodule ℤ E) [DiscreteTopology M] (hm : M ≤ L) :
    ∃ k : ℕ, 0 < k ∧ volume M ^ 2 = (k : ℝ) := by
  let c := finBasis ℤ M
  let v : Fin (finrank ℤ M) → L := fun j => ⟨c j, hm (c j).property⟩
  let A := b.toMatrix v
  have hp := (posDef_gram_of_linearIndependent (linearIndependent_basis M c)).det_pos
  have hd : volume M ^ 2 = ((Aᵀ * A).det : ℝ) := by
    rw [volume_eq, content_eq, Real.sq_sqrt hp.le, Int.cast_det]
    exact congrArg Matrix.det (gram_eq_map_transpose_mul L b h v)
  have hk : volume M ^ 2 = ((Aᵀ * A).det.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← hd, abs_of_nonneg (sq_nonneg _)]
  refine ⟨_, (Nat.cast_pos (α := ℝ)).mp ?_, hk⟩
  rw [← hk]
  exact pow_pos (volume_pos M) _

end SHIGURE.IntegerRegulator.Lattice
