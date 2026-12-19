import Formal.SHIGURE.Part5.Arithmetic.ResidueCriterion

/-!
# 定理C.5　法が 2 で余核が自由な列行列

## Implementation notes

補題C.4 の `modulus` を同じ行列の整数特性多項式から計算する。
余核の階数だけではねじれの有無が分からないため、整数上の座標差を使い、
余核の各元を整数に送る同型を第一同型定理で構成する。
-/

open Matrix Polynomial
noncomputable section
namespace SHIGURE.IntegerRegulator.Example

/-- 定理C.5 末尾の例で指定された整数列行列。 -/
def column : Matrix (Fin 2) (Fin 1) ℤ := fun _ _ => 1

/-- 定理C.5 の列行列の計算補題。補題C.4 の積の特性多項式を整数上で分解する。 -/
theorem charpoly_gram_column : (gram column).charpoly = (X - C 2) * X := by
  rw [Matrix.charpoly_fin_two]
  norm_num [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, gram_eq,
    Matrix.mul_apply, column, sub_mul, sq]

/-- 定理C.5 末尾の例の法。指定された行列の特性多項式から単根 0 を除く。 -/
theorem modulus_column : modulus column = 2 := by
  have h : ¬ IsRoot (X - C 2 : ℤ[X]) 0 := by norm_num [IsRoot.def]
  have hm : ((X - C 2 : ℤ[X]) * X).rootMultiplicity 0 = 1 := by
    simpa only [map_zero, sub_zero, pow_one, rootMultiplicity_eq_zero h, zero_add] using
      rootMultiplicity_mul_X_sub_C_pow (a := 0) (n := 1) (monic_X_sub_C (2 : ℤ)).ne_zero
  rw [modulus_eq, constantTerm_eq, reduced_eq, charpoly_gram_column, hm, pow_one,
    mul_comm, mul_divByMonic_cancel_left _ monic_X]
  norm_num

/-- 定理C.5 の `column` の像判定。任意の整数ベクトルに対し共通の座標が原像を与える。 -/
theorem mem_range_column_iff (z : Fin 2 → ℤ) :
    z ∈ LinearMap.range column.mulVecLin ↔ z 0 = z 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro hz
    refine ⟨fun _ => z 0, ?_⟩
    apply funext
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, column,
      Fintype.sum_unique, one_mul]
    exact Fin.forall_fin_two.mpr ⟨rfl, hz⟩

/-- 定理C.5 末尾の例の像の飽和性。飽和性の定義に従って任意の非零整数倍を調べる。 -/
theorem column_range_saturated {n : ℤ} (hn : n ≠ 0) {z : Fin 2 → ℤ}
    (hz : n • z ∈ LinearMap.range column.mulVecLin) :
    z ∈ LinearMap.range column.mulVecLin := by
  rw [mem_range_column_iff] at hz ⊢
  exact mul_left_cancel₀ hn hz

/-- 定理C.5 末尾の例の余核の同型。指定された列の像が座標差の核に一致することを使う。 -/
def columnCoker : ((Fin 2 → ℤ) ⧸ LinearMap.range column.mulVecLin) ≃ₗ[ℤ] ℤ := by
  let π (i : Fin 2) : (Fin 2 → ℤ) →ₗ[ℤ] ℤ := LinearMap.proj i
  let f := π 0 - π 1
  have hk : LinearMap.range column.mulVecLin = LinearMap.ker f := by
    ext z
    rw [mem_range_column_iff, LinearMap.mem_ker]
    exact sub_eq_zero.symm
  have hf : Function.Surjective f := by
    intro n
    exact ⟨![n, 0], sub_zero n⟩
  exact (Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hf)

/-- 定理C.5 の `columnCoker` の評価補題。任意の整数代表の第 1 座標から第 2 座標を引く。 -/
theorem columnCoker_mk (z : Fin 2 → ℤ) :
    columnCoker (Submodule.Quotient.mk z) = z 0 - z 1 := rfl

/-- 定理C.5 末尾の例の余核の自由性。整数環の標準基底を `columnCoker` で移す。 -/
theorem columnCoker_free :
    Module.Free ℤ ((Fin 2 → ℤ) ⧸ LinearMap.range column.mulVecLin) :=
  Module.Free.of_equiv columnCoker.symm

/-- 定理C.5 末尾の例の余核の無ねじれ性。整数環の無ねじれ性を `columnCoker` で移す。 -/
theorem columnCoker_isTorsionFree :
    Module.IsTorsionFree ℤ ((Fin 2 → ℤ) ⧸ LinearMap.range column.mulVecLin) :=
  Function.Injective.moduleIsTorsionFree columnCoker columnCoker.injective (map_smul columnCoker)

end SHIGURE.IntegerRegulator.Example
