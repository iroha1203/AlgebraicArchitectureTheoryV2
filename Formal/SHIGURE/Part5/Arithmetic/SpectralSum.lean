import Formal.SHIGURE.Part5.Arithmetic.Spectral

/-!
# 付録 C.6 定理C.7　ラプラシアンの二項の特性多項式

## Implementation notes

Hodge 直交分解の各成分に基底を選ばず、二項の合成が零になることから特性行列の積を計算する。
行列式を取ると余分な零根が `X ^ finrank ℝ V` にまとまり、`primeFactorValue` で除去できる。
-/

open Matrix Polynomial Module

namespace SHIGURE.IntegerRegulator

/-- 付録 C.6 定理C.7 の特性多項式の計算を支える行列補題。
有限次元の実線形写像の合成が零であることを同一基底で表した仮定を使う。 -/
private theorem charmatrix_mul_of_mul_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℝ) (h : A * B = 0) :
    A.charmatrix * B.charmatrix = (X : ℝ[X]) • (A + B).charmatrix := by
  simp only [charmatrix, scalar_apply, map_add]
  rw [mul_sub, ← Matrix.smul_eq_mul_diagonal, sub_mul, ← map_mul, h, map_zero, sub_zero,
    ← Matrix.smul_eq_diagonal_mul, ← smul_sub, sub_add_eq_sub_sub]

/-- 付録 C.6 定理C.7 の `spectrumProduct` の積公式に用いる補題。
実有限次元性は各次数の有限自由群の実係数化に由来し、ラプラシアンの二項の合成は
連続する微分の合成が零であることと随伴の合成則から消える。 -/
theorem charpoly_add_of_comp_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (A B : V →ₗ[ℝ] V) (h : A.comp B = 0) :
    A.charpoly * B.charpoly = X ^ Module.finrank ℝ V * (A + B).charpoly := by
  let b := Module.finBasis ℝ V
  have hm : LinearMap.toMatrix b b A * LinearMap.toMatrix b b B = 0 := by
    rw [← LinearMap.toMatrix_comp, h, map_zero]
  rw [← A.charpoly_toMatrix b, ← B.charpoly_toMatrix b, ← (A + B).charpoly_toMatrix b,
    map_add, Matrix.charpoly, Matrix.charpoly, Matrix.charpoly, ← Matrix.det_mul,
    charmatrix_mul_of_mul_eq_zero _ _ hm, Matrix.det_smul, Fintype.card_fin]

end SHIGURE.IntegerRegulator
