import Formal.SHIGURE.Part5.Arithmetic.SpectralPos
import Formal.SHIGURE.Part5.Arithmetic.RepairSign

/-!
# 定理C.7　指定整数基底が正規直交のときの η

## Implementation notes

定理C.7 の標準内積の条件を、正規直交基底での微分の行列が整数行列の実係数拡張に
一致することとして使う。空間を座標空間に固定せず、随伴との合成だけを行列に移して
補題C.4 の gₙ と比較する。有限添字の等号判定は行列表示と特性多項式に用いる。
-/

open Matrix
namespace SHIGURE.IntegerRegulator

/-- 定理C.7 で実行列の転置との積から得る量。指定整数基底では補題C.4 の法に一致。 -/
theorem primeFactorValue_gram {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix J I ℤ) :
    primeFactorValue ((Aᵀ * A).map (Int.castRingHom ℝ)).charpoly = modulus A := by
  have h := transpose_mul_self_posSemidef A
  rw [modulus_eq_detPrime, primeFactorValue_eq, charpoly_constant _ h.1, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (detPrime_pos _ h)]

variable {U V I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [NormedAddCommGroup U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]

/-- 定理C.7 の標準内積での比較。指定整数基底の実係数拡張 e, f が正規直交で、
その間の微分 a が整数行列 A で表されるとき、η は補題C.4 の正整数 gₙ に等しい。 -/
theorem eta_eq_modulus (a : U →ₗ[ℝ] V) (e : OrthonormalBasis I ℝ U)
    (f : OrthonormalBasis J ℝ V) (A : Matrix J I ℤ)
    (ha : LinearMap.toMatrix e.toBasis f.toBasis a = A.map (Int.castRingHom ℝ)) :
    eta a = (modulus A : ℝ) := by
  rw [eta_toMatrix a e, modulus_eq_detPrime]
  congr 1
  rw [LinearMap.toMatrix_comp e.toBasis f.toBasis e.toBasis, LinearMap.toMatrix_adjoint e f,
    ha, conjTranspose_eq_transpose_of_trivial, Matrix.map_mul, Matrix.transpose_map]

end SHIGURE.IntegerRegulator
