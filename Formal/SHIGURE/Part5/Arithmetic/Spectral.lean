import Formal.SHIGURE.Part5.Arithmetic.RepairSpectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Formal.SHIGURE.Part5.Diagnostics.HodgeBase

/-!
# 定理C.7　内積空間の非零固有値の積

## Implementation notes

座標を固定せずに直交補への制限や写像の合成を扱うため、零根を除いた特性多項式から非零固有値の積の絶対値を定める。半正定値行列での計算は補題C.4 と一致する。
-/

open Matrix Polynomial Module
open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.IntegerRegulator

variable {U V W : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- 定理C.7 の特性多項式から取り出す量。零根を重複度の分だけ除いた定数項の絶対値。 -/
def primeFactorValue (p : ℝ[X]) : ℝ := |(p /ₘ X ^ p.rootMultiplicity 0).coeff 0|

/-- 定理C.7 の特性多項式を用いる計算式。 -/
theorem primeFactorValue_eq (p : ℝ[X]) :
    primeFactorValue p = |(p /ₘ X ^ p.rootMultiplicity 0).coeff 0| := rfl

/-- 定理C.7 の非零固有値の積の絶対値。半正定値のとき det' になる。 -/
def spectrumProduct (A : V →ₗ[ℝ] V) : ℝ := primeFactorValue A.charpoly

/-- 定理C.7 の非零固有値の積を特性多項式で計算する。 -/
theorem spectrumProduct_eq (A : V →ₗ[ℝ] V) :
    spectrumProduct A = primeFactorValue A.charpoly := rfl

/-- 定理C.7 の η。指定した内積の随伴と微分の合成を使う。 -/
def eta (a : U →ₗ[ℝ] V) := spectrumProduct (a.adjoint.comp a)

/-- 定理C.7 で η を与える作用素。 -/
theorem eta_eq (a : U →ₗ[ℝ] V) : eta a = spectrumProduct (a.adjoint.comp a) := rfl

/-- 定理C.7 の非零固有値の積と補題C.4 の比較。指定基底で行列が半正定値のとき。 -/
theorem spectrumProduct_toMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (A : V →ₗ[ℝ] V) (b : Basis I ℝ V) (h : (LinearMap.toMatrix b b A).PosSemidef) :
    spectrumProduct A = detPrime (LinearMap.toMatrix b b A) h.1 := by
  rw [spectrumProduct_eq, ← A.charpoly_toMatrix b, primeFactorValue_eq,
    charpoly_constant _ h.1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (detPrime_pos _ h)]

end SHIGURE.IntegerRegulator
