import Formal.SHIGURE.Part5.Arithmetic.SpectralMul
import Formal.SHIGURE.Part5.Arithmetic.SpectralSum
import Formal.SHIGURE.Part5.Arithmetic.SpectralPos

/-!
# 定理C.7　ラプラシアンの非零固有値積

## Implementation notes

微分の二乗零から二つの半正定値項の一方の積が零になる。特性多項式の積を使えば、調和空間の次元を先に決めることなく零根だけを取り除いて重複度を保てる。
-/

open Matrix Polynomial Module
open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.IntegerRegulator

variable {U V W : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

open SHIGURE.Diagnostic.Hodge

/-- 定理C.7 の第一式。隣接微分が複体条件を満たすとき、ラプラシアンの
非零固有値の積が二つの η の積に一致する。 -/
theorem spectrumProduct_laplacian (a : U →ₗ[ℝ] V) (b : V →ₗ[ℝ] W)
    (h : b.comp a = 0) :
    spectrumProduct (laplacian a b) = eta a * eta b := by
  let A := b.adjoint.comp b
  let B := a.comp a.adjoint
  have hz : A.comp B = 0 := by
    ext v
    change b.adjoint (b (a (a.adjoint v))) = 0
    rw [← LinearMap.comp_apply b a, h, LinearMap.zero_apply, map_zero]
  have e := congrArg primeFactorValue (charpoly_add_of_comp_eq_zero A B hz)
  rw [primeFactorValue_mul A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero,
    primeFactorValue_mul (pow_ne_zero _ X_ne_zero) (A+B).charpoly_monic.ne_zero,
    primeFactorValue_X_pow, one_mul, add_comm A B, mul_comm] at e
  rw [eta_eq, eta_eq, ← spectrumProduct_comp a a.adjoint]
  exact e.symm

/-- 定理C.7 で零写像に対応する η は空積。 -/
theorem eta_zero : eta (0 : U →ₗ[ℝ] V) = 1 := by
  rw [eta_eq, LinearMap.comp_zero, spectrumProduct_eq, LinearMap.charpoly_zero,
    primeFactorValue_X_pow]

end SHIGURE.IntegerRegulator
