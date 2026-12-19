import Formal.SHIGURE.Part5.Arithmetic.SpectralStandard
import Formal.SHIGURE.Part5.Arithmetic.BasedTest

/-!
# 定理C.7　標準内積での積の検査

## Implementation notes

例16.30 の整数微分の一成分を使い、補題C.4 の法との接続を重複度込みの式で確認する。
-/

open Matrix Polynomial Module
open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.IntegerRegulator

open Example

/-- 例16.30 の算術部分で使う非零固有値積は 4。 -/
theorem primeFactorValue_twice :
    primeFactorValue ((twiceᵀ * twice).map (Int.castRingHom ℝ)).charpoly = 4 := by
  rw [primeFactorValue_gram, modulus_twice]
  norm_num

/-- 定理C.7 の零写像での空積を例16.30 と同じサイズで確認する。 -/
theorem primeFactorValue_empty :
    let A := (0 : Matrix (Fin 1) (Fin 1) ℤ)
    primeFactorValue ((Aᵀ * A).map (Int.castRingHom ℝ)).charpoly = 1 := by
  dsimp only
  rw [primeFactorValue_gram, modulus_zero, Nat.cast_one]

end SHIGURE.IntegerRegulator
