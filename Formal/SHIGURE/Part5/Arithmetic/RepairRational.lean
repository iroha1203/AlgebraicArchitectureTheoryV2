import Formal.SHIGURE.Part5.Arithmetic.RepairIdentity
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Action.Units

/-!
# 補題C.4　有理修復と座標の既約分母

## Implementation notes

整数基底で計算した u の各成分を共通の正整数で割り、`Rat.den` によって
各座標の既約分母を読む。任意の有理解を存在証明から選ぶと、分母の整除性や
標準内積での最小性に必要な u との関係が得られない。
-/

open Matrix
noncomputable section
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  (A : Matrix J I ℤ) (z : J → ℤ)

/-- 補題C.4 の有理修復候補 u/g。有限整数行列 A と整数ベクトル z から構成する。 -/
def rationalRepair (i : I) : ℚ := (repair A z i : ℚ) / (modulus A : ℚ)

/-- 補題C.4 の `rationalRepair` を係数変更とスカラー倍で表す。
有限整数行列 A の修復を有理数上の行列積に渡すための補題。 -/
theorem rationalRepair_eq_inv_smul :
    rationalRepair A z = (modulus A : ℚ)⁻¹ • ((Int.castRingHom ℚ) ∘ repair A z) := by
  funext i
  rw [rationalRepair, div_eq_inv_mul]
  rfl

/-- 補題C.4 の既約分母の整除性。整数行列 A と z から得る各座標で、
約分前の分母を `modulus A` として `Rat.den_dvd` を適用する。 -/
theorem rationalRepair_den_dvd (i : I) : (rationalRepair A z i).den ∣ modulus A := by
  rw [rationalRepair, ← Int.cast_natCast, Rat.intCast_div_eq_divInt]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)

/-- 補題C.4 の有理修復の方程式と整数での修復恒等式との同値。
有限整数行列 A と z について、分母の非零性は `modulus_pos` から従う。 -/
theorem rationalRepair_spec_iff :
    A.map (Int.castRingHom ℚ) *ᵥ rationalRepair A z = (Int.castRingHom ℚ) ∘ z ↔
      A *ᵥ repair A z = (modulus A : ℤ) • z := by
  have hg : (modulus A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (modulus_pos A).ne'
  rw [rationalRepair_eq_inv_smul, Matrix.mulVec_smul, inv_smul_eq_iff₀ hg,
    funext_iff, funext_iff]
  apply forall_congr'
  intro j
  rw [← RingHom.map_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  change ((A *ᵥ repair A z) j : ℚ) = (modulus A : ℚ) * (z j : ℚ) ↔ _
  rw [← Int.cast_inj (α := ℚ), Int.cast_mul, Int.cast_natCast]

end SHIGURE.IntegerRegulator
