import Formal.SHIGURE.Part5.Transport.MateFreeSquare
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.NormNum

/-!
# 例15.2a　次数零における係数変更

## Implementation notes

次数零への制限は代数射がスカラーを保つことから決まる。有理数の 1/2 が像に入らないことを考えるとき、逆射があれば二倍して 1 となる整数を取り出せる。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Beck.Free
variable {R S : Type u} [CommRing R] [CommRing S] (b : R →+* S)

/-- 例15.2a で比較が次数零に誘導する環射。 -/
theorem alpha_scalar (X : ModuleCat.{u} S) (r : R) :
    (alpha b).app X
      (algebraMap R (TensorAlgebra R ((ModuleCat.restrictScalars b).obj X)) r) =
    algebraMap S (TensorAlgebra S X) (b r) :=
  ((alpha b).app X).hom.commutes r

/-- 例15.2a の零加群を空集合上の関数として取る。 -/
abbrev zeroSpace : ModuleCat ℚ := ModuleCat.of ℚ (Fin 0 → ℚ)

/-- 例15.2a の整数から有理数への係数射。 -/
abbrev inclusion : ℤ →+* ℚ := Int.castRingHom ℚ

/-- 例15.2a の零加群では次数零の 1 が 1 に移る。 -/
theorem alpha_one :
    (alpha inclusion).app zeroSpace 1 = 1 := map_one ((alpha inclusion).app zeroSpace).hom

/-- 例15.2a の比較に逆射があれば有理数から整数への単位的環射を得る。 -/
private def backwards [IsIso ((alpha inclusion).app zeroSpace)] : ℚ →+* ℤ :=
  let M := (ModuleCat.restrictScalars inclusion).obj zeroSpace
  (TensorAlgebra.algebraMapInv (R := ℤ) (M := M)).toRingHom.comp
    ((inv ((alpha inclusion).app zeroSpace)).hom.toRingHom.comp
      (algebraMap ℚ (TensorAlgebra ℚ zeroSpace)))

/-- 例15.2a では 2 の可逆性の相違により元の圏で可逆ではない。 -/
theorem alpha_noniso : ¬ IsIso ((alpha inclusion).app zeroSpace) := by
  intro h
  have e := congrArg backwards (show (2 : ℚ) * (1/2) = 1 by norm_num)
  rw [map_mul, map_ofNat, map_one] at e
  omega

end SHIGURE.Transport.Beck.Free
