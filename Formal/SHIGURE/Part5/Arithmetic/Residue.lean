import Formal.SHIGURE.Part5.Arithmetic.RepairSolution
import Mathlib.Data.ZMod.QuotientRing

/-!
# 定理C.5　有限個の素数冪と中国剰余定理による持ち上げ

## Implementation notes

補題C.4 の法と独立に任意の正の法を許す。素因数の有限集合で添字を取り、指数は素因数分解から得る。法が 1 の場合にも同じ逆同型を使う。
-/

open Matrix
noncomputable section
namespace SHIGURE.IntegerRegulator

variable {I : Type*} (g : ℕ)

/-- 定理C.5 の素数冪。各素因数について最大の指数を取る。 -/
abbrev primePart (p : g.primeFactors) : ℕ := (p : ℕ) ^ g.factorization p

/-- 定理C.5 の入力に用いる全ての合同ベクトル。 -/
abbrev Residues (I : Type*) := ∀ p : g.primeFactors, I → ZMod (primePart g p)

/-- 定理C.5 の座標ごとの整数代表。正の法の中国剰余同型を逆向きに使う。 -/
def crtLift (hg : g ≠ 0) (s : Residues g I) (i : I) : ℤ :=
  ZMod.cast ((ZMod.equivPi g hg).symm (fun p => s p i))

/-- 定理C.5 で全ての剰余を束ねた法 g の値を回収する。 -/
theorem crtLift_cast (hg : g ≠ 0) (s : Residues g I) (i : I) :
    (crtLift g hg s i : ZMod g) = (ZMod.equivPi g hg).symm (fun p => s p i) :=
  ZMod.intCast_zmod_cast _

/-- 定理C.5 の各素数冪で指定された元を回収する。 -/
theorem crtLift_spec (hg : g ≠ 0) (s : Residues g I) (p : g.primeFactors) (i : I) :
    (crtLift g hg s i : ZMod (primePart g p)) = s p i := by
  have h := map_intCast (ZMod.equivPi g hg) (crtLift g hg s i)
  rw [crtLift_cast, RingEquiv.apply_symm_apply] at h
  exact (congrFun h p).symm

end SHIGURE.IntegerRegulator
