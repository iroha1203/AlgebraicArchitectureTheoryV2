import Formal.SHIGURE.Part5.Arithmetic.ResidueDifference
import Formal.SHIGURE.Part5.Arithmetic.ResidueCorrection
import Formal.SHIGURE.Part5.Arithmetic.ResiduePrimes

/-!
# 定理C.5　全ての合同解から整数解を復元する

## Implementation notes

補題C.4 の法に中国剰余定理を使って得た整数代表を a とする。代表そのものが解になるとは限らないので、誤差を法で割った y を repair に渡し、a に足して返す。
-/

open Matrix
noncomputable section
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix J I ℤ) (z : J → ℤ)
    (s : Residues (modulus A) I)

/-- 定理C.5 の整数代表。補題C.4 から法の正値性を得る。 -/
abbrev representative := crtLift (modulus A) (modulus_pos A).ne' s

/-- 定理C.5 の誤差を法で割った整数ベクトル。 -/
def errorQuotient (j : J) : ℤ :=
  (z j - (A *ᵥ representative A s) j) / (modulus A : ℤ)

/-- 定理C.5 の補正前の誤差は法の倍数。各素数冪で指定した合同解を使う。 -/
theorem errorQuotient_spec
    (hs : ∀ p, A.map (Int.castRingHom (ZMod (primePart (modulus A) p))) *ᵥ s p =
      fun j => (z j : ZMod (primePart (modulus A) p))) :
    z - A *ᵥ representative A s = (modulus A : ℤ) • errorQuotient A z s :=
  crt_difference A z (modulus A) (modulus_pos A).ne' s hs

/-- 定理C.5 の解復元。入力は各素数冪の合同解と右辺。 -/
def recover := representative A s + repair A (errorQuotient A z s)

/-- 定理C.5 の復元式を明記する。 -/
theorem recover_eq : recover A z s = representative A s + repair A (errorQuotient A z s) :=
  rfl

/-- 定理C.5 の復元した整数ベクトルは実際の解。実像条件は任意の標数零体で十分。 -/
theorem recover_spec {R : Type*} [Field R] [CharZero R]
    (h : ∃ x : I → R, A.map (Int.castRingHom R) *ᵥ x = fun j => (z j : R))
    (hs : ∀ p, A.map (Int.castRingHom (ZMod (primePart (modulus A) p))) *ᵥ s p =
      fun j => (z j : ZMod (primePart (modulus A) p))) :
    A *ᵥ recover A z s = z :=
  correction_spec A z _ _ (errorQuotient_spec A z s hs) h

end SHIGURE.IntegerRegulator
