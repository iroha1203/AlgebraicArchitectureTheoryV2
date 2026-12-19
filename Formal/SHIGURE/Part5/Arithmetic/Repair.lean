import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Inductions

/-!
# 補題C.4　整数修復の多項式と行列

## Implementation notes

直交基底の標準内積による転置で計算する。実固有値を求めず、零根の部分を除いた整数特性多項式の定数項を用いる。定数項の符号で正規化し、階数零のときも同じ式を使う。
-/

open Matrix Polynomial
noncomputable section
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (A : Matrix J I ℤ)

/-- 補題C.4 の終域での積 P。 -/
def gram := A * Aᵀ

/-- 補題C.4 の p。零根の重複度だけ X で割る。 -/
def reduced (P : Matrix J J ℤ) : ℤ[X] :=
  P.charpoly /ₘ X ^ P.charpoly.rootMultiplicity 0

/-- 補題C.4 の p の定数項。 -/
def constantTerm : ℤ := (reduced (gram A)).coeff 0

/-- 補題C.4 の正整数を整数特性多項式で表した値。 -/
def modulus : ℕ := (constantTerm A).natAbs

/-- 補題C.4 の整数多項式 Q。定数項の符号と逆の符号を取る。 -/
def correction : ℤ[X] := C (-(constantTerm A).sign) * (reduced (gram A)).divX

/-- 補題C.4 で整数元を復元する行列。 -/
def repairMatrix : Matrix I J ℤ := Aᵀ * aeval (gram A) (correction A)

/-- 補題C.4 の z に対する整数元 u。 -/
def repair (z : J → ℤ) := repairMatrix A *ᵥ z

omit [Fintype J] [DecidableEq J] in
/-- 補題C.4 の終域の積を転置で計算する。 -/
theorem gram_eq :
    gram A = A * Aᵀ := rfl

/-- 補題C.4 の零根を除いた因子をモニック除算で計算する。 -/
theorem reduced_eq (P : Matrix J J ℤ) :
    reduced P = P.charpoly /ₘ X ^ P.charpoly.rootMultiplicity 0 := rfl

/-- 補題C.4 の定数項を係数として読む。 -/
theorem constantTerm_eq :
    constantTerm A = (reduced (gram A)).coeff 0 := rfl

/-- 補題C.4 の修復の倍率を定数項から計算する。 -/
theorem modulus_eq :
    modulus A = (constantTerm A).natAbs := rfl

/-- 補題C.4 の修復多項式を定数項と商で計算する。 -/
theorem correction_eq :
    correction A = C (-(constantTerm A).sign) * (reduced (gram A)).divX := rfl

/-- 補題C.4 の修復行列を多項式の評価に結ぶ。 -/
theorem repairMatrix_eq :
    repairMatrix A = Aᵀ * aeval (gram A) (correction A) := rfl

/-- 補題C.4 の整数修復を行列の作用として計算する。 -/
theorem repair_eq (z : J → ℤ) :
    repair A z = repairMatrix A *ᵥ z := rfl

end SHIGURE.IntegerRegulator
