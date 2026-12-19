import Formal.SHIGURE.Part5.Arithmetic.Repair
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# 補題C.4 の空積と定理C.5 の整数修復

## Implementation notes

付録 C.5 の整数基底を有限な行・列の添字型で表す。行の等号判定は
特性多項式の計算に使い、古典論でも得られる。階数零の分岐を
修復の定義に追加すると、一般式が空積の規約を満たすか検証できない。
そこで零行列の特性多項式を直接割り、行または列が空の場合にも適用する。
恒等行列では同じ法 1 で任意の右辺が修復できることを確認する。
-/

open Matrix Polynomial
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- 補題C.4 の階数零の場合。有限整数零行列の終域の次元だけ零根を除く。 -/
theorem reduced_gram_zero : reduced (gram (0 : Matrix J I ℤ)) = 1 := by
  rw [gram_eq, Matrix.zero_mul, reduced_eq, Matrix.charpoly_zero]
  have h : ((X : ℤ[X]) ^ Fintype.card J).rootMultiplicity 0 = Fintype.card J := by
    simpa only [map_zero, sub_zero] using rootMultiplicity_X_sub_C_pow (0 : ℤ) (Fintype.card J)
  rw [h]
  simpa only [mul_one] using
    mul_divByMonic_cancel_left (1 : ℤ[X]) (monic_X.pow (Fintype.card J))

/-- 補題C.4 の空積の規約。零微分の整数基底の大きさは任意。 -/
theorem modulus_zero : modulus (0 : Matrix J I ℤ) = 1 := by
  rw [modulus_eq, constantTerm_eq, reduced_gram_zero, coeff_one_zero]
  rfl

/-- 補題C.4 の多項式 Q の API。有限整数零行列では p の定数項だけが残る。 -/
theorem correction_zero : correction (0 : Matrix J I ℤ) = 0 := by
  rw [correction_eq, reduced_gram_zero, divX_one, mul_zero]

/-- 補題C.4 の階数零で指定した u が、任意の整数右辺に対して一般式から得られる。 -/
theorem repair_zero (z : J → ℤ) : repair (0 : Matrix J I ℤ) z = 0 := by
  rw [repair_eq, repairMatrix_eq, correction_zero, map_zero, Matrix.mul_zero, Matrix.zero_mulVec]

omit [Fintype J] [DecidableEq J] in
/-- 定理C.5 で素数冪条件が空でも、零微分の像に入る整数右辺は零に限る。 -/
theorem zero_has_solution_iff (z : J → ℤ) :
    (∃ x, (0 : Matrix J I ℤ) *ᵥ x = z) ↔ z = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact hx.symm.trans (Matrix.zero_mulVec x)
  · rintro rfl
    exact ⟨0, Matrix.zero_mulVec _⟩

/-- 補題C.4 の終域の整数基底が空なら、任意の右辺に対し零が整数解になる。 -/
theorem repair_empty_rows [IsEmpty J] (A : Matrix J I ℤ) (z : J → ℤ) :
    modulus A = 1 ∧ repair A z = 0 ∧ A *ᵥ repair A z = z := by
  rw [Subsingleton.elim A 0]
  exact ⟨modulus_zero, repair_zero z, Subsingleton.elim _ _⟩

/-- 補題C.4 の始域の整数基底が空なら、定理C.5 の整数修復は零の右辺に限る。 -/
theorem repair_empty_cols [IsEmpty I] (A : Matrix J I ℤ) (z : J → ℤ) :
    modulus A = 1 ∧ repair A z = 0 ∧ ((∃ x, A *ᵥ x = z) ↔ z = 0) := by
  rw [Subsingleton.elim A 0]
  exact ⟨modulus_zero, repair_zero z, zero_has_solution_iff z⟩

/-- 補題C.4 の p の API。任意の有限整数基底の恒等行列では零根がない。 -/
theorem reduced_gram_one : reduced (gram (1 : Matrix J J ℤ)) = (1 : Matrix J J ℤ).charpoly := by
  rw [gram_eq, Matrix.transpose_one, Matrix.one_mul, reduced_eq, Matrix.charpoly_one]
  have h : ¬IsRoot ((X - 1 : ℤ[X]) ^ Fintype.card J) 0 := by simp [IsRoot.def]
  rw [rootMultiplicity_eq_zero h, pow_zero, divByMonic_one]

/-- 定理C.5 の素数冪条件が空になる例。任意の有限整数基底で恒等行列を使う。 -/
theorem modulus_one : modulus (1 : Matrix J J ℤ) = 1 := by
  rw [modulus_eq, constantTerm_eq, reduced_gram_one, Matrix.charpoly_one, coeff_zero_eq_eval_zero]
  simp [Int.natAbs_pow]

/-- 補題C.4 の修復の確認。有限整数基底の恒等行列では任意の右辺を復元する。 -/
theorem repair_one (z : J → ℤ) : repair (1 : Matrix J J ℤ) z = z := by
  have e : (1 : Matrix J J ℤ).charpoly.coeff 0 = constantTerm (1 : Matrix J J ℤ) := by
    rw [constantTerm_eq, reduced_gram_one]
  have h := congrArg (aeval (1 : Matrix J J ℤ)) (X_mul_divX_add (1 : Matrix J J ℤ).charpoly)
  rw [map_add, map_mul, aeval_X, Matrix.one_mul, aeval_C, e, Matrix.aeval_self_charpoly] at h
  rw [repair_eq, repairMatrix_eq, correction_eq, reduced_gram_one, gram_eq, Matrix.transpose_one,
    Matrix.one_mul, Matrix.one_mul, map_mul, aeval_C, eq_neg_of_add_eq_zero_left h,
    ← map_neg, ← map_mul, neg_mul_neg, Int.sign_mul_self_eq_natAbs,
    show (constantTerm (1 : Matrix J J ℤ)).natAbs = 1 from modulus_one,
    Nat.cast_one, map_one, Matrix.one_mulVec]

/-- 定理C.5 の法 1 の比較。整数基底が一元のとき、同じ右辺 1 は
恒等微分で修復できるが、零微分では修復できない。 -/
theorem modulus_one_solution_contrast :
    let A : Matrix (Fin 1) (Fin 1) ℤ := 1
    let B : Matrix (Fin 1) (Fin 1) ℤ := 0
    let z : Fin 1 → ℤ := fun _ => 1
    modulus A = 1 ∧ modulus B = 1 ∧ A *ᵥ repair A z = z ∧ ¬ ∃ x, B *ᵥ x = z := by
  refine ⟨modulus_one, modulus_zero, ?_, ?_⟩
  · rw [Matrix.one_mulVec, repair_one]
  · rw [zero_has_solution_iff]
    exact fun h => one_ne_zero (congrFun h 0)

end SHIGURE.IntegerRegulator
