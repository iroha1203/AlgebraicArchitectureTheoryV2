import Formal.SHIGURE.Part5.Arithmetic.RepairPolynomial
import Formal.SHIGURE.Part5.Arithmetic.RepairAnnihilate
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# 補題C.4　整数特性多項式の因数分解と有理階数

## Implementation notes

本文の階数 r は有理数体で測るので、零根の重複度だけを整数から有理数に移す。
対称行列 P では P とその二乗の核が一致し、零固有値の広義固有空間は核になる。
この方法で有理数体上の固有基底の存在を仮定せずに重複度を計算できる。
-/

open Matrix Polynomial
namespace SHIGURE.IntegerRegulator

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- 補題C.4 の p の最高次係数の確認。有限正方整数行列の特性多項式と
零根の因子がともにモニックであることを使う。 -/
theorem reduced_monic (P : Matrix J J ℤ) : (reduced P).Monic := by
  apply Monic.of_mul_monic_right (monic_X.pow (P.charpoly.rootMultiplicity 0))
  rw [reduced_mul_X_pow]
  exact P.charpoly_monic

omit [DecidableEq J] in
/-- 補題C.4 の零根の重複度を計算する補題。有理対称行列の仮定は
標準内積の転置を使った積 P の有理数への係数変更から得られる。 -/
private theorem maxGenEigenspace_zero_eq_ker (P : Matrix J J ℚ) (hP : Pᵀ = P) :
    Module.End.maxGenEigenspace P.mulVecLin 0 = LinearMap.ker P.mulVecLin := by
  have h : LinearMap.ker (P.mulVecLin ^ 1) = LinearMap.ker (P.mulVecLin ^ 2) := by
    rw [pow_one, pow_two, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul]
    simpa only [hP] using (Matrix.ker_mulVecLin_transpose_mul_self P).symm
  ext x
  rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
  constructor
  · rintro ⟨k, hx⟩
    have he := Module.End.ker_pow_constant h k
    rw [pow_one] at he
    rw [he, LinearMap.mem_ker, pow_add, Module.End.mul_apply, hx, map_zero]
  · intro hx
    exact ⟨1, by rw [pow_one]; exact hx⟩

variable (A : Matrix J I ℤ)

/-- 補題C.4 の積 P の零根の重複度と r の和は終域の基底数 b。
有限整数行列 A の有理数上の階数と、P の広義固有空間の次元を使う。 -/
theorem rank_add_rootMultiplicity_gram :
    (A.map (Int.castRingHom ℚ)).rank + (gram A).charpoly.rootMultiplicity 0 = Fintype.card J := by
  let P := (gram A).map (Int.castRingHom ℚ)
  have hP : Pᵀ = P := by
    dsimp only [P]
    rw [← Matrix.transpose_map, gram_eq, transpose_mul, transpose_transpose]
  have hr : P.rank = (A.map (Int.castRingHom ℚ)).rank := by
    dsimp only [P]
    rw [gram_eq, Matrix.map_mul, Matrix.transpose_map, Matrix.rank_self_mul_transpose]
  have hm : (gram A).charpoly.rootMultiplicity 0 = P.mulVecLin.charpoly.rootMultiplicity 0 := by
    dsimp only [P]
    rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_map,
      eq_rootMultiplicity_map (Int.castRingHom ℚ).injective_int, map_zero]
  rw [← hr, hm, ← LinearMap.finrank_maxGenEigenspace_eq, maxGenEigenspace_zero_eq_ker P hP]
  exact P.mulVecLin.finrank_range_add_finrank_ker.trans (Module.finrank_pi ℚ)

/-- 補題C.4 の整数多項式 p の次数は r。有限整数行列 A の有理数上の
階数を用い、零行列や空の基底も許す。 -/
theorem natDegree_reduced_gram :
    (reduced (gram A)).natDegree = (A.map (Int.castRingHom ℚ)).rank := by
  rw [reduced_eq, natDegree_divByMonic _ (monic_X.pow _), natDegree_X_pow,
    Matrix.charpoly_natDegree_eq_dim, ← rank_add_rootMultiplicity_gram A, Nat.add_sub_cancel]

/-- 補題C.4 の整数特性多項式の因数分解。有限整数行列 A の行数 b と
有理階数 r から、除去した X の指数を b − r と同定する。 -/
theorem charpoly_gram :
    (gram A).charpoly =
      X ^ (Fintype.card J - (A.map (Int.castRingHom ℚ)).rank) * reduced (gram A) := by
  rw [← rank_add_rootMultiplicity_gram A, Nat.add_sub_cancel_left, mul_comm, reduced_mul_X_pow]

end SHIGURE.IntegerRegulator
