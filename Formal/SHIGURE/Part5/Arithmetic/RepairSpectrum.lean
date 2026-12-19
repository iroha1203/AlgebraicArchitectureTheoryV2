import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# 補題C.4　非零固有値の積

## Implementation notes

固有値の値域で積を取ると重複度を失う。実対称行列の固有値を正規直交基底の添字で数え、
零固有値に対応する因子をまとめてから特性多項式の零根の重複度に同定する。
空積や階数零にも同じ式を用いる。
-/

open Matrix Polynomial Finset
noncomputable section
namespace SHIGURE.IntegerRegulator

variable {J : Type*} [Fintype J] [DecidableEq J] (B : Matrix J J ℝ) (h : B.IsHermitian)

/-- 補題C.4 の det'。実対称行列の非零固有値を重複度込みで掛ける。 -/
def detPrime (h : B.IsHermitian) : ℝ :=
  ∏ j ∈ univ.filter (fun i => h.eigenvalues i ≠ 0), h.eigenvalues j

/-- 補題C.4 の det' を固有値列から計算する。 -/
theorem detPrime_eq :
    detPrime B h = ∏ j ∈ univ.filter (fun i => h.eigenvalues i ≠ 0), h.eigenvalues j := rfl

/-- 補題C.4 の半正定値性から非零固有値の積が正である。 -/
theorem detPrime_pos (hp : B.PosSemidef) : 0 < detPrime B hp.1 :=
  Finset.prod_pos fun i hi => lt_of_le_of_ne (hp.eigenvalues_nonneg i)
    (Ne.symm (mem_filter.mp hi).2)

/-- 補題C.4 の零根の重複度で割る計算。残りの因子の定数項が非零のとき。 -/
private theorem remove_zero {p f : ℝ[X]} {k : ℕ} (e : f = p * X ^ k)
    (hp : p.eval 0 ≠ 0) : f /ₘ X ^ f.rootMultiplicity 0 = p := by
  have hn : p ≠ 0 := by
    intro he
    exact hp (by rw [he,eval_zero])
  have hm : f.rootMultiplicity 0 = k := by
    simpa only [e,map_zero,sub_zero,rootMultiplicity_eq_zero (show ¬p.IsRoot 0 from hp),
      zero_add] using rootMultiplicity_mul_X_sub_C_pow (a := 0) (n := k) hn
  rw [hm]
  apply mul_left_cancel₀ (pow_ne_zero k (X_ne_zero (R := ℝ)))
  have he := pow_mul_divByMonic_rootMultiplicity_eq f 0
  rw [hm,map_zero,sub_zero] at he
  rw [he,e,mul_comm]

/-- 補題C.4 の実対称行列の非零固有値に対応する因子の積。 -/
theorem charpoly_remove_zero :
    B.charpoly /ₘ X ^ B.charpoly.rootMultiplicity 0 =
      ∏ j ∈ univ.filter (fun i => h.eigenvalues i ≠ 0), (X - C (h.eigenvalues j)) := by
  let s := univ.filter (fun i => ¬ h.eigenvalues i ≠ 0)
  apply remove_zero (k := s.card)
  · rw [h.charpoly_eq]
    have hs : (∏ j ∈ s, (X - C (h.eigenvalues j))) = (X : ℝ[X]) ^ s.card := by
      rw [← prod_const]
      apply prod_congr rfl
      intro j hj
      rw [not_not.mp (mem_filter.mp hj).2,map_zero,sub_zero]
    rw [← hs]
    exact (prod_filter_mul_prod_filter_not _ (fun i => h.eigenvalues i ≠ 0)
      (fun i => X - C (h.eigenvalues i))).symm
  · rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro j hj
    simpa only [eval_sub,eval_X,eval_C,zero_sub,neg_ne_zero] using (mem_filter.mp hj).2

/-- 補題C.4 の零根を除いたモニック因子の定数項。符号はその次数から決まる。 -/
theorem charpoly_constant (h : B.IsHermitian) :
    let p := B.charpoly /ₘ X ^ B.charpoly.rootMultiplicity 0
    p.coeff 0 = (-1 : ℝ) ^ p.natDegree * detPrime B h := by
  dsimp only
  rw [charpoly_remove_zero B h,coeff_zero_eq_eval_zero,eval_prod,detPrime_eq]
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp only [eval_sub,eval_X,eval_C,zero_sub,natDegree_X_sub_C,Finset.sum_const,
    smul_eq_mul,mul_one,Finset.prod_neg]

end SHIGURE.IntegerRegulator
