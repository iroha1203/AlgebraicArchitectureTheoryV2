import Formal.SHIGURE.Part5.Arithmetic.LatticeVolume

/-!
# 定理C.7　格子体積と調和レギュレータの交互積

## Implementation notes

次数ごとの体積公式を実数の整数べきで展開し、二つの積の添字を一つずらして
飽和部分格子の体積を相殺する。対数を取る方法では全因子の正値性が必要になる。
ここでは実際に逆数と掛け合わせる中間次数の格子体積だけに正値性を使う。
-/

open Finset
namespace SHIGURE.IntegerRegulator

/-- 定理C.7 の体積公式の一項。本文の t、b、R、次の次数の b、ν に対し、
分母の因子は次数を一つずらした符号で現れる。 -/
private theorem alternating_volume_term (n : ℕ) (t b R b' ν : ℝ) :
    (t ^ 2 * b ^ 2 * R ^ 2 * b' ^ 2 / ν ^ 2) ^ ((-1 : ℤ) ^ n) =
      R ^ (2 * (-1 : ℤ) ^ n) * t ^ (2 * (-1 : ℤ) ^ n) *
        ν ^ (2 * (-1 : ℤ) ^ (n + 1)) *
          (b ^ (2 * (-1 : ℤ) ^ n) * b' ^ (2 * (-1 : ℤ) ^ n)) := by
  rw [div_zpow, div_eq_mul_inv, pow_succ (-1 : ℤ) n, mul_neg_one, mul_neg, zpow_neg]
  simp only [mul_zpow, zpow_mul, zpow_ofNat]
  ac_rfl

/-- 定理C.7 の飽和部分格子の体積の相殺。両端は本文の零格子の体積であり、
中間次数の正値性は補題C.6 の格子体積の正値性から得る。 -/
private theorem alternating_volume_cancel (m : ℕ) (b : ℕ → ℝ)
    (hbpos : ∀ n < m, 0 < b (n + 1)) (hb : b 0 = 1) (hb' : b (m + 1) = 1) :
    (∏ n ∈ range (m + 1), b n ^ (2 * (-1 : ℤ) ^ n)) *
      (∏ n ∈ range (m + 1), b (n + 1) ^ (2 * (-1 : ℤ) ^ n)) = 1 := by
  rw [prod_range_succ', prod_range_succ (fun n => b (n + 1) ^ (2 * (-1 : ℤ) ^ n)),
    hb, hb', one_zpow, one_zpow, mul_one, mul_one, ← prod_mul_distrib]
  apply prod_eq_one
  intro n hn
  rw [pow_succ (-1 : ℤ) n, mul_neg_one, mul_neg]
  exact zpow_neg_mul_zpow_self _ (hbpos n (mem_range.mp hn)).ne'

/-- 定理C.7 の交互積の体積計算。本文の各次数の体積公式を he とし、
零格子の体積と範囲外のねじれ群の位数を 1 とする。正値性は補題C.6 から
得られる中間次数の飽和部分格子の体積についてのみ用いる。 -/
theorem alternating_volume (m : ℕ) (η t b R ν : ℕ → ℝ)
    (hbpos : ∀ n < m, 0 < b (n + 1)) (hb : b 0 = 1) (hb' : b (m + 1) = 1)
    (ht : t (m + 1) = 1)
    (he : ∀ n ≤ m, η n = t (n + 1) ^ 2 * b n ^ 2 * R n ^ 2 * b (n + 1) ^ 2 / ν n ^ 2) :
    (∏ n ∈ range (m + 1), η n ^ ((-1 : ℤ) ^ n)) =
      (∏ n ∈ range (m + 1), R n ^ (2 * (-1 : ℤ) ^ n)) *
        (∏ n ∈ range m, t (n + 1) ^ (2 * (-1 : ℤ) ^ n)) *
        (∏ n ∈ range (m + 1), ν n ^ (2 * (-1 : ℤ) ^ (n + 1))) := by
  trans ∏ n ∈ range (m + 1), R n ^ (2 * (-1 : ℤ) ^ n) *
      t (n + 1) ^ (2 * (-1 : ℤ) ^ n) * ν n ^ (2 * (-1 : ℤ) ^ (n + 1)) *
        (b n ^ (2 * (-1 : ℤ) ^ n) * b (n + 1) ^ (2 * (-1 : ℤ) ^ n))
  · refine prod_congr rfl fun n hn => ?_
    rw [he n (Nat.le_of_lt_succ (mem_range.mp hn)), alternating_volume_term]
  · simp only [prod_mul_distrib]
    rw [alternating_volume_cancel m b hbpos hb hb', mul_one,
      prod_range_succ (fun n => t (n + 1) ^ (2 * (-1 : ℤ) ^ n)), ht, one_zpow, mul_one]

end SHIGURE.IntegerRegulator
