import Formal.SHIGURE.Part5.Arithmetic.LatticeVolume

/-!
# 定理C.7　ラプラシアンの交互積の整理

## Implementation notes

次数 `k` で打ち切ると `η k` は隣接する二項のうち片方にだけ現れる。
次の次数の寄与を補った等式を帰納法で示し、最後に `η m = 1` を適用する。
これにより負の次数の値を参照せず、次数零から始まる積を扱える。
-/

namespace SHIGURE.IntegerRegulator

/-- 定理C.7 の交互積公式を支える有限積の補題。`D n` はラプラシアンの非零固有値の積、
`η n` は微分とその随伴の合成の非零固有値の積。本文の正値性と次数上限での空積の規約、
Hodge 分解による隣接二項への分解を用いる。次数零では `D 0` の指数が零になる。 -/
theorem alternating_laplacian (m : ℕ) (D η : ℕ → ℝ) (hη : ∀ n, 0 < η n)
    (he : η m = 1) (hd : ∀ n < m, D (n + 1) = η n * η (n + 1)) :
    (∏ n ∈ Finset.range (m + 1), D n ^ ((-1 : ℤ) ^ (n + 1) * (n : ℤ))) =
      ∏ n ∈ Finset.range (m + 1), η n ^ ((-1 : ℤ) ^ n) := by
  let w (n : ℕ) := (-1 : ℤ) ^ (n + 1) * (n : ℤ)
  have hw (n : ℕ) : w n + w (n + 1) = (-1 : ℤ) ^ n := by
    simp only [w, pow_succ, Nat.cast_add, Nat.cast_one, mul_neg_one, neg_neg]
    rw [neg_mul, mul_add, mul_one, neg_add_cancel_left]
  have aux (k : ℕ) (hk : k ≤ m) :
      (∏ n ∈ Finset.range (k + 1), D n ^ w n) * η k ^ w (k + 1) =
        ∏ n ∈ Finset.range (k + 1), η n ^ ((-1 : ℤ) ^ n) := by
    induction k with
    | zero => simp [w]
    | succ k ih =>
      conv_rhs => rw [Finset.prod_range_succ]
      rw [Finset.prod_range_succ, hd k hk, mul_zpow, ← mul_assoc, ih (Nat.le_of_succ_le hk),
        mul_assoc, ← zpow_add₀ (hη (k + 1)).ne', hw]
  simpa only [he, one_zpow, mul_one] using aux m le_rfl

end SHIGURE.IntegerRegulator
