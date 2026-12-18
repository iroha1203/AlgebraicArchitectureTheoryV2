import Formal.SHIGURE.Part5.Transport.ScalarRestriction
import Formal.SHIGURE.Part5.Transport.TensorValueExample
import Mathlib.Algebra.Ring.Rat

/-!
# 補題14.6a　有理数値の量に対するスカラー制限

## Implementation notes

定理14.2の一変数量の署名を使い、単一の入力を読む標準同型で有理数値の量を作る。
スカラー制限は入力の有理数全体を保つ。整数入力だけを調べると整数以外の値を
見落とすため、全入力での値が標準環射 ℤ → ℚ を通じて復元できるかを調べる。
-/

noncomputable section
namespace SHIGURE.Transport.Multilinear

/-- 補題14.6a の反例に使うテンソル構造。唯一の量は有理数の入力をそのまま返す。 -/
def rationalQuantity : TensorStructure ℚ quantitySignature where
  carrier _ := ModuleCat.of ℚ ℚ
  total f := Empty.elim f
  quantity _ :=
    (singleArgumentEquiv (fun _ : Unit => ModuleCat.of ℚ ℚ) ()).toLinearMap.compMultilinearMap
      (PiTensorProduct.tprod ℚ)

/-- 補題14.6a の制限を実際の量に適用すると、任意の有理数が出力として残る。 -/
theorem restrict_rational_quantity_apply (x : ℚ) :
    (restrict ℤ rationalQuantity).quantity () (fun _ => x) = x :=
  singleArgumentEquiv_tprod (fun _ : Unit => ModuleCat.of ℚ ℚ) () (fun _ => x)

/-- 補題14.6a の反例で、整数から復元できる値を既約分数の分母で判定する。 -/
theorem restrict_rational_quantity_mem_range_iff (x : ℚ) :
    (restrict ℤ rationalQuantity).quantity () (fun _ => x) ∈ Set.range (algebraMap ℤ ℚ) ↔
      x.den = 1 := by
  rw [restrict_rational_quantity_apply]
  constructor
  · rintro ⟨n, rfl⟩
    exact Rat.den_intCast n
  · exact fun h => ⟨x.num, Rat.coe_int_num_of_den_eq_one h⟩

/-- 補題14.6a の肯定例。整数を入力したときには同じ整数から値を復元できる。 -/
theorem restrict_rational_quantity_int_mem_range (n : ℤ) :
    (restrict ℤ rationalQuantity).quantity () (fun _ => (n : ℚ)) ∈ Set.range (algebraMap ℤ ℚ) :=
  ⟨n, (restrict_rational_quantity_apply n).symm⟩

/-- 補題14.6a の反例。入力 1/2 に対する制限後の量の値はどの整数の像でもない。 -/
theorem restrict_rational_quantity_half_not_mem_range :
    (restrict ℤ rationalQuantity).quantity () (fun _ => (1 / 2 : ℚ)) ∉ Set.range (algebraMap ℤ ℚ) :=
  by
    rintro ⟨n,h⟩
    have eq : (n : ℚ) = 1 / 2 := h.trans (restrict_rational_quantity_apply _)
    have e : n * 2 = 1 := by
      exact_mod_cast (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).mp eq
    omega

/-- 補題14.6a の固定係数への反例。線形性を要求せずとも、制限した担体全体で
元の量を復元する整数値関数は存在しない。 -/
theorem restrict_rational_quantity_no_integer_lift :
    ¬ ∃ q : ℚ → ℤ, ∀ x : ℚ, algebraMap ℤ ℚ (q x) =
      (restrict ℤ rationalQuantity).quantity () (fun _ => x) := by
  rintro ⟨q, h⟩
  exact restrict_rational_quantity_half_not_mem_range ⟨q (1 / 2), h (1 / 2)⟩

end SHIGURE.Transport.Multilinear
