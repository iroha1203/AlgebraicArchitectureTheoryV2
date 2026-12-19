import Formal.SHIGURE.Part5.Transport.SectionFour
import Mathlib.GroupTheory.OrderOfElement

/-!
# 第15章 §15.5　剰余準同型 ℤ/4 → ℤ/2 の群切断の不存在

## Implementation notes

本文の加法群を `Multiplicative` で扱い、非零元を `ofAdd 1` と書く。
特定の代表元での計算だけでは他の切断を排除できないため、まず全持ち上げの平方を求める。
その平方から Mathlib の `orderOf` と、任意の規格化した切断の `defect` を計算する。
-/

open Multiplicative
namespace SHIGURE.Transport.Lifting.Four

/-- 第15章 §15.5 の反例で用いる `reduce` のファイバーの記述。
本文の非零元の持ち上げを四つの剰余類からすべて求める。追加仮定はない。 -/
theorem reduce_eq_nonzero_iff (x : Multiplicative (ZMod 4)) :
    reduce x = ofAdd 1 ↔ x = ofAdd 1 ∨ x = ofAdd 3 := by
  have h : ∀ a : ZMod 4, reduce (ofAdd a) = ofAdd 1 ↔ a = 1 ∨ a = 3 := by decide
  exact h x.toAdd

/-- 第15章 §15.5 の位数とずれを結ぶ補題。仮定は本文の非零元への持ち上げ条件。 -/
theorem lift_sq {x : Multiplicative (ZMod 4)} (hx : reduce x = ofAdd 1) :
    x ^ 2 = ofAdd 2 := by
  rcases (reduce_eq_nonzero_iff x).mp hx with rfl | rfl <;> rfl

/-- 第15章 §15.5 の反例の位数計算。本文の持ち上げ条件だけから位数を決定する。 -/
theorem orderOf_lift {x : Multiplicative (ZMod 4)} (hx : reduce x = ofAdd 1) :
    orderOf x = 4 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · rw [pow_one, lift_sq hx]
    exact (by decide : (2 : ZMod 4) ≠ 0)
  · change x ^ (2 * 2) = 1
    rw [pow_mul, lift_sq hx]
    rfl

/-- 第15章 §15.5 の反例で、像側の非零元の位数を二元群の演算から求める。仮定はない。 -/
theorem orderOf_nonzero : orderOf (ofAdd (1 : ZMod 2)) = 2 := by
  apply orderOf_eq_prime
  · rfl
  · exact (by decide : (1 : ZMod 2) ≠ 0)

/-- 第15章 §15.5 の反例の主張。全射性は `onto` で解消済み。
群切断ならば単射準同型として非零元の位数を保つため、どの持ち上げも選べない。 -/
theorem no_splitting : ¬ Nonempty (extension reduce onto).Splitting := by
  rintro ⟨s⟩
  apply (by decide : (4 : ℕ) ≠ 2)
  calc
    4 = orderOf (s (ofAdd 1)) := (orderOf_lift (s.rightInverse_rightHom (ofAdd 1))).symm
    _ = orderOf (ofAdd (1 : ZMod 2)) :=
      orderOf_injective s.toMonoidHom s.rightInverse_rightHom.injective (ofAdd 1)
    _ = 2 := orderOf_nonzero

/-- 第15章 §15.5 のずれの計算。本文の持ち上げ選択と単位規格化を仮定し、
非零元同士のずれが選択によらず核の非零元になることを示す。 -/
theorem defect_square (s : (extension reduce onto).Section) (hs : s 1 = 1) :
    (defect s (ofAdd 1) (ofAdd 1)).val = ofAdd 2 := by
  rw [defect_val, ← pow_two, lift_sq (section_apply s (ofAdd 1)),
    show ofAdd (1 : ZMod 2) * ofAdd 1 = 1 by rfl, hs, inv_one, mul_one]

end SHIGURE.Transport.Lifting.Four
