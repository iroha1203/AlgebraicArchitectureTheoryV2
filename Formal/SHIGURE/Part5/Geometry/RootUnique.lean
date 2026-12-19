import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.Ring

/-!
# 補題D.6　有限代数における冪等元の持ち上げの一意性

## Implementation notes

本文の剰余代数を極大イデアルの拡大による商で表す。二つの冪等元を比較するとき、
和から 1 を引いた元の剰余像は共通の剰余冪等元におけるヤコビアンに一致する。
この元の可逆性にはヤコブソン根基への包含で十分であり、剰余イデアルの冪零性は
一般の局所環では保証されない。有限代数の整性からこの包含を導く。
-/

namespace SHIGURE.FiniteRoot

variable {A E : Type*} [CommRing A] [CommRing E] {e f : E}

/-- 補題D.6 の方程式 `e² - e = 0` のヤコビアンの計算。
本文の冪等性だけを使うため、任意の可換環で成り立つ。 -/
theorem sq_two_mul_sub_one_of_isIdempotentElem (he : IsIdempotentElem e) :
    (2 * e - 1) ^ 2 = 1 := by
  calc
    _ = 4 * (e * e - e) + 1 := by ring
    _ = 1 := by rw [he.eq, sub_self, mul_zero, zero_add]

/-- 補題D.6 の一意性に使う単元判定。法 `I` で `f` が冪等元 `e` と一致するとき、
剰余ヤコビアンの平方から可逆性を得る。本文の剰余イデアルに対する根基への包含は
`map_maximalIdeal_le_jacobson` で導く。 -/
theorem isUnit_add_sub_one_of_mk_eq {I : Ideal E} (hI : I ≤ Ideal.jacobson ⊥)
    (he : IsIdempotentElem e) (h : Ideal.Quotient.mk I e = Ideal.Quotient.mk I f) :
    IsUnit (e + f - 1) := by
  apply (isUnit_pow_iff (show (2 : ℕ) ≠ 0 by decide)).mp
  apply Ideal.isUnit_of_sub_one_mem_jacobson_bot
  apply hI
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_sub, map_add, map_one,
    ← h, ← two_mul, sq_two_mul_sub_one_of_isIdempotentElem (he.map (Ideal.Quotient.mk I)),
    sub_self]

/-- 補題D.6 の一意性を、ヤコブソン根基に含まれる任意のイデアルで示す補題。
二つの冪等元と剰余像の一致は本文の持ち上げの比較条件である。 -/
theorem idempotent_eq_of_mk_eq {I : Ideal E} (hI : I ≤ Ideal.jacobson ⊥)
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : Ideal.Quotient.mk I e = Ideal.Quotient.mk I f) : e = f := by
  apply sub_eq_zero.mp
  apply (isUnit_add_sub_one_of_mk_eq hI he h).mul_left_eq_zero.mp
  calc
    _ = (e * e - e) - (f * f - f) := by ring
    _ = 0 := by rw [he.eq, hf.eq, sub_self, sub_self, sub_self]

variable (A) [IsLocalRing A] [Algebra A E] [Module.Finite A E]

variable (E) in
/-- 補題D.6 の剰余イデアルに対する根基への包含。本文の有限自由性のうち有限性を
使うと、各極大イデアルの縮約は局所環 `A` の唯一の極大イデアルになる。 -/
theorem map_maximalIdeal_le_jacobson :
    (IsLocalRing.maximalIdeal A).map (algebraMap A E) ≤ Ideal.jacobson ⊥ := by
  refine le_sInf ?_
  rintro J ⟨_, hJ⟩
  exact Ideal.map_le_iff_le_comap.mpr (IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) J)).ge

/-- 補題D.6 の冪等元の持ち上げの一意性。厳密局所環の局所性と根代数の有限性で
十分であり、剰余代数で一致する二つの冪等元は元の代数でも一致する。 -/
theorem idempotent_eq_of_residue_eq (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A).map (algebraMap A E)) e =
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A).map (algebraMap A E)) f) : e = f :=
  idempotent_eq_of_mk_eq (map_maximalIdeal_le_jacobson A E) he hf h

end SHIGURE.FiniteRoot
