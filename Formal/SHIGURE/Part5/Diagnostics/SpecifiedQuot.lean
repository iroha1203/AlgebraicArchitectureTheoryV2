import Formal.SHIGURE.Part5.Diagnostics.SpecifiedTest
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedCoker
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedZero

/-!
# 例16.21　半整数と奇数の指定値から生じる非零残差

## Implementation notes

一本の辺で不一致と通常解をともに零とし、定理16.20 の残差を `cokerEquiv_residual`
で係数の商に移す。余核の元の位数だけでは指定した代表が分からないため、
有理数では 1 の整数倍で割る商写像を、倍写像では法 2 への標準射を使う。
後者の核は四つの剰余類を調べて求め、第一同型定理で余核を同定する。
-/

open CategoryTheory.Limits HomologicalComplex

noncomputable section
namespace SHIGURE.Diagnostic.Specified.Edge

/-- 例16.21 の有理数係数の余核に使う像の公式。包含は整数を 1 の整数倍に送る。 -/
theorem range_rational : LinearMap.range rational = ℤ ∙ (1 : ℚ) := by
  ext x
  rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  change (∃ n : ℤ, (n : ℚ) = x) ↔ _
  simp only [zsmul_eq_mul, mul_one]

/-- 例16.21 の整数から有理数への単辺比較の余核。左端評価と包含の像の公式による。 -/
def rationalCokerEquiv :
    (cokernel (homologyMap (compare rational) 0) : ModuleCat ℤ) ≃ₗ[ℤ] ℚ ⧸ (ℤ ∙ (1 : ℚ)) :=
  (cokerEquiv rational).trans (Submodule.quotEquivOfEq _ _ range_rational)

/-- 例16.21 の半整数の残差。定数対の適合性と通常解 (0,0) を使い、左端の類を得る。 -/
theorem rationalCokerEquiv_residual :
    rationalCokerEquiv (residual (compare rational) 0 (1/2,1/2)
      (compatible rational (1/2)) 0 (by exact map_zero _)) =
      Submodule.Quotient.mk (1/2 : ℚ) := by
  rw [rationalCokerEquiv, LinearEquiv.trans_apply, cokerEquiv_residual,
    Submodule.quotEquivOfEq_mk]

/-- 例16.21 の半整数の残差の非零性。零延長で定理16.20 を適用し、
整数値の指定解が存在しないことを使う。 -/
theorem half_residual_ne_zero :
    residual (compare rational) 0 (1/2,1/2)
      (compatible rational (1/2)) 0 (by exact map_zero _) ≠ 0 := by
  rw [Ne, residual_eq_zero_iff, obstruction_eq_zero_iff _ _ _ _
    (Three.isZero_X (short ℚ) (-1) (by decide) (by decide) (by decide))]
  exact fun ⟨a⟩ => half_impossible.false a

/-- 例16.21 の商での非零性。整数解の不存在から得た残差の非零性を余核同型で移す。 -/
theorem half_class_ne_zero :
    (Submodule.Quotient.mk (1/2 : ℚ) : ℚ ⧸ (ℤ ∙ (1 : ℚ))) ≠ 0 := by
  rw [← rationalCokerEquiv_residual]
  exact fun h => half_residual_ne_zero (rationalCokerEquiv.injective
    (h.trans (map_zero rationalCokerEquiv).symm))

/-- 例16.21 の倍写像の余核を読む射。2 は 4 を割るので法 2 に落とせる。 -/
private def parity : ZMod 4 →ₗ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

/-- 例16.21 の `parity` の核。法 4 の四つの元のうち偶数だけが倍写像の像に入る。 -/
private theorem range_twice : LinearMap.range twice = LinearMap.ker parity := by
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  exact (by decide : ∀ t, (∃ s, twice s = t) ↔ parity t = 0) x

/-- 例16.21 の単辺の倍写像の余核。法 2 への標準射の全射性と核の計算を使う。 -/
def twiceCokerEquiv :
    (cokernel (homologyMap (compare twice) 0) : ModuleCat ℤ) ≃ₗ[ℤ] ZMod 2 :=
  (cokerEquiv twice).trans ((Submodule.quotEquivOfEq _ _ range_twice).trans
    (parity.quotKerEquivOfSurjective (ZMod.castHom_surjective (by decide : 2 ∣ 4))))

/-- 例16.21 の奇数の残差。適合する指定値 (1,1) と通常解 (0,0) の差から 1 を得る。 -/
theorem twiceCokerEquiv_residual :
    twiceCokerEquiv (residual (compare twice) 0 (1,1)
      (compatible twice 1) 0 (by exact map_zero _)) = 1 := by
  rw [twiceCokerEquiv, LinearEquiv.trans_apply, cokerEquiv_residual,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- 例16.21 の奇数の残差の非零性。余核同型での像は法 2 の非零元である。 -/
theorem odd_residual_ne_zero :
    residual (compare twice) 0 (1,1) (compatible twice 1) 0 (by exact map_zero _) ≠ 0 := by
  intro h
  have he := twiceCokerEquiv_residual
  rw [h, map_zero] at he
  exact zero_ne_one he

end SHIGURE.Diagnostic.Specified.Edge
