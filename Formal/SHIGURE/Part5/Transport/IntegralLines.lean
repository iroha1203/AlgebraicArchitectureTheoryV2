import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionExamples
import Formal.SHIGURE.Part5.Transport.IntersectionCriterion
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# 第14章 §14.6　整数平面の二直線（例14.14 前半）

Implementation notes. 第IV部の二直線を用いる。商はそれぞれ直線の方程式と
第二座標の偶奇で記述する。交差増分の次元を求めるために、周囲のテンソル積
全体を二次元の座標空間に移す。Tor は付録 C.10 と同じ整数加群圏で計算し、
新たに分解を選ばず、始域の消滅と交差増分から終域を同定する。
-/

noncomputable section
namespace SHIGURE.Intersection
open DerivedTensor
open scoped TensorProduct

/-- 例14.14 の二つの自由商を、整数の傾き a に対する残差 y − ax で同定する。 -/
def integralLineQuotient (a : ℤ) :
    ((ℤ × ℤ) ⧸ Submodule.span ℤ {((1, a) : ℤ × ℤ)}) ≃ₗ[ℤ] ℤ := by
  let f := LinearMap.snd ℤ ℤ ℤ - a • LinearMap.fst ℤ ℤ ℤ
  have h : Submodule.span ℤ {((1, a) : ℤ × ℤ)} = LinearMap.ker f := by
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      change a - a • (1 : ℤ) = 0
      rw [smul_eq_mul, mul_one, sub_self]
    · rintro ⟨x, y⟩ hx
      change y - a • x = 0 at hx
      refine Submodule.mem_span_singleton.mpr ⟨x, ?_⟩
      apply Prod.ext
      · exact mul_one x
      · exact (mul_comm x a).trans (sub_eq_zero.mp hx).symm
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(0, y), ?_⟩
    change y - a • (0 : ℤ) = y
    rw [smul_zero, sub_zero]
  exact (Submodule.quotEquivOfEq _ _ h).trans (f.quotKerEquivOfSurjective hf)

/-- 例14.14 の二直線で割った商はどちらも自由である。 -/
theorem integralLineQuotients_free :
    Module.Free ℤ ((ℤ × ℤ) ⧸ horizontalLine) ∧ Module.Free ℤ ((ℤ × ℤ) ⧸ slopeTwoLine) :=
  ⟨Module.Free.of_equiv (integralLineQuotient 0).symm,
    Module.Free.of_equiv (integralLineQuotient 2).symm⟩

/-- 例14.14 で二直線の和による商を第二座標の偶奇により同定する。 -/
def integralLinesSumQuotient :
    ((ℤ × ℤ) ⧸ (horizontalLine ⊔ slopeTwoLine)) ≃ₗ[ℤ] ZMod 2 := by
  let f := (Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.snd ℤ ℤ ℤ)
  have h : horizontalLine ⊔ slopeTwoLine = LinearMap.ker f := by
    apply le_antisymm
    · apply sup_le
      · rw [horizontalLine, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        exact Int.cast_zero
      · rw [slopeTwoLine, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        change ((2 : ℤ) : ZMod 2) = 0
        decide
    · rintro ⟨x, y⟩ hy
      change (y : ZMod 2) = 0 at hy
      have hd : (2 : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mp hy
      obtain ⟨k, rfl⟩ := hd
      refine Submodule.mem_sup.mpr
        ⟨_, horizontalLine.smul_mem (x - k) (Submodule.mem_span_singleton_self _),
         _, slopeTwoLine.smul_mem k (Submodule.mem_span_singleton_self _), ?_⟩
      apply Prod.ext
      · change (x - k) • (1 : ℤ) + k • (1 : ℤ) = x
        rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one, sub_add_cancel]
      · change (x - k) • (0 : ℤ) + k • (2 : ℤ) = 2 * k
        rw [smul_zero, zero_add, smul_eq_mul, mul_comm]
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨y, hy⟩ := ZMod.intCast_surjective z
    exact ⟨(0, y), hy⟩
  exact (Submodule.quotEquivOfEq _ _ h).trans (f.quotKerEquivOfSurjective hf)

/-- 例14.14 の係数変更を各座標に分配し、周囲の平面を同定する。 -/
def planeModTwo : ZMod 2 ⊗[ℤ] (ℤ × ℤ) ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
  let e := TensorProduct.AlgebraTensorModule.rid ℤ (ZMod 2) (ZMod 2)
  (TensorProduct.prodRight ℤ (ZMod 2) (ZMod 2) ℤ ℤ).trans (e.prodCongr e)

/-- 例14.14 の二直線の像を求めるための生成元の座標公式。 -/
private theorem planeModTwo_line (a : ℤ) :
    ((Submodule.span ℤ {((1, a) : ℤ × ℤ)}).baseChange (ZMod 2)).map
        planeModTwo.toLinearMap =
      Submodule.span (ZMod 2) {(1, a • (1 : ZMod 2))} := by
  rw [Submodule.baseChange_span, Set.image_singleton, Submodule.map_span, Set.image_singleton]
  change Submodule.span (ZMod 2) {((1 : ℤ) • (1 : ZMod 2), a • (1 : ZMod 2))} = _
  rw [one_smul]

/-- 例14.14 で水平線と傾き二の直線は係数変更後に同じ水平線へ移る。 -/
theorem integralLines_mod_two :
    (horizontalLine.baseChange (ZMod 2)).map planeModTwo.toLinearMap =
        Submodule.span (ZMod 2) {(1, 0)} ∧
      (slopeTwoLine.baseChange (ZMod 2)).map planeModTwo.toLinearMap =
        Submodule.span (ZMod 2) {(1, 0)} := by
  constructor
  · rw [horizontalLine, planeModTwo_line, zero_smul]
  · rw [slopeTwoLine, planeModTwo_line, show (2 : ℤ) • (1 : ZMod 2) = 0 by decide]

/-- 例14.14 の整数上の交差は零なので、増分を共通の水平線の座標で表せる。 -/
def integralLinesGainEquiv :
    Gain (ZMod 2) horizontalLine slopeTwoLine ≃ₗ[ZMod 2] ZMod 2 := by
  have hd : denominator (ZMod 2) horizontalLine slopeTwoLine = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x.val ∈ (horizontalLine ⊓ slopeTwoLine : Submodule ℤ (ℤ × ℤ)).baseChange
      (ZMod 2) at hx
    rw [horizontalLine_inf_slopeTwoLine, Submodule.baseChange_bot, Submodule.mem_bot] at hx
    rw [Submodule.mem_bot]
    exact Subtype.ext hx
  have hn : (numerator (ZMod 2) horizontalLine slopeTwoLine).map planeModTwo.toLinearMap =
      Submodule.span (ZMod 2) {(1, 0)} := by
    rw [numerator, Submodule.map_inf _ planeModTwo.injective, integralLines_mod_two.1,
      integralLines_mod_two.2, inf_idem]
  exact (Submodule.quotEquivOfEqBot _ hd).trans
    ((planeModTwo.ofSubmodules _ _ hn).trans
      (LinearEquiv.coord (ZMod 2) (ZMod 2 × ZMod 2) (1, 0) (by decide)))

/-- 例14.14 の交差増分は二元体上一次元である。 -/
theorem integralLines_gain_finrank :
    Module.finrank (ZMod 2) (Gain (ZMod 2) horizontalLine slopeTwoLine) = 1 :=
  integralLinesGainEquiv.finrank_eq.trans (CommSemiring.finrank_self _)

/-- 例14.14 の差写像に Tor を施した射の始域は二つの商の自由性により消える。 -/
theorem integralLines_tor_source :
    Subsingleton (tor (ModuleCat.of ℤ (ZMod 2)) (pair horizontalLine slopeTwoLine).X₂ 1) := by
  letI := integralLineQuotients_free.1
  letI := integralLineQuotients_free.2
  letI : Module.Free ℤ (pair horizontalLine slopeTwoLine).X₂ :=
    Module.Free.prod ℤ ((ℤ × ℤ) ⧸ horizontalLine) ((ℤ × ℤ) ⧸ slopeTwoLine)
  exact ModuleCat.subsingleton_of_isZero
    (tor_flat (ModuleCat.of ℤ (ZMod 2)) (pair horizontalLine slopeTwoLine).X₂ 0)

/-- 例14.14 の定理14.13 に現れる実際の射は零写像である。 -/
theorem integralLines_torMap_zero :
    (torMap (ModuleCat.of ℤ (ZMod 2)) (pair horizontalLine slopeTwoLine).g 1).hom = 0 := by
  letI := integralLines_tor_source
  exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

/-- 例14.14 では C.10 の比較と同じ商加群構造を優先する。 -/
local instance : Module ℤ (TorQuot (ZMod 2) horizontalLine slopeTwoLine) :=
  Submodule.Quotient.module (LinearMap.range
    (torMap (ModuleCat.of ℤ (ZMod 2)) (pair horizontalLine slopeTwoLine).g 1).hom)

/-- 例14.14 の Tor 余核は定理14.13 により一次元の増分に一致する。 -/
def integralLinesCokerEquiv : TorQuot (ZMod 2) horizontalLine slopeTwoLine ≃ₗ[ℤ] ZMod 2 :=
  (intersectionTor (ZMod 2) horizontalLine slopeTwoLine).symm.trans
    (integralLinesGainEquiv.restrictScalars ℤ)

/-- 例14.14 の Tor の射は始域が零なので、終域そのものが二元体と同型である。 -/
def integralLinesTorTargetEquiv :
    tor (ModuleCat.of ℤ (ZMod 2)) (pair horizontalLine slopeTwoLine).X₃ 1 ≃ₗ[ℤ] ZMod 2 :=
  (Submodule.quotEquivOfEqBot _ (LinearMap.range_eq_bot.mpr integralLines_torMap_zero)).symm.trans
    integralLinesCokerEquiv

/-- 例14.14 の二直線の増分は非零であり、定理14.13 の全射性は成り立たない。 -/
theorem integralLines_torMap_not_surjective :
    ¬ Function.Surjective
      (torMap (ModuleCat.of ℤ (ZMod 2)) (pair horizontalLine slopeTwoLine).g 1).hom := by
  rw [← baseChange_inf_iff_surjective, ← gain_subsingleton_iff]
  letI := gain_zmod_two_nontrivial
  exact not_subsingleton _

end SHIGURE.Intersection
