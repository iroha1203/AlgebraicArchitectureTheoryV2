import Formal.SHIGURE.Part5.Transport.ValueDescent
import Formal.SHIGURE.Part2.MinimalRing.IntegerExample

/-!
# 第14章 §14.6　偶数上の二つの値写像

Implementation notes. 第II部で計算した 2 倍写像の像として 2ℤ を扱う。
割り算の式を整数全体に延長せず、この像への同型の逆で半分を取る。
-/

noncomputable section
namespace SHIGURE.LinearDomain
open MinimalRing.IntegerExample
open scoped TensorProduct

/-- 命題14.15 の例の部分操作。整数の 2 倍写像を像に制限した同型の逆。 -/
def halve : LinearMap.range twice ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofInjective twice twice_injective).symm

/-- 半分を取る値写像を元の整数表示で計算する。 -/
theorem halve_twice (n : ℤ) : halve (twice.rangeRestrict n) = n :=
  (LinearEquiv.ofInjective twice twice_injective).symm_apply_apply n

/-- 例14.3 と命題14.15。包含は係数変更で零写像になる。 -/
theorem even_inclusion_zero :
    (LinearMap.range twice).subtype.baseChange (ZMod 2) = 0 := by
  have he : (LinearMap.range twice).subtype = twice.comp halve.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact (LinearEquiv.ofInjective_symm_apply twice (h := twice_injective) x).symm
  rw [he, LinearMap.baseChange_comp, twice_baseChange_zmod_two, LinearMap.zero_comp]

/-- 命題14.15 の例。像定義域は零部分加群。 -/
theorem even_domain_zero : (LinearMap.range twice).baseChange (ZMod 2) = ⊥ := by
  rw [Submodule.baseChange, even_inclusion_zero, LinearMap.range_zero]

/-- 命題14.15 の例。半分を取る値写像自体は係数変更後も同型。 -/
theorem halve_baseChange_bijective :
    Function.Bijective (halve.toLinearMap.baseChange (ZMod 2)) :=
  (halve.baseChange ℤ (ZMod 2) _ _).bijective

/-- 命題14.15 の否定例。連結像の元 1 ⊗ 2 の値は 1 ⊗ 1 である。 -/
theorem halve_not_descends :
    ¬ ∃ g : (LinearMap.range twice).baseChange (ZMod 2) →ₗ[ZMod 2] ZMod 2 ⊗[ℤ] ℤ,
      ∀ x, g (((LinearMap.range twice).subtype.baseChange (ZMod 2)).rangeRestrict x) =
        halve.toLinearMap.baseChange (ZMod 2) x := by
  intro h
  let x := (1 : ZMod 2) ⊗ₜ[ℤ] twice.rangeRestrict 1
  have hx := (baseChange_subtype_eq_zero_iff (ZMod 2) (LinearMap.range twice) x).mp
    (by rw [even_inclusion_zero, LinearMap.zero_apply])
  have hz := (exists_value_iff (ZMod 2) _ halve.toLinearMap).mp h x hx
  have he := congrArg (TensorProduct.rid ℤ (ZMod 2)) hz
  change TensorProduct.rid ℤ (ZMod 2)
    ((1 : ZMod 2) ⊗ₜ[ℤ] halve (twice.rangeRestrict 1)) = _ at he
  rw [halve_twice, TensorProduct.rid_tmul, one_smul, map_zero] at he
  exact one_ne_zero he

/-- 命題14.15 の肯定例。同じ定義域で、包含を値に取ると一意に降りる。 -/
theorem even_inclusion_descends :
    ∃! g : (LinearMap.range twice).baseChange (ZMod 2) →ₗ[ZMod 2] ZMod 2 ⊗[ℤ] ℤ,
      ∀ x, g (((LinearMap.range twice).subtype.baseChange (ZMod 2)).rangeRestrict x) =
        (LinearMap.range twice).subtype.baseChange (ZMod 2) x :=
  (existsUnique_value_iff (ZMod 2) _ _).mpr fun x hx =>
    (baseChange_subtype_eq_zero_iff _ _ x).mpr hx

end SHIGURE.LinearDomain
