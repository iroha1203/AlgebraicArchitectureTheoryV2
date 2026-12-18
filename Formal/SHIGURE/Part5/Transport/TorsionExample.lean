import Formal.SHIGURE.Part4.DeformationsObstructions.CrossDelta
import Formal.SHIGURE.Part4.HomologicalFoundations.TorExamples
import Formal.SHIGURE.Part5.Transport.IntersectionCriterion

/-!
# 第14章 §14.6　非零の Tor と零の交差増分

Implementation notes. 例14.14 後半の Tor を定理14.13 の差写像の終域で計算する。
商を取る前の加群での計算だけではこの射との関係が見えないため、商同型を
Tor の第2変数で輸送し、付録 C.3 の連結射と合成する。
-/

noncomputable section
namespace SHIGURE.Intersection
open CategoryTheory DerivedTensor
open scoped TensorProduct

local notation "F₂" => ZMod 2
local notation "U₀" => (⊥ : Submodule ℤ F₂)

/-- 例14.14 の補題。右単位同型で任意のテンソルを x ⊗ 1 と表示すると、
整数の 2 倍写像は係数変更で消える。 -/
private theorem modTwo_tensor_zero (t : F₂ ⊗[ℤ] ℤ) :
    (LinearMap.mul ℤ ℤ 2).lTensor F₂ t = 0 := by
  obtain ⟨x, rfl⟩ := (TensorProduct.rid ℤ F₂).symm.surjective t
  apply (TensorProduct.rid ℤ F₂).injective
  have htwo : ((2 : ℤ) : F₂) = 0 := by decide
  rw [TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, LinearMap.mul_apply', mul_one,
    TensorProduct.rid_tmul, map_zero, zsmul_eq_mul, htwo, zero_mul]

/-- 例14.14 の計算。中央項 ℤ の平坦性と 2 倍写像の消滅を
連結射の前後の完全性に適用する。 -/
theorem connecting_modTwo_bijective :
    Function.Bijective (connecting (ModuleCat.of ℤ F₂) modTwoSequence_shortExact).hom := by
  letI : Module.Flat ℤ modTwoSequence.X₂ := inferInstanceAs (Module.Flat ℤ ℤ)
  refine ⟨connecting_injective (ModuleCat.of ℤ F₂) modTwoSequence_shortExact, ?_⟩
  intro t
  exact (exact_connecting (ModuleCat.of ℤ F₂) modTwoSequence_shortExact t).mp
    (modTwo_tensor_zero t)

/-- 例14.14 後半。零部分加群二つの和で割った商の Tor₁ を ℤ/2 と同定する。 -/
def torsionTargetEquiv :
    tor (ModuleCat.of ℤ F₂) (pair U₀ U₀).X₃ 1 ≃ₗ[ℤ] F₂ := by
  let e : (pair U₀ U₀).X₃ ≅ modTwoSequence.X₃ :=
    (Submodule.quotEquivOfEqBot (U₀ ⊔ U₀) (sup_bot_eq U₀)).toModuleIso
  let F := (Tor' (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ F₂)
  let c := LinearEquiv.ofBijective
    (connecting (ModuleCat.of ℤ F₂) modTwoSequence_shortExact).hom connecting_modTwo_bijective
  exact (F.mapIso e).toLinearEquiv.trans (c.trans (TensorProduct.rid ℤ F₂))

/-- 例14.14 後半。定理14.13 の差写像の終域は非零。 -/
theorem torsion_target_nontrivial :
    Nontrivial (tor (ModuleCat.of ℤ F₂) (pair U₀ U₀).X₃ 1) :=
  torsionTargetEquiv.toEquiv.nontrivial

/-- 例14.14 後半。零部分加群と自身の交差は保存されるので Tor 上の差は全射。 -/
theorem torsion_difference_surjective :
    Function.Surjective (torMap (ModuleCat.of ℤ F₂) (pair U₀ U₀).g 1).hom := by
  apply (baseChange_inf_iff_surjective F₂ U₀ U₀).mp
  rw [inf_idem, inf_idem]

/-- 例14.14 後半。全射性により非零の終域を持つ差写像の余核が消える。 -/
theorem torsion_coker_subsingleton : Subsingleton (TorQuot F₂ U₀ U₀) := by
  rw [TorQuot, Coker, Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
  exact torsion_difference_surjective

/-- 例14.14 後半。定理14.13 の同型で交差増分も零になる。 -/
theorem torsion_gain_subsingleton : Subsingleton (Gain F₂ U₀ U₀) :=
  (intersectionTor F₂ U₀ U₀).toEquiv.subsingleton_congr.mpr torsion_coker_subsingleton

end SHIGURE.Intersection
