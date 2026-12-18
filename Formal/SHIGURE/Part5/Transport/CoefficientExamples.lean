import Formal.SHIGURE.Part5.Transport.ValueExamples
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# 第14章 §14.1　部分加群の包含と同型の反映

Implementation notes. 例14.3 の二つの係数変更を同じ整数写像で比較する。
有理化では加群圏の実際の係数拡張関手の像を計算し、同型の反映に適用する。
-/

noncomputable section
namespace SHIGURE.LinearDomain
open CategoryTheory MinimalRing.IntegerExample
open scoped TensorProduct

/-- 例14.3。2ℤ のテンソル積は半分を取る写像により二元体と同型。 -/
def evenTensorEquiv :
    (ZMod 2 ⊗[ℤ] LinearMap.range twice) ≃ₗ[ZMod 2] ZMod 2 :=
  (halve.baseChange ℤ (ZMod 2) _ _).trans
    (TensorProduct.AlgebraTensorModule.rid ℤ (ZMod 2) (ZMod 2))

/-- 例14.3。包含の像は零でもテンソル積には異なる元がある。 -/
theorem even_inclusion_not_injective :
    ¬ Function.Injective ((LinearMap.range twice).subtype.baseChange (ZMod 2)) := by
  intro h
  have hz := h (a₁ := evenTensorEquiv.symm 1) (a₂ := evenTensorEquiv.symm 0)
    (by rw [even_inclusion_zero, LinearMap.zero_apply, LinearMap.zero_apply])
  exact one_ne_zero (evenTensorEquiv.symm.injective hz)

/-- 例14.3。元の核の像は零で、変更後の核は全体となる。 -/
theorem twice_kernel_change :
    LinearMap.ker twice = ⊥ ∧ LinearMap.ker (twice.baseChange (ZMod 2)) = ⊤ ∧
    (LinearMap.ker twice).baseChange (ZMod 2) ≠ LinearMap.ker (twice.baseChange (ZMod 2)) := by
  haveI := (TensorProduct.rid ℤ (ZMod 2)).toEquiv.nontrivial
  have hk := LinearMap.ker_eq_bot.mpr twice_injective
  rw [hk, twice_baseChange_zmod_two, LinearMap.ker_zero, Submodule.baseChange_bot]
  exact ⟨rfl, rfl, bot_ne_top⟩

/-- 例14.3。整数上では 1 が像に入らない。 -/
theorem twice_not_iso : ¬ IsIso (ModuleCat.ofHom twice) := by
  intro h
  obtain ⟨n, hn⟩ := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom twice)).mp inferInstance 1
  change (2 : ℤ) * n = 1 at hn
  omega

/-- 例14.3。有理化すると 2 倍写像の逆は 1/2 倍である。 -/
theorem twice_rational_iso :
    IsIso ((ModuleCat.extendScalars (algebraMap ℤ ℚ)).map (ModuleCat.ofHom twice)) := by
  let F := ModuleCat.extendScalars.{0,0,0} (algebraMap ℤ ℚ)
  let X := F.obj (ModuleCat.of ℤ ℤ)
  have he : F.map (ModuleCat.ofHom twice) = (2 : ℚ) • 𝟙 X := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    rw [ModuleCat.ExtendScalars.map_tmul]
    change ((1 : ℚ) ⊗ₜ[ℤ] ((2 : ℤ) • (m : ℤ))) = (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] (m : ℤ))
    rw [two_zsmul, TensorProduct.tmul_add, two_smul]
  change IsIso (F.map (ModuleCat.ofHom twice))
  rw [he]
  refine ⟨⟨(2 : ℚ)⁻¹ • 𝟙 X, ?_, ?_⟩⟩
  · rw [Linear.smul_comp, Category.id_comp, smul_smul, mul_inv_cancel₀ (by decide), one_smul]
  · rw [Linear.smul_comp, Category.id_comp, smul_smul, inv_mul_cancel₀ (by decide), one_smul]

/-- 例14.3。圏同値の同型反映性により有理化関手は圏同値にならない。 -/
theorem rationalization_not_equivalence :
    ¬ (ModuleCat.extendScalars.{0,0,0} (algebraMap ℤ ℚ)).IsEquivalence := by
  intro h
  let F := ModuleCat.extendScalars.{0,0,0} (algebraMap ℤ ℚ)
  letI : F.Full := h.full
  letI : F.Faithful := h.faithful
  letI := twice_rational_iso
  exact twice_not_iso (isIso_of_reflects_iso (ModuleCat.ofHom twice) F)

end SHIGURE.LinearDomain
