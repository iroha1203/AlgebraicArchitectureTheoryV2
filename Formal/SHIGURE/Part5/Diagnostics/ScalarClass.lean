import Formal.SHIGURE.Part5.Diagnostics.ScalarImage
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# 系16.16a　一次コホモロジーの係数拡大

## Implementation notes

係数体を左に置くことで拡大後の線形構造を mathlib の標準定義のまま使える。普遍性だけでは指定類の移り先が判定できないため、商の対応を純テンソルで計算する。
-/

open CategoryTheory TensorProduct
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Scalar
variable (𝕜 : Type r) [Field 𝕜] [CharZero 𝕜]
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)

/-- 系16.16a の一次コホモロジーの係数拡大。可視座標を拡大し、微分像による商に降ろす。 -/
def expandH : 𝕜 ⊗[ℚ] (P.H ℚ 1) ≃ₗ[𝕜] P.H 𝕜 1 := by
  let p := AlgebraTensorModule.lTensor 𝕜 𝕜 (classOf (P.complex ℚ) 1)
  let q := (classOf (P.complex 𝕜) 1).comp (expandKer 𝕜 P).toLinearMap
  exact (p.quotKerEquivOfSurjective (surjective_tensor 𝕜 _)).symm ≪≫ₗ
    Submodule.quotEquivOfEq p.ker q.ker (Submodule.ext (expand_zero_iff 𝕜 P)) ≪≫ₗ
    q.quotKerEquivOfSurjective ((classOf_surjective _ _).comp (expandKer 𝕜 P).surjective)

/-- 系16.16a の係数拡大同型の代表元での計算。 -/
theorem expandH_apply (x : 𝕜 ⊗[ℚ] LinearMap.ker ((P.complex ℚ).d 1 2).hom) :
    expandH 𝕜 P (AlgebraTensorModule.lTensor 𝕜 𝕜 (classOf (P.complex ℚ) 1) x) =
      classOf (P.complex 𝕜) 1 (expandKer 𝕜 P x) := by
  simp only [expandH, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

/-- 系16.16a の有理係数の閉元の類は同じ閉元の係数拡大の類に移る。 -/
theorem expandH_tmul (t : 𝕜) (x : LinearMap.ker ((P.complex ℚ).d 1 2).hom) :
    expandH 𝕜 P (t ⊗ₜ[ℚ] classOf (P.complex ℚ) 1 x) =
      classOf (P.complex 𝕜) 1 (expandKer 𝕜 P (t ⊗ₜ[ℚ] x)) :=
  expandH_apply 𝕜 P (t ⊗ₜ[ℚ] x)

/-- 系16.16a の任意の有理一次類の零性は標数零の体への係数拡大で反映される。
有理数体上で非自明な自由加群なので忠実平坦性が使える。 -/
theorem expandH_one_eq_zero_iff (x : P.H ℚ 1) :
    expandH 𝕜 P (1 ⊗ₜ[ℚ] x) = 0 ↔ x = 0 := by
  rw [EmbeddingLike.map_eq_zero_iff]
  exact Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ _ (A := 𝕜) x

end SHIGURE.Diagnostic.Scalar
