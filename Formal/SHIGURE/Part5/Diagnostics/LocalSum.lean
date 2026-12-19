import Formal.SHIGURE.Part5.Diagnostics.LocalPi
import Mathlib.Algebra.DirectSum.Module

/-!
# 定理16.6　垂直部分と局所ホモロジーの直和

## Implementation notes

有限性は定義16.1 の粗頂点に対してだけ使う。直和座標は同じサイクルの各粗頂点への制限から計算する。
-/

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の有限個の加群の直和を積として計算する。 -/
def coordinates {I : Type*} [Finite I] (X : I → Type*) [∀ i, AddCommGroup (X i)]
    [∀ i, Module ℚ (X i)] : (⨁ i, X i) ≃ₗ[ℚ] (∀ i, X i) := by
  classical
  letI := Fintype.ofFinite I
  exact DirectSum.linearEquivFunOnFintype ℚ I X

/-- 定理16.6 の座標の復元。 -/
theorem coordinates_symm_apply {I : Type*} [Finite I] (X : I → Type*) [∀ i, AddCommGroup (X i)]
    [∀ i, Module ℚ (X i)] (x : ∀ i, X i) (i : I) : (coordinates X).symm x i = x i :=
  congrFun ((coordinates X).apply_symm_apply x) i

/-- 定理16.6 の粗頂点上の一次ホモロジーの直和。 -/
abbrev W := ⨁ c, ↥(HΦ m hm c)

/-- 定理16.6 の垂直部分の一次ホモロジーの直和分解。 -/
def θ : HV m hm ≃ₗ[ℚ] W m hm :=
  (equivPi m hm).trans (coordinates (fun c => ↥(HΦ m hm c))).symm

/-- 定理16.6 の同型は各ファイバーへの制限で得られる。 -/
theorem θ_apply (z : HV m hm) (c : M.V) : θ m hm z c = equivPi m hm z c :=
  coordinates_symm_apply _ _ _

/-- 定理16.6 の κ は B の核の D による像の類。 -/
def κ : LinearMap.ker (B m) →ₗ[ℚ] W m hm :=
  (θ m hm).toLinearMap.comp (κ₀ m hm)

/-- 定理16.6 の κ における D による代表表示。 -/
theorem κ_apply (y : LinearMap.ker (B m)) : κ m hm y = θ m hm (vClass m hm (cycleD m y)) := rfl

/-- 定理16.6 の κ の各座標は同じ Dy を粗頂点上に制限した類。 -/
theorem κ_at (y : LinearMap.ker (B m)) (c : M.V) :
    equivΦ m hm c (κ m hm y c) =
      cls _ _ ((phi m hm c).boundary1_comp_boundary2 ℚ)
        ⟨splitEv m (D m y.val) c, splitEv_mem_ker m hm (cycleD m y) c⟩ := by
  rw [κ_apply, θ_apply]
  exact equivPi_vClass m hm (cycleD m y) c

end SHIGURE.Diagnostic.Image
