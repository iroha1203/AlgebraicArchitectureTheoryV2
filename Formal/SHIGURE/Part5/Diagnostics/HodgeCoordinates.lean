import Formal.SHIGURE.Part5.Diagnostics.HodgeMinimum
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 定理16.16　内積を選んだ座標での複体

## Implementation notes

元の加群に直接ノルムのインスタンスを追加すると、同じ加群の異なる次数で別の内積を選べない。各次数の線形同型で有限次元内積空間へ移し、微分を共役して扱う。任意の内積を既に持つ空間なら恒等同型を使える。
-/

open CategoryTheory
universe u r
noncomputable section
namespace SHIGURE.Diagnostic.Hodge
variable {𝕜 : Type r} [RCLike 𝕜] {U V W : Type*}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module 𝕜 U] [Module 𝕜 V] [Module 𝕜 W]
  (D : CochainComplex (ModuleCat.{u} 𝕜) ℤ) (n : ℤ)
  (i : D.X (n-1) ≃ₗ[𝕜] U) (j : D.X n ≃ₗ[𝕜] V) (k : D.X (n+1) ≃ₗ[𝕜] W)

/-- 定理16.16 の隣り合う二次数の内積座標に移した微分。 -/
def differential {X Y : ModuleCat.{u} 𝕜} (a : X ⟶ Y)
    (u : X ≃ₗ[𝕜] U) (v : Y ≃ₗ[𝕜] V) : U →ₗ[𝕜] V :=
  v.toLinearMap.comp (a.hom.comp u.symm.toLinearMap)

/-- 定理16.16 の座標微分は元の微分と可換。 -/
theorem differential_apply {X Y : ModuleCat.{u} 𝕜} (a : X ⟶ Y)
    (u : X ≃ₗ[𝕜] U) (v : Y ≃ₗ[𝕜] V) (x : X) :
    differential a u v (u x) = v (a x) := by
  change v (a (u.symm (u x))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- 定理16.16 の内積座標での複体条件は元の複体から従う。 -/
theorem differential_comp :
    (differential (D.d n (n+1)) j k).comp (differential (D.d (n-1) n) i j) = 0 := by
  ext x
  obtain ⟨x,rfl⟩ := i.surjective x
  rw [LinearMap.comp_apply,differential_apply,differential_apply]
  have h : D.d n (n+1) (D.d (n-1) n x) = 0 := ConcreteCategory.congr_hom (D.d_comp_d _ _ _) x
  rw [h,map_zero,LinearMap.zero_apply]

end SHIGURE.Diagnostic.Hodge
