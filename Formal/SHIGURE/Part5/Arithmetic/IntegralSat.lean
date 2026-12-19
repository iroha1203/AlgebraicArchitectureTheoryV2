import Formal.SHIGURE.Part5.Arithmetic.IntegralMap

/-!
# 定理C.7　飽和微分像の整数代表

## Implementation notes

飽和微分像に属する実元から元の整数元へ戻す際には、実係数化の単射性を使う。閉性を整数複体で確認してからコホモロジー類を取るため、実係数で消えるねじれも保持できる。
-/

open CategoryTheory Module Submodule
universe u
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic

variable {U V W : Type*}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V] [InnerProductSpace ℝ W]
    {J : Type*}
    (C : CochainComplex (ModuleCat.{u} ℤ) ℤ) (n : ℤ)
    (i : (changeRing C ℝ).X (n-1) ≃ₗ[ℝ] U)
    (j : (changeRing C ℝ).X n ≃ₗ[ℝ] V)
    (k : (changeRing C ℝ).X (n+1) ≃ₗ[ℝ] W)
    (b : Module.Basis J ℤ (C.X n))
    {K : Type*} (c : Basis K ℤ (C.X (n+1)))

/-- 定理C.7 の飽和微分像。直前の実微分像と整数格子の共通部分。 -/
abbrev saturatedImage :=
  integralLattice C n j ⊓ (LinearMap.range (realD C (n-1) n i j)).restrictScalars ℤ

/-- 定理C.7 で元の整数微分像は飽和微分像に含まれる。 -/
theorem image_le_saturatedImage :
    (integralLattice C (n-1) i).map ((realD C (n-1) n i j).restrictScalars ℤ) ≤
    saturatedImage C n i j := by
  apply le_inf (map_integralLattice_le C (n-1) n i j)
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

/-- 定理C.7 の飽和微分像から整数元を回収する。基底 b により埋め込みが単射となる。 -/
def integralRepresentative : saturatedImage C n i j →ₗ[ℤ] C.X n :=
  (LinearEquiv.ofInjective (embed C n j) (embed_injective C n j b)).symm.toLinearMap.comp
    (inclusion (show saturatedImage C n i j ≤ integralLattice C n j from inf_le_left))

/-- 定理C.7 の整数代表は指定された実元に写る。 -/
theorem embed_integralRepresentative (x : saturatedImage C n i j) :
    embed C n j (integralRepresentative C n i j b x) = x.val :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective (embed C n j) (embed_injective C n j b)).apply_symm_apply
      ⟨x.val, x.property.1⟩)

include c k in
/-- 定理C.7 で飽和微分像の整数代表は閉じている。次の次数の自由性と複体条件による。 -/
theorem integralRepresentative_closed (x : saturatedImage C n i j) :
    (C.d n (n+1)).hom (integralRepresentative C n i j b x) = 0 := by
  apply embed_injective C (n+1) k c
  rw [map_zero, ← real_d_embed C n (n+1) j k, embed_integralRepresentative]
  have h : LinearMap.range (realD C (n-1) n i j) ≤ LinearMap.ker (realD C n (n+1) j k) :=
    LinearMap.range_le_ker_iff.mpr (Hodge.differential_comp _ n i j k)
  exact h x.property.2

end SHIGURE.IntegerRegulator
