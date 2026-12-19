import Formal.SHIGURE.Part5.Diagnostics.QuotDual

/-!
# 定理16.6　双対への制限の複体射

## Implementation notes

定義16.1 の微分を線形汎関数の引き戻しとして計算し、部分複体の包含の可換性を使う。
-/

open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の一次微分と双対化の正方形。 -/
theorem ρ₁_d₀ (z : K.V → ℚ) :
    ρ₁ m (K.d0 ℚ z) = (l₁ m).dualMap (ρ₀ m z) := by
  apply LinearMap.ext
  intro x
  change llift ℚ ℚ ℚ K.E (K.d0 ℚ z) (i₁ m x) = llift ℚ ℚ ℚ K.V z (i₀ m (l₁ m x))
  rw [Cells.llift_d0, i₀_l₁]
  rfl

include hm in
/-- 定理16.6 の二次微分と双対化の正方形。命題16.2 による退化部分の包含を使う。 -/
theorem ρ₂_d₁ (z : K.E → ℚ) :
    ρ₂ m (K.d1 ℚ z) = (l₂ m).dualMap (ρ₁ m z) := by
  apply LinearMap.ext
  intro x
  change llift ℚ ℚ ℚ K.F (K.d1 ℚ z) (i₂ m x) = llift ℚ ℚ ℚ K.E z (i₁ m (l₂ m x))
  rw [Cells.llift_d1, i₁_l₂ m hm]
  rfl

/-- 定理16.6 の退化部分への制限を三項の射として表す。 -/
def shortRestriction : K.short ℚ ⟶ dualShort m hm where
  τ₁ := ModuleCat.ofHom (ρ₀ m)
  τ₂ := ModuleCat.ofHom (ρ₁ m)
  τ₃ := ModuleCat.ofHom (ρ₂ m)
  comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun z => (ρ₁_d₀ m z).symm)
  comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun z => (ρ₂_d₁ m hm z).symm)

/-- 定理16.6 の細コチェインから Q への制限。 -/
def ρ : K.cochains ℚ ⟶ Q m hm := Three.map (shortRestriction m hm)

/-- 定理16.6 の零次での制限の座標。 -/
theorem ρ_zero : (ρ m hm).f 0 = ModuleCat.ofHom (ρ₀ m) := rfl

/-- 定理16.6 の一次での制限の座標。 -/
theorem ρ_one : (ρ m hm).f 1 = ModuleCat.ofHom (ρ₁ m) := rfl

/-- 定理16.6 の二次での制限の座標。 -/
theorem ρ_two : (ρ m hm).f 2 = ModuleCat.ofHom (ρ₂ m) := rfl

/-- 定理16.6 の制限は各次数で全射。 -/
theorem ρ_surjective (n : ℤ) : Function.Surjective ((ρ m hm).f n) := by
  by_cases h₀ : n = 0
  · subst n
    exact restrictDual_surjective _ (i₀_injective m)
  by_cases h₁ : n = 1
  · subst n
    exact restrictDual_surjective _ (i₁_injective m)
  by_cases h₂ : n = 2
  · subst n
    exact restrictDual_surjective _ (i₂_injective m)
  apply (ModuleCat.epi_iff_surjective _).mp
  exact (Three.isZero_X _ n h₀ h₁ h₂).epi _

end SHIGURE.Diagnostic.Image
