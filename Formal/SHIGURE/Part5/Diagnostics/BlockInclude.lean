import Formal.SHIGURE.Part5.Diagnostics.BlockSub

/-!
# 定理16.6　退化部分から元のチェインへの包含

## Implementation notes

二つの座標同型を用いて、次数ごとの包含を出現に戻す。命題16.2 による行列表示から微分との可換性を得る。
-/

open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の退化零鎖の包含。 -/
def i₀ : L₀ m →ₗ[ℚ] Chains K.V := (L₀ m).subtype

/-- 定理16.6 の退化一鎖の包含。 -/
def i₁ : L₁ m →ₗ[ℚ] Chains K.E :=
  (joinEdge m).toLinearMap.comp ((LinearMap.id : Ev m →ₗ[ℚ] Ev m).prodMap
    (LinearMap.range (B m)).subtype)

/-- 定理16.6 の退化二鎖の包含。 -/
def i₂ : L₂ m →ₗ[ℚ] Chains K.F :=
  (joinFace m).toLinearMap.comp ((LinearMap.id : Fv m →ₗ[ℚ] Fv m).prodMap
    (LinearMap.inl ℚ (Fm m) (Fh m)))

/-- 定理16.6 の零鎖の座標。 -/
theorem i₀_apply (x : L₀ m) : i₀ m x = x.val := rfl

/-- 定理16.6 の一鎖の座標。 -/
theorem i₁_apply (x : L₁ m) : i₁ m x = joinEdge m (x.1,x.2.val) := rfl

/-- 定理16.6 の二鎖の座標。 -/
theorem i₂_apply (x : L₂ m) : i₂ m x = joinFace m (x.1,x.2,0) := rfl

/-- 定理16.6 の零鎖の包含は単射。 -/
theorem i₀_injective : Function.Injective (i₀ m) := fun _ _ h => Subtype.ext h

/-- 定理16.6 の一鎖の包含は単射。 -/
theorem i₁_injective : Function.Injective (i₁ m) := by
  intro x y h
  rw [i₁_apply, i₁_apply] at h
  have e := (joinEdge m).injective h
  have h₁ := congrArg Prod.fst e
  exact Prod.ext h₁ (Subtype.ext (congrArg Prod.snd e))

/-- 定理16.6 の二鎖の包含は単射。 -/
theorem i₂_injective : Function.Injective (i₂ m) := by
  intro x y h
  rw [i₂_apply, i₂_apply] at h
  have e := (joinFace m).injective h
  have h₁ := congrArg Prod.fst e
  exact Prod.ext h₁ (congrArg (fun z => z.2.1) e)

/-- 定理16.6 の辺から頂点への微分との可換性。 -/
theorem i₀_l₁ (x : L₁ m) : i₀ m (l₁ m x) = K.boundary1 ℚ (i₁ m x) := rfl

include hm in
/-- 定理16.6 の面から辺への微分との可換性。 -/
theorem i₁_l₂ (x : L₂ m) : i₁ m (l₂ m x) = K.boundary2 ℚ (i₂ m x) := by
  rw [i₁_apply, l₂_fst, l₂_snd, i₂_apply, ← join_upper, upper_blocks m hm,
    map_zero, add_zero]

end SHIGURE.Diagnostic.Image
