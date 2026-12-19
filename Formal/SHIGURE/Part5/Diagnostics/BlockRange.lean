import Formal.SHIGURE.Part5.Diagnostics.BlockInclude

/-!
# 定理16.6　細チェイン複体における退化部分の像

## Implementation notes

構成16.5 の細セル分割から得た座標同型で、各成分を原始チェインへ戻す。
生成元の張る空間を別に作ると、各ブロックとの同定がもう一度必要になるため、
同じ線形写像の像を使う。次数 2 の直和は二つの像の和と交わりの消滅で示す。
以下の仮定は §16.3 の細粗比較と有理係数だけで、混在面の計算には列の座標だけを使う。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M)

/-- 定理16.6 の垂直辺の包含。構成16.5 の辺の二分割を用いる。 -/
def inclV : Ev m →ₗ[ℚ] Chains K.E :=
  (joinEdge m).toLinearMap.comp (LinearMap.inl ℚ _ _)

/-- 定理16.6 の垂直面の包含。構成16.5 の面の三分割の第一成分を取る。 -/
def inclFv : Fv m →ₗ[ℚ] Chains K.F :=
  (joinFace m).toLinearMap.comp (LinearMap.inl ℚ _ _)

/-- 定理16.6 の混在面の包含。構成16.5 の面の三分割の第二成分を取る。 -/
def inclFm : Fm m →ₗ[ℚ] Chains K.F :=
  (joinFace m).toLinearMap.comp ((LinearMap.inr ℚ _ _).comp (LinearMap.inl ℚ _ _))

/-- 定理16.6 の `inclV` の座標補題。構成16.5 の水平成分は零。 -/
theorem inclV_apply (a : Ev m) : inclV m a = joinEdge m (a,0) := rfl

/-- 定理16.6 の `inclFv` の座標補題。構成16.5 の混在・水平成分は零。 -/
theorem inclFv_apply (x : Fv m) : inclFv m x = joinFace m (x,0,0) := rfl

/-- 定理16.6 の `inclFm` の座標補題。構成16.5 の垂直・水平成分は零。 -/
theorem inclFm_apply (y : Fm m) : inclFm m y = joinFace m (0,y,0) := rfl

/-- 定理16.6 第1段の零次の像。構成16.5 の垂直辺に原始微分を施す。 -/
theorem range_i₀ :
    LinearMap.range (i₀ m) = LinearMap.range ((K.boundary1 ℚ).comp (inclV m)) :=
  Submodule.range_subtype (L₀ m)

/-- 定理16.6 第2段の混在列を使う一次の像の計算補題。構成16.5 の分割だけで従う。 -/
theorem inclV_add_boundary2_inclFm (a : Ev m) (y : Fm m) :
    inclV m a + K.boundary2 ℚ (inclFm m y) = joinEdge m (a + D m y,B m y) := by
  rw [inclV_apply, inclFm_apply, ← join_upper, ← colM_apply, colM_eq, ← map_add]
  simp

/-- 定理16.6 第1段の一次の像。構成16.5 の混在面の微分から垂直成分を差し引く。 -/
theorem range_i₁ :
    LinearMap.range (i₁ m) = LinearMap.range (inclV m) ⊔
      LinearMap.range ((K.boundary2 ℚ).comp (inclFm m)) := by
  ext z
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨⟨a,b,hb⟩,rfl⟩
    obtain ⟨y,rfl⟩ := hb
    refine ⟨_,⟨a - D m y,rfl⟩,_,⟨y,rfl⟩,?_⟩
    rw [LinearMap.comp_apply, inclV_add_boundary2_inclFm, sub_add_cancel]
    rfl
  · rintro ⟨_,⟨a,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    refine ⟨(a + D m y,(B m).rangeRestrict y),?_⟩
    rw [LinearMap.comp_apply, inclV_add_boundary2_inclFm]
    rfl

/-- 定理16.6 第1段の二次の像。構成16.5 の退化面に対応する二つの列を合わせる。 -/
theorem range_i₂ :
    LinearMap.range (i₂ m) = LinearMap.range (inclFv m) ⊔ LinearMap.range (inclFm m) := by
  ext z
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    refine ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,?_⟩
    rw [inclFv_apply, inclFm_apply, ← map_add, i₂_apply]
    simp
  · rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
    refine ⟨(x,y),?_⟩
    rw [inclFv_apply, inclFm_apply, ← map_add, i₂_apply]
    simp

/-- 定理16.6 第1段の二次の和は直和。構成16.5 の面の分割の一意性を使う。 -/
theorem disjoint_range_inclFv_inclFm :
    Disjoint (LinearMap.range (inclFv m)) (LinearMap.range (inclFm m)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  rw [inclFm_apply, inclFv_apply] at h
  have hx : 0 = x := congrArg Prod.fst ((joinFace m).injective h)
  rw [← hx, map_zero]

end SHIGURE.Diagnostic.Image
