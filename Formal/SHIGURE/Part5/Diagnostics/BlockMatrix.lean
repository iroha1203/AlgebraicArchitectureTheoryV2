import Formal.SHIGURE.Part5.Diagnostics.BlockBasis
import Formal.SHIGURE.Part5.Diagnostics.ImageMaps

/-!
# 定理16.6　原始微分の各ブロック

## Implementation notes

構成16.5 の分割の線形同型で微分の座標を変える。二つの零ブロックと積の関係は命題16.2 の辺・面条件と細セル系の微分から導く。
-/

open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の垂直辺の行。 -/
abbrev Ev := Chains (VerticalEdge m)

/-- 定理16.6 の水平辺の行。 -/
abbrev Eh := Chains (HorizontalEdge m)

/-- 定理16.6 の垂直面の列。 -/
abbrev Fv := Chains (VerticalFace m)

/-- 定理16.6 の混在面の列。 -/
abbrev Fm := Chains (MixedFace m)

/-- 定理16.6 の水平面の列。 -/
abbrev Fh := Chains (HorizontalFace m)

/-- 定理16.6 の辺から頂点への微分の座標表示。 -/
def lower : (Ev m × Eh m) →ₗ[ℚ] Chains K.V :=
  (K.boundary1 ℚ).comp (joinEdge m).toLinearMap

/-- 定理16.6 の面から辺への微分の座標表示。 -/
def upper : (Fv m × Fm m × Fh m) →ₗ[ℚ] Ev m × Eh m :=
  (joinEdge m).symm.toLinearMap.comp ((K.boundary2 ℚ).comp (joinFace m).toLinearMap)

/-- 定理16.6 の垂直辺からの微分。 -/
def A : Ev m →ₗ[ℚ] Chains K.V := (lower m).comp (LinearMap.inl ℚ _ _)

/-- 定理16.6 の水平辺からの微分。 -/
def B₀ : Eh m →ₗ[ℚ] Chains K.V := (lower m).comp (LinearMap.inr ℚ _ _)

/-- 定理16.6 の垂直面からの列。 -/
def colV := (upper m).comp (LinearMap.inl ℚ _ _)

/-- 定理16.6 の混在面からの列。 -/
def colM := (upper m).comp ((LinearMap.inr ℚ _ _).comp (LinearMap.inl ℚ _ _))

/-- 定理16.6 の水平面からの列。 -/
def colH := (upper m).comp ((LinearMap.inr ℚ _ _).comp (LinearMap.inr ℚ _ _))

/-- 定理16.6 の垂直面から垂直辺への写像。 -/
def V : Fv m →ₗ[ℚ] Ev m := (LinearMap.fst ℚ _ _).comp (colV m)

/-- 定理16.6 の混在面から垂直辺への写像。 -/
def D : Fm m →ₗ[ℚ] Ev m := (LinearMap.fst ℚ _ _).comp (colM m)

/-- 定理16.6 の混在面から水平辺への写像。 -/
def B : Fm m →ₗ[ℚ] Eh m := (LinearMap.snd ℚ _ _).comp (colM m)

/-- 定理16.6 の水平面から水平辺への写像。 -/
def H : Fh m →ₗ[ℚ] Eh m := (LinearMap.snd ℚ _ _).comp (colH m)

/-- 定理16.6 の辺からの原始微分を復元する。 -/
theorem lower_apply (x : Ev m × Eh m) :
    lower m x = K.boundary1 ℚ (joinEdge m x) := rfl

/-- 定理16.6 の面からの原始微分を復元する。 -/
theorem join_upper (x : Fv m × Fm m × Fh m) :
    joinEdge m (upper m x) = K.boundary2 ℚ (joinFace m x) :=
  (joinEdge m).apply_symm_apply _

/-- 定理16.6 の各ブロックの関係を導くための積の消滅。 -/
theorem lower_upper (x : Fv m × Fm m × Fh m) : lower m (upper m x) = 0 := by
  rw [lower_apply, join_upper]
  exact LinearMap.congr_fun (K.boundary1_comp_boundary2 ℚ) _

/-- 定理16.6 の垂直辺のみの微分。 -/
theorem A_apply (x : Ev m) : A m x = lower m (x,0) := rfl

/-- 定理16.6 の水平辺のみの微分。 -/
theorem B₀_apply (x : Eh m) : B₀ m x = lower m (0,x) := rfl

/-- 定理16.6 の垂直面の列を復元する。 -/
theorem colV_apply (x : Fv m) : colV m x = upper m (x,0,0) := rfl

/-- 定理16.6 の混在面の列を復元する。 -/
theorem colM_apply (x : Fm m) : colM m x = upper m (0,x,0) := rfl

/-- 定理16.6 の水平面の列を復元する。 -/
theorem colH_apply (x : Fh m) : colH m x = upper m (0,0,x) := rfl

/-- 定理16.6 の垂直面からの垂直成分。 -/
theorem V_apply (x : Fv m) : V m x = (colV m x).1 := rfl

/-- 定理16.6 の混在面からの垂直成分。 -/
theorem D_apply (x : Fm m) : D m x = (colM m x).1 := rfl

/-- 定理16.6 の混在面からの水平成分。 -/
theorem B_apply (x : Fm m) : B m x = (colM m x).2 := rfl

/-- 定理16.6 の水平面からの水平成分。 -/
theorem H_apply (x : Fh m) : H m x = (colH m x).2 := rfl

/-- 定理16.6 の A の各列は端点差。 -/
theorem A_single (a : VerticalEdge m) :
    A m (single a 1) = single (K.t a.val) 1 - single (K.s a.val) 1 := by
  rw [A_apply, lower_apply, joinEdge_v, Cells.boundary1_single]

/-- 定理16.6 の B₀ の各列は端点差。 -/
theorem B₀_single (a : HorizontalEdge m) :
    B₀ m (single a 1) = single (K.t a.val) 1 - single (K.s a.val) 1 := by
  rw [B₀_apply, lower_apply, joinEdge_h, Cells.boundary1_single]

end SHIGURE.Diagnostic.Image
