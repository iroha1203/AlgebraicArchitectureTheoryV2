import Formal.SHIGURE.Part5.Diagnostics.BlockVertical
import Formal.SHIGURE.Part5.Diagnostics.BlockHorizontal

/-!
# 定理16.6　二つの行と三つの列の積

## Implementation notes

各列を別々に微分する。垂直面・水平面では命題16.2 による零成分を用い、混在面では一般の座標分解だけを用いる。
-/

open Finsupp
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の辺から頂点への行表示。 -/
theorem lower_blocks (a : Ev m) (b : Eh m) :
    lower m (a,b) = A m a + B₀ m b := by
  rw [A_apply, B₀_apply, ← map_add]
  simp

/-- 定理16.6 の混在面の列。 -/
theorem colM_eq (y : Fm m) : colM m y = (D m y,B m y) := rfl

/-- 定理16.6 の混在面で二つの寄与が相殺する。 -/
theorem AD_B₀B (y : Fm m) : A m (D m y) + B₀ m (B m y) = 0 := by
  rw [← lower_blocks, ← colM_eq, colM_apply, lower_upper]

include hm

/-- 定理16.6 の面から辺への行列表示。命題16.2 により二つの成分は零。 -/
theorem upper_blocks (x : Fv m) (y : Fm m) (z : Fh m) :
    upper m (x,y,z) = (V m x + D m y, B m y + H m z) := by
  have h : (x,y,z) = (x,0,0) + (0,y,0) + (0,0,z) := by simp
  rw [h, map_add, map_add, ← colV_apply, ← colM_apply, ← colH_apply,
    colV_eq m hm, colM_eq, colH_eq m hm]
  simp

/-- 定理16.6 の垂直面の微分は垂直なサイクル。 -/
theorem AV (x : Fv m) : A m (V m x) = 0 := by
  rw [A_apply, ← colV_eq m hm, colV_apply, lower_upper]

/-- 定理16.6 の水平面の微分は水平なサイクル。 -/
theorem B₀H (z : Fh m) : B₀ m (H m z) = 0 := by
  rw [B₀_apply, ← colH_eq m hm, colH_apply, lower_upper]

end SHIGURE.Diagnostic.Image
