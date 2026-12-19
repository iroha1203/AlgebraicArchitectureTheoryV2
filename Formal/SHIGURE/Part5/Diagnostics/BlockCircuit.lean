import Formal.SHIGURE.Part5.Diagnostics.BlockInclude
import Formal.SHIGURE.Part5.Diagnostics.BlockChain
import Formal.SHIGURE.Part5.Diagnostics.BlockTest

/-!
# 定理16.6　一点への比較と退化部分

## Implementation notes

例16.7 の三角形で三辺を足すと退化部分内で閉じる。最初の一辺では閉じない。一般の消滅定理にも同じ比較を渡す。
-/

open Finsupp
noncomputable section
namespace SHIGURE.Diagnostic.Image

namespace Point

/-- 例16.7 の各辺を退化部分の一鎖として取る。 -/
def arc (i : Fin 3) : L₁ collapse := (single (side i) 1,0)

/-- 例16.7 の退化部分の辺は元の三角形の辺と一致する。 -/
theorem i₁_arc (i : Fin 3) : i₁ collapse (arc i) = single (i : Triangle.cells.E) 1 :=
  joinEdge_v collapse (side i)

/-- 例16.7 で一周は退化部分のサイクル。 -/
theorem circuit_closed : l₁ collapse (arc 0 + arc 1 + arc 2) = 0 := by
  apply Subtype.ext
  rw [l₁_apply]
  change A collapse _ + B₀ collapse 0 = 0
  rw [map_zero, add_zero]
  exact (LinearMap.mem_ker.mp circuit_mem)

/-- 例16.7 で最初の辺は退化するが閉じない。 -/
theorem arc_not_closed : l₁ collapse (arc 0) ≠ 0 := by
  intro h
  apply side_not_mem
  have g := congrArg Subtype.val h
  rw [l₁_apply] at g
  change A collapse _ + B₀ collapse 0 = 0 at g
  rw [map_zero, add_zero] at g
  exact g

/-- 例16.7 における定理16.6 の零次の消滅。 -/
theorem point_zero : CategoryTheory.Limits.IsZero ((L collapse compatible).homology 0) :=
  L_homology_zero collapse compatible

end Point

end SHIGURE.Diagnostic.Image
