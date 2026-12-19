import Formal.SHIGURE.Part5.Diagnostics.BlockMatrix
import Formal.SHIGURE.Part5.Diagnostics.ImagePoint
import Formal.SHIGURE.Part5.Diagnostics.ImageMixedExample

/-!
# 定理16.6　三角形における一周と一辺

## Implementation notes

例16.7 の一周と一辺を区別する。混在面では交代和が次の微分で消えることを確認する。
-/

open Finsupp
noncomputable section
namespace SHIGURE.Diagnostic.Image

namespace Point

/-- 例16.7 の一点への比較における垂直な一辺。 -/
def side (i : Fin 3) : VerticalEdge collapse := ⟨i,rfl⟩

/-- 例16.7 の三辺の和は定理16.6 の垂直なサイクルを与える。 -/
theorem circuit_mem :
    single (side 0) 1 + single (side 1) 1 + single (side 2) 1 ∈ LinearMap.ker (A collapse) := by
  rw [LinearMap.mem_ker, map_add, map_add, A_single, A_single, A_single]
  change single (1 : Fin 3) (1 : ℚ) - single 0 1 + (single 2 1 - single 1 1) +
    (single 0 1 - single 2 1) = 0
  abel

/-- 例16.7 で最初の一辺だけを取るとサイクルにならない。 -/
theorem side_not_mem : single (side 0) 1 ∉ LinearMap.ker (A collapse) := by
  rw [LinearMap.mem_ker, A_single]
  change single (1 : Fin 3) (1 : ℚ) - single (0 : Fin 3) (1 : ℚ) ≠ (0 : Chains (Fin 3))
  intro h
  have e := DFunLike.congr_fun h (1 : Fin 3)
  simp at e

end Point

namespace MixedExample

/-- 構成16.2a の添字を途中で切り、定理16.6 の混在面を得る。 -/
def mixed : MixedFace (Ordered.map (cut 2)) := ⟨triangle,rfl,rfl⟩

/-- 定理16.6 の混在面の二つの成分からサイクルを得る。 -/
theorem mixed_closed :
    let p := Ordered.map (cut 2)
    let x := single mixed (1 : ℚ)
    A p (D p x) + B₀ p (B p x) = 0 := by
  dsimp only
  rw [A_apply, B₀_apply, ← map_add, D_apply, B_apply]
  simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, colM_apply]
  exact lower_upper _ _

end MixedExample

end SHIGURE.Diagnostic.Image
