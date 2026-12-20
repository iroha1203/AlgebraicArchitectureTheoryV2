import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Cellular
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 20.6 節　面の方程式と一次コホモロジー

## Implementation notes

計算の入力は辺関数で、第 V 部の類は整数次数の複体から作られる。
核と像への所属を座標計算に戻す補題を先に用意し、比較の両側で共用する。
-/

namespace SHIGURE.LawSupport.FaceTest

open Diagnostic
universe u r

variable (k : Type r) [Field k] (K : Cells.{u})

/-- 面の交代和がすべて消える条件は定義16.1 の複体で閉じる条件。 -/
theorem closed_iff (z : K.E → k) :
    z ∈ LinearMap.ker ((K.cochains k).d 1 (1+1)).hom ↔ d₁ k K z = 0 := by
  change z ∈ LinearMap.ker ((K.cochains k).d 1 2).hom ↔ _
  rw [LinearMap.mem_ker, Cells.cochains_d_one, d₁_eq]
  rfl

/-- 辺関数が完全元になることを可計算な端点差で表す。 -/
theorem boundary_iff (z : K.E → k) :
    z ∈ LinearMap.range ((K.cochains k).d (1-1) 1).hom ↔ ∃ a, d₀ k K a = z := by
  change z ∈ LinearMap.range ((K.cochains k).d 0 1).hom ↔ _
  rw [LinearMap.mem_range, Cells.cochains_d_zero, d₀_eq]
  rfl

/-- 20.6 節の閉元に対する零類判定。 -/
theorem class_zero (x : LinearMap.ker ((K.cochains k).d 1 (1+1)).hom) :
    classOf (K.cochains k) 1 x = 0 ↔ ∃ a, d₀ k K a = x.val :=
  (classOf_eq_zero_iff _ _ x).trans (boundary_iff k K _)

/-- 20.6 節の二つの閉元が同一の類を定める条件。 -/
theorem class_eq (x z : LinearMap.ker ((K.cochains k).d 1 (1+1)).hom) :
    classOf (K.cochains k) 1 x = classOf (K.cochains k) 1 z ↔
      ∃ a, d₀ k K a = z.val - x.val := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, class_zero, Submodule.coe_sub]

end SHIGURE.LawSupport.FaceTest
