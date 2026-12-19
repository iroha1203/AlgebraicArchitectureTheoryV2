import Formal.SHIGURE.Part5.Diagnostics.PeriodPair
import Formal.SHIGURE.Part5.Diagnostics.TriangleCohomology
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonComp

/-!
# 定理16.15　面なし三角形の周期

## Implementation notes

構成16.2a の三角形の周期が双対サイクルを与える。微分像と周期 1 の両方を評価し、命題16.2 の比較の双対への適用を確かめる。
-/

open CategoryTheory HomologicalComplex Module
universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Period

open Triangle
variable (k : Type*) [Field k]

/-- 定理16.15 の双対サイクル。構成16.2a で作った周期が端点差を消すことを使う。 -/
def triangleCycle : Cycle (input.complex k) 1 :=
  ⟨period k, by
    apply LinearMap.ext
    intro x
    exact period_d k x⟩

/-- 定理16.15 の評価による構成16.2a の周期の復元。 -/
theorem triangle_pair (z : Edges k) :
    pairing (input.complex k) 1 (toClass k z)
      (chainClass _ 1 (triangleCycle k)) = period k z :=
  pairing_class _ 1 (closed k z) (triangleCycle k)

/-- 定理16.15 で周期 1 の非零類を検出し、微分の像は検出しない。 -/
theorem triangle_detect (x : Family.C0 input.visible k) :
    let read := fun z => pairing (input.complex k) 1 (toClass k z)
      (chainClass _ 1 (triangleCycle k))
    read (first k 1) ≠ 0 ∧ read ((input.complex k).d 0 1 x) = 0 := by
  dsimp only
  rw [triangle_pair, triangle_pair, period_first, period_d]
  exact ⟨one_ne_zero, rfl⟩

/-- 命題16.2 の恒等比較では定理16.15 の双対比較も元の評価を保つ。 -/
theorem triangle_comparison (z : Edges k) :
    let F := input.comparison input k (CellMap.identity _) id rfl
      (CellMap.compatible_identity _) (CellMap.maps_identity _)
    (dualChainMap F).f 1 (triangleCycle k).val z = period k z := by
  dsimp only
  rw [Input.comparison_identity, dualChainMap_apply]
  rfl

end SHIGURE.Diagnostic.Period
