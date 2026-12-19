import Formal.SHIGURE.Part5.Arithmetic.PeriodFree
import Formal.SHIGURE.Part5.Arithmetic.Triangle

/-!
# 命題C.9　無面三角形の整数周期

## Implementation notes

例C.8 と例16.30 に共通の辺の周期和を双対整数複体のサイクルにする。体上で次元だけを比較すると整数係数の生成元を判定できないため、周期 1 の辺と周期零の辺を使う。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic SHIGURE.Diagnostic.Period
namespace Period



open Two

/-- 命題C.9 を例16.30 の三角形で使うための周回サイクル。 -/
def circuit : Cycle (complex triangle) 1 := by
  let p (i : Fin 3) : Dual ℤ (Fin 3 → ℤ) := LinearMap.proj i
  let v := p 0 + p 1 + p 2
  refine ⟨v, LinearMap.mem_ker.mpr ?_⟩
  apply LinearMap.ext
  intro x
  change v (((complex triangle).d 0 1).hom x) = 0
  rw [Three.d_zero]
  exact triangle_period x

/-- 命題C.9 の三角形における周期は三辺の和。 -/
theorem circuit_apply (x : Fin 3 → ℤ) : circuit.val x = x 0 + x 1 + x 2 := rfl

/-- 命題C.9 の三角形では面がないため、任意の辺がコサイクル。 -/
def edge (x : Fin 3 → ℤ) : Closed (complex triangle) 1 := by
  haveI := outside triangle (1+1) (by decide)
  exact ⟨x, LinearMap.mem_ker.mpr (Subsingleton.elim _ _)⟩

/-- 命題C.9 の自由部分上での周期の正負例。 -/
theorem circuit_test :
    onFree (complex triangle) 1 (edge ![1,0,0]) (freeClass (complex triangle) 1 circuit) = 1 ∧
    onFree (complex triangle) 1 (edge ![1,0,-1]) (freeClass (complex triangle) 1 circuit) = 0 := by
  rw [onFree_apply, onFree_apply]
  change circuit.val ![1,0,0] = 1 ∧ circuit.val ![1,0,-1] = 0
  exact ⟨(circuit_apply ![1,0,0]).trans (by decide),
    (circuit_apply ![1,0,-1]).trans (by decide)⟩

end Period

end SHIGURE.IntegerRegulator
