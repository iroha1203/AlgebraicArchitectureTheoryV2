import Formal.SHIGURE.Part5.Arithmetic.TwoProduct

/-!
# 例C.8　無面向き付き三角形の微分

## Implementation notes

第16章の頂点差の向きにそろえた行列を整数複体の入力とする。閉路の周期が零の差分と周期が非零の辺を区別する。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic Lattice
namespace Two
open Matrix

/-- 例C.8 の無面向き付き三角形の微分。 -/
def triangle : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-1, 1, 0; 0, -1, 1; 1, 0, -1]

/-- 例C.8 の向き付き三角形の頂点差の式。 -/
theorem triangle_apply (x : Fin 3 → ℤ) :
    triangle *ᵥ x = ![x 1 - x 0, x 2 - x 1, x 0 - x 2] := by
  funext i
  fin_cases i <;> simp [triangle, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- 例C.8 の微分像の元は閉路上で総和が零。 -/
theorem triangle_period (x : Fin 3 → ℤ) :
    (triangle *ᵥ x) 0 + (triangle *ᵥ x) 1 + (triangle *ᵥ x) 2 = 0 := by
  rw [triangle_apply]
  simp

/-- 例C.8 で周期零の辺は頂点差であり、周期 1 の辺は頂点差でない。 -/
theorem triangle_test :
    ![1,0,-1] ∈ LinearMap.range triangle.mulVecLin ∧
    ![1,0,0] ∉ LinearMap.range triangle.mulVecLin := by
  constructor
  · refine ⟨![0,1,1], ?_⟩
    rw [Matrix.mulVecLin_apply, triangle_apply]
    simp
  · rintro ⟨x, hx⟩
    have ht := triangle_period x
    rw [Matrix.mulVecLin_apply] at hx
    rw [hx] at ht
    change (1 : ℤ) + 0 + 0 = 0 at ht
    omega

end Two

end SHIGURE.IntegerRegulator
