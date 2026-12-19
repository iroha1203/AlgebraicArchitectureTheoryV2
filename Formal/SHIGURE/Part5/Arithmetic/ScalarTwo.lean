import Formal.SHIGURE.Part5.Arithmetic.TwoProduct

/-!
# 例C.8　整数倍の二項複体

## Implementation notes

正負の整数を同じ式で扱うため、微分に符号付きの整数を使う。整数座標を評価し、非零倍で核が消えることを先に確認する。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic Lattice
namespace Two
open Matrix

/-- 例C.8 の整数 m を一成分の微分にする。 -/
def scalar (m : ℤ) : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => m

/-- 例C.8 の整数倍写像の計算式。 -/
theorem scalar_apply (m : ℤ) (x : Fin 1 → ℤ) : scalar m *ᵥ x = fun _ => m * x 0 := by
  funext i
  simp [scalar, Matrix.mulVec, dotProduct]

/-- 例C.8 の整数倍写像の像は m で割り切れる整数に対応する。 -/
theorem scalar_range (m : ℤ) (x : Fin 1 → ℤ) :
    x ∈ LinearMap.range (scalar m).mulVecLin ↔ m ∣ x 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [Matrix.mulVecLin_apply, scalar_apply]
    exact dvd_mul_right _ _
  · rintro ⟨y,hy⟩
    refine ⟨fun _ => y, ?_⟩
    rw [Matrix.mulVecLin_apply, scalar_apply]
    funext i
    exact hy.symm.trans (congrArg x (Subsingleton.elim _ i))

/-- 例C.8 の整数倍 m が非零なら微分は単射。 -/
theorem scalar_injective {m : ℤ} (hm : m ≠ 0) :
    Function.Injective (scalar m).mulVecLin := by
  intro x y he
  simp only [Matrix.mulVecLin_apply, scalar_apply] at he
  funext i
  rw [Subsingleton.elim i 0]
  exact mul_left_cancel₀ hm (congrFun he 0)

end Two

end SHIGURE.IntegerRegulator
