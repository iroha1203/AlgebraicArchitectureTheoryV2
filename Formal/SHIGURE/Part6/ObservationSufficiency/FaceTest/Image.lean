import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Kernel
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# 20.6 節　核の中で零次微分の像を割るための計算

## Implementation notes

構成20.8 の有理数での余核計算を任意の計算可能な体に適用する。
補題19.6 のピボットは 1 なので、行変換後の末尾だけで像への所属が判定できる。
逆行変換を記録しているため、各座標の代表も入力から復元できる。
-/

namespace SHIGURE.LawSupport.FaceTest

open Smith Matrix

variable {k : Type*} [Field k] [DecidableEq k] {m n : ℕ} {A : Mat k m n}
  (f : Form (fieldStrategy k).toArithmetic A)

/-- 余核の座標となる非ピボット行の値を読む。 -/
def residual : (Fin m → k) →ₗ[k] (Fin (m - f.diag.rank) → k) where
  toFun x := suffix f.diag.rows (f.change.left.val *ᵥ x)
  map_add' x y := by rw [Matrix.mulVec_add]; rfl
  map_smul' a x := by rw [Matrix.mulVec_smul]; rfl

/-- 余核の座標から元の空間での代表を作る。 -/
def liftResidual (x : Fin (m - f.diag.rank) → k) : Fin m → k :=
  f.change.left.inv *ᵥ assemble f.diag.rows 0 x

/-- 非ピボット成分を自由に与えて元の空間へ戻すと、指定した座標になる。 -/
theorem residual_lift (x : Fin (m - f.diag.rank) → k) :
    residual f (liftResidual f x) = x := by
  change suffix _ (f.change.left.val *ᵥ (f.change.left.inv *ᵥ assemble _ _ x)) = x
  rw [Matrix.mulVec_mulVec, f.change.left.val_inv, Matrix.one_mulVec, suffix_assemble]

/-- 零座標になることは行列の像への所属と同値。 -/
theorem residual_zero (x : Fin m → k) :
    residual f x = 0 ↔ ∃ y, A *ᵥ y = x := by
  rw [f.exists_iff, f.consistent_iff]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · have he : f.diag.entries i = 1 := f.diag.normal i
      rw [he]
      exact one_dvd _
    · let j : Fin (m - f.diag.rank) := ⟨i.val - f.diag.rank, by omega⟩
      have he : trailing f.diag.rows j = i := Fin.ext (Nat.add_sub_of_le hi)
      rw [← he]
      exact congrFun h j
  · intro h
    funext j
    exact h.2 (trailing f.diag.rows j) (by simp)

end SHIGURE.LawSupport.FaceTest
