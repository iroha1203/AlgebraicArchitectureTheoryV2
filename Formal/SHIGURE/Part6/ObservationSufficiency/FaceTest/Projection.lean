import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Cellular

/-!
# 20.6 節　閉元と零次の補正を一つの入力にまとめる

## Implementation notes

補題19.6 の消去をそのまま使うため、関数の対を直和型上の関数として持つ。
各射影と挿入はゼロ次の補正と一次の代表を分けるための座標操作である。
-/

namespace SHIGURE.LawSupport.FaceTest

variable {k X Y Z : Type*} [Field k]

/-- 二つの座標の左成分。 -/
def left (k X Y : Type*) [Field k] : (X ⊕ Y → k) →ₗ[k] (X → k) where
  toFun t x := t (.inl x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 二つの座標の右成分。 -/
def right (k X Y : Type*) [Field k] : (X ⊕ Y → k) →ₗ[k] (Y → k) where
  toFun t y := t (.inr y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 二組の線形方程式の行をまとめる。 -/
def pair (f : (Z → k) →ₗ[k] (X → k)) (g : (Z → k) →ₗ[k] (Y → k)) :
    (Z → k) →ₗ[k] (X ⊕ Y → k) where
  toFun t := Sum.elim (f t) (g t)
  map_add' x y := by
    rw [map_add, map_add]
    funext i
    cases i <;> rfl
  map_smul' a x := by
    rw [map_smul, map_smul]
    funext i
    cases i <;> rfl

/-- 二組の方程式を分けて解ける。 -/
theorem pair_eq_iff (f : (Z → k) →ₗ[k] (X → k)) (g : (Z → k) →ₗ[k] (Y → k))
    (t : Z → k) (x : X → k) (y : Y → k) :
    pair f g t = Sum.elim x y ↔ f t = x ∧ g t = y := by
  constructor
  · intro h
    exact ⟨congrArg (left k X Y) h, congrArg (right k X Y) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

end SHIGURE.LawSupport.FaceTest
