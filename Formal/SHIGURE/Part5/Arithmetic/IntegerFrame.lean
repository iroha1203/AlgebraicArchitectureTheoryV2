import Formal.SHIGURE.Part5.Arithmetic.IntegerTransport
import Formal.SHIGURE.Part4.Ariadne.ReferenceDefect

/-!
# 例16.30　二つの経路と面の不一致

## Implementation notes

基準操作の両経路を塔の射として計算し、線形成分の一致から面比較を構成する。式 (11.2) の一意性を使うことで、不一致の符号が第11章の規約で決まる。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine

/-- 例16.30 の基準左路は二つの反転の合成で恒等。 -/
theorem path_left (t : ℤ) (f : cells.F) :
    (choice t).path (cells.left f) = affine 0 1 := by
  change affine 0 (-1) * (affine 0 1 * (affine 0 (-1) * affine 0 1)) = _
  simp only [affine_mul, mul_zero, add_zero, mul_one, one_mul, neg_mul_neg]

/-- 例16.30 の基準右路は固定平行移動 r。 -/
theorem path_right (t : ℤ) (f : cells.F) :
    (choice t).path (cells.right f) = affine t 1 := by
  change (choice t).path (loop .e).2.2.toPath ≫ (choice t).base (loop .r) = _
  rw [Selection.path_edge, choice_base, choice_base]
  change affine t 1 * affine 0 1 = _
  rw [affine_mul, mul_zero, add_zero, mul_one]

/-- 例16.30 の指定面比較は恒等。両経路の線形成分は恒等で、辺輸送は符号による全単射。 -/
def diagram (t : ℤ) : Frame cells (choice t) where
  bijective := edge_bijective t
  compare _ := 1
  aligns f := by
    change linear.map ((choice t).path (cells.left f) ≫ 𝟙 _) = _
    rw [Category.comp_id, path_left, path_right]
    rfl
  central _ a := by
    change (choice t).act a ≫ 𝟙 _ = 𝟙 _ ≫ (choice t).act a
    rw [Category.comp_id, Category.id_comp]

/-- 例16.30 の面比較の射。 -/
theorem diagram_compare (t : ℤ) (f : cells.F) :
    arrow ((diagram t).compare f) = 𝟙 _ := rfl

/-- 例16.30 の実際の不一致は固定平行移動の負。特に t=1 で −1、t=2 で −2。 -/
theorem delta (t : ℤ) (f : cells.F) :
    (diagram t).delta f = entry t (cells.tgt f) (-t) := by
  symm
  apply Frame.delta_unique
  rw [diagram_compare, Category.comp_id, path_left, path_right, act_entry]
  change affine 0 1 = affine (-t) 1 * affine t 1
  rw [affine_mul, Units.val_one, one_mul, neg_add_cancel, one_mul]

end SHIGURE.Ariadne.IntegerAffine
