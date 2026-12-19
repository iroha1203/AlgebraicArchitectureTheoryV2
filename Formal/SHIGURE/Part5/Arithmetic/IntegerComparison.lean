import Formal.SHIGURE.Part5.Arithmetic.IntegerFrame
import Formal.SHIGURE.Part5.Arithmetic.IntegerAffineDouble
import Formal.SHIGURE.Part5.Arithmetic.IntegerLayout
import Formal.SHIGURE.Part4.Ariadne.TowerNativeSame

/-!
# 例16.30　二倍写像による塔の比較

## Implementation notes

自由な行列を選ぶと原始操作との関係が失われるため、三つの関手を指定して第11章の比較を使う。二倍写像は符号を保つので下二段は恒等に取れる。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine

open TowerMap

/-- 例16.30 の原始比較。 -/
def triple : Triple linear terminal linear terminal
    (fun _ : Quiver.SingleObj Name => point) (fun _ => point) where
  upper := doubleFunctor
  middle := 𝟭 _
  lower := 𝟭 _
  first := double_linear
  second := rfl
  obj _ := rfl

/-- 例16.30 の原始比較で各操作を二倍準同型で移す。 -/
theorem send_affine (x y : Quiver.SingleObj Name) (t : ℤ) (s : ℤˣ) :
    send triple (x := x) (y := y) (affine t s) = affine (2*t) s := by
  change 𝟙 point ≫ doubleFunctor.map (show point ⟶ point from affine t s) ≫ 𝟙 point = _
  rw [Category.id_comp]
  exact (Category.comp_id (doubleFunctor.map (show point ⟶ point from affine t s))).trans
    (doubleFunctor_map t s)

/-- 例16.30 の二倍関手は元の操作、持ち上げ、指定面比較の全てを保つ。 -/
theorem preserves (t : ℤ) : Preserves triple (diagram t) (diagram (2*t)) where
  original d := by
    change send triple (x := d.1) (y := d.2.1) (ops t d) = ops (2*t) d
    rcases edges d with rfl | rfl | rfl <;>
      simp only [ops, loop, send_affine, mul_zero]
  lift d := send_affine _ _ 0 1
  compare f := send_affine _ _ 0 1

/-- 例16.30 の許可範囲を固定した上で第11章から生成される比較。 -/
def comparison (t : ℤ) :
    design.scopedComplex (diagram t) Set.univ ⟶ design.scopedComplex (diagram (2*t)) Set.univ :=
  (preserves t).native design Set.univ

end SHIGURE.Ariadne.IntegerAffine
