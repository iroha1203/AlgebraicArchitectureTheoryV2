import Formal.SHIGURE.Part5.Diagnostics.TransBase

/-!
# 定理16.6　垂直成分と水平成分による持ち上げ

## Implementation notes

細辺の関数を二成分の汎関数から復元し、原始微分のブロックで任意の鎖への値を計算する。
-/

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

variable (z : Dual ℚ (Ev m)) (w : Dual ℚ (Eh m))

/-- 定理16.6 の細辺上のコチェイン (z,λ)。 -/
def edgeLift : K.E → ℚ :=
  (llift ℚ ℚ ℚ K.E).symm ((z.coprod w).comp (joinEdge m).symm.toLinearMap)

/-- 定理16.6 の細辺上のコチェインの二つの座標による評価。 -/
theorem edgeLift_join (v : Ev m) (u : Eh m) :
    llift ℚ ℚ ℚ K.E (edgeLift m z w) (joinEdge m (v,u)) = z v + w u := by
  rw [edgeLift, LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- 定理16.6 の持ち上げの退化部分での評価。 -/
theorem edgeLift_restrict (v : L₁ m) :
    ρ₁ m (edgeLift m z w) v = z v.1 + w v.2.val :=
  edgeLift_join m z w v.1 v.2.val

include hm in
/-- 定理16.6 の持ち上げの微分を三つのブロックで評価する。 -/
theorem edgeLift_d (x : Fv m) (y : Fm m) (t : Fh m) :
    llift ℚ ℚ ℚ K.F (K.d1 ℚ (edgeLift m z w)) (joinFace m (x,y,t)) =
      z (V m x + D m y) + w (B m y + H m t) := by
  rw [Cells.llift_d1, LinearMap.dualMap_apply, ← join_upper, upper_blocks m hm, edgeLift_join]

/-- 定理16.6 の二成分が適合するとき、持ち上げの微分には水平面の成分だけが残る。 -/
theorem edgeLift_horizontal {r : R m hm} (hz : Represents m hm r z) (hw : Balances m z w)
    (x : Fv m) (y : Fm m) (t : Fh m) :
    llift ℚ ℚ ℚ K.F (K.d1 ℚ (edgeLift m z w)) (joinFace m (x,y,t)) = w (H m t) := by
  rw [edgeLift_d m hm, map_add, map_add, hz.1, hw y, zero_add, add_neg_cancel_left]

/-- 定理16.6 の水平成分で H を評価した P の二次コチェイン。 -/
def faceValue (t : Tiles m) : ℚ :=
  w (H m (single ⟨t.2.val,Option.isSome_iff_exists.mpr ⟨t.1,t.2.property⟩⟩ 1))

/-- 定理16.6 の面ごとの λH の表示。 -/
theorem faceValue_apply (b : M.F) (f : K.F) (h : m.f f = some b) :
    faceValue m w ⟨b,f,h⟩ =
      w (H m (single ⟨f,Option.isSome_iff_exists.mpr ⟨b,h⟩⟩ 1)) := rfl

end SHIGURE.Diagnostic.Image
