import Formal.SHIGURE.Part5.Diagnostics.TransLift

/-!
# 定理16.6　持ち上げの微分と成分の評価

## Implementation notes

垂直面・混在面で零となり、水平面で λH が残ることを生成元で調べる。退化面の型は負号の辺の像で分ける。
-/

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

variable {r : R m hm} {z : Dual ℚ (Ev m)} {w : Dual ℚ (Eh m)}
  (hz : Represents m hm r z) (hw : Balances m z w)
include hz hw

/-- 定理16.6 の退化面上での持ち上げの微分は零。 -/
theorem edgeLift_none (f : K.F) (h : m.f f = none) :
    K.d1 ℚ (edgeLift m z w) f = 0 := by
  have e := congrFun ((llift ℚ ℚ ℚ K.F).symm_apply_apply (K.d1 ℚ (edgeLift m z w))) f
  rw [← e, llift_symm_apply]
  cases g : m.e (K.e02 f) with
  | none =>
    let x : VerticalFace m := ⟨f,h,g⟩
    rw [← joinFace_v m x, edgeLift_horizontal m hm _ _ hz hw, map_zero, map_zero]
  | some a =>
    let u : MixedFace m := ⟨f,h,by rw [g]; rfl⟩
    rw [← joinFace_m m u, edgeLift_horizontal m hm _ _ hz hw, map_zero, map_zero]

/-- 定理16.6 の水平面上での微分は λH の対応する値。 -/
theorem edgeLift_some (f : K.F) (b : M.F) (h : m.f f = some b) :
    K.d1 ℚ (edgeLift m z w) f = faceValue m w ⟨b,f,h⟩ := by
  have e := congrFun ((llift ℚ ℚ ℚ K.F).symm_apply_apply (K.d1 ℚ (edgeLift m z w))) f
  let t : HorizontalFace m := ⟨f,by rw [h]; rfl⟩
  rw [← e, llift_symm_apply, ← joinFace_h m t, edgeLift_horizontal m hm _ _ hz hw]
  rfl

/-- 定理16.6 の λH を細側で評価すると持ち上げの微分を得る。 -/
theorem eps_faceValue :
    (eps m hm).f 2 (faceValue m w) = K.d1 ℚ (edgeLift m z w) := by
  funext f
  rw [eps_two]
  cases h : m.f f with
  | none => rw [sendFace_none m f h, edgeLift_none m hm hz hw f h]; rfl
  | some b => rw [sendFace_some m f b h, edgeLift_some m hm hz hw f b h]; rfl

end SHIGURE.Diagnostic.Image
