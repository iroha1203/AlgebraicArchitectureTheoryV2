import Formal.SHIGURE.Part5.Diagnostics.LocalMiddle
import Formal.SHIGURE.Part5.Diagnostics.BlockFiberA
import Formal.SHIGURE.Part5.Diagnostics.BlockFiberV

/-!
# 定理16.6　垂直部分の類と混在列

## Implementation notes

垂直部分と退化部分の商を同じ形式で扱う。B で消える元に D を施した結果の閉性は混在列の関係式から従う。
-/

open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の垂直部分の複体条件。 -/
theorem vertical_zero (h : m.Compatible) : (A m).comp (V m) = 0 :=
  LinearMap.ext (AV m h)

/-- 定理16.6 の垂直部分の一次ホモロジーの商。 -/
abbrev HV := Middle (V m) (A m) (vertical_zero m hm)

/-- 定理16.6 の退化部分の一次ホモロジーの商。 -/
abbrev HL := Middle (l₂ m) (l₁ m) (l₁_l₂ m hm)

/-- 定理16.6 の退化部分の商表示と L のホモロジーの対応。 -/
def equivL : (L m hm).homology 1 ≃ₗ[ℚ] HL m hm := downEquiv _ _ _

/-- 定理16.6 の垂直部分の類。 -/
abbrev vClass := cls (V m) (A m) (vertical_zero m hm)

/-- 定理16.6 の退化部分の類。 -/
abbrev lClass := cls (l₂ m) (l₁ m) (l₁_l₂ m hm)

/-- 定理16.6 で B の核を D により垂直サイクルへ送る。 -/
def cycleD : LinearMap.ker (B m) →ₗ[ℚ] LinearMap.ker (A m) :=
  ((D m).comp (LinearMap.ker (B m)).subtype).codRestrict _ fun y => by
    have h := AD_B₀B m y.val
    rw [LinearMap.mem_ker.mp y.property, map_zero, add_zero] at h
    exact h

/-- 定理16.6 の D によるサイクルの座標。 -/
theorem cycleD_apply (y : LinearMap.ker (B m)) : (cycleD m y).val = D m y.val := rfl

/-- 定理16.6 の κ を垂直部分で表示したもの。 -/
def κ₀ := (vClass m hm).comp (cycleD m)

/-- 定理16.6 の κ₀ は混在列の垂直成分の類を取る。 -/
theorem κ₀_apply (y : LinearMap.ker (B m)) :
    κ₀ m hm y = vClass m hm (cycleD m y) := rfl

/-- 定理16.6 の垂直サイクルを退化部分に含める。 -/
def cycleL : LinearMap.ker (A m) →ₗ[ℚ] LinearMap.ker (l₁ m) :=
  ((LinearMap.inl ℚ (Ev m) (LinearMap.range (B m))).comp
    (LinearMap.ker (A m)).subtype).codRestrict _ fun v => by
      apply Subtype.ext
      rw [l₁_apply]
      change A m v.val + B₀ m 0 = 0
      rw [LinearMap.mem_ker.mp v.property, map_zero, add_zero]

/-- 定理16.6 の垂直サイクルは水平成分が零。 -/
theorem cycleL_apply (v : LinearMap.ker (A m)) : (cycleL m v).val = (v.val,0) := rfl

/-- 定理16.6 の各粗頂点のファイバーの一次ホモロジー。 -/
abbrev HΦ (c : M.V) := (fineChains (phi m hm c)).homology 1

/-- 定理16.6 の各粗頂点のホモロジーの商表示。 -/
def equivΦ (c : M.V) : HΦ m hm c ≃ₗ[ℚ]
    Middle ((phi m hm c).boundary2 ℚ) ((phi m hm c).boundary1 ℚ)
      ((phi m hm c).boundary1_comp_boundary2 ℚ) := downEquiv _ _ _

end SHIGURE.Diagnostic.Image
