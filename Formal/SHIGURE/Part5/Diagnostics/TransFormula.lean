import Formal.SHIGURE.Part5.Diagnostics.TransDifferential
import Formal.SHIGURE.Part5.Diagnostics.TransDelta
import Formal.SHIGURE.Part5.Diagnostics.TransRep
import Formal.SHIGURE.Part5.Diagnostics.TransBalance

/-!
# 定理16.6　連結射の明示式

## Implementation notes

退化部分での持ち上げの制限が与えられた適合空間の元に対応することを同じサイクルでの評価で確かめ、標準の連結射に渡す。
-/

open scoped DirectSum
open CategoryTheory CategoryTheory.Limits Finsupp Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

variable {r : R m hm} {z : Dual ℚ (Ev m)} {w : Dual ℚ (Eh m)}

/-- 定理16.6 の制限は退化部分の閉汎関数を与える。 -/
theorem edgeLift_closed (hz : Represents m hm r z) (hw : Balances m z w) :
    ρ₁ m (edgeLift m z w) ∈ LinearMap.ker (l₂ m).dualMap := by
  rw [LinearMap.mem_ker, ← ρ₂_d₁ m hm, ← eps_faceValue m hm hz hw, two_preimage m hm]
  exact ⟨_,rfl⟩

/-- 定理16.6 の持ち上げの制限は元の適合空間の元を表す。 -/
theorem edgeLift_relation (hz : Represents m hm r z) (hw : Balances m z w) :
    relationEquiv m hm (classOf (Q m hm) 1
      ⟨ρ₁ m (edgeLift m z w),edgeLift_closed m hm hz hw⟩) = r := by
  apply (relationEquiv_iff m hm ⟨_,edgeLift_closed m hm hz hw⟩ r).mpr
  intro v
  rw [hz.2]
  change z v.val = ρ₁ m (edgeLift m z w) (v.val,0)
  rw [edgeLift_restrict]
  exact (add_zero _).symm.trans (congrArg (z v.val + ·) (map_zero w).symm)

/-- 定理16.6 の連結射の明示式。任意の代表 z と相殺条件を満たす任意の λ に適用する。 -/
theorem τ_formula (hz : Represents m hm r z) (hw : Balances m z w) :
    τ m hm r = classOf (direct m hm) 2 ⟨faceValue m w,closed_two m hm _⟩ := by
  exact (congrArg (τ m hm) (edgeLift_relation m hm hz hw).symm).trans
    ((τ_relation m hm _).trans (connect_class m hm ⟨_,edgeLift_closed m hm hz hw⟩
      (edgeLift m z w) (faceValue m w) rfl (eps_faceValue m hm hz hw)))

/-- 定理16.6 の任意の入力で明示式の両成分が存在する。 -/
theorem τ_computable (r : R m hm) :
    ∃ z w, Represents m hm r z ∧ Balances m z w ∧
      τ m hm r = classOf (direct m hm) 2 ⟨faceValue m w,closed_two m hm _⟩ := by
  obtain ⟨z,hz⟩ := exists_representative m hm r
  obtain ⟨w,hw⟩ := exists_balance m hm r z hz
  exact ⟨z,w,hz,hw,τ_formula m hm hz hw⟩

end SHIGURE.Diagnostic.Image
