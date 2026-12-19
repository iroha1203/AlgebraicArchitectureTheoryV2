import Formal.SHIGURE.Part5.Diagnostics.TransBase

/-!
# 定理16.6　水平コチェインの存在と代表の交換

## Implementation notes

§16.3 の連結射の計算では、混在面上で垂直成分を打ち消す水平成分を任意に選べる。
選択の差を一般に比較するため、延長の基底を固定せずに双対射の像と核の零化空間の
一致を使って存在を示す。代表交換の効果は微分の二つのブロック関係から計算する。
-/

open Module
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 証明第3段階の `Represents` の補題。適合条件 `mem_R` を
混在面から来る垂直サイクルにおける代表の評価に移す。 -/
theorem represents_D_zero {r : R m hm} {z : Dual ℚ (Ev m)} (h : Represents m hm r z)
    (y : LinearMap.ker (B m)) : z (D m y.val) = 0 :=
  (h.2 (cycleD m y)).symm.trans ((mem_R m hm r.val).mp r.property y)

/-- 定理16.6 証明第3段階の水平成分の存在。適合空間の元とその垂直代表から、
体 ℚ 上での汎関数の延長により混在面で相殺する水平コチェインを得る。 -/
theorem exists_balance (r : R m hm) (z : Dual ℚ (Ev m)) (h : Represents m hm r z) :
    ∃ w, Balances m z w := by
  have hB : -(z.comp (D m)) ∈ LinearMap.range (B m).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro y hy
    change -z (D m y) = 0
    rw [represents_D_zero m hm h ⟨y, hy⟩, neg_zero]
  obtain ⟨w, hw⟩ := hB
  exact ⟨w, fun y => LinearMap.congr_fun hw y⟩

/-- 定理16.6 証明第3段階の `Balances` の補題。混在面で相殺する対に
頂点コチェインの微分を加えると、`AD_B₀B` により相殺が保たれる。 -/
theorem balance_add {z : Dual ℚ (Ev m)} {w : Dual ℚ (Eh m)} (hw : Balances m z w)
    (γ : Dual ℚ (Chains K.V)) : Balances m (z + γ.comp (A m)) (w + γ.comp (B₀ m)) := by
  intro y
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    hw, eq_neg_of_add_eq_zero_right (AD_B₀B m y), map_neg, neg_add]

include hm in
/-- 定理16.6 証明第3段階の代表交換で水平面上の値は不変。
命題16.2 の整合性から得た `B₀H` により頂点コチェインの寄与が消える。 -/
theorem balance_add_comp_H (w : Dual ℚ (Eh m)) (γ : Dual ℚ (Chains K.V)) :
    (w + γ.comp (B₀ m)).comp (H m) = w.comp (H m) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply,
    B₀H m hm, map_zero, add_zero, LinearMap.comp_apply]

/-- 定理16.6 証明第3段階の `Balances` の補題。同じ垂直成分を打ち消す
二つの水平成分の差は混在面からの像を消し、順像係数への降下条件を満たす。 -/
theorem balance_sub_B {z : Dual ℚ (Ev m)} {w w' : Dual ℚ (Eh m)}
    (hw : Balances m z w) (hw' : Balances m z w') (y : Fm m) :
    (w - w') (B m y) = 0 := by
  rw [LinearMap.sub_apply, hw, hw', sub_self]

end SHIGURE.Diagnostic.Image
