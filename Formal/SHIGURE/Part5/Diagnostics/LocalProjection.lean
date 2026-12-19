import Formal.SHIGURE.Part5.Diagnostics.LocalVertical

/-!
# 定理16.6　垂直部分から退化部分への一次ホモロジーの全射

## Implementation notes

定理16.6 の証明第2段階に従い、垂直閉元の包含を `Submodule.liftQ` で商へ降ろす。
混在面の微分を引く際に必要な原像は全射性の証明内でだけ取り出す。
これにより `B` の像からの線形な切断を選ばず、同じ閉元への評価を双対に移せる。
-/

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image
variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 定理16.6 の `j` の補題。構成16.5 のブロック座標で垂直な微分の像を判定する。 -/
private theorem l₂_eq_vertical_iff (x : Fv m) (y : Fm m) (v : Ev m) :
    l₂ m (x,y) = (v,0) ↔ V m x + D m y = v ∧ B m y = 0 := by
  rw [Prod.ext_iff, Subtype.ext_iff, l₂_fst, l₂_snd]
  rfl

/-- 定理16.6 の垂直閉元の包含が誘導する射。命題16.2 の整合条件により両商を取れる。 -/
def j : HV m hm →ₗ[ℚ] HL m hm :=
  (LinearMap.range (toClosed (V m) (A m) (vertical_zero m hm))).liftQ
    ((lClass m hm).comp (cycleL m)) fun _ ⟨x,hx⟩ => by
      rw [← hx, LinearMap.mem_ker, LinearMap.comp_apply, cls_zero, cycleL_apply]
      refine ⟨(x,0), (l₂_eq_vertical_iff m _ _ _).mpr ?_⟩
      rw [map_zero, add_zero, map_zero]
      exact ⟨rfl,rfl⟩

/-- 定理16.6 の `j` の代表公式。命題16.2 の整合条件の下で垂直閉元に適用する。 -/
theorem j_vClass (v : LinearMap.ker (A m)) :
    j m hm (vClass m hm v) = lClass m hm (cycleL m v) := rfl

/-- 定理16.6 の全射性。命題16.2 の整合条件の下で混在面の微分を引き、垂直な代表を得る。 -/
theorem j_surjective : Function.Surjective (j m hm) := by
  intro w
  obtain ⟨z,rfl⟩ := cls_surjective (l₂ m) (l₁ m) (l₁_l₂ m hm) w
  obtain ⟨y,hy⟩ := z.val.2.property
  have hv : z.val.1 - D m y ∈ LinearMap.ker (A m) := by
    rw [LinearMap.mem_ker, map_sub, eq_neg_of_add_eq_zero_left (AD_B₀B m y),
      hy, sub_neg_eq_add, ← l₁_apply, LinearMap.mem_ker.mp z.property]
    rfl
  refine ⟨vClass m hm ⟨_,hv⟩, ?_⟩
  rw [j_vClass, eq_comm, cls_eq, cycleL_apply]
  refine ⟨(0,y), Prod.ext ?_ (Subtype.ext ?_)⟩
  · rw [l₂_fst]
    change V m 0 + D m y = z.val.1 - (z.val.1 - D m y)
    rw [map_zero, zero_add, sub_sub_cancel]
  · rw [l₂_snd]
    change B m y = (z.val.2 - 0).val
    rw [sub_zero, hy]

/-- 定理16.6 の核の計算。命題16.2 の整合条件の下で、退化部分で消える垂直類は
`B` の核に属する混在面の組合せからちょうど得られる。 -/
theorem ker_j : LinearMap.ker (j m hm) = LinearMap.range (κ₀ m hm) := by
  apply le_antisymm
  · intro w hw
    obtain ⟨v,rfl⟩ := cls_surjective (V m) (A m) (vertical_zero m hm) w
    rw [LinearMap.mem_ker, j_vClass, cls_zero, cycleL_apply] at hw
    obtain ⟨⟨x,y⟩,h⟩ := hw
    obtain ⟨hx,hy⟩ := (l₂_eq_vertical_iff m x y v.val).mp h
    refine ⟨⟨y,hy⟩, ?_⟩
    rw [κ₀_apply, eq_comm, cls_eq, cycleD_apply]
    exact ⟨x, eq_sub_iff_add_eq.mpr hx⟩
  · rintro _ ⟨y,rfl⟩
    rw [LinearMap.mem_ker, κ₀_apply, j_vClass, cls_zero, cycleL_apply, cycleD_apply]
    refine ⟨(0,y.val), (l₂_eq_vertical_iff m _ _ _).mpr ⟨?_,y.property⟩⟩
    rw [map_zero, zero_add]

end SHIGURE.Diagnostic.Image
