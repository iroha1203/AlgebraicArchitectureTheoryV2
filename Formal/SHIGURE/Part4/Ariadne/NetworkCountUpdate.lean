import Formal.SHIGURE.Part4.Ariadne.NetworkCountSigns

/-! # The input update in Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

/-- At the updated input the two displayed tuples give actual
repairs in the corresponding singleton scopes. Neither is allowed
at the empty scope, and no alternative empty-scope repair exists. -/
theorem updated :
    (∃ r : Repairs true 0 1 {b}, (answers true 0 1 {b} r).val = (2,0,1,0)) ∧
    (∃ r : Repairs true 0 1 {c}, (answers true 0 1 {c} r).val = (0,0,0,1)) ∧
    IsEmpty (Repairs true 0 1 ∅) := by
  have hb : Pass true 0 1 {b} (2,0,1,0) := by
    rw [reflected]
    exact ⟨by decide, by decide, fun h => (h rfl).elim, fun _ => rfl⟩
  have hc : Pass true 0 1 {c} (0,0,0,1) := by
    rw [reflected]
    exact ⟨by decide, by decide, fun _ => rfl, fun h => (h rfl).elim⟩
  refine ⟨⟨_, congrArg Subtype.val ((answers true 0 1 {b}).apply_symm_apply ⟨_,hb⟩)⟩,
    ⟨_, congrArg Subtype.val ((answers true 0 1 {c}).apply_symm_apply ⟨_,hc⟩)⟩, ⟨?_⟩⟩
  intro a
  obtain ⟨⟨u,h,z,v⟩,ha⟩ := answers true 0 1 ∅ a
  obtain ⟨_,eq,hz,hv⟩ := (reflected _ _ _ _ _ _ _).mp ha
  rw [hz (by simp), hv (by simp), sub_zero, sub_zero] at eq
  exact zero_ne_one eq

end SHIGURE.Ariadne.Network
