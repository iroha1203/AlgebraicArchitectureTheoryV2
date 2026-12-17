import Formal.SHIGURE.Part4.Ariadne.PathScopeMotion
import Formal.SHIGURE.Part4.Ariadne.AffineLawReident

/-! # The frozen middle and all path comparisons in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

open CategoryTheory
variable (S : Set design.Candidate) (a b : Repairs S)

/-- All and only the actual arrows act by the prescribed pair of shifts. -/
def moves : (a ⟶ b) ≃ Shift (pairs S a) (pairs S b) :=
  (moveEquiv ops ops cells (fun _ => 0) aligned design S a b).trans
    (shifts S (repairRows ops ops cells (fun _ => 0) aligned design S a)
      (repairRows ops ops cells (fun _ => 0) aligned design S b))

/-- An arrow acts on the middle vertex by exactly the recovered translation. -/
theorem move_action (f : a ⟶ b) :
    arrow (f.app .w) = shift F (moves S a b f).val :=
  reident_action ops ops cells (fun _ => 0) aligned f .w

/-- Omitting either permission forces the shared shift to vanish. -/
theorem frozen (h : left ∉ S ∨ right ∉ S) (f : a ⟶ b) : (moves S a b f).val = 0 := by
  rcases h with h | h
  · have e := (moves S a b f).property.1
    generalize (moves S a b f).val = t at e ⊢
    rw [(pairs S a).property.1 h, (pairs S b).property.1 h, zero_add] at e
    exact e.symm
  · have e := (moves S a b f).property.2
    generalize (moves S a b f).val = t at e ⊢
    rw [(pairs S a).property.2 h, (pairs S b).property.2 h, zero_sub] at e
    exact neg_eq_zero.mp e.symm

/-- A translation by one cannot be induced at the middle if neither
edge is permitted, even though the overlap has no edge. -/
theorem forbidden_one (f : baseRepair ⟶ baseRepair) : arrow (f.app .w) ≠ shift F 1 := by
  rw [move_action, frozen ∅ _ _ (.inl (by simp))]
  intro h
  have v := congrArg (fun g : F ≃ᵃ[F] F => g 0) h
  change (0 : F) + 0 = 1 + 0 at v
  exact zero_ne_one (add_right_cancel v)

end SHIGURE.Ariadne.TwoStep
