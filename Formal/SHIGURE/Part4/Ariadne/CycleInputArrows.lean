import Formal.SHIGURE.Part4.Ariadne.CycleInputMotion
import Formal.SHIGURE.Part4.Ariadne.AffineLawReident

/-! # Actual arrows and the return displacement in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory
variable (T : A ≃ₗ[F] A) (S : Set design.Candidate) (a b : Repairs T S)
local notation "R" => ops T

/-- Recover every reidentification and both of its vertex labels. -/
def moves : (a ⟶ b) ≃ Shifts T (pairs T S a) (pairs T S b) :=
  (moveEquiv R R cells (fun _ => 0) (aligned T) design S a b).trans
    (shifts T S (repairRows R R cells (fun _ => 0) (aligned T) design S a)
      (repairRows R R cells (fun _ => 0) (aligned T) design S b))

/-- Both translations are the actual components of the arrow. -/
theorem move_action (g : a ⟶ b) :
    arrow (g.app .s) = shift F (moves T S a b g).val.1 ∧
    arrow (g.app .t) = shift F (moves T S a b g).val.2 :=
  ⟨reident_action R R cells (fun _ => 0) (aligned T) g .s,
    reident_action R R cells (fun _ => 0) (aligned T) g .t⟩

/-- Translation part of the full cycle. -/
def result : A := (pairs T S a).val.2 + T (pairs T S a).val.1

/-- Evaluate both actual repaired operations in sequence. -/
theorem result_apply (x : A) :
    (show A ≃ᵃ[F] A from a.op f) ((show A ≃ᵃ[F] A from a.op e) x) =
      T x + result T S a := by
  have h := pair_apply T S (pairs T S a)
  rw [Equiv.symm_apply_apply] at h
  rw [(h x).1, (h _).2, map_add, result]
  abel

/-- The vertical shift at the turning point cancels after a round trip. -/
theorem result_move (g : a ⟶ b) :
    result T S b = result T S a + ((moves T S a b g).val.1 - T (moves T S a b g).val.1) := by
  have h := (moves T S a b g).property
  generalize (moves T S a b g).val = z at h ⊢
  unfold result
  rw [h.1,h.2,map_add,map_sub]
  abel

end SHIGURE.Ariadne.RoundTrip
