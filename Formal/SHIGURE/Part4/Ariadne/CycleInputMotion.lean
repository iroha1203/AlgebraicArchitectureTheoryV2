import Formal.SHIGURE.Part4.Ariadne.CycleInputPairs

/-! # All vertex shifts of the cycle in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

variable (T : A ≃ₗ[F] A)
local notation "R" => ops T

/-- Keep both vertex labels, even when the edge displacement is zero. -/
def labels (s t : A) : Vertex → A
  | .s => s
  | .t => t

/-- The degree-zero differential on both actual names. -/
theorem motion (a : Vertex → A) :
    vertexTest (table ∘ R) a = values (a .t - a .s) (a .s - T (a .t)) := by
  funext d
  rcases edges d with rfl | rfl
  · change a .t - (a .s - 0) = _
    rw [sub_zero]
    rfl
  · change a .s - (T (a .t) - T 0) = _
    rw [map_zero, sub_zero]
    rfl

/-- All labels between the chosen two pairs, with the support
restrictions already imposed on both objects. -/
abbrev Shifts {S : Set design.Candidate} (a b : Pairs S) :=
  {z : A × A // b.val.1 = a.val.1 + (z.2 - z.1) ∧ b.val.2 = a.val.2 + (z.1 - T z.2)}

/-- The vertex comparison in the full table is exactly the two-coordinate action. -/
def shifts (S : Set design.Candidate) (a b : Rows (table ∘ R) cells (fun _ => 0) design S) :
    Moves (table ∘ R) cells design a.val b.val ≃ Shifts T (pairRows T S a) (pairRows T S b) where
  toFun m := ⟨(m.val .s,m.val .t), by
    have h := m.property.2
    rw [motion] at h
    exact ⟨congrFun h e, congrFun h f⟩⟩
  invFun z := ⟨labels z.val.1 z.val.2, fun _ h => h.elim, by
    rw [motion]
    funext d
    rcases edges d with rfl | rfl
    · exact z.property.1
    · exact z.property.2⟩
  left_inv m := Subtype.ext (funext fun x => by cases x <;> rfl)
  right_inv _ := rfl

end SHIGURE.Ariadne.RoundTrip
