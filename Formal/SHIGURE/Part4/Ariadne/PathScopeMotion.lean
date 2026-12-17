import Formal.SHIGURE.Part4.Ariadne.PathScopePairs

/-! # The relative vertex differential of Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

/-- The endpoints stay fixed while the middle receives t. -/
def middle (t : F) : Vertex → F
  | .w => t
  | _ => 0

/-- These and only these labels leave the endpoints fixed. -/
theorem middle_iff (f : Vertex → F) :
    (∀ x ∈ design.P.vertices, f x = 0) ↔ f = middle (f .w) := by
  constructor
  · intro h
    funext x
    cases x
    · exact h _ (.inl rfl)
    · rfl
    · exact h _ (.inr rfl)
  · intro h x hx
    rw [h]
    rcases hx with h | h
    · change x = .p at h
      rw [h]; rfl
    · change x = .q at h
      rw [h]; rfl

/-- Both components of the differential are computed on the full path. -/
theorem motion (t : F) :
    vertexTest (table ∘ ops) (middle t) = values t (-t) := by
  funext d
  rcases edges d with rfl | rfl
  · change t - (0 - 0) = t
    simp
  · change 0 - (t - 0) = -t
    simp

/-- A permitted displacement between two pairs. -/
abbrev Shift {S : Set design.Candidate} (a b : Pairs S) :=
  {t : F // b.val.1 = a.val.1 + t ∧ b.val.2 = a.val.2 - t}

/-- All moves between two rows, with the inverse retaining the actual
label at the shared vertex, even when one permission is missing. -/
def shifts (S : Set design.Candidate) (a b : Rows (table ∘ ops) cells (fun _ => 0) design S) :
    Moves (table ∘ ops) cells design a.val b.val ≃ Shift (pairRows S a) (pairRows S b) where
  toFun m := ⟨m.val .w, by
    have h := m.property.2
    rw [(middle_iff m.val).mp m.property.1, motion] at h
    exact ⟨congrFun h e1, (congrFun h e2).trans (sub_eq_add_neg _ _).symm⟩⟩
  invFun t := ⟨middle t.val, (middle_iff _).mpr rfl, by
    rw [motion]
    funext d
    rcases edges d with rfl | rfl
    · exact t.property.1
    · exact t.property.2.trans (sub_eq_add_neg _ _)⟩
  left_inv m := Subtype.ext ((middle_iff _).mp m.property.1).symm
  right_inv _ := rfl

end SHIGURE.Ariadne.TwoStep
