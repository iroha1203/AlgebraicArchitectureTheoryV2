import Formal.SHIGURE.Part4.DeformationsObstructions.FuturePoints

/-! # Public observations in Example 12.22

## Implementation notes

The first projection of a state is the public observation. The second has the
coordinate type of `Request.Solves`, so the law applies directly to the final
state. A word over the singleton alphabet records each increment. Folding the
word keeps the transition separate from the formula for the final observation.
-/

namespace SHIGURE.Future

open Request

variable {k : Type*} [Field k]

/-- Execute the public operation of Example 12.22 once for each letter, from left to right. -/
def publicRun (s : k × (Bool → k)) (w : List Unit) : k × (Bool → k) :=
  w.foldl (fun state _ => (state.1 + 1, state.2)) s

/-- The full state after a word gives both the observation formula of Example 12.22
and invariance of the private coordinates, in every characteristic. -/
theorem publicRun_eq (s : k × (Bool → k)) (w : List Unit) :
    publicRun s w = (s.1 + (w.length : k), s.2) := by
  induction w generalizing s with
  | nil => simp [publicRun]
  | cons _ w ih =>
    change publicRun (s.1 + 1, s.2) w = _
    rw [ih, List.length_cons, Nat.cast_succ]
    change (s.1 + 1 + (w.length : k), s.2) = _
    rw [add_assoc, add_comm (1 : k)]

/-- Starting at the same public state in Example 12.22, both repairs give the same
observation after every word and remain distinct solutions at zero demand. -/
theorem publicRun_repairs (q : k) (w : List Unit) :
    let a := publicRun (q, pair 1 0) w
    let b := publicRun (q, pair 0 0) w
    a.1 = b.1 ∧ b.1 = q + (w.length : k) ∧ a.2 ≠ b.2 ∧
      Solves (law k) 0 a.2 ∧ Solves (law k) 0 b.2 := by
  simp only [publicRun_eq]
  refine ⟨True.intro, True.intro, ?_, (repairs k).2⟩
  intro h
  have hx : (1 : k) = 0 := congrFun h false
  exact one_ne_zero hx

end SHIGURE.Future
