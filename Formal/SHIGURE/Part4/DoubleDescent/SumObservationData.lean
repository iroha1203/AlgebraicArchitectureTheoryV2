import Formal.SHIGURE.Part4.DoubleDescent.SupportCoverReferences
import Mathlib.Algebra.Group.Basic

/-! # The observation and the two local projections of Example 10.9

## Implementation notes

Work with the functions on the entire state carrier. Before specializing
to abelian groups, track exactly where the two translations must commute.
The two independent local observations read different coordinates
out of the common state space, so each has its own preservation equation.
-/

namespace SHIGURE.SumObservation
universe u
variable {A : Type u} [AddGroup A]

/-- The single observed value in Example 10.9. -/
def observe (p : A × A) : A := p.1 + p.2

/-- The specified change of the two variables. -/
def translate (a b : A) (p : A × A) : A × A := (p.1 + a, p.2 + b)

/-- Preserving the joint observation tests the sum and commutation with
all possible values of the second input. -/
theorem preserve_iff_central (a b : A) :
    observe ∘ translate a b = observe ↔ a + b = 0 ∧ ∀ y, a + y = y + a := by
  constructor
  · intro h
    have p (y : A) : a + (y + b) = y := by
      simpa [observe, translate] using congrFun h (0,y)
    have e : a + b = 0 := by simpa using p 0
    refine ⟨e, fun y => add_right_cancel (b := b) ?_⟩
    rw [add_assoc, p, add_assoc, e, add_zero]
  · rintro ⟨e,k⟩
    funext ⟨x,y⟩
    change x + a + (y + b) = x + y
    rw [add_assoc, ← add_assoc a, k, add_assoc y, e, add_zero]

/-- If each piece fixes its own input as observation, both corrections vanish. -/
theorem projections_iff (a b : A) :
    (Prod.fst ∘ translate a b = Prod.fst ∧ Prod.snd ∘ translate a b = Prod.snd) ↔
      a = 0 ∧ b = 0 := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨by simpa [translate] using congrFun h (0,0),
      by simpa [translate] using congrFun k (0,0)⟩
  · rintro ⟨rfl,rfl⟩
    constructor <;> funext p <;> simp [translate]

end SHIGURE.SumObservation
