import Formal.SHIGURE.Part4.Ariadne.PathCountClasses
import Formal.SHIGURE.Part4.Ariadne.PathCountObjects
import Formal.SHIGURE.Part4.Ariadne.PathCountStrict

/-! # The two identical tables in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

/-- The permission sets are ordered as in Example 11.15. -/
def columns (f : Set design.Candidate → Nat) :=
  (f ∅, f {left}, f {right}, f Set.univ)

/-- The global object and class columns for the four scopes. -/
theorem path_table :
    columns (fun S => Nat.card (Repairs S)) = (1,3,3,9) ∧
    columns (fun S => Nat.card (Components diagram design S)) = (1,3,3,3) := by
  obtain ⟨a,b,c,d⟩ := object_counts
  constructor
  · exact Prod.ext a (Prod.ext b (Prod.ext c d))
  · exact Prod.ext ((Nat.card_congr (rigidClasses ∅ (.inl (by simp)))).trans a)
      (Prod.ext ((Nat.card_congr (rigidClasses {left} (.inr (by simp [distinct.symm])))).trans b)
        (Prod.ext ((Nat.card_congr (rigidClasses {right} (.inl (by simp [distinct])))).trans c)
          ((Nat.card_congr fullClasses).trans (Nat.card_zmod 3))))

/-- Theorem 11.7 with both actual charts gives exactly the same two
columns, including the one class when neither edge is allowed. -/
theorem strict_table :
    columns (fun S => Nat.card (Joined S)) = (1,3,3,9) ∧
    columns (fun S => Nat.card (JoinedClasses S)) = (1,3,3,3) := by
  rw [show (fun S => Nat.card (Joined S)) = fun S => Nat.card (Repairs S) from
      funext fun S => Nat.card_congr (joinObjects S),
    show (fun S => Nat.card (JoinedClasses S)) = fun S => Nat.card (Components diagram design S)
      from funext fun S => Nat.card_congr (joinClasses S)]
  exact path_table

end SHIGURE.Ariadne.TwoStep
