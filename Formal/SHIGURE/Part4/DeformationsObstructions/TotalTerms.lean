import Formal.SHIGURE.Part4.DeformationsObstructions.TotalDiff

/-! # Leading component and remaining diagonal -/

noncomputable section
namespace SHIGURE.Totalization
open CategoryTheory
universe w

namespace Grid
variable (B : Grid.{w})

/-- Project onto highest cover degree. -/
def first : ∀ n q, B.diag n q →+ B.X n q
  | 0, _ => AddMonoidHom.id _
  | n+1, q => AddMonoidHom.fst (B.X (n+1) q) (B.diag n (q+1))

/-- Read the leading component of a singleton. -/
theorem first_top (n q : ℕ) (a : B.X n q) :
    B.first n q (B.top n q a) = a := by cases n <;> rfl

/-- None of the remaining summands contributes to the first component. -/
theorem first_rest (n q : ℕ) (b : B.diag n (q+1)) :
    B.first (n+1) q (B.rest n q b) = 0 := rfl

/-- Appending the remaining diagonal is injective. -/
theorem rest_injective (n q : ℕ) : Function.Injective (B.rest n q) :=
  fun _ _ h => congrArg (fun x : B.X (n+1) q × B.diag n (q+1) => x.2) h

/-- A positive-degree diagonal splits into the two indicated summands. -/
theorem decompose (n q : ℕ) (z : B.diag (n+1) q) :
    ∃ a b, z = B.top (n+1) q a + B.rest n q b := by
  obtain ⟨a,b⟩ := (show B.X (n+1) q × B.diag n (q+1) from z)
  exact ⟨a,b,Prod.ext (add_zero _).symm (zero_add _).symm⟩

/-- Both contributions of the top summand as a sum in the next diagonal. -/
theorem split_eq (n q : ℕ) (a : B.X n q) :
    B.split n q a = B.top (n+1) q (B.h n q a) +
      B.rest n q (B.top n (q+1) (B.signed n q a)) :=
  Prod.ext (add_zero _).symm (zero_add _).symm

end Grid

end SHIGURE.Totalization
