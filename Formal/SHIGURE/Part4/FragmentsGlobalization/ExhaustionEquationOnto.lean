import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionEquationTower
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionCoordinates

/-! # Degreewise surjectivity of the equation tower in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Ariadne.Piece
namespace Equations
variable {I : Type u} {J : Type v} {A : I → Type w} {B : J → Type t}
  [∀ i, AddCommGroup (A i)] [∀ j, AddCommGroup (B j)]
variable {L : Rows A B} (c : Schedule L)

/-- Lift the extension of one component to the common universe. -/
theorem extend_onto {U W : Set I} (incl : U ⊆ W) :
    Function.Surjective (Ariadne.Four.raised.{r} (res A incl)) := by
  intro x
  obtain ⟨y,e⟩ := res_surjective A incl x.down
  exact ⟨⟨y⟩,congrArg ULift.up e⟩

/-- Newly added variables and equations can each be filled with zeros. -/
theorem onto (n b : ℕ) : Function.Surjective ((transition c n).f b) := by
  match b with
  | 0 => exact extend_onto (A := A) (c.inc (Nat.le_succ n))
  | 1 => exact extend_onto (A := B) (c.more (Nat.le_succ n))
  | _ + 2 => exact fun x => ⟨x,rfl⟩

/-- The tower over the integers has the same surjectivity property. -/
theorem integer_onto (n : ℕ) (b : ℤ) :
    Function.Surjective ((regrade.map (transition c n)).f b) :=
  regrade_onto _ (onto c n) b

end Equations

end SHIGURE.Exhaustion
