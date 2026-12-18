import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRun

/-! # The two-term tower of Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Ariadne.Piece
namespace Equations
variable {I : Type u} {J : Type v} {A : I → Type w} {B : J → Type t}
  [∀ i, AddCommGroup (A i)] [∀ j, AddCommGroup (B j)]
variable {L : Rows A B} (c : Schedule L)

/-- All variables and equations. -/
abbrev full (L : Rows A B) := Two.bundle (global L)

/-- The same differential on each closed stage. -/
abbrev part (n : ℕ) := Two.bundle (localMap c n)

/-- The comparison from all coordinates. -/
def projection (n : ℕ) : full L ⟶ part c n :=
  Two.map _ _ _ _ (cut_global c n)

/-- Forget the coordinates newly added at the next stage. -/
def transition (n : ℕ) : part c (n+1) ⟶ part c n :=
  Two.map _ _ _ _ (res_local c (Nat.le_succ n))

/-- Projecting in two steps gives the same cochain map. -/
theorem compatible (n : ℕ) :
    projection c (n+1) ≫ transition c n = projection c n := by
  apply HomologicalComplex.hom_ext
  intro b
  match b with
  | 0 | 1 | _ + 2 => rfl

end Equations

end SHIGURE.Exhaustion
