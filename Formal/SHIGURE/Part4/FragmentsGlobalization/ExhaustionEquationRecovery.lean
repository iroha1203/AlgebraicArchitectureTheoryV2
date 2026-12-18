import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionEquationOnto
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionProduct
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRecovery

/-! # Unique recovery of the linear change in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Ariadne.Piece
namespace Equations
variable {I : Type u} {J : Type v} {A : I → Type w} {B : J → Type t}
  [∀ i, AddCommGroup (A i)] [∀ j, AddCommGroup (B j)]
variable {L : Rows A B} (c : Schedule L)

/-- Recover the two products independently. The compatibility of their
differentials has been checked on the original rows. -/
theorem recovers (b : ℕ) :
    Recovers ((full L).X b) (fun n => (part c n).X b)
      (fun n => (transition c n).f b) (fun n => (projection c n).f b) := by
  match b with
  | 0 => exact product_recovers.{_,_,max u v w t} A c.inc c.seen
  | 1 => exact product_recovers.{_,_,max u v w t} B c.more c.tested
  | _ + 2 =>
    intro x _
    exact ⟨PUnit.unit,fun _ => Subsingleton.elim (α := PUnit) _ _,
      fun _ _ => Subsingleton.elim (α := PUnit) _ _⟩

/-- The equations for the integer-graded cone. -/
theorem integer_compatible (n : ℕ) :
    regrade.map (projection c (n+1)) ≫ regrade.map (transition c n) =
      regrade.map (projection c n) :=
  (regrade.map_comp _ _).symm.trans (congrArg regrade.map (compatible c n))

end Equations

end SHIGURE.Exhaustion
