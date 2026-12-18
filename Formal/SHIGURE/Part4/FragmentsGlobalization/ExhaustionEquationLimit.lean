import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionEquationRecovery
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionLimit
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionProjections

/-! # The inverse limit of the linear state changes in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Ariadne.Piece
namespace Equations
variable {I : Type u} {J : Type v} {A : I → Type w} {B : J → Type t}
  [∀ i, AddCommGroup (A i)] [∀ j, AddCommGroup (B j)]
variable {L : Rows A B} (c : Schedule L)

/-- The global variable-to-equation complex is the limit of the stages. -/
def iso : regrade.obj (full L) ≅ CountableTower.Tower.limitComplex
    (fun n => regrade.obj (part c n)) (fun n => regrade.map (transition c n)) :=
  limitIso _ (fun n => regrade.map (projection c n)) (integer_compatible c)
    (regrade_recovers _ _ _ _ (recovers c))

/-- Evaluation on every stage is given by the original restrictions. -/
theorem iso_evaluate (n : ℕ) :
    (iso c).hom ≫ evaluate (D := fun k => regrade.obj (part c k))
      (fun k => regrade.map (transition c k)) n =
      regrade.map (projection c n) := by
  rw [iso,limitIso_hom,comparison_evaluate]

end Equations

end SHIGURE.Exhaustion
