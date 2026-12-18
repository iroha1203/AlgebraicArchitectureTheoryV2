import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorOriginal
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionEquationLimit

/-! # Theorem 13.5 for the two-term complex of linear state changes -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory Ariadne.Piece
open Exhaustion Exhaustion.Equations
variable {I : Type u} {J : Type v} {A : I → Type w} {B : J → Type t}
  [∀ i, AddCommGroup (A i)] [∀ j, AddCommGroup (B j)]
variable {L : Rows A B} (c : Schedule L)

/-- For the variable-to-equation complex, the comparison constructed
using the same coordinates as the original equations is a quasi-isomorphism. -/
theorem equation_quasi :
    QuasiIso (toTotal (fun n => regrade.obj (part c n))
      (fun n => regrade.map (Equations.transition c n))
      (fun n => regrade.map (projection c n)) (integer_compatible c)) :=
  original_quasi _ _ _ _ (integer_onto c) (regrade_recovers _ _ _ _ (Equations.recovers c))

end SHIGURE.Milnor
