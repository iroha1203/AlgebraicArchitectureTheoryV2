import Formal.SHIGURE.Part6.OverwritePareto.Network.Laws
import Formal.SHIGURE.Part6.RepairObservation.Linear.Output

/-! # Numerical output for a prescribed overwrite

## Implementation notes

Theorem 21.28 uses the validity relation of §21.3 on the three operators
of (21.19). Its answer contains precisely one value per designated edge,
or the failure symbol. Using a variable set in the answer would give
the different problem of Definition 21.31. Face alignment is used only
to relate the computed equation to the primitive operations.
-/

namespace SHIGURE.Ariadne.Network.Primitives
open Quiver
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))

/-- The affine equation (21.20) on the columns of the prescribed edge set. -/
def overwriteSystem : Correction R P (↥K → A) (W.F → A) where
  D := D.overwriteD K
  B := D.overwriteB K
  b := D.overwriteBase K

/-- The numerical test uses the retained edges and comparisons of (21.19). -/
theorem overwriteSystem_rhs (v : P) :
    (D.overwriteSystem K).rhs v = D.overwriteBase K + D.overwriteB K v := rfl

variable (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))

include align in
/-- Theorem 21.28. The concrete answer is accepted exactly when its
substitution satisfies every original face at every state. -/
theorem overwrite_valid_some (v : P) (a : ↥K → A) :
    (D.overwriteSystem K).Valid v (some a) ↔ D.Laws K a v :=
  ((D.overwriteSystem K).valid_some v a).trans (D.laws_iff K align a v).symm

include align in
/-- Theorem 21.28. Solvability of the calculated system is the existence
of some assignment on this very set, including the empty designation. -/
theorem overwrite_solvable_iff (v : P) :
    (D.overwriteSystem K).Solvable v ↔ ∃ a, D.Laws K a v :=
  exists_congr fun a => (D.laws_iff K align a v).symm

include align in
/-- Theorem 21.28. Failure is correct only when every assignment fails. -/
theorem overwrite_valid_none (v : P) :
    (D.overwriteSystem K).Valid v none ↔ ¬ ∃ a, D.Laws K a v :=
  ((D.overwriteSystem K).valid_none v).trans (D.overwrite_solvable_iff K align v).not

end SHIGURE.Ariadne.Network.Primitives
