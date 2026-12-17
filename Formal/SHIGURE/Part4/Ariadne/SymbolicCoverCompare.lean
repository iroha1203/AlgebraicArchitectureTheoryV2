import Formal.SHIGURE.Part4.Ariadne.SymbolicFiberInverse

/-! # Comparing the retrieved block maps in Theorem 11.11

## Implementation notes

The chart uses the actual system computed from the operations.
Its identification with the system at a parameter must be established
on the four linear maps and the right hand side. Transport by this
equality keeps the original choice of section, avoiding a second
basis computation at the observed value.
-/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber CategoryTheory
universe o u v w t i
variable {k : Type o} [Field k]
  {X : Type u} {Z : Type v} {V : Type w} {B : Type t} {P : Type i}
  [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
  [AddCommGroup P] [Module k P]
  (S : System k X Z V B) (M : P →ₗ[k] V) (s : Blocks.Section S.D) (p : P)
  {T : System k X Z V B} (h : atValue S M p = T)

/-- Reuse the chosen section after identifying the block equations. -/
def sectionAt : Blocks.Section T.D := by
  subst T
  exact s

/-- Evaluation in the actual coordinates. -/
def toActual : Layer S M s p ⥤ Object T (sectionAt S M s p h) := by
  subst T
  exact evaluate S M s p

/-- Place actual coordinates over the observed value. -/
def fromActual : Object T (sectionAt S M s p h) ⥤ Layer S M s p := by
  subst T
  exact record S M s p

/-- Evaluation recovers the whole original object and every label. -/
theorem from_to : fromActual S M s p h ⋙ toActual S M s p h = 𝟭 _ := by
  subst T
  exact record_evaluate S M s p

/-- All points and arrows of the symbolic fiber are recovered. -/
theorem to_from : toActual S M s p h ⋙ fromActual S M s p h = 𝟭 _ := by
  subst T
  exact evaluate_record S M s p

end SHIGURE.Ariadne.Symbolic
