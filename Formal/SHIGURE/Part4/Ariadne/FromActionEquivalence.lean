import Formal.SHIGURE.Part4.Ariadne.FromActionForget
import Formal.SHIGURE.Part4.Ariadne.FromActionSolution
import Formal.SHIGURE.Part4.Ariadne.RepairInverse

/-! # From the conditional family to physical repairs in Proposition 11.5a

## Implementation notes

Only essential surjectivity needs a way to supply a presentation label.
The two instances use the trivial label and the zero vertex change.
All existing objects and comparisons are read using their actual functions,
independently of that choice.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace ActionRule
open ActionData
variable {W : Type s}
open CategoryTheory.Limits SemanticChanges ConstrainedChanges
attribute [local instance] output

variable (H : Frame K R) (L : Layout K) (S : Set L.Candidate)

/-- Equivalence to physical repairs by evaluation at all origins, followed
by the explicit realization of Theorem 11.5. -/
def toRepairs (w : W) : Family H L S W ≌ Repair H L S := by
  letI := forgetWitnesses_isEquivalence H L S W
  letI := solve_isEquivalence H L S w
  exact ((forgetWitnesses H L S W).asEquivalence.trans
    (solve H L S W).asEquivalence).trans (solutionEquivalence H L S).symm

/-- Proposition 11.5a with a strict fixed identification. -/
def strictRecovery : Family H L S Unit ≌ Repair H L S :=
  toRepairs H L S ()

/-- Proposition 11.5a with an additional label for the vertex change. -/
def recordedRecovery : Family H L S R.C0 ≌ Repair H L S :=
  toRepairs H L S (0 : R.C0)

/-- Each recovered edge uses exactly the correction read at its origin. -/
theorem toRepairs_op (w : W) (A : Family H L S W) (e : Edge V) :
    ((toRepairs H L S w).functor.obj A).op e =
      R.base e ≫ R.act (A.fst.fst.obj.op e 0) := rfl

/-- The physical comparison acts by the actual kernel element read at the origin. -/
theorem toRepairs_app (w : W) {A B : Family H L S W} (f : A ⟶ B) (x : V) :
    ((toRepairs H L S w).functor.map f).app x = R.vertical (f.fst.fst.hom.raw.app x 0) := rfl

/-- The inverse on comparisons restores every value of the active function. -/
theorem recover_app (w : W) {A B : Family H L S W}
    (g : (toRepairs H L S w).functor.obj A ⟶ (toRepairs H L S w).functor.obj B)
    (x : V) (b : R.A x) :
    (((toRepairs H L S w).fullyFaithfulFunctor.homEquiv (X := A) (Y := B)).symm g).fst.fst.hom.raw.app x b =
      b + g.vertex x := by
  obtain ⟨f, rfl⟩ := ((toRepairs H L S w).fullyFaithfulFunctor.homEquiv (X := A) (Y := B)).surjective g
  rw [Equiv.symm_apply_apply]
  exact f.fst.fst.hom.raw.translation x b

end ActionRule
end SHIGURE.Ariadne
