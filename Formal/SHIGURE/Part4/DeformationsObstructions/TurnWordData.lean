import Formal.SHIGURE.Part4.DeformationsObstructions.TurnAtomPresentation

/-! # Evaluation of words by the original permutations -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable {A B : Set (V ⊕ E)}
open FreeAbelianGroup

/-- Evaluate a word by performing the corresponding rotations. -/
def perform (m : ℕ) (A : Set (V ⊕ E)) :
    FreeAbelianGroup (atoms m A) →+ Additive (atoms m A) :=
  FreeAbelianGroup.lift Additive.ofMul

/-- Evaluation of a single letter is the original family. -/
theorem perform_of (x : atoms m A) : (perform m A (of x)).toMul = x :=
  congrArg Additive.toMul (FreeAbelianGroup.lift_apply_of Additive.ofMul x)

end Graph
end SHIGURE.Rotation
