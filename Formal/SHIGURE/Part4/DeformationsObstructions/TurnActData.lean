import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordRestriction
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnUniformRatio
import Mathlib.Algebra.AddTorsor.Defs

/-! # Repair words act on the original cyclic states -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable {A B : Set (V ⊕ E)}
variable {G : Graph V E} {c : E → ZMod m}
open FreeAbelianGroup

/-- Multiply by a single supported atom on the left at every vertex.
Uniformity and commutativity preserve the original law. -/
def moveBy (s : atoms m A) (x : G.State c A) : G.State c A := by
  refine ⟨fun i => s.val i * x.val i,fun d hd hs ht => ?_⟩
  dsimp only
  rw [x.property d hd hs ht,s.property ⟨G.dst d,ht⟩ ⟨G.src d,hs⟩,
    ← mul_assoc,commute _ (turn (c d)),mul_assoc]

/-- The word acts by the actual composition of its letters. -/
def act (w : FreeAbelianGroup (atoms m A)) (x : G.State c A) : G.State c A :=
  moveBy (perform m A w).toMul x

/-- Pointwise formula for the state action. -/
theorem act_apply (w : FreeAbelianGroup (atoms m A)) (x : G.State c A) (v : Point A) :
    (act w x).val v = (perform m A w).toMul.val v * x.val v := rfl

/-- The generator action is exactly the original permutation family. -/
theorem act_of (s : atoms m A) (x : G.State c A) : act (of s) x = moveBy s x := by
  rw [act,perform_of]

/-- The action before passing to the semantic quotient of Theorem 12.6. -/
def wordAction (G : Graph V E) (c : E → ZMod m) (A : Set (V ⊕ E)) :
    AddAction (FreeAbelianGroup (atoms m A)) (G.State c A) where
  vadd := act
  zero_vadd x := by
    apply Subtype.ext
    funext v
    change (act 0 x).val v = x.val v
    rw [act_apply,map_zero,toMul_zero]
    exact one_mul _
  add_vadd g h x := by
    apply Subtype.ext
    funext v
    change (act (g+h) x).val v = (act g (act h x)).val v
    rw [act_apply,act_apply,act_apply,map_add,toMul_add]
    exact mul_assoc _ _ _

end Graph
end SHIGURE.Rotation
