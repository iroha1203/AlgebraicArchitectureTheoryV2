import Formal.SHIGURE.Part4.DeformationsObstructions.TurnShiftOrbit
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnRingTest

/-! # Zero and nonzero translations of genuine lifts -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
namespace Test
variable (m : ℕ) [NeZero m]

/-- The actual one-vertex graph with no edge constraints. -/
def loneGraph : Graph Unit Empty := ⟨Empty.elim,Empty.elim⟩

/-- A solution of the original equation system on the singleton. -/
def loneZero : loneGraph.Lift (fun _ => (0 : ZMod m)) (piece lone ()).val :=
  ⟨fun _ => 0,fun e => nomatch e⟩

local notation "move" => loneGraph.translate (fun _ => (0 : ZMod m)) lone (op (piece lone ()))
local notation "actual" => Saga.Equations.residual (equations m lone) (op (piece lone ()))

/-- Shifting by a full period preserves the given zero lift. -/
theorem period_fixes :
    move (actual (write (piece lone ()).val (m : ℤ)) () ()) (loneZero m) = loneZero m := by
  rw [period_zero]
  apply Subtype.ext
  funext v
  rw [translate_apply,map_zero]
  exact zero_add _

/-- A unit shift gives a different solution. -/
theorem unit_moves (h : 2 ≤ m) :
    move (actual (write (piece lone ()).val (1 : ℤ)) () ()) (loneZero m) ≠ loneZero m := by
  intro e
  have eq := loneGraph.free (fun _ => (0 : ZMod m)) lone (op (piece lone ())) (loneZero m)
    (e.trans (period_fixes m).symm)
  rw [period_zero] at eq
  exact one_survives m h eq

end Test

end Graph
end SHIGURE.Rotation
