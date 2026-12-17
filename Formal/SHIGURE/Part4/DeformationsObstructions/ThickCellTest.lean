import Formal.SHIGURE.Part4.DeformationsObstructions.ThickScript
import Formal.SHIGURE.Part4.DeformationsObstructions.ThickWordTest

/-! # Parallel paths with agreeing and conflicting linear cores -/

noncomputable section
namespace SHIGURE.AffineReduction
open TensorProduct
universe u v w t
open Ariadne Quiver

namespace Test

/-- Compare a path with the fixed translate-then-negate word. -/
def compareWith (p : Path () ()) : Cells.{0,0,0,0} Unit where
  F := Unit
  src _ := ()
  tgt _ := ()
  left _ := forward
  right _ := p
  G := Empty
  start := Empty.elim
  finish := Empty.elim
  initial g := g.elim
  final g := g.elim
  upper g := g.elim
  lower g := g.elim

/-- The two orders give the same core despite their different translations. -/
theorem linear_agrees : signs.Aligned (compareWith backward) := by
  intro f
  apply LinearEquiv.ext
  intro x
  rfl

/-- Replacing the other word with the identity spoils linear agreement. -/
theorem linear_fails : ¬ signs.Aligned (compareWith .nil) := by
  intro h
  have e := DFunLike.congr_fun (h ()) (1 : ℤ)
  exact (by decide : (-1 : ℤ) ≠ 1) e

/-- The first differential detects the two distinct translation sums. -/
theorem difference_two :
    signs.d1 (compareWith backward) (fun e => if e.2.2 then 0 else (1 : ℤ)) () = (-2 : ℤ) := by
  change -(1 : ℤ) + 0 - (0 + 1) = -2
  decide

end Test

end SHIGURE.AffineReduction
