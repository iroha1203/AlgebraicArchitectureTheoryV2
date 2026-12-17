import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Field.Defs

/-! # Incremental Gaussian elimination in Theorem 11.7

## Implementation notes

Store the evolving solution as a linear function of the right hand side.
The remaining columns are the original generators corrected to vanish
on the rows already processed. A pivot divides by its nonzero entry and
eliminates the new row from the remaining columns. Retaining these maps
instead of mutating an augmented matrix also yields a section on the
image and a projection to the kernel. Lists give the iteration order.
-/

namespace SHIGURE.Ariadne.Eliminate
universe o u v
variable {k : Type o} [Field k] {X : Type u} {Y : Type v}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  (D : X →ₗ[k] Y) (T : Y →ₗ[k] X)

/-- Theorem 11.7, step 5. Recover equality using the given zero test
and subtraction, so DecidableEq below needs no ordering or enumeration. -/
def equality (test : ∀ a : k, Decidable (a = 0)) : DecidableEq k :=
  fun x y => match test (x - y) with
  | isTrue h => isTrue (sub_eq_zero.mp h)
  | isFalse h => isFalse (fun e => h (sub_eq_zero.mpr e))

/-- Step 5. Subtract the part solved by T from a column of the
internal block, preserving the earlier homogeneous equations. -/
def residual : X →ₗ[k] X := LinearMap.id - T.comp D

/-- Step 5. Compute the discrepancy for the next coordinate form a
from the current transformation of right hand sides. -/
def errorRow (a : Y →ₗ[k] k) : Y →ₗ[k] k := a - (a.comp D).comp T

/-- Step 5. Add the row discrepancy times the normalized column.
The pivot search certifies that the scalar used here is nonzero. -/
def pivot (a : Y →ₗ[k] k) (x : X) : Y →ₗ[k] X :=
  let v := residual D T x
  T + (errorRow D T a).smulRight ((a (D v))⁻¹ • v)

variable [DecidableEq k]

/-- Step 5. The supplied finite source basis bounds the search for
a pivot whose entry passes the field zero test. -/
def pick (cols : List X) (a : Y →ₗ[k] k) : Option X :=
  cols.find? (fun x => decide (a (D (residual D T x)) ≠ 0))

/-- Theorem 11.7, step 5. One row update using a spanning list.
A dependent row leaves the current map unchanged. -/
def advance (cols : List X) (a : Y →ₗ[k] k) : Y →ₗ[k] X :=
  match pick D T cols a with
  | none => T
  | some x => pivot D T a x

/-- Theorem 11.7, step 5. Process the coordinate rows in order from
the zero map. The outer fold consumes one row at a time and each
inner search consumes at most the supplied list of columns. -/
def solve (cols : List X) (rows : List (Y →ₗ[k] k)) : Y →ₗ[k] X :=
  rows.foldl (fun t a => advance D t cols a) 0

end SHIGURE.Ariadne.Eliminate
