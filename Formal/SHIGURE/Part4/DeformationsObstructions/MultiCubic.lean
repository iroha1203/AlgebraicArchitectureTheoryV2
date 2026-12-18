import Formal.SHIGURE.Part4.DeformationsObstructions.MultiIso
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiEval

/-! # The cubic law of Example 12.17

## Implementation notes

All four coordinates stay visible through the whole calculation.
Keeping the auxiliary coordinate allows arbitrary corrections to it
in the three-parameter problem and a free square root in the discrete
problem. Setting it to zero at the outset would test fewer solutions.
-/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
namespace Cubic
open MvPolynomial
variable {k : Type u} [CommRing k]

/-- The cubic law including the auxiliary square. -/
def law (x : Fin 4 → k) : k := x 0 * x 1 * x 2 - x 3 ^ 2

/-- The value of the law at the origin is zero. -/
theorem origin : law (0 : Fin 4 → k) = 0 := by
  simp [law]

/-- The three directions, including the negative first coordinate. -/
def axes (k : Type u) [CommRing k] : Fin 3 → Fin 4 → k :=
  ![![-1,0,0,0],![0,1,0,0],![0,0,1,0]]

/-- Retain exactly two of the discrete changes and set y to zero. -/
def discrete (k : Type u) [CommRing k] (i j : Fin 3) : Fin 4 → k :=
  axes k i + axes k j

/-- For the simultaneous discrete change only the fourth coordinate is free. -/
def simultaneous (y : k) : Fin 4 → k := ![-1,1,1,y]

end Cubic

end SHIGURE.Mixed
