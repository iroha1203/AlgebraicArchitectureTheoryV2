import Formal.SHIGURE.Part6.RepairObservation.Linear.Equation

/-! # Evaluating the affine right hand side

Theorem 21.3.

## Implementation notes

Keep the evaluation rules over the original commutative ring. A change of
the constant term to zero gives precisely the linear map used to compare
two inputs. These rules also apply before taking finite field coordinates.
-/

namespace SHIGURE.Correction

variable {R V H Y : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] (E : Correction R V H Y)

/-- The evaluation at an input includes the known constant term. -/
theorem rhs_apply (v : V) : E.rhs v = E.b + E.B v := rfl

/-- Setting the offset to zero gives the linear part on a displacement. -/
theorem homogeneous_rhs (v : V) :
    ({ E with b := 0 } : Correction R V H Y).rhs v = E.B v := by
  rw [rhs_apply, zero_add]

end SHIGURE.Correction
