import Formal.SHIGURE.Part4.DeformationsObstructions.RequestCriterion

/-! # Repairs of the private coordinates in Example 12.22

## Implementation notes

The two private variables use Boolean indices, leaving a singleton
for the demand. This gives the two blocks of Proposition 12.20 with
the same choice of internal and external coordinates at both repairs.
-/

noncomputable section
namespace SHIGURE.Future
universe u v w t r z
open MvPolynomial Request FirstOrder Jet
variable (k : Type u) [Field k]

/-- The two internal coordinates precede the single prescribed parameter. -/
def law (_ : Unit) : MvPolynomial (Bool ⊕ Unit) k :=
  X (.inl false) * X (.inl true) - X (.inr ())

/-- A pair of internal coordinates, in the order x,y. -/
def pair {R : Type*} (x y : R) (i : Bool) : R := if i then y else x

/-- At zero demand the exact solution condition is the vanishing product. -/
theorem solves (x y : k) : Solves (law k) 0 (pair x y) ↔ x * y = 0 := by
  simp [Solves,law,pair]

/-- The original entry is invalid, and both replacements repair it. -/
theorem repairs :
    ¬ Solves (law k) 0 (pair 1 1) ∧ Solves (law k) 0 (pair 1 0) ∧
      Solves (law k) 0 (pair 0 0) := by
  simp [solves]

end SHIGURE.Future
