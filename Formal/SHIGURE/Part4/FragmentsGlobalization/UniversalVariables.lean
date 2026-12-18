import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalPolynomial

/-! # Coordinates adapted to the universal equations

## Implementation notes

The new coefficient ring is the polynomial ring of changes alone.
Keeping the old coefficients fixed would give a different substitution.
Both substitutions act on the entire countable presentation.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial

/-- The inner variables are the changes and the outer variables are the equations. -/
abbrev Q := MvPolynomial ℕ Changes

/-- Solve for the old parameters using changes and independent equation variables. -/
def newParameters : S →ₐ[ℤ] Q :=
  aeval fun n => X n + C (X n - 2 * X (n+1))

/-- Write the original expression in the new variables. -/
def rewriteIn : P →+* Q := eval₂Hom newParameters.toRingHom (fun n => C (X n))

/-- Parameters become sums of equations and differences of changes. -/
theorem newParameters_X (n : ℕ) :
    newParameters (X n) = X n + C (X n - 2 * X (n+1)) := aeval_X _ n

/-- Coefficients use the new parameter values. -/
theorem rewrite_C (p : S) : rewriteIn (C p) = newParameters p := eval₂Hom_C _ _ _

/-- Changes pass to the coefficient algebra. -/
theorem rewrite_X (n : ℕ) : rewriteIn (X n) = C (X n) :=
  eval₂Hom_X' _ _ _

/-- The actual signed relation is now the independent variable. -/
theorem rewrite_f (n : ℕ) : rewriteIn (f n) = X n := by
  rw [f_eq,map_add,map_sub,map_mul,map_ofNat,rewrite_X,rewrite_X]
  rw [rewrite_C]
  change newParameters (X n) - _ + _ = _
  rw [newParameters_X,map_sub,map_mul,map_ofNat]
  abel

/-- Place the changes back in the original ring. -/
def oldChanges : Changes →ₐ[ℤ] P := aeval X

/-- Substitute the original signed equations for the outer variables. -/
def rewriteOut : Q →+* P := eval₂Hom oldChanges.toRingHom f

/-- The inverse substitution retains the change coordinates. -/
theorem oldChanges_X (n : ℕ) : oldChanges (X n) = X n := aeval_X _ n

/-- The inverse reads coefficients as polynomials in the old changes. -/
theorem rewriteOut_C (p : Changes) : rewriteOut (C p) = oldChanges p := eval₂Hom_C _ _ _

/-- Each new variable maps back to the original signed equation. -/
theorem rewriteOut_X (n : ℕ) : rewriteOut (X n) = f n := eval₂Hom_X' _ _ _

end SHIGURE.Universal
