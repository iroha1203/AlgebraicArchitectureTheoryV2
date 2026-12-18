import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalIdeal

/-! # Eliminating the universal parameters via the difference map -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial

/-- An independent polynomial algebra on the changes alone.
It has the same variable names as the parameter algebra. -/
abbrev Changes := MvPolynomial ℕ ℤ

/-- Substitute the difference of consecutive changes for each parameter. -/
def base : S →ₐ[ℤ] Changes := aeval fun n => X n - 2 * X (n+1)

/-- The substitution on the original ambient algebra. -/
def substitute : P →+* Changes := eval₂Hom base.toRingHom X

/-- Effect of the structural substitution on a parameter. -/
theorem base_X (n : ℕ) : base (X n) = X n - 2 * X (n+1) := aeval_X _ n

/-- Coefficients use the structural substitution. -/
theorem substitute_C (p : S) : substitute (C p) = base p := eval₂Hom_C _ _ _

/-- The change coordinates are unchanged. -/
theorem substitute_X (n : ℕ) : substitute (X n) = X n := eval₂Hom_X' _ _ _

/-- Every signed relation vanishes under this substitution. -/
theorem kills : I ≤ RingHom.ker substitute := by
  rw [← span,Ideal.span_le,Set.range_subset_iff]
  intro n
  change substitute (f n) = 0
  rw [f_eq,map_add,map_sub,map_mul,map_ofNat,substitute_C,substitute_X,substitute_X]
  change base (X n) - X n + 2 * X (n+1) = 0
  rw [base_X]
  abel

/-- Eliminate all parameters in the quotient. -/
def eliminate : A →+* Changes := Ideal.Quotient.lift I substitute fun _ h => kills h

/-- No change coordinate is altered by elimination. -/
theorem eliminate_c (n : ℕ) : eliminate (c n) = X n :=
  eval₂Hom_X' _ _ _

/-- The parameters are mapped by the difference map. -/
theorem eliminate_y (n : ℕ) :
    eliminate (algebraMap S A (y n)) = X n - 2 * X (n+1) := by
  rw [parameter,map_sub,map_mul,map_ofNat,eliminate_c,eliminate_c]

end SHIGURE.Universal
