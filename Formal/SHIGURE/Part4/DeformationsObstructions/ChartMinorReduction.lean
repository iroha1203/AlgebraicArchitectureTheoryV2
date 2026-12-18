import Formal.SHIGURE.Part4.HomologicalFoundations.NewtonIteration
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # Reduction of the chosen minor in Theorem 12.21

## Implementation notes

We use the matrix over the prescribed quotient, so that changing the
ideal does not silently change the specified solution. The residue
field alone would lose the other coefficients of a local quotient.
-/

noncomputable section
namespace SHIGURE.SimpleRoot
universe u v w t r z
open MvPolynomial Matrix IsLocalRing
variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]
  (F : ι → MvPolynomial ι R) {N : Ideal R}

open scoped QuotientGroup
open Ideal.Quotient

/-- Evaluate the Jacobian in the given quotient, including the empty matrix. -/
def reducedMatrix (N : Ideal R) (a : ι → R ⧸ N) : Matrix ι ι (R ⧸ N) :=
  Matrix.of fun i j => eval₂ (mk N) a (pderiv j (F i))

omit [Fintype ι] [DecidableEq ι] in
/-- Entries before taking the determinant. -/
theorem reducedMatrix_apply (a : ι → R ⧸ N) (i j : ι) :
    reducedMatrix F N a i j = eval₂ (mk N) a (pderiv j (F i)) := rfl

/-- The determinant at a representative reduces to the given minor. -/
theorem reduce_det (a : ι → R) :
    mk N (jacobian F a).det = (reducedMatrix F N (mk N ∘ a)).det := by
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j =>
    eval₂_comp (mk N) a (pderiv j (F i)))

omit [Fintype ι] [DecidableEq ι] in
/-- Residual vanishing modulo the ideal is independent of representatives. -/
theorem reduces (a : ι → R) :
    (∀ i, eval₂ (mk N) (mk N ∘ a) (F i) = 0) ↔ ∀ i, value F a i ∈ N := by
  apply forall_congr'
  intro i
  rw [← eval₂_comp,Ideal.Quotient.eq_zero_iff_mem]
  rfl

end SHIGURE.SimpleRoot
