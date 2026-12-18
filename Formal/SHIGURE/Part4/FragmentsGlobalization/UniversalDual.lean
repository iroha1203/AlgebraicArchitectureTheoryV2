import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalIdeal
import Mathlib.Algebra.DualNumber

/-! # The specified square-zero extension in Proposition 13.7

## Implementation notes

The index on Thick separates the algebra structures for different
integer sequences. Working with the underlying ring alone would omit the
prescribed values of the parameters and change the lifting problem.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial TrivSqZeroExt
open scoped DualNumber
variable (a : ℕ → ℤ)

/-- Index the dual numbers by the chosen base change. -/
def Thick (_ : ℕ → ℤ) := DualNumber ℤ

/-- The underlying ring does not change with the parameters. -/
instance thickRing : CommRing (Thick a) := inferInstanceAs (CommRing (DualNumber ℤ))

/-- The purely infinitesimal coefficient of a change. -/
def infinitesimal (m : ℤ) : Thick a := (inr m : DualNumber ℤ)

/-- The value is precisely the scalar multiple of epsilon. -/
theorem multiple (m : ℤ) : (show DualNumber ℤ from infinitesimal a m) = m • ε :=
  DualNumber.inr_eq_smul_eps m

/-- Fix the prescribed base change on all universal parameters. -/
instance thickAlgebra : Algebra S (Thick a) :=
  (aeval (R := ℤ) (fun n => infinitesimal a (a n))).toRingHom.toAlgebra

/-- The reduction takes every universal parameter to zero. -/
scoped instance reducedAlgebra : Algebra S ℤ :=
  (eval (fun _ : ℕ => (0 : ℤ))).toAlgebra

/-- The coefficient action on each generator. -/
theorem variable_value (n : ℕ) : algebraMap S (Thick a) (y n) = infinitesimal a (a n) :=
  aeval_X (R := ℤ) (fun i => infinitesimal a (a i)) n

/-- Reduction forgets the infinitesimal coordinate. -/
def reduce : Thick a →ₐ[S] ℤ :=
  { (fstHom ℤ ℤ ℤ).toRingHom with
    commutes' := by
      have e : (fstHom ℤ ℤ ℤ).toRingHom.comp (algebraMap S (Thick a)) = algebraMap S ℤ := by
        apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
        intro n
        rw [RingHom.comp_apply,show X n = y n from rfl]
        exact (congrArg (fun z : Thick a => (show DualNumber ℤ from z).fst)
          (variable_value a n)).trans
          (show (0 : ℤ) = eval (fun _ : ℕ => (0 : ℤ)) (X n) by rw [eval_X])
      exact DFunLike.congr_fun e }

end SHIGURE.Universal
