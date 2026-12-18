import Mathlib.Algebra.MvPolynomial.CommRing
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiData
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Eval

/-! # The polynomial quotients in Setting 12.15 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open TrivSqZeroExt
open scoped DualNumber
variable (k : Type u) [CommRing k]

open scoped Ideal.Quotient
open MvPolynomial

/-- Relations kill only the squares of the individual parameters. -/
def powers (n : ℕ) : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (Set.range fun i => (X i : MvPolynomial (Fin n) k) ^ 2)

/-- The indicated polynomial quotient on n labelled variables. -/
abbrev Variables (n : ℕ) := MvPolynomial (Fin n) k ⧸ powers k n

/-- The class of a parameter. -/
def parameter {n : ℕ} (i : Fin n) : Variables k n := Ideal.Quotient.mk _ (X i)

/-- The defining equation on each parameter. -/
theorem square {n : ℕ} (i : Fin n) : parameter k i * parameter k i = 0 := by
  rw [parameter,← map_mul,← pow_two,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_range_self (f := fun j => (X j : MvPolynomial (Fin n) k) ^ 2) i)

variable {k} {n : ℕ} {A : Type v} [CommRing A] [Algebra k A]

/-- The algebra map defined by a family of independent square-zero images. -/
def assign (x : Fin n → A) (h : ∀ i, x i * x i = 0) : Variables k n →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ (aeval x) (by
    suffices d : powers k n ≤ RingHom.ker (aeval (R := k) x) from fun _ m => d m
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change aeval (R := k) x (X i ^ 2) = 0
    rw [map_pow,aeval_X,pow_two,h])

/-- The value of each parameter under that map. -/
theorem assign_parameter (x : Fin n → A) (h : ∀ i, x i * x i = 0) (i : Fin n) :
    assign x h (parameter k i) = x i := aeval_X x i

end SHIGURE.Mixed
