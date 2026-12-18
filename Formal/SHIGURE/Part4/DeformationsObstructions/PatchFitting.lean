import Formal.SHIGURE.Part4.DeformationsObstructions.PatchExact

/-! # Fitting ideal of the unlocalized algebra in Theorem 12.21(3) -/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra Extension
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V : Type v} {n : ℕ} (F : Fin n → MvPolynomial V B)

open Fitting
variable [Fintype V]

/-- The intrinsic ideal of the module of relative differentials. -/
def ideal (s : ℕ) : Ideal (Base F) :=
  letI := finite F
  fittingIdeal (Base F) (KaehlerDifferential B (Base F)) s

/-- Compute the Fitting ideal before choosing any particular chart.
Here s denotes the number of free coordinates. -/
theorem fitting (s : ℕ) (h : Fintype.card V = n + s) :
    ideal F s = minors (full F (coords F)) n := by
  letI := finite F
  rw [ideal,fittingIdeal_eq _ _ (omega_surjective F) (exact F),ofMatrix_eq_minors,
    h,Nat.add_sub_cancel,minors_transpose]

end SHIGURE.SmoothPatch
