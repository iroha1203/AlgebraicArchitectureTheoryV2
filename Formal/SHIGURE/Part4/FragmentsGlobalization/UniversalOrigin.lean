import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalKernel

/-! # The specified reduced point of the universal family -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial TrivSqZeroExt
open scoped DualNumber
variable (a : ℕ → ℤ)

/-- The zero sequence satisfies the reduced equations. -/
def zeroPoint : Protocol.Points (algebraMap S ℤ ∘ y) := by
  refine ⟨0,fun n => ?_⟩
  change (0 : ℤ) - 2 * 0 = eval (fun _ : ℕ => (0 : ℤ)) (X n)
  rw [eval_X,mul_zero,sub_zero]

/-- The actual point in the zero-parameter fiber. -/
def origin : A →ₐ[S] ℤ := (Protocol.algebraPoints y ℤ).symm zeroPoint

/-- The specified point sets every change coordinate to zero. -/
theorem origin_c (n : ℕ) : origin (c n) = 0 := by
  change (Protocol.algebraPoints y ℤ origin).val n = 0
  rw [origin,Equiv.apply_symm_apply]
  rfl

/-- A lift of the actual reduced algebra point. -/
abbrev Lifts := {p : A →ₐ[S] Thick a // (reduce a).comp p = origin}

/-- Testing the reductions of all coordinates detects equality of algebra maps. -/
theorem lift_iff (p : A →ₐ[S] Thick a) :
    (reduce a).comp p = origin ↔ ∀ n, reduce a (p (c n)) = 0 := by
  constructor
  · intro h n
    exact (DFunLike.congr_fun h (c n)).trans (origin_c n)
  · intro h
    apply (Protocol.algebraPoints y ℤ).injective
    apply Subtype.ext
    funext n
    exact (h n).trans (origin_c n).symm

end SHIGURE.Universal
