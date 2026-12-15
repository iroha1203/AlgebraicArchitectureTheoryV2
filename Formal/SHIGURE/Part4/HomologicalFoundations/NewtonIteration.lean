import Formal.SHIGURE.Part4.HomologicalFoundations.HenselDifference

/-!
# Newton iteration for finite square systems (Appendix C.9, Lemma C.12)

Implementation notes. The matrix inverse is the total operation of mathlib.
The certificate that the determinant is a unit is re-established at every
stage from the initial residual vector, so the recursion itself needs no
extra choices. The error estimates also apply to nilpotent ideals in 12.21.
-/

noncomputable section
namespace SHIGURE.SimpleRoot

open Matrix IsLocalRing MvPolynomial
universe u v
variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]
  (F : ι → MvPolynomial ι R)

/-- C.12, one simultaneous correction of the variables. -/
def newtonStep (a : ι → R) : ι → R :=
  a - (jacobian F a)⁻¹ *ᵥ value F a

/-- C.12, every correction lies in the same ideal as the residual vector. -/
theorem newtonStep_sub_mem {I : Ideal R} {a : ι → R} (h : ∀ i, value F a i ∈ I)
    (j : ι) : newtonStep F a j - a j ∈ I := by
  rw [newtonStep, Pi.sub_apply, sub_right_comm, sub_self, zero_sub, Matrix.mulVec, dotProduct]
  exact I.neg_mem (Submodule.sum_mem _ fun i _ => I.mul_mem_left _ (h i))

/-- C.12, cancellation of the first-order term squares the error ideal. -/
theorem newtonStep_error {I : Ideal R} {a : ι → R} (h : ∀ i, value F a i ∈ I)
    (hu : IsUnit (jacobian F a).det) (i : ι) : value F (newtonStep F a) i ∈ I ^ 2 := by
  have ht := taylor_error F _ _ (newtonStep_sub_mem F h) i
  have e : newtonStep F a - a = -((jacobian F a)⁻¹ *ᵥ value F a) := by
    rw [newtonStep, sub_right_comm, sub_self, zero_sub]
  rw [e, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
    Matrix.one_mulVec, sub_neg_eq_add, sub_add_cancel] at ht
  exact ht

/-- C.12, the full sequence starting at an arbitrary representative. -/
def newton (a : ι → R) : ℕ → ι → R
  | 0 => a
  | n+1 => newtonStep F (newton a n)

variable [IsLocalRing R]

/-- C.12, the initial simple residue vector persists while the order of
the residual ideal doubles at every iteration. -/
theorem newton_estimate {a : ι → R} (h : ∀ i, value F a i ∈ maximalIdeal R)
    (hu : IsUnit (jacobian F a).det) (n : ℕ) :
    residue R ∘ newton F a n = residue R ∘ a ∧
    ∀ i, value F (newton F a n) i ∈ maximalIdeal R ^ (2^n) := by
  induction n with
  | zero => simpa only [newton, pow_zero, pow_one, true_and] using h
  | succ n ih =>
    have hd : IsUnit (jacobian F (newton F a n)).det := by
      rw [← simple_iff_unit, ih.1, simple_iff_unit]
      exact hu
    rw [newton, pow_succ, pow_mul]
    refine ⟨?_, newtonStep_error F ih.2 hd⟩
    apply Eq.trans _ ih.1
    funext i
    apply sub_eq_zero.mp
    rw [Function.comp_apply, Function.comp_apply, ← map_sub, residue_eq_zero_iff]
    exact Ideal.pow_le_self (by positivity : (2:ℕ)^n ≠ 0) (newtonStep_sub_mem F ih.2 i)

end SHIGURE.SimpleRoot
