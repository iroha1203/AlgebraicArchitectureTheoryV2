import Formal.SHIGURE.Part4.DeformationsObstructions.ChartMinorReduction

/-! # Pulling congruences back through the difference matrix in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SimpleRoot
universe u v w t r z
open MvPolynomial Matrix IsLocalRing
variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]
  (F : ι → MvPolynomial ι R) {N : Ideal R}

open scoped QuotientGroup
open Ideal.Quotient

/-- In a single simple fiber an output congruence for any smaller
ideal already implies the input congruence. -/
theorem pull_difference (hu : ∀ x : R, IsUnit (mk N x) → IsUnit x)
    {a b : ι → R} (h : mk N ∘ a = mk N ∘ b)
    (hd : IsUnit (jacobian F b).det)
    {I : Ideal R} (he : ∀ i, value F a i - value F b i ∈ I) :
    ∀ i, a i - b i ∈ I := by
  have hh (i : ι) : a i - b i ∈ N := Ideal.Quotient.eq.mp (congrFun h i)
  obtain ⟨H,e,hm⟩ := difference_matrix F a b hh
  have hm' : (mk N).mapMatrix H = (mk N).mapMatrix (jacobian F b) :=
    Matrix.ext fun i j => Ideal.Quotient.eq.mpr (hm i j)
  have hinv : IsUnit H.det := by
    apply hu
    rw [RingHom.map_det, hm', ← RingHom.map_det]
    exact hd.map _
  have eq : a - b = H⁻¹ *ᵥ (value F a - value F b) := by
    rw [e,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul H hinv,Matrix.one_mulVec]
  intro i
  rw [← Pi.sub_apply,eq,Matrix.mulVec,dotProduct]
  exact Submodule.sum_mem _ fun j _ => I.mul_mem_left _ (he j)

end SHIGURE.SimpleRoot
