import Formal.SHIGURE.Part4.DeformationsObstructions.ChartDifference

/-! # Lifting a specified simple root in Theorem 12.21 -/

noncomputable section
namespace SHIGURE.SimpleRoot
universe u v w t r z
open MvPolynomial Matrix IsLocalRing
variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]
  (F : ι → MvPolynomial ι R) {N : Ideal R}

open scoped QuotientGroup
open Ideal.Quotient

/-- Reduce the lifting problem to exact roots near a representative.
The inverse difference matrix supplies uniqueness in the original fiber. -/
theorem lift_of_near (hu : ∀ x : R, IsUnit (mk N x) → IsUnit x)
    (near : ∀ a, (∀ i, value F a i ∈ N) → IsUnit (jacobian F a).det →
      ∃ b, mk N ∘ b = mk N ∘ a ∧ value F b = 0)
    (x : ι → R ⧸ N) (hx : ∀ i, eval₂ (mk N) x (F i) = 0)
    (hd : IsUnit (reducedMatrix F N x).det) :
    ∃! b, mk N ∘ b = x ∧ value F b = 0 := by
  choose a ha using fun i => Ideal.Quotient.mk_surjective (x i)
  have e : mk N ∘ a = x := funext ha
  have unit (c : ι → R) (hc : mk N ∘ c = x) : IsUnit (jacobian F c).det := by
    apply hu
    rwa [reduce_det,hc]
  obtain ⟨b,hb,hz⟩ := near a ((reduces F a).mp (by rwa [e])) (unit a e)
  have eq := hb.trans e
  refine ⟨b,⟨eq,hz⟩,fun c hc => ?_⟩
  have h := pull_difference F hu (hc.1.trans eq.symm) (unit b eq) (I := ⊥)
    (by intro i; rw [hc.2,hz,sub_self]; exact zero_mem _)
  exact funext fun i => sub_eq_zero.mp (Ideal.mem_bot.mp (h i))

end SHIGURE.SimpleRoot
