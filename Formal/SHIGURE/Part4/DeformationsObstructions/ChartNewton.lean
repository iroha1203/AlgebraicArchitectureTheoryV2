import Formal.SHIGURE.Part4.DeformationsObstructions.ChartLift

/-! # Finite Newton approximation for Theorem 12.21(1) -/

noncomputable section
namespace SHIGURE.SimpleRoot
universe u v w t r z
open MvPolynomial Matrix IsLocalRing
variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]
  (F : ι → MvPolynomial ι R) {N : Ideal R}

open scoped QuotientGroup
open Ideal.Quotient

/-- At each step preserve the given fiber and raise the order by
at least one. No local ring structure is required. -/
theorem improve (hN : IsNilpotent N) (a : ι → R)
    (h : ∀ i, value F a i ∈ N) (hu : IsUnit (jacobian F a).det) (n : ℕ) :
    ∃ b, mk N ∘ b = mk N ∘ a ∧ ∀ i, value F b i ∈ N^(n+1) := by
  induction n with
  | zero => exact ⟨a,rfl,by simpa using h⟩
  | succ n ih =>
    obtain ⟨b,hb,hv⟩ := ih
    have hd : IsUnit (jacobian F b).det := by
      rw [← IsNilpotent.isUnit_quotient_mk_iff hN,reduce_det,hb,← reduce_det]
      exact hu.map _
    refine ⟨newtonStep F b,Eq.trans ?_ hb,fun i => ?_⟩
    · funext i
      exact Ideal.Quotient.eq.mpr (Ideal.pow_le_self (Nat.succ_ne_zero n)
        (newtonStep_sub_mem F hv i))
    · have he := newtonStep_error F hv hd i
      rw [← pow_mul] at he
      exact Ideal.pow_le_pow_right (by omega) he

/-- A prescribed simple root lifts uniquely over every nilpotent ideal. -/
theorem nilpotent_lift (hN : IsNilpotent N) (x : ι → R ⧸ N)
    (hx : ∀ i, eval₂ (mk N) x (F i) = 0)
    (hd : IsUnit (reducedMatrix F N x).det) :
    ∃! b, mk N ∘ b = x ∧ value F b = 0 := by
  refine lift_of_near F (fun _ => (IsNilpotent.isUnit_quotient_mk_iff hN).mp) ?_ x hx hd
  intro a h hu
  obtain ⟨n,hn⟩ := hN
  obtain ⟨b,e,hb⟩ := improve F ⟨n,hn⟩ a h hu n
  refine ⟨b,e,funext fun i => Ideal.mem_bot.mp ?_⟩
  have hm := hb i
  rwa [pow_succ,hn,Ideal.zero_eq_bot,Ideal.bot_mul] at hm

end SHIGURE.SimpleRoot
