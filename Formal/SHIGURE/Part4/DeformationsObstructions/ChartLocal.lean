import Formal.SHIGURE.Part4.DeformationsObstructions.ChartLift
import Formal.SHIGURE.Part4.HomologicalFoundations.NewtonLimit

/-!
# Hensel lifting in the prescribed quotient fiber (Theorem 12.21(2))

After fixing the free coordinates, the remaining equations form a square
system. The difference matrix over the local ring carries the congruence
of the values modulo the given ideal back to the coordinates.
-/

noncomputable section
namespace SHIGURE.SimpleRoot

open MvPolynomial IsLocalRing Ideal.Quotient
open scoped QuotientGroup
universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] {n : ℕ}
  (F : Fin n → MvPolynomial (Fin n) R) {N : Ideal R}

/-- The square system in Theorem 12.21(2). The Hensel hypothesis gives a
root with the prescribed residue. Invertibility of the chosen minor and
containment of the ideal in the maximal ideal give the unique lift modulo N. -/
theorem local_lift (h : Hensel R) (hN : N ≤ maximalIdeal R)
    (x : Fin n → R ⧸ N) (hx : ∀ i, eval₂ (mk N) x (F i) = 0)
    (hd : IsUnit (reducedMatrix F N x).det) :
    ∃! b, mk N ∘ b = x ∧ value F b = 0 := by
  have hu {I : Ideal R} (hI : I ≤ maximalIdeal R) (y : R) (hy : IsUnit (mk I y)) :
      IsUnit y := by
    apply (residue_ne_zero_iff_isUnit y).mp
    apply isUnit_iff_ne_zero.mp
    have hv := hy.map (Ideal.Quotient.factor hI)
    rw [factor_mk] at hv
    exact hv
  refine lift_of_near F (hu hN) ?_ x hx hd
  intro a ha huj
  obtain ⟨b, hb, hz⟩ := (hensel_iff R).mp h n F a (fun i => hN (ha i)) huj
  refine ⟨b, ?_, hz⟩
  have he (i : Fin n) : value F b i - value F a i ∈ N := by
    rw [hz, Pi.zero_apply, zero_sub]
    exact N.neg_mem (ha i)
  have hm := pull_difference F (N := maximalIdeal R) (hu le_rfl)
    (a := b) (b := a) hb huj he
  exact funext fun i => Ideal.Quotient.eq.mpr (hm i)

end SHIGURE.SimpleRoot
