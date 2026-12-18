import Formal.SHIGURE.Part4.DeformationsObstructions.ChartLocal

/-! # Complete local rings in Theorem 12.21(2) -/

noncomputable section
namespace SHIGURE.SimpleRoot

open MvPolynomial IsLocalRing Ideal.Quotient
open scoped QuotientGroup
universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] {n : ℕ}
  (F : Fin n → MvPolynomial (Fin n) R) {N : Ideal R}

/-- The complete local case of Theorem 12.21(2). Lemma C.12 supplies
the Hensel property from completeness at the maximal ideal, while the
specified simple root may be given modulo any ideal contained in it. -/
theorem complete_lift [IsAdicComplete (maximalIdeal R) R] (hN : N ≤ maximalIdeal R)
    (x : Fin n → R ⧸ N) (hx : ∀ i, eval₂ (mk N) x (F i) = 0)
    (hd : IsUnit (reducedMatrix F N x).det) :
    ∃! b, mk N ∘ b = x ∧ value F b = 0 := by
  have h := hensel_of_bijective (AdicCompletion.of_bijective (maximalIdeal R) R)
  exact local_lift F h hN x hx hd

end SHIGURE.SimpleRoot
