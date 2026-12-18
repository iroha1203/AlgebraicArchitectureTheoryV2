import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolPoints
import Formal.SHIGURE.Part2.AffineFoundations
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingQuotientPoints
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # The countable presentation for Example 13.6 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory
variable {R : Type u} [CommRing R] (a : ℕ → R) (S : Type u) [CommRing S] [Algebra R S]

open MvPolynomial PolynomialRealizations

/-- One actual polynomial for each preservation equation. -/
def relation (n : ℕ) : MvPolynomial ℕ R := X n - 2 * X (n+1) - C (a n)

/-- The entire ideal, with no degree bound or finite truncation. -/
def relations : Ideal (MvPolynomial ℕ R) := Ideal.span (Set.range (relation a))

/-- Coordinate algebra of the prescribed affine scheme. -/
abbrev Coordinate := MvPolynomial ℕ R ⧸ relations a

/-- The defining ideal imposes precisely the transported recurrence. -/
theorem kills_iff (f : MvPolynomial ℕ R →ₐ[R] S) :
    relations a ≤ RingHom.ker f.toRingHom ↔
      ∀ n, f (X n) - 2 * f (X (n+1)) = algebraMap R S (a n) := by
  rw [relations,Ideal.span_le]
  rw [Set.range_subset_iff]
  apply forall_congr'
  intro n
  change f (relation a n) = 0 ↔ _
  rw [relation,map_sub,map_sub,map_mul,map_ofNat,sub_eq_zero,
    show f (C (a n)) = algebraMap R S (a n) from f.commutes (a n)]

/-- Algebra points are the solutions over every test algebra. -/
def algebraPoints : (Coordinate a →ₐ[R] S) ≃ Points (algebraMap R S ∘ a) :=
  (quotientAlgebraPointEquiv (R := R) (relations a) S).trans
    (Equiv.subtypeEquiv polynomialPointEquiv (kills_iff a S))

/-- Each entry is evaluation on a specific quotient coordinate. -/
theorem algebraPoints_apply (f : Coordinate a →ₐ[R] S) (n : ℕ) :
    (algebraPoints a S f).val n = f (Ideal.Quotient.mk (relations a) (X n)) := rfl

end SHIGURE.Protocol
