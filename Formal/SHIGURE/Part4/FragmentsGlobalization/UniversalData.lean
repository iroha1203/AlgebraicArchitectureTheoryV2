import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolCoordinate

/-! # The universal parameters in Proposition 13.7

## Implementation notes

Keep the quotient and the algebra structure of Example 13.6.
Although the parameters and the changes are both indexed by natural
numbers, the structural map between the polynomial algebras is a
difference map. Treating it as the identity would lose the family.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial

/-- The parameter algebra over the integers. -/
abbrev S := MvPolynomial ℕ ℤ

/-- Universal right hand side, before any specialization. -/
def y (n : ℕ) : S := X n

/-- The ambient polynomial algebra over the parameters. -/
abbrev P := MvPolynomial ℕ S

/-- The chosen sign makes evaluation at the zero lift a positive residual. -/
def f (n : ℕ) : P := C (y n) - X n + 2 * X (n+1)

/-- The relation in parameter and change coordinates. -/
theorem f_eq (n : ℕ) : f n = C (y n) - X n + 2 * X (n+1) := rfl

/-- Each signed relation is the negative of the corresponding protocol equation. -/
theorem signed (n : ℕ) : f n = -Protocol.relation y n := by
  change C (y n) - X n + 2 * X (n+1) = -(X n - 2 * X (n+1) - C (y n))
  rw [neg_sub,sub_sub_eq_add_sub]
  abel

/-- The ideal of all universal equations. -/
abbrev I := Protocol.relations y

/-- The quotient used by the native protocol, with its actual S-action. -/
abbrev A := Protocol.Coordinate y

/-- The coordinate corresponding to the nth operation. -/
def c (n : ℕ) : A := Ideal.Quotient.mk I (X n)

/-- The parameter evaluates to the prescribed difference in the quotient. -/
theorem parameter (n : ℕ) : algebraMap S A (y n) = c n - 2 * c (n+1) :=
  ((Protocol.algebraPoints y A (AlgHom.id S A)).property n).symm

end SHIGURE.Universal
