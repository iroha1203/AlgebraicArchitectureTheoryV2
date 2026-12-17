import Mathlib.Data.Fin.Parity
import Mathlib.Data.Fintype.BigOperators

/-!
# Cancellation in the Čech differential of §12.4

For Theorems 12.5 and 12.6 and Proposition 12.7, the two orders of deleting
two positions give equal restrictions with opposite signs.

## Implementation notes

The second index refers to the shortened tuple. Using `succAbove` and
`predAbove` accounts for the shift that a plain transposition would miss.
Pairing the terms works even when the coefficient group has 2-torsion.
-/

namespace SHIGURE.Cech

variable {n : ℕ}

/-- Reverse the order of two face deletions in the double sum of §12.4. -/
def exchange (p : Fin (n + 2) × Fin (n + 1)) : Fin (n + 2) × Fin (n + 1) :=
  (p.1.succAbove p.2, p.2.predAbove p.1)

/-- The two index shifts in `exchange` undo each other on the second application. -/
theorem exchange_involutive : Function.Involutive (@exchange n) := by
  intro p
  exact Prod.ext (Fin.succAbove_succAbove_predAbove p.1 p.2)
    (Fin.predAbove_predAbove_succAbove p.1 p.2)

/-- The first deletion changes position, so `exchange` has no fixed point. -/
theorem exchange_ne (p : Fin (n + 2) × Fin (n + 1)) : exchange p ≠ p :=
  fun h => Fin.succAbove_ne p.1 p.2 (congrArg Prod.fst h)

/-- The two integral signs of the Čech differential act with opposite
combined sign after `exchange`, for any abelian coefficient group. -/
theorem exchange_sign {A : Type*} [AddCommGroup A]
    (p : Fin (n + 2) × Fin (n + 1)) (a : A) :
    (-1 : ℤ) ^ (exchange p).1.val • ((-1 : ℤ) ^ (exchange p).2.val • a) =
      -((-1 : ℤ) ^ p.1.val • ((-1 : ℤ) ^ p.2.val • a)) := by
  simp only [exchange, ← mul_zsmul, ← pow_add, Fin.neg_one_pow_succAbove_add_predAbove,
    neg_zsmul]

/-- Cancellation for the square of the Čech differential in §12.4.
The hypothesis is the face identity for the unsigned terms, obtained
from functoriality of restriction and equality of the twice-deleted tuples. -/
theorem cancel_faces {A : Type*} [AddCommGroup A]
    (f : Fin (n + 2) → Fin (n + 1) → A)
    (h : ∀ (i : Fin (n + 2)) (j : Fin (n + 1)), f (i.succAbove j) (j.predAbove i) = f i j) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 1),
      (-1 : ℤ) ^ i.val • ((-1 : ℤ) ^ j.val • f i j)) = 0 := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution exchange ?_ (fun p _ => exchange_ne p)
    (fun _ => Finset.mem_univ _) exchange_involutive
  intro p
  have hp : f (exchange p).1 (exchange p).2 = f p.1 p.2 := h p.1 p.2
  rw [hp, exchange_sign, add_neg_cancel]

end SHIGURE.Cech
