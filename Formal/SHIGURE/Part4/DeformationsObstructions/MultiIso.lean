import Formal.SHIGURE.Part4.DeformationsObstructions.MultiExt
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTriple

/-! # The two polynomial presentations of Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open TrivSqZeroExt
open scoped DualNumber
variable (k : Type u) [CommRing k]

/-- The pair ring is the quotient by the two separate square relations. -/
def pairIso : Variables k 2 ≃ₐ[k] Pair k :=
  identify (two k) (two_square k) (pairLift (parameter k) (square k))
    (pairLift_apply _ _) pair_ext

/-- The triple ring is the quotient by the three separate square relations. -/
def tripleIso : Variables k 3 ≃ₐ[k] Triple k :=
  identify (three k) (three_square k) (tripleLift (parameter k) (square k))
    (tripleLift_apply _ _) triple_ext

/-- The first isomorphism respects the names of the two directions. -/
theorem pairIso_apply (i : Fin 2) : pairIso k (parameter k i) = two k i :=
  assign_parameter (two k) (two_square k) i

/-- The second isomorphism respects the names of the three directions. -/
theorem tripleIso_apply (i : Fin 3) : tripleIso k (parameter k i) = three k i :=
  assign_parameter (three k) (three_square k) i

end SHIGURE.Mixed
