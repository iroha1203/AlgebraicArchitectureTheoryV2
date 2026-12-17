import Formal.SHIGURE.Part4.DeformationsObstructions.ConeSupport
import Formal.SHIGURE.Part4.DeformationsObstructions.ConeFaces

/-! # A support with and without room for the first vertex -/

noncomputable section
namespace SHIGURE.Cech.Cone
open CategoryTheory Opposite
universe u v w t r
variable {I : Type u} [LinearOrder I] {n : ℕ} {i : I}

namespace Test

/-- The later member belongs to the two-member support. -/
theorem available : Supported (Set.univ : Set (Fin 2)) (point 1) :=
  fun _ => trivial

/-- A vertex outside the support cannot be used in the contraction. -/
theorem absent : ¬ Supported ({0} : Set (Fin 2)) (point 1) :=
  fun h => (by decide : (1 : Fin 2) ≠ 0) (h 0)

/-- The singleton at one acquires a predecessor. -/
theorem grow : prepend (point (1 : Fin 2)) (i := 0) (by decide) =
    pair (show (0 : Fin 2) < 1 by decide) := by
  ext j
  rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) j with rfl | rfl <;> rfl

/-- In the two-element simplex no such insertion at zero remains. -/
theorem full : ¬ (0 : Fin 2) < pair (show (0 : Fin 2) < 1 by decide) 0 :=
  lt_irrefl _

end Test

end SHIGURE.Cech.Cone
