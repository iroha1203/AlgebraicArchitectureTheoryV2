import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolLocal
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolOpens

/-! # Local origins over the actual cover of Spec of the integers -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory Alternating CountableTower

open Sections

/-- The local solution with initial value zero, as a point. -/
def leftPoint : Y (away 2) := (read _).symm first

/-- The two-periodic local solution, as a point. -/
def rightPoint : Y (away 3) := (read _).symm second

/-- An origin in the localization supplies one in the structure sheaf. -/
def origin (d : ℤ) [NeZero d] (x : Lifts (away d)) : Lifts (Gamma d) :=
  restrict (coordinates d).toRingEquiv.toRingHom x

/-- On the principal opens covering the base, every further restriction
of the two origins trivializes the actual solution functor by chart. -/
theorem covered :
    domain 2 ∪ domain 3 = Set.univ ∧ domain 2 ∩ domain 3 = domain 6 ∧
    Nonempty (Lifts (Gamma 2)) ∧ Nonempty (Lifts (Gamma 3)) :=
  ⟨covers,meet,⟨origin 2 first⟩,⟨origin 3 second⟩⟩

/-- Translation from the first local solution to the second, computed
by pulling the two scheme points back to the overlap. -/
def cocycle : Alternating.Group (away 6) :=
  gap (read _ (specOverMap (fromThree.toIntAlgHom) ≫ rightPoint))
    (read _ (specOverMap (fromTwo.toIntAlgHom) ≫ leftPoint))

/-- The comparison identifies the full sequence, not only the first value. -/
theorem cocycle_eq : cocycle = difference := by
  rw [cocycle,read_cut,read_cut,leftPoint,rightPoint,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

end SHIGURE.Protocol
