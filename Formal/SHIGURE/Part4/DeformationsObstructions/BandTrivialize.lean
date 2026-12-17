import Formal.SHIGURE.Part4.DeformationsObstructions.BandExampleData
import Formal.SHIGURE.Part4.DeformationsObstructions.BandOnPair
import Formal.SHIGURE.Part4.DeformationsObstructions.BandIdentification

/-! # Trivializing a system of transitions on four identical opens -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}

namespace Test
variable (g : Transitions diagram)

/-- Use the zeroth local object as the global one. All the cover members
are the whole region, so these are arrows of the actual groupoid. -/
def based : Identification diagram () := fun i =>
  g.entry (inside (piece repeated i) i) (inside (piece repeated i) 0)

/-- On every intersection the chosen arrow is still the transition from zero. -/
theorem based_read {A : Region repeated} {i : Fin 4} (hi : A ≤ piece repeated i) :
    (based g).read hi = g.entry hi (inside A 0) :=
  g.cut_entry hi (inside (piece repeated i) i) (inside (piece repeated i) 0)

end Test

end SHIGURE.Banded
