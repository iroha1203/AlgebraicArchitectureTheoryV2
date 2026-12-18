import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicEquivalence
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicTransition

/-! # Split and nonsplit cases of the primitive extension -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open Alternating
namespace Extension
variable (a : ℕ → ℤ)

open CategoryTheory CountableTower
namespace Test

/-- The identity arrow splits the zero extension. -/
theorem split : Nonempty (Retractions (fun _ => 0)) :=
  ⟨(arrows _).symm (𝟙 _)⟩

/-- Alternation obstructs every retraction. -/
theorem nonsplit : IsEmpty (Retractions alternating) :=
  ⟨fun f => no_alternating_arrow ⟨arrows _ f⟩⟩

end Test

end Extension

end SHIGURE.Dyadic
