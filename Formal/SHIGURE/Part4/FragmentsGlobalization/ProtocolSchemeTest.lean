import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolRestriction
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolStageTest

/-! # Alternating integer points of Example 13.6 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory
variable {R : Type u} [CommRing R] (a : ℕ → R) (S : Type u) [CommRing S] [Algebra R S]

namespace Test
open CountableTower

/-- Every finite scheme has integral points. -/
theorem zero_terminal : ∃ p : specOver (k := ℤ) ℤ ⟶ line ℤ, value ℤ p = 0 :=
  (value (R := ℤ) ℤ).surjective 0

/-- No integral point represents the full prescribed arrow. -/
theorem empty_integral : IsEmpty (specOver (k := ℤ) ℤ ⟶ scheme alternating) := by
  constructor
  intro p
  apply no_alternating_arrow
  exact ⟨(arrows alternating).symm (pointsEquiv alternating ℤ p)⟩

end Test

end SHIGURE.Protocol
