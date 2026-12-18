import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeTest
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeRealize
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopGluing

/-! # Gluing on the split primitive cover of Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Chapter3.OmittedLaw
namespace Native.Test

/-- Orient the edge of the two-operation cover by the underlying Boolean
order so the ordered correction criterion applies. -/
local instance : LinearOrder primitiveCover.Index := inferInstanceAs (LinearOrder Bool)

/-- Reassemble the two local models on the primitive cover and
recover the transition induced by the original model. -/
theorem reassemble : Realized identify.induced :=
  effective primitiveCover localModel identify.induced identify.coherent

/-- Even starting with different reference maps, the primitive-only
model gives corrections on the ordered edges. -/
theorem correction (g : Transitions (diagram primitiveCover localModel)) :
    ∃ a : Family (diagram primitiveCover localModel), Ordered g a :=
  (gluing g (effective primitiveCover localModel)).mp ⟨both,⟨identify⟩⟩

end Native.Test

end SHIGURE.Banded.Loop
