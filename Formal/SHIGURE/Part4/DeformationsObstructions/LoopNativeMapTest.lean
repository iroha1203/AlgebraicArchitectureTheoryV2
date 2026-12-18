import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeEquivalence
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeTest

/-! # The groupoid equivalence on the split cover of Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Chapter3.OmittedLaw
namespace Native.Test

local instance : LinearOrder primitiveCover.Index := inferInstanceAs (LinearOrder Bool)

/-- The primitive-only model witnesses an object on the global side. -/
def sourceObject : Global (diagram primitiveCover localModel) := ⟨both,⟨identify⟩⟩

/-- The actual automorphisms of the primitive model are identified
with the arrows at the corresponding coherent correction. -/
def comparisons :
    (sourceObject ⟶ sourceObject) ≃
      ((equivalence primitiveCover localModel identify.induced).functor.obj sourceObject ⟶
       (equivalence primitiveCover localModel identify.induced).functor.obj sourceObject) :=
  (equivalence primitiveCover localModel identify.induced).fullyFaithfulFunctor.homEquiv

end Native.Test

end SHIGURE.Banded.Loop
