import Formal.SHIGURE.Part4.Ariadne.FaithExample
import Formal.SHIGURE.Part4.Ariadne.FaithApplication
import Formal.SHIGURE.Part4.Ariadne.ThirdComparison

/-! # The image obstruction and the transported comparison of Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory ConstrainedChanges FixedShape
universe u

/-- No identification exists if the two fixed loop values conflict. -/
theorem ReferenceExample.impossible (G : Type u) [CommGroup G] (g : G) (h : g ≠ 1) :
    IsEmpty (DiagramCompletion (ReferenceExample.p G) (𝟭 _)) :=
  ⟨fun A => ReferenceExample.incompatible G g h (compatible_of_completion _ _ A)⟩

namespace ThreeExample

/-- Restriction to the two fixed points preserves the nontrivial counit component. -/
theorem points_target :
    ((Moved.pointsEquiv fixed repair.record record comparison).val.fst.iso.hom.app
      (Shape.vertex cells .q)) = tau :=
  counit_gamma_target

/-- The same component survives descent of the fixed identification. -/
theorem image_target :
    ((Moved.imageEquiv fixed repair.record record comparison).val.fst.iso.hom.app
      (Shape.vertex cells .q)) = tau :=
  counit_gamma_target

end ThreeExample
end SHIGURE.Ariadne
