import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeMaps
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeRealize
import Formal.SHIGURE.Part4.DeformationsObstructions.LoopEquivalence

/-! # Proposition 12.18 on a declaration cover using Theorem 10.3 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Cech
namespace Native
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (c : DeclarationCover U)
  (p : ∀ i, Models (c.piece i))
  [LinearOrder c.Index] (g : Transitions (diagram c p))

/-- For a declaration cover, gluing is equivalent to eliminating
the loop defects by corrections on the increasing pairs. -/
theorem criterion :
    (∃ x : (diagram c p).G, Nonempty (Identification (diagram c p) x)) ↔
      ∃ a : Family (diagram c p), Ordered g a :=
  gluing g (effective c p)

/-- The global groupoid with the local isomorphism property
is equivalent to the groupoid of coherent corrections. -/
def equivalence : Global (diagram c p) ≌ Fixed g :=
  (view c p).equivalence g (choices _) (effective c p) (descent c p)

end Native

end SHIGURE.Banded.Loop
