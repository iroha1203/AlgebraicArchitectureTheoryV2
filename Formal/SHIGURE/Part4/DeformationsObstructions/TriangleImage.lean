import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleLift
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleAmbient

/-! # Neither law produces a nonzero specified class (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Conormal SiteCech.Kernel

/-- For the law with nonzero nilpotent residual the domain is still
all sections and the homomorphism still vanishes. -/
theorem eta_image :
    liftable U (additiveMap ((law eta).pi J (sheaf Ring))) = ⊤ ∧
      (law eta).connecting J (sheaf Ring) nerve = 0 :=
  ⟨domain eta,connecting_zero eta⟩

/-- The same conclusion holds on the same space for the idempotent residual. -/
theorem e_image :
    liftable U (additiveMap ((law e).pi J (sheaf Ring))) = ⊤ ∧
      (law e).connecting J (sheaf Ring) nerve = 0 :=
  ⟨domain e,connecting_zero e⟩

end SHIGURE.Triangle
