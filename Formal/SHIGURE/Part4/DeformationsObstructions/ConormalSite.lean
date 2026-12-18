import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalLaws
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteAdd

/-! # The sectionwise kernel and connecting map of (12.6) -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{max u v})
  {X Y : Cᵒᵖ}
variable {O} (J : GrothendieckTopology C)
namespace Residuals
variable (r : Residuals O)
  (hO : Presheaf.IsSheaf J (O ⋙ forget CommRingCat))
open SiteCech SiteCech.Kernel
variable {W : C} {I : Type w} {U : I → Over W} (N : Nerve U)

/-- The sectionwise kernel used for every entry in (12.7). -/
theorem kernel :
    SiteCech.Kernel (r.extension J hO).f.val (additiveMap (r.pi J hO)) where
  mono X := (r.generated J).iota_injective J (r.local_ideals J hO).1
    (r.local_ideals J hO).2 (op X)
  exact _ := (r.generated J).image_iff J (r.local_ideals J hO).1 (r.local_ideals J hO).2

/-- The obstruction homomorphism for this cover on the locally liftable sections. -/
def connecting :
    liftable U (additiveMap (r.pi J hO)) →+ H N ((r.generated J).conormal J).val 1 :=
  (r.kernel J hO).connecting N

/-- Compute the obstruction with any chosen family of lifts of the same section. -/
theorem connecting_eq (a : liftable U (additiveMap (r.pi J hO)))
    (x : Choices U (additiveMap (r.pi J hO)) a.val) :
    r.connecting J hO N a = classOf N ((r.generated J).conormal J).val 1
      ((r.kernel J hO).cocycle N x) :=
  (r.kernel J hO).connecting_eq N a x

end Residuals

end SHIGURE.Conormal
