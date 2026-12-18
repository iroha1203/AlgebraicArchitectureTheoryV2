import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalSite
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteVanish
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteAction

/-! # The lifting criterion for a generated conormal sheaf in Theorem 12.13 -/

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

variable (hU : Sieve.ofArrows (fun i => (U i).left) (arrows U) ∈ J W)

include hU in
/-- The class vanishes exactly when the specified section has a global lift. -/
theorem criterion (a : liftable U (additiveMap (r.pi J hO))) :
    r.connecting J hO N a = 0 ↔ ∃ z, (r.pi J hO).app (op W) z = a.val :=
  (r.kernel J hO).vanishing N hU
    (additive_sheaf J _ (((r.generated J).square J).isSheaf J))
    (additive_sheaf J _ ((r.generated J).isSheaf J)) a.property

/-- The conormal sheaf supplies the gluing condition for the acting group. -/
theorem conormal_sheaf :
    Presheaf.IsSheaf J (((r.generated J).conormal J).val ⋙ forget Ab) :=
  (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget Ab)).mp
    ((r.generated J).conormal J).cond

/-- The full fiber is a torsor under Čech degree zero whenever nonempty. -/
def action {s : ((r.generated J).quotient J).obj (op W)}
    (h : Nonempty (Fiber (additiveMap (r.pi J hO)) s)) :
    AddTorsor (H N ((r.generated J).conormal J).val 0)
      (Fiber (additiveMap (r.pi J hO)) s) :=
  (r.kernel J hO).cechTorsor N hU (r.conormal_sheaf J) h

end Residuals

end SHIGURE.Conormal
