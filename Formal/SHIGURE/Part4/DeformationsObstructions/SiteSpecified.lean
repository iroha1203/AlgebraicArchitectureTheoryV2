import Formal.SHIGURE.Part4.DeformationsObstructions.SiteChange

/-! # The specified class of a locally liftable section -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite Nerve
variable {U} (N : Nerve U) {M E Q : Cᵒᵖ ⥤ Ab.{t}}
variable {ι : M ⟶ E} {π : E ⟶ Q} {s : Q.obj (op W)}
namespace Kernel
variable (k : Kernel ι π)

/-- For (12.7) in Theorem 12.13, local lifts on this cover and exactness
at the middle term suffice to define the class. -/
def specified (h : Nonempty (Choices U π s)) : H N M 1 :=
  classOf N M 1 (k.cocycle N (Classical.choice h))

/-- Any choice on the cover computes the same specified class. -/
theorem specified_eq (h : Nonempty (Choices U π s)) (x : Choices U π s) :
    k.specified N h = classOf N M 1 (k.cocycle N x) :=
  k.independent N x (Classical.choice h)

end Kernel

end SHIGURE.SiteCech
