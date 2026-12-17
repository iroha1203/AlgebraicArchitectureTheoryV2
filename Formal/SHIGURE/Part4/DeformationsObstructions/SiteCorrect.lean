import Formal.SHIGURE.Part4.DeformationsObstructions.SiteSpecified

/-! # Removing a coboundary from the given lifts -/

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

/-- Naturality of restriction to the original domains. -/
theorem push_localize (π : E ⟶ Q) (z : E.obj (op W)) :
    push (U := U) π (localize E z) = localize Q (π.app (op W) z) :=
  funext fun i => ConcreteCategory.congr_hom (π.naturality (U i).hom.op) z

include k

/-- In Theorem 12.13 subtract the primitive of the specified difference.
The new family remains over the given section and has zero difference. -/
theorem correct (x : Choices U π s) (a : Cochains N M 0)
    (ha : delta N M 0 a = k.gap N x) :
    ∃ y : Choices U π s, delta N E 0 (encode N E y.val) = 0 := by
  have e : push π (push ι (decode N M a)) = 0 := by
    funext i
    exact (k.exact _ _).mpr ⟨decode N M a i,rfl⟩
  refine ⟨⟨x.val - push ι (decode N M a),by rw [map_sub,x.property,e,sub_zero]⟩,?_⟩
  change delta N E 0 (encode N E (x.val - push ι (decode N M a))) = 0
  rw [map_sub,encode_push,encode_decode,map_sub,delta_act,ha,k.image,sub_self]

/-- A global lift restricts to a choice with vanishing differences. -/
theorem necessary (h : Nonempty (Choices U π s)) (z : E.obj (op W))
    (hz : π.app (op W) z = s) : k.specified N h = 0 := by
  let x : Choices U π s := ⟨localize E z,by rw [push_localize,hz]⟩
  have e : k.cocycle N x = 0 := by
    apply Subtype.ext
    apply k.injective N 1
    change act N ι 1 (k.gap N x) = act N ι 1 0
    rw [k.image,map_zero]
    exact local_closed N E z
  rw [k.specified_eq N h x,e,map_zero]

end Kernel

end SHIGURE.SiteCech
