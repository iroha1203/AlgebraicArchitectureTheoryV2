import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalIsoValue

/-! # Sectionwise exactness at the first thickening -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{max u v})
  {X Y : Cᵒᵖ}
variable {O} (J : GrothendieckTopology C)
namespace Ideals
variable (A : Ideals O)
variable (h : A.Local J)

variable (hs : (A.square J).Local J)

/-- Read a section of the quotient as a kernel section, with an actual inverse. -/
def kernelEquiv (hA : A.Local J) (hS : (A.square J).Local J) (X : Cᵒᵖ) :
    (A.conormal J).val.obj X ≃+ (A.coefficients J hA).obj X where
  toFun := (A.iso J hA hS).hom.val.app X
  invFun := (A.iso J hA hS).inv.val.app X
  left_inv x := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun f => f.val) (A.iso J hA hS).hom_inv_id) X) x
  right_inv x := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun f => f.val) (A.iso J hA hS).inv_hom_id) X) x
  map_add' x y := map_add ((A.iso J hA hS).hom.val.app X).hom x y

/-- The conormal map is injective on sections. -/
theorem iota_injective (X : Cᵒᵖ) : Function.Injective ((A.iota J h hs).app X) :=
  (inclusion_injective (additiveMap (A.projection J h)) X).comp
    (A.kernelEquiv J h hs X).injective

/-- The kernel on sections in (12.6) is the image of the conormal sheaf
on that same object. -/
theorem image_iff (x : ((A.square J).quotient J).obj X) :
    (A.projection J h).app X x = 0 ↔ ∃ y, (A.iota J h hs).app X y = x := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (A.kernelEquiv J h hs X).surjective ⟨x,hx⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  · rintro ⟨y,rfl⟩
    exact (A.kernelEquiv J h hs X y).property

end Ideals

end SHIGURE.Conormal
