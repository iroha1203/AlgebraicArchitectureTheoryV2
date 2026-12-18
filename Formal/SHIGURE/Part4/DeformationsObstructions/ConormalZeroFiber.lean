import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalAdditive

/-! # The additive kernel on every domain -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] {M E Q : Cᵒᵖ ⥤ Ab.{max u v}}
  {X Y : Cᵒᵖ} (π : E ⟶ Q)

/-- A restriction of a zero-fiber section remains in the zero fiber. -/
def restrictKernel (f : X ⟶ Y) : (π.app X).hom.ker →+ (π.app Y).hom.ker :=
  ((E.map f).hom.comp (π.app X).hom.ker.subtype).codRestrict _ fun x => by
    change π.app Y (E.map f x.val) = 0
    rw [NatTrans.naturality_apply,show π.app X x.val = 0 from x.property,map_zero]

/-- The sectionwise kernel for the additive maps in (12.6). -/
def zeroFiber : Cᵒᵖ ⥤ Ab.{max u v} where
  obj X := AddCommGrpCat.of (π.app X).hom.ker
  map f := AddCommGrpCat.ofHom (restrictKernel π f)
  map_id X := by
    ext x
    change E.map (𝟙 X) x.val = x.val
    rw [E.map_id]
    rfl
  map_comp f g := by
    ext x
    change E.map (f ≫ g) x.val = E.map g (E.map f x.val)
    rw [E.map_comp]
    rfl

/-- The additive inclusion of the kernel. -/
def inclusion : zeroFiber π ⟶ E where
  app X := AddCommGrpCat.ofHom (π.app X).hom.ker.subtype
  naturality _ _ _ := by ext; rfl

/-- The kernel inclusion is injective on every object. -/
theorem inclusion_injective (X : Cᵒᵖ) : Function.Injective ((inclusion π).app X) :=
  Subtype.val_injective

end SHIGURE.Conormal
