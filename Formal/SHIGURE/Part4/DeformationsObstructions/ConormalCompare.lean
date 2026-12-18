import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalNormal

/-! # From sectionwise conormal classes to the kernel sheaf -/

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

/-- An ideal section maps to a kernel section in the thickening of (12.6). -/
def enter (hA : A.Local J) (X : Cᵒᵖ) :
    A.atObj X →+ (A.coefficients J hA).obj X where
  toFun x := ⟨((A.square J).project J).app X x.val,by
    change (A.projection J hA).app X _ = 0
    rw [triangle_apply]
    exact A.project_of_mem J x.property⟩
  map_zero' := Subtype.ext (map_zero (((A.square J).project J).app X).hom)
  map_add' _ _ := Subtype.ext (map_add (((A.square J).project J).app X).hom _ _)

/-- The map vanishes on the square and hence descends to the quotient. -/
def enterClass (hA : A.Local J) (X : Cᵒᵖ) :
    A.Normal J X →+ (A.coefficients J hA).obj X :=
  QuotientAddGroup.lift _ (A.enter J hA X)
    (fun _ hx => Subtype.ext ((A.square J).project_of_mem J hx))

/-- The image of a representative is still its projection. -/
theorem enterClass_apply (x : A.atObj X) :
    (A.enterClass J h X (A.modSquare J X x)).val =
      ((A.square J).project J).app X x.val := rfl

/-- The map of conormal presheaves is independent of the domain. -/
def compare (hA : A.Local J) : A.normalPresheaf J ⟶ A.coefficients J hA where
  app X := AddCommGrpCat.ofHom (A.enterClass J hA X)
  naturality X Y f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    obtain ⟨x,rfl⟩ := A.modSquare_onto J X z
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (((A.square J).project J).naturality f) x.val

end Ideals

end SHIGURE.Conormal
