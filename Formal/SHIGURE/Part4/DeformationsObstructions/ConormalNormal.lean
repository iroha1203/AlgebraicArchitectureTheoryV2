import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalSubgroup
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalZeroSheaf

/-! # Restriction and comparison for conormal classes -/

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

/-- The additive presheaf of sections of I modulo sections of its square. -/
def normalPresheaf : Cᵒᵖ ⥤ Ab.{max u v} where
  obj X := AddCommGrpCat.of (A.Normal J X)
  map f := AddCommGrpCat.ofHom (A.cutNormal J f)
  map_id X := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    obtain ⟨x,rfl⟩ := A.modSquare_onto J X z
    change A.cutNormal J (𝟙 X) (A.modSquare J X x) = A.modSquare J X x
    rw [cutNormal_apply]
    apply congrArg (A.modSquare J X)
    apply Subtype.ext
    change O.map (𝟙 X) x.val = x.val
    rw [O.map_id]
    rfl
  map_comp {X Y Z} f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    obtain ⟨x,rfl⟩ := A.modSquare_onto J X z
    change A.cutNormal J (f ≫ g) (A.modSquare J X x) =
      A.cutNormal J g (A.cutNormal J f (A.modSquare J X x))
    rw [cutNormal_apply,cutNormal_apply,cutNormal_apply]
    apply congrArg (A.modSquare J Z)
    apply Subtype.ext
    change O.map (f ≫ g) x.val = O.map g (O.map f x.val)
    rw [O.map_comp]
    rfl

/-- The additive kernel of the projection of quotient sheaves in (12.6). -/
abbrev coefficients (h : A.Local J) := zeroFiber (additiveMap (A.projection J h))

/-- The coefficients satisfy the sheaf condition. -/
theorem coefficients_sheaf (h : A.Local J) :
    Presheaf.IsSheaf J (A.coefficients J h ⋙ forget Ab) :=
  zeroFiber_sheaf _ J (additive_sheaf J _ ((A.square J).isSheaf J))
    (additive_sheaf J _ (A.isSheaf J))

end Ideals

end SHIGURE.Conormal
