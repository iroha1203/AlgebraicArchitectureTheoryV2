import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalUniversal
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalSquare

/-! # The map between the two sheaf quotients in (12.6) -/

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

/-- The projection to the quotient by the ideal kills its square. -/
theorem kills_square (hA : A.Local J) (X : Cᵒᵖ) (x : O.obj X)
    (hx : x ∈ (A.square J).atObj X) : (A.project J).app X x = 0 :=
  (A.project_zero J hA x).mpr (A.square_le J hA X hx)

/-- The ring map in (12.6) is induced by inclusion of the square. -/
def projection (hA : A.Local J) : (A.square J).quotient J ⟶ A.quotient J :=
  (A.square J).lift J (A.project J) (A.kills_square J hA) (A.isSheaf J)

/-- Both ways of projecting from the ambient sheaf give the same morphism. -/
theorem triangle : (A.square J).project J ≫ A.projection J h = A.project J :=
  (A.square J).project_lift J _ _ _

/-- Evaluate the projection on a section presented by an ambient representative. -/
theorem triangle_apply (x : O.obj X) :
    (A.projection J h).app X (((A.square J).project J).app X x) =
      (A.project J).app X x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (A.triangle J h) X) x

/-- Quotient sections locally lift to the first thickening. -/
theorem projection_onto : Presheaf.IsLocallySurjective J (A.projection J h) where
  imageSieve_mem {U} z := by
    haveI := A.locally_onto J
    apply J.superset_covering _ (Presheaf.imageSieve_mem J (A.project J) z)
    rintro V f ⟨x,hx⟩
    exact ⟨_,(A.triangle_apply J h x).trans hx⟩

end Ideals

end SHIGURE.Conormal
