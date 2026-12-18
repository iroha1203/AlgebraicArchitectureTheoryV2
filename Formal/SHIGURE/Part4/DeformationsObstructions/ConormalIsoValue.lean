import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalIso

/-! # Conormal representatives in the actual quotient sheaf -/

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

/-- The isomorphism is the extension of the map on representatives. -/
theorem iso_hom :
    toSheafify J (A.normalPresheaf J) ≫ (A.iso J h hs).hom.val = A.compare J h := by
  change toSheafify J _ ≫ sheafifyMap J (A.compare J h) ≫
    (isoSheafify J (A.kernelSheaf J h).cond).inv = _
  rw [← Category.assoc,← toSheafify_naturality,Category.assoc,isoSheafify_inv,
    toSheafify_sheafifyLift]
  exact Category.comp_id _

/-- The map from the conormal sheaf to the first thickening in (12.6). -/
def iota (hA : A.Local J) (hS : (A.square J).Local J) :
    (A.conormal J).val ⟶ additive ((A.square J).quotient J) :=
  (A.iso J hA hS).hom.val ≫ inclusion (additiveMap (A.projection J hA))

/-- On a local ideal section the inclusion is reduction modulo the square. -/
theorem iota_apply (x : A.atObj X) :
    (A.iota J h hs).app X ((toSheafify J (A.normalPresheaf J)).app X (A.modSquare J X x)) =
      ((A.square J).project J).app X x.val := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (A.iso_hom J h hs) X)
    (A.modSquare J X x)
  exact congrArg ((inclusion (additiveMap (A.projection J h))).app X) e

end Ideals

end SHIGURE.Conormal
