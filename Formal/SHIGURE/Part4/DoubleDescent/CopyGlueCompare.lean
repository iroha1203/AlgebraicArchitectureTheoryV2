import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueAssembly
import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueArrow
import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueData

/-! # Comparing the assembled native copy with each given splitting -/

noncomputable section
namespace SHIGURE.CopyGlue
open AlgebraicGeometry CategoryTheory Copying DeclarationContext DeclarationContext.Selected
  SheafBridge CopyRead

universe u
variable {P : PrimitivePresentation.{u}} {U V W : DeclarationContext P} {S T : Scheme.{u}}
  {K : DeclarationCover U} {A : LocalData S U}

open Inclusion.Native
variable (D : Frames K A) (x : S) (g : T ⟶ S) (i : K.Index)

/-- The native model assembled at a point by the declaration equivalence. -/
abbrev modelAt : Models U := global K (datum D x)

/-- Return the given splitting to the named Chapter 4 presentation. -/
def namedChart :
    copied S (D.model i) ≅ restrictDeclarations (namesOfLE (K.subset i)) (realize A) :=
  D.chart i ≪≫ (eqToIso (SheafSupport.restrict_eq (K.subset i) A)).symm

/-- Changing the presentation leaves all chart arrows unchanged. -/
theorem namedChart_onSort (s : SortName (K.piece i)) :
    (namedChart D i).hom.onSort s = (D.chart i).hom.onSort s := by
  change (D.chart i).hom.onSort s ≫
    (eqToHom (SheafSupport.restrict_eq (K.subset i) A).symm).onSort s = _
  rw [transport_onSort]
  exact Category.comp_id _

/-- The native identification followed by the given splitting on the new base. -/
def comparePiece :
    restrictDeclarations (namesOfLE (K.subset i)) (copied T (modelAt D x)) ≅
    restrictDeclarations (namesOfLE (K.subset i)) (restrictStructure g (realize A)) :=
  (restriction T (K.subset i) (modelAt D x)).symm ≪≫
    liftIso T (localIso K (datum D x) i) ≪≫
    (restrictStructureFunctor _ g).mapIso (namedChart D i)

/-- The map on a sort first acts on labels and then applies the pulled back chart. -/
theorem comparePiece_onSort (s : SortName (K.piece i)) :
    (comparePiece D x g i).hom.onSort s =
      constantCarrierMap T (arrow K (datum D x) i s.val s.property) ≫
        (Scheme.zariskiTopology.overMapPullback (Type u) g).map ((D.chart i).hom.onSort s) := by
  change (restriction T (K.subset i) (modelAt D x)).inv.onSort s ≫
    (CopyRead.lift T (localIso K (datum D x) i).hom).onSort s ≫
      (Scheme.zariskiTopology.overMapPullback (Type u) g).map
        ((namedChart D i).hom.onSort s) = _
  rw [namedChart_onSort, restriction_inv, lift_onSort, ← Category.assoc]
  exact congrArg (· ≫ (Scheme.zariskiTopology.overMapPullback (Type u) g).map
    ((D.chart i).hom.onSort s)) (by ext R z; rfl)

end SHIGURE.CopyGlue
