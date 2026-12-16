import Formal.SHIGURE.Part4.DoubleDescent.GridLawsUnique
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsForget

/-! # Compatibility with the primitive sheaf comparison of Theorem 10.6 -/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying SheafSupport SheafBridge Reconstruction
universe u v w t
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)
  {J : Type v} (L : J → Written P)
variable (joint : SupportCover.Together K (fun j => (L j).refs))
attribute [local instance] restrict_equiv lawRestriction_equiv

/-- Forgetting the Laws recovers the very same comparison of sheaf structures. -/
theorem forget_xi (X : (localLaws C K L).FullSubcategory) :
    (show ObjectProperty (Whole S U) from satisfies L).ι.mapIso
      ((lawXi C K L joint).app X) = (xi C K).app X.obj :=
  checked_xi (satisfies L) (localLaws C K L) (laws_iff C K L joint)
    (local_transport C K L) (UC C K) (CU C K) X

/-- A map between either order of reconstruction preserves given trivializations
exactly when its full family of local maps does. -/
theorem fixed_iff {X Y : (localLaws C K L).FullSubcategory}
    {B : (show ObjectProperty (Whole S U) from satisfies L).FullSubcategory}
    (α : X ≅ (lawRestriction C K L joint).obj B)
    (β : Y ≅ (lawRestriction C K L joint).obj B) (f : X ⟶ Y) :
    (lawUC C K L joint X).descend (lawCU C K L joint Y) f ≫
        ((lawCU C K L joint Y).trivialization β).hom =
      ((lawUC C K L joint X).trivialization α).hom ↔ f ≫ β.hom = α.hom :=
  (lawUC C K L joint X).descend_trivialization_iff (lawCU C K L joint Y) α β f

end SHIGURE.SheafGrid
