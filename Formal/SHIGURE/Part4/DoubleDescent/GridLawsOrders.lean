import Formal.SHIGURE.Part4.DoubleDescent.GridLawsDetection

/-! # Both orders of descent for the sheaf models of Theorem 10.6

## Implementation notes

The same comparison is used to express both markings, so an arbitrary
morphism of the checked double family still has the same local formula.
Use the equivalence only to recover maps. The two objects are those
produced by the two original reconstruction procedures.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying SheafSupport SheafBridge Reconstruction
universe u v w t
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)
  {J : Type v} (L : J → Written P)
variable (joint : SupportCover.Together K (fun j => (L j).refs))

attribute [local instance] restrict_equiv

/-- All structure maps and objects satisfying the written Laws descend. -/
theorem lawRestriction_equiv : (lawRestriction C K L joint).IsEquivalence :=
  TensorLaws.restrict_isEquivalence _ _ _ _ (local_transport C K L)

/-- In particular all named Laws retained in the ambient declaration context
are detected with their entire support. -/
theorem named_equiv :
    (lawRestriction C K (fun l : U.RetainedLaw => named l.val) (named_together K)).IsEquivalence :=
  lawRestriction_equiv C K _ (named_together K)

/-- Coefficient-first recovery with the very same local identifications. -/
def lawCU (X : (localLaws C K L).FullSubcategory) : Lift (lawRestriction C K L joint) X :=
  checked _ _ (laws_iff C K L joint) (local_transport C K L) (CU C K) X

/-- Declaration-first recovery with the very same local identifications. -/
def lawUC (X : (localLaws C K L).FullSubcategory) : Lift (lawRestriction C K L joint) X :=
  checked _ _ (laws_iff C K L joint) (local_transport C K L) (UC C K) X

attribute [local instance] lawRestriction_equiv

/-- The comparison between the two models, natural on all compatible maps. -/
def lawXi : functor (lawUC C K L joint) ≅ functor (lawCU C K L joint) :=
  comparison (lawUC C K L joint) (lawCU C K L joint)

/-- Law models retain the prescribed trivialization with its original target. -/
theorem law_fixed {X : (localLaws C K L).FullSubcategory}
    {B : (show ObjectProperty (Whole S U) from satisfies L).FullSubcategory}
    (α : X ≅ (lawRestriction C K L joint).obj B) :
    (lawXi C K L joint).hom.app X ≫ ((lawCU C K L joint X).trivialization α).hom =
      ((lawUC C K L joint X).trivialization α).hom :=
  comparison_fixed (lawUC C K L joint) (lawCU C K L joint) α

end SHIGURE.SheafGrid
