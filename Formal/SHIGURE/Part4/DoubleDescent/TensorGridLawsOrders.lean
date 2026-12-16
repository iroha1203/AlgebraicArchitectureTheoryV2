import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsData

/-! # Both orders of descent for the tensor models of Theorem 10.6

## Implementation notes

The same comparison is used to express both markings, so an arbitrary
morphism of the checked double family still has the same local formula.
Use the equivalence only to recover maps. The two objects are those
produced by the two original reconstruction procedures.
-/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorSupport TensorBridge WholeContext.Presentation
attribute [local instance] TensorAxis.flat_member
universe u v w t a b d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)
open Reconstruction
variable {k : Type u} [CommRing k] {J : Type w} (c : S ⟶ Spec (CommRingCat.of k)) (L : J → Written k P)
variable (joint : SupportCover.Together K (fun j => (L j).refs))

attribute [local instance] restrict_equiv

/-- All structure maps and objects satisfying the written Laws descend. -/
theorem lawRestriction_equiv : (lawRestriction C K c L joint).IsEquivalence :=
  TensorLaws.restrict_isEquivalence _ _ _ _ (local_transport C K c L)

/-- Coefficient-first recovery with the very same local identifications. -/
def lawCU (X : (localLaws C K c L).FullSubcategory) : Lift (lawRestriction C K c L joint) X :=
  checked _ _ (laws_iff C K c L joint) (local_transport C K c L) (CU C K) X

/-- Declaration-first recovery with the very same local identifications. -/
def lawUC (X : (localLaws C K c L).FullSubcategory) : Lift (lawRestriction C K c L joint) X :=
  checked _ _ (laws_iff C K c L joint) (local_transport C K c L) (UC C K) X

attribute [local instance] lawRestriction_equiv

/-- The comparison between the two models, natural on all compatible maps. -/
def lawXi : functor (lawUC C K c L joint) ≅ functor (lawCU C K c L joint) :=
  comparison (lawUC C K c L joint) (lawCU C K c L joint)

/-- Law models retain the prescribed trivialization with its original target. -/
theorem law_fixed {X : (localLaws C K c L).FullSubcategory}
    {B : (satisfies c L U).FullSubcategory}
    (α : X ≅ (lawRestriction C K c L joint).obj B) :
    (lawXi C K c L joint).hom.app X ≫ ((lawCU C K c L joint X).trivialization α).hom =
      ((lawUC C K c L joint X).trivialization α).hom :=
  comparison_fixed (lawUC C K c L joint) (lawCU C K c L joint) α

end SHIGURE.TensorGrid
