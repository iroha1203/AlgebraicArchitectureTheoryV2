import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsUnique
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsForget

/-! # Compatibility of the tensor comparison in Theorem 10.6

The joint support condition in Setting 10.1 lets the primitive comparison
act on models satisfying the tensor equations and submodule inclusions.
The two orders of descent use a single restriction functor, so they can
be compared against a prescribed global target.
-/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorSupport TensorBridge WholeContext.Presentation
attribute [local instance] TensorAxis.flat_member
universe u v w
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)
open Reconstruction
variable {k : Type u} [CommRing k] {J : Type w} (c : S ⟶ Spec (CommRingCat.of k)) (L : J → Written k P)
variable (joint : SupportCover.Together K (fun j => (L j).refs))
attribute [local instance] restrict_equiv lawRestriction_equiv

/-- For the supported Laws of Setting 10.1(1), forgetting the Law proofs in
`lawXi` recovers the primitive comparison of Theorem 10.6 on the same family. -/
theorem forget_xi (X : (localLaws C K c L).FullSubcategory) :
    (satisfies c L U).ι.mapIso
      ((lawXi C K c L joint).app X) = (xi C K).app X.obj :=
  checked_xi (satisfies c L U) (localLaws C K c L) (laws_iff C K c L joint)
    (local_transport C K c L) (UC C K) (CU C K) X

/-- Theorem 10.6 with the fixed trivializations of Definition 10.4.
For any compatible local map, descent from `lawUC` to `lawCU` preserves
and reflects the equation over the given tensor Law model. -/
theorem fixed_iff {X Y : (localLaws C K c L).FullSubcategory}
    {B : (satisfies c L U).FullSubcategory}
    (α : X ≅ (lawRestriction C K c L joint).obj B)
    (β : Y ≅ (lawRestriction C K c L joint).obj B) (f : X ⟶ Y) :
    (lawUC C K c L joint X).descend (lawCU C K c L joint Y) f ≫
        ((lawCU C K c L joint Y).trivialization β).hom =
      ((lawUC C K c L joint X).trivialization α).hom ↔ f ≫ β.hom = α.hom :=
  (lawUC C K c L joint X).descend_trivialization_iff (lawCU C K c L joint Y) α β f

end SHIGURE.TensorGrid
