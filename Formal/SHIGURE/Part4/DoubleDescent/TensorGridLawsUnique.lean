import Formal.SHIGURE.Part4.DoubleDescent.TensorGridLawsOrders

/-! # Uniqueness of the marked tensor comparison in Theorem 10.6

The equations and submodule inclusions of Setting 10.1(1) select a full
subcategory. Its inclusion followed by evaluation on the cells of
Definition 10.4 is faithful, so the original cell identifications suffice
to determine the comparison.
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
variable (X : (localLaws C K c L).FullSubcategory)
attribute [local instance] lawRestriction_equiv

/-- The joint support condition of Setting 10.1 allows `lawUC` and `lawCU` to
retain both identifications with the given double family in Theorem 10.6. -/
theorem markings :
    (lawUC C K c L joint X).localIso.hom.hom = (UC C K X.obj).localIso.hom ∧
    (lawCU C K c L joint X).localIso.hom.hom = (CU C K X.obj).localIso.hom :=
  ⟨rfl, rfl⟩

/-- Theorem 10.6 for the tensor Laws of Setting 10.1(1). The original
identifications at every declaration piece and coefficient chart determine
`lawXi` uniquely among isomorphisms of the two recovered Law models. -/
theorem law_unique :
    ∃! g : (lawUC C K c L joint X).obj ≅ (lawCU C K c L joint X).obj,
      ((lawRestriction C K c L joint).map g.hom).hom.hom.app ≫
        (CU C K X.obj).localIso.hom.hom.app = (UC C K X.obj).localIso.hom.hom.app := by
  let F := (localLaws C K c L).ι ⋙
    (grid C K).localFamily (horizontal C K) (vertical C K)
  refine ⟨(lawXi C K c L joint).app X, congrArg F.map
    ((lawUC C K c L joint X).xi_comm (lawCU C K c L joint X)), ?_⟩
  intro g h
  exact Iso.ext ((lawUC C K c L joint X).xi_unique (lawCU C K c L joint X) g.hom
    (F.map_injective h))

end SHIGURE.TensorGrid
