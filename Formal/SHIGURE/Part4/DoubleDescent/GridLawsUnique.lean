import Formal.SHIGURE.Part4.DoubleDescent.GridLawsOrders

/-! # The markings determine the comparison of Law models in Theorem 10.6 -/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying SheafSupport SheafBridge Reconstruction
universe u v w t
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)
  {J : Type v} (L : J → Written P)
variable (joint : SupportCover.Together K (fun j => (L j).refs))
variable (X : (localLaws C K L).FullSubcategory)
attribute [local instance] lawRestriction_equiv

/-- Forgetting the Law condition on the double family retains exactly the
two identifications from primitive descent. -/
theorem markings :
    (lawUC C K L joint X).localIso.hom.hom = (UC C K X.obj).localIso.hom ∧
    (lawCU C K L joint X).localIso.hom.hom = (CU C K X.obj).localIso.hom :=
  ⟨rfl, rfl⟩

/-- The comparison is already unique if one checks its equation at the cells. -/
theorem law_unique :
    ∃! g : (lawUC C K L joint X).obj ≅ (lawCU C K L joint X).obj,
      ((lawRestriction C K L joint).map g.hom).hom.hom.app ≫
        (CU C K X.obj).localIso.hom.hom.app = (UC C K X.obj).localIso.hom.hom.app := by
  let F := (localLaws C K L).ι ⋙
    (grid C K).localFamily (horizontal C K) (vertical C K)
  refine ⟨(lawXi C K L joint).app X, congrArg F.map
    ((lawUC C K L joint X).xi_comm (lawCU C K L joint X)), ?_⟩
  intro g h
  exact Iso.ext ((lawUC C K L joint X).xi_unique (lawCU C K L joint X) g.hom (F.map_injective h))

end SHIGURE.SheafGrid
