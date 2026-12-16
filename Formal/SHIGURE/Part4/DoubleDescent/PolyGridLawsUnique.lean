import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsOrders

/-! # The markings determine the comparison of Law models in Theorem 10.6 -/

noncomputable section
namespace SHIGURE.PolyGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected PolySupport PolyBridge WholeContext.Presentation
open CoeffPairs.Nerve (DiagramRestriction)
universe u v w t a b' d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)
open Reconstruction
variable {k : Type u} [CommRing k] {J : Type w} (c : k →+* Γ(S, ⊤)) (L : J → Written k P)
variable (joint : SupportCover.Together K (fun j => (L j).refs))
variable (X : (localLaws C r b K c L).FullSubcategory)
attribute [local instance] lawRestriction_equiv

/-- Forgetting the Law condition on the double family retains exactly the
two identifications from primitive descent. -/
theorem markings :
    (lawUC C r b K c L joint X).localIso.hom.hom = (UC C r b K X.obj).localIso.hom ∧
    (lawCU C r b K c L joint X).localIso.hom.hom = (CU C r b K X.obj).localIso.hom :=
  ⟨rfl, rfl⟩

/-- The comparison is already unique if one checks its equation at the cells. -/
theorem law_unique :
    ∃! g : (lawUC C r b K c L joint X).obj ≅ (lawCU C r b K c L joint X).obj,
      ((lawRestriction C r b K c L joint).map g.hom).hom.hom.app ≫
        (CU C r b K X.obj).localIso.hom.hom.app = (UC C r b K X.obj).localIso.hom.hom.app := by
  let F := (localLaws C r b K c L).ι ⋙
    (grid C r b K).localFamily (horizontal C r b K) (vertical C r b K)
  refine ⟨(lawXi C r b K c L joint).app X, congrArg F.map
    ((lawUC C r b K c L joint X).xi_comm (lawCU C r b K c L joint X)), ?_⟩
  intro g h
  exact Iso.ext ((lawUC C r b K c L joint X).xi_unique (lawCU C r b K c L joint X) g.hom (F.map_injective h))

end SHIGURE.PolyGrid
