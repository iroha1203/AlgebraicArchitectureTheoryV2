import Formal.SHIGURE.Part4.DoubleDescent.PolyGridLawsUnique
import Formal.SHIGURE.Part4.DoubleDescent.GridLawsForget

/-! # Compatibility with the primitive polynomial comparison of Theorem 10.6 -/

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
attribute [local instance] restrict_equiv lawRestriction_equiv

/-- Forgetting the Laws recovers the very same comparison of polynomial models. -/
theorem forget_xi (X : (localLaws C r b K c L).FullSubcategory) :
    (satisfies r b c L U).ι.mapIso
      ((lawXi C r b K c L joint).app X) = (xi C r b K).app X.obj :=
  checked_xi (satisfies r b c L U) (localLaws C r b K c L) (laws_iff C r b K c L joint)
    (local_transport C r b K c L) (UC C r b K) (CU C r b K) X

/-- A map between either order of reconstruction preserves given trivializations
exactly when its full family of local maps does. -/
theorem fixed_iff {X Y : (localLaws C r b K c L).FullSubcategory}
    {B : (satisfies r b c L U).FullSubcategory}
    (α : X ≅ (lawRestriction C r b K c L joint).obj B)
    (β : Y ≅ (lawRestriction C r b K c L joint).obj B) (f : X ⟶ Y) :
    (lawUC C r b K c L joint X).descend (lawCU C r b K c L joint Y) f ≫
        ((lawCU C r b K c L joint Y).trivialization β).hom =
      ((lawUC C r b K c L joint X).trivialization α).hom ↔ f ≫ β.hom = α.hom :=
  (lawUC C r b K c L joint X).descend_trivialization_iff (lawCU C r b K c L joint Y) α β f

end SHIGURE.PolyGrid
