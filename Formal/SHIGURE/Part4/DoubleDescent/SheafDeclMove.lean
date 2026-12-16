import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclPredicates

/-!
# Conjugating a partial operation in the declaration descent of Theorem 10.3

## Implementation notes

The image of the domain under a tuple isomorphism is its preimage under the inverse.
This description gives the map back to the original domain by restriction, avoiding
a choice of representatives in a sheaf image. The value therefore needs no extension
to sections outside the specified domain.
-/

noncomputable section
namespace SHIGURE.SheafDecl
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected DeclFields

universe u

section
variable {S : Scheme.{u}} {X Y Z W : ZariskiSheaf S}
  (i : X ≅ Y) (o : Z ≅ W) (p : PartialValue X Z)

/-- For relations and domains in Theorem 10.3, a tuple isomorphism carries
every satisfying section into the preimage under its inverse. -/
theorem le_preimage_inv_hom (D : SheafPredicate X) :
    D.carrier ≤ ((D.preimage i.inv).preimage i.hom).carrier := by
  change D.carrier ≤ (D.preimage (i.hom ≫ i.inv)).carrier
  rw [i.hom_inv_id]
  exact SheafPredicate.respects_id _

/-- The input and output identifications of Theorem 10.3 act on the specified
domain and on the map out of it, respectively. -/
def movePartial : PartialValue Y W where
  domain := p.domain.preimage i.inv
  value := SheafPredicate.mapAlong i.inv (P := p.domain.preimage i.inv)
    (Q := p.domain) le_rfl ≫ p.value ≫ o.hom

/-- Restriction to the domains respects cancellation of the tuple isomorphism.
This gives the cancellation used in the forward square for `movePartial`. -/
private theorem cancel_on_domain {D : SheafPredicate X} {E : SheafPredicate Y}
    (h : D.carrier ≤ (E.preimage i.hom).carrier)
    (k : E.carrier ≤ (D.preimage i.inv).carrier) :
    SheafPredicate.mapAlong i.hom h ≫ SheafPredicate.mapAlong i.inv k = 𝟙 D.toSheaf := by
  have restrict_id (f : X ⟶ X) (hf : f = 𝟙 X)
      (w : D.carrier ≤ (D.preimage f).carrier) :
      SheafPredicate.mapAlong f w = 𝟙 D.toSheaf := by
    subst f
    exact SheafPredicate.mapAlong_id D
  rw [← SheafPredicate.mapAlong_comp h k]
  exact restrict_id _ i.hom_inv_id (SheafPredicate.respects_comp h k)

/-- For the forward identification in Theorem 10.3 the inverse image domain
contains the transported sections and the value square commutes on them. -/
theorem movePartial_forward :
    ∃ h : p.domain.carrier ≤ ((movePartial i o p).domain.preimage i.hom).carrier,
      p.value ≫ o.hom = SheafPredicate.mapAlong i.hom h ≫ (movePartial i o p).value := by
  have h := le_preimage_inv_hom i p.domain
  refine ⟨h, ?_⟩
  change p.value ≫ o.hom = SheafPredicate.mapAlong i.hom h ≫
    SheafPredicate.mapAlong i.inv (P := p.domain.preimage i.inv) (Q := p.domain) le_rfl ≫
      p.value ≫ o.hom
  rw [← Category.assoc, cancel_on_domain i h le_rfl, Category.id_comp]

/-- The reverse identification in Theorem 10.3 lands in the original domain
by construction, and the two output maps cancel there. -/
theorem movePartial_backward :
    ∃ h : (movePartial i o p).domain.carrier ≤ (p.domain.preimage i.inv).carrier,
      (movePartial i o p).value ≫ o.inv = SheafPredicate.mapAlong i.inv h ≫ p.value := by
  refine ⟨le_rfl, ?_⟩
  change (SheafPredicate.mapAlong i.inv (P := p.domain.preimage i.inv) (Q := p.domain)
    le_rfl ≫ p.value ≫ o.hom) ≫ o.inv =
      SheafPredicate.mapAlong i.inv (P := p.domain.preimage i.inv) (Q := p.domain)
        le_rfl ≫ p.value
  rw [Category.assoc, Category.assoc, o.hom_inv_id, Category.comp_id]

end

/-- Transport a partial operation along the retained sort identifications in
Theorem 10.3, using the full ordered tuple and the designated output sort. -/
def partialChange {P : PrimitivePresentation.{u}} (S : Scheme.{u}) (d : Declaration P)
    (a : Arity (SortName (scope d))) : Change (partialOp S d a) where
  move e p := movePartial ((tuples S a.inputs).mapIso (slotsIso e))
    ((output S a.output).mapIso (slotsIso e)) p
  forward e p := movePartial_forward ((tuples S a.inputs).mapIso (slotsIso e))
    ((output S a.output).mapIso (slotsIso e)) p
  backward e p := movePartial_backward ((tuples S a.inputs).mapIso (slotsIso e))
    ((output S a.output).mapIso (slotsIso e)) p

end SHIGURE.SheafDecl
