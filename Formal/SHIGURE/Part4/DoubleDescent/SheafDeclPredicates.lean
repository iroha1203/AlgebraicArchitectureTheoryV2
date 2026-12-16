import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclTuple

/-! # A predicate on the ordered inputs and a partial value on its specified domain -/

noncomputable section
namespace SHIGURE.SheafDecl
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected DeclFields

universe u
variable {P : PrimitivePresentation.{u}} (S : Scheme.{u}) (d : Declaration P)

/-- A relation is a subsheaf of the input tuple, preserved by direct action on tuples. -/
def relation (Γ : List (SortName (scope d))) :
    DeclFields.Field.{u,u+1,u+1,u+1} (ZariskiSheaf S) d where
  Value X := SheafPredicate ((tuples S Γ).obj (slots X))
  Pres p q f := p.carrier ≤ (q.preimage ((tuples S Γ).map (slotsMap f))).carrier
  identity p := by
    simpa only [CategoryTheory.Functor.map_id] using SheafPredicate.respects_id p
  compose {X Y Z p q r f g} h k := by
    change p.carrier ≤ (r.preimage ((tuples S Γ).map (slotsMap f ≫ slotsMap g))).carrier
    rw [CategoryTheory.Functor.map_comp]
    exact SheafPredicate.respects_comp h k

/-- A partial operation specifies a subsheaf and a map on that very subsheaf. -/
structure PartialValue {S : Scheme.{u}} (X Y : ZariskiSheaf S) where
  /-- The chosen domain. -/
  domain : SheafPredicate X
  /-- The value is only defined on the given domain. -/
  value : domain.toSheaf ⟶ Y

/-- Both domain preservation and commutation on the domain are mandatory. -/
def partialOp (a : Arity (SortName (scope d))) :
    DeclFields.Field.{u,u+1,u+1,u+1} (ZariskiSheaf S) d where
  Value X := PartialValue ((tuples S a.inputs).obj (slots X)) (slots X a.output)
  Pres p q f :=
    ∃ h : p.domain.carrier ≤
      (q.domain.preimage ((tuples S a.inputs).map (slotsMap f))).carrier,
      p.value ≫ slotsMap f a.output =
        SheafPredicate.mapAlong ((tuples S a.inputs).map (slotsMap f)) h ≫ q.value
  identity {X} p := by
    change ∃ h : p.domain.carrier ≤ (p.domain.preimage ((tuples S a.inputs).map (𝟙 (slots X)))).carrier,
      p.value ≫ 𝟙 _ = SheafPredicate.mapAlong ((tuples S a.inputs).map (𝟙 (slots X))) h ≫ p.value
    rw [CategoryTheory.Functor.map_id]
    exact ⟨SheafPredicate.respects_id _, by simp⟩
  compose {X Y Z p q r f g} h k := by
    obtain ⟨hp, he⟩ := h
    obtain ⟨hq, hf⟩ := k
    change ∃ w : p.domain.carrier ≤
      (r.domain.preimage ((tuples S a.inputs).map (slotsMap f ≫ slotsMap g))).carrier,
      p.value ≫ slotsMap f a.output ≫ slotsMap g a.output =
        SheafPredicate.mapAlong ((tuples S a.inputs).map (slotsMap f ≫ slotsMap g)) w ≫ r.value
    rw [CategoryTheory.Functor.map_comp]
    refine ⟨SheafPredicate.respects_comp hp hq, ?_⟩
    rw [SheafPredicate.mapAlong_comp hp hq, ← Category.assoc, he, Category.assoc, hf,
      Category.assoc]

end SHIGURE.SheafDecl
