import Formal.SHIGURE.Part1.Contexts

/-!
# Primitive interpretations along an isomorphism of native models

A common carrier can be mapped into two models in different ways.
If an isomorphism identifies the maps, all three primitive interpretations
pulled back to that carrier agree, including the partial domains.
-/

noncomputable section
namespace SHIGURE.Inclusion.Native
open CategoryTheory DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  {A B : Models U} {X : P.signature.SortType → Type u}

/-- Each local isomorphism identifies the given interpretations on arbitrary tuples. -/
theorem view_eq (e : A ≅ B) (f : CarrierMap U X A.obj.carrier)
    (g : CarrierMap U X B.obj.carrier)
    (h : ∀ s hs x, Models.onSort e.hom s hs (f s hs x) = g s hs x) :
    A.obj.evaluation.pullback (le_refl U) f = B.obj.evaluation.pullback (le_refl U) g := by
  have hi : ∀ s hs x, Models.onSort e.inv s hs (g s hs x) = f s hs x := by
    intro s hs x
    rw [← h, ← Models.comp_onSort, e.hom_inv_id]
    rfl
  let a : ContextStructure.Hom A.obj B.obj := e.hom.hom
  let b : ContextStructure.Hom B.obj A.obj := e.inv.hom
  have ha : ∀ s hs x, a.onSort s hs (f s hs x) = g s hs x := h
  have hb : ∀ s hs x, b.onSort s hs (g s hs x) = f s hs x := hi
  apply RestrictedEvaluation.ext
  · intro r hr v
    rw [RestrictedEvaluation.pullback_relation, RestrictedEvaluation.pullback_relation]
    constructor
    · intro p
      simpa only [mapAssignment_comp _ _ (le_refl U), mapAssignment_congr ha] using
        a.relation_mem r hr _ p
    · intro p
      simpa only [mapAssignment_comp _ _ (le_refl U), mapAssignment_congr hb] using
        b.relation_mem r hr _ p
  · intro r hr v
    rw [RestrictedEvaluation.pullback_domain, RestrictedEvaluation.pullback_domain]
    constructor
    · intro p
      simpa only [mapAssignment_comp _ _ (le_refl U), mapAssignment_congr ha] using
        a.domain_mem r hr _ p
    · intro p
      simpa only [mapAssignment_comp _ _ (le_refl U), mapAssignment_congr hb] using
        b.domain_mem r hr _ p
  · intro r hr v y
    rw [RestrictedEvaluation.pullback_graph, RestrictedEvaluation.pullback_graph]
    constructor
    · intro p
      simpa only [mapAssignment_comp _ _ (le_refl U), mapAssignment_congr ha, ha] using
        a.graph_mem r hr _ _ p
    · intro p
      simpa only [mapAssignment_comp _ _ (le_refl U), mapAssignment_congr hb, hb] using
        b.graph_mem r hr _ _ p

/-- An isomorphism acting by the carrier equalities identifies the two
models strictly, including all primitive interpretations. -/
theorem strict_eq (e : A ≅ B)
    (h : ∀ s, Declaration.sort s ∈ U.declarations → A.obj.carrier s = B.obj.carrier s)
    (he : ∀ s hs x, Models.onSort e.hom s hs x = cast (h s hs) x) : A = B := by
  have hc := ContextStructure.carrier_ext (A := A.obj) (B := B.obj) h
  apply ObjectProperty.FullSubcategory.ext
  apply ContextStructure.ext hc
  rw [RestrictedEvaluation.cast_evaluation, ← B.obj.evaluation.pullback_id]
  apply view_eq e
  intro s hs x
  simp only [he, cast_cast, cast_eq]
  exact hc

/-- The original isomorphism then acts by the matching equality. -/
theorem strict_hom (e : A ≅ B) (p : A = B)
    (h : ∀ s, Declaration.sort s ∈ U.declarations → A.obj.carrier s = B.obj.carrier s)
    (he : ∀ s hs x, Models.onSort e.hom s hs x = cast (h s hs) x) :
    e.hom = eqToHom p := by
  apply Models.hom_ext
  intro s hs x
  rw [Models.eqToHom_onSort]
  exact he s hs x

end SHIGURE.Inclusion.Native
