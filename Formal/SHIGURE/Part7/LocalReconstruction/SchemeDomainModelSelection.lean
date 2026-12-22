import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainSelection
import Formal.SHIGURE.Part7.LocalReconstruction.SchemeDomainLaws

/-! # Selecting equations and inclusion Laws on domain models

## Implementation notes

A declaration selection supplies the literal text of each selected
equation and the occurrence of each renamed pair of slots. Satisfaction
is derived from the ambient model. The functor on local models is then
obtained by assembly followed by restriction and reading. Its action on
the whole domain diagram agrees with the original selection.
-/

noncomputable section
universe u v w

namespace SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
open SHIGURE.TensorDomains (expanded expandedNames)
open SHIGURE.Reconstruction.TensorDomains.Inclusions (rename)

variable {σ τ : Signature.{u}} {k : Type u} [CommRing k] {I : Type v} {J : Type w}
  {P : AffineLawPresentation k (expanded τ)} {Q : AffineLawPresentation k (expanded σ)}
  {K : J → DomainLaws.Clause τ} {L : I → DomainLaws.Clause σ}
  (n : SignatureNames σ τ) (r : LawPresentationRestriction (expandedNames n) Q P)
  (h : ∀ i, ∃ j, K j = rename n (L i))
  {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k))

include r h in
/-- A structure obeying the full list satisfies the selected clauses,
including those on domain sorts in the expanded signature. -/
theorem laws_restrict (A : Realizations P K b) :
    DomainLaws.laws Q L b ((restriction n X).obj A.obj) := by
  refine ⟨r.satisfiesSchemeLaws b A.obj.obj.obj A.property.1, fun i => ?_⟩
  obtain ⟨j, hj⟩ := h i
  rw [restriction_obj, holds_retained_iff, ← hj]
  exact A.property.2 j

/-- Restriction of the original model with all its maps of domain sheaves. -/
def realizationSelect : Realizations P K b ⥤ Realizations Q L b where
  obj A := ⟨(restriction n X).obj A.obj, laws_restrict n r h b A⟩
  map m := ObjectProperty.homMk ((restriction n X).map m.hom)
  map_id A := ObjectProperty.hom_ext _ ((restriction n X).map_id A.obj)
  map_comp m p := ObjectProperty.hom_ext _ ((restriction n X).map_comp m.hom p.hom)

/-- The induced selection of the local models of Theorem 22.2a(1). -/
def modelSelect : Models P K b ⥤ Models Q L b :=
  ReadingTransport.transport (modelIso P K b) (modelIso Q L b) (realizationSelect n r h b)

/-- Both directions of reconstruction commute with selecting the text
of equations and inclusions, on objects and on all comparisons. -/
theorem modelSelect_squares :
    modelReading P K b ⋙ modelSelect n r h b =
      realizationSelect n r h b ⋙ modelReading Q L b ∧
    modelSelect n r h b ⋙ modelAssembly Q L b =
      modelAssembly P K b ⋙ realizationSelect n r h b :=
  ⟨ReadingTransport.reading (modelIso P K b) (modelIso Q L b) _,
    ReadingTransport.assembly (modelIso P K b) (modelIso Q L b) _⟩

/-- Forgetting the two Law tests returns the selection on domain diagrams. -/
theorem modelSelect_obj (A : Models P K b) :
    ((modelSelect n r h b).obj A).obj = (select n X).obj A.obj :=
  modelReading_obj Q L b ((realizationSelect n r h b).obj ((modelAssembly P K b).obj A))

/-- Every sort, including the two auxiliary sorts for each slot, keeps
the original linear comparison after selecting its name. -/
theorem modelSelect_map {A B : Models P K b} (m : A ⟶ B) (s : (expanded σ).SortType) :
    HEq (((modelAssembly Q L b).map ((modelSelect n r h b).map m)).hom.hom.hom.onSort s)
      (((modelAssembly P K b).map m).hom.hom.hom.onSort ((expandedNames n).onSort s)) := by
  change HEq (((modelSelect n r h b ⋙ modelAssembly Q L b).map m).hom.hom.hom.onSort s) _
  rw [(modelSelect_squares n r h b).2]
  rfl

end SHIGURE.Reconstruction.ModuleSheaf.SchemeDomains
