import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeSupports
import Formal.SHIGURE.Part1.ContextSelectedTerms

/-! # Primitive syntax of a supported set representative

The replacement terms and formulas are selected from the original representative.
Only their typed contexts change: variable positions and primitive names are kept.
-/

universe u

namespace SHIGURE.SemanticChanges.SetTheory

open DeclarationContext

variable {P Q : PrimitivePresentation.{u}}
  {I : Interpretation P.theory Q.theory}
  {U : DeclarationContext P} {V : DeclarationContext Q}

namespace RepresentativeSupported

/-- The original sort map restricted to the retained sort names. -/
def onSort (h : RepresentativeSupported I U V) (s : Selected.SortName U) :
    Selected.SortName V :=
  ⟨I.onSort s.val, h.sorts s.val s.property⟩

/-- The restricted sort map has exactly the original ambient value. -/
@[simp] theorem onSort_val (h : RepresentativeSupported I U V) (s : Selected.SortName U) :
    (h.onSort s).val = I.onSort s.val := rfl

/-- Retyping a retained context retains every translated sort. -/
theorem mapSortsSupported (h : RepresentativeSupported I U V)
    {Γ : List P.signature.SortType} (kept : Declaration.sorts Γ ⊆ U.declarations) :
    Declaration.sorts (Γ.map I.onSort) ⊆ V.declarations := by
  rw [Declaration.sorts_eq_image]
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact h.sorts t (kept (Declaration.sort_mem_sorts ht))

/-- Selection and the representative's sort map keep the same ordered input positions. -/
theorem context_map (h : RepresentativeSupported I U V)
    (Γ : List P.signature.SortType) (kept : Declaration.sorts Γ ⊆ U.declarations) :
    (Selected.context Γ kept).map h.onSort =
      Selected.context (Γ.map I.onSort) (h.mapSortsSupported kept) := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  simp only [List.map_map, Function.comp_def, onSort_val, Selected.map_context]
  change List.map (I.onSort ∘ Subtype.val) (Selected.context Γ kept) = _
  rw [← List.map_map, Selected.map_context]

/-- Every primitive reference of a replacement is present in its supported value graph. -/
theorem operationReferences (h : RepresentativeSupported I U V)
    (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations) :
    Selected.termReferences (I.translation.operation op) ⊆ V.declarations :=
  (Selected.termReferences_subset_graph _).trans
    (Set.subset_union_right.trans (h.operations op kept))

/-- Select one original operation replacement at its original retained input profile. -/
def operation (h : RepresentativeSupported I U V) (op : Operation P.signature)
    (kept : Declaration.ofOperation op ∈ U.declarations) :
    Term (Selected.signature V)
      ((Selected.context op.arity.inputs (operationInputs op kept)).map h.onSort)
      (h.onSort ⟨op.arity.output, operationOutput op kept⟩) :=
  (Selected.selectTerm (I.translation.operation op)
    (h.mapSortsSupported (operationInputs op kept))
    (h.sorts op.arity.output (operationOutput op kept))
    (h.operationReferences op kept)).castContext (h.context_map _ _).symm

/-- The original relation formula over the retained, translated input positions. -/
def relation (h : RepresentativeSupported I U V) (r : P.signature.Rel)
    (kept : Declaration.relation r ∈ U.declarations) :
    Formula (Selected.signature V)
      ((Selected.context (P.signature.relInputs r) (relationInputs r kept)).map h.onSort) :=
  Formula.castContext (h.context_map _ _).symm
    (Selected.selectFormula (I.translation.relation r) (h.relations r kept))

/-- The original partial-domain formula over the retained, translated input positions. -/
def partialDomain (h : RepresentativeSupported I U V) (p : P.signature.Partial)
    (kept : Declaration.partialOp p ∈ U.declarations) :
    Formula (Selected.signature V)
      ((Selected.context (P.signature.partialArity p).inputs
        (operationInputs (.partialOp p) (Declaration.ofOperation_partialOp_mem p kept))).map h.onSort) :=
  Formula.castContext (h.context_map _ _).symm
    (Selected.selectFormula (I.translation.partialDomain p) (h.domains p kept))

/-- The actual replacement data on the selected signatures, without additional choices. -/
def translation (h : RepresentativeSupported I U V) :
    Translation (Selected.signature U) (Selected.signature V) h.onSort where
  operation
    | .total f => h.operation (.total f.val)
        (by simpa only [Declaration.ofOperation_total] using f.property)
    | .partialOp p => h.operation (.partialOp p.val)
        (Declaration.ofOperation_partialOp_mem p.val p.property)
    | .quantity q => h.operation (.quantity q.val)
        (by simpa only [Declaration.ofOperation_quantity] using q.property)
  relation r := h.relation r.val r.property
  partialDomain p := h.partialDomain p.val p.property

/-- The total-operation branch is the selected original term, at unchanged positions. -/
theorem translation_total (h : RepresentativeSupported I U V) (f : Selected.Total U) :
    h.translation.operation (.total f) = h.operation (.total f.val)
      (by simpa only [Declaration.ofOperation_total] using f.property) := rfl

/-- The partial-operation branch retains the selected original partial term. -/
theorem translation_partial (h : RepresentativeSupported I U V) (p : Selected.Partial U) :
    h.translation.operation (.partialOp p) = h.operation (.partialOp p.val)
      (Declaration.ofOperation_partialOp_mem p.val p.property) := rfl

/-- The quantity branch retains the selected original quantity term. -/
theorem translation_quantity (h : RepresentativeSupported I U V) (q : Selected.Quantity U) :
    h.translation.operation (.quantity q) = h.operation (.quantity q.val)
      (by simpa only [Declaration.ofOperation_quantity] using q.property) := rfl

/-- Recover the exact selected original term by undoing only its input-context transport. -/
theorem operation_recover (h : RepresentativeSupported I U V)
    (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations) :
    (h.operation op kept).castContext (h.context_map _ _) =
      Selected.selectTerm (I.translation.operation op)
        (h.mapSortsSupported (operationInputs op kept))
        (h.sorts op.arity.output (operationOutput op kept))
        (h.operationReferences op kept) := by
  simp only [operation, Term.castContext, cast_cast, cast_eq]

/-- Recover the exact selected original relation formula. -/
theorem relation_recover (h : RepresentativeSupported I U V)
    (r : P.signature.Rel) (kept : Declaration.relation r ∈ U.declarations) :
    Formula.castContext (h.context_map _ _) (h.relation r kept) =
      Selected.selectFormula (I.translation.relation r) (h.relations r kept) := by
  simp only [relation, Formula.castContext, cast_cast, cast_eq]

/-- Recover the exact selected original partial-domain formula. -/
theorem partialDomain_recover (h : RepresentativeSupported I U V)
    (p : P.signature.Partial) (kept : Declaration.partialOp p ∈ U.declarations) :
    Formula.castContext (h.context_map _ _) (h.partialDomain p kept) =
      Selected.selectFormula (I.translation.partialDomain p) (h.domains p kept) := by
  simp only [partialDomain, Formula.castContext, cast_cast, cast_eq]

end RepresentativeSupported
end SHIGURE.SemanticChanges.SetTheory
