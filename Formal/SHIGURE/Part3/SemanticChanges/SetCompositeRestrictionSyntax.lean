import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeTermNaturality
import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeRestriction
import Formal.SHIGURE.Part1.PositiveLogic

/-! # Literal composite programs after declaration restriction

The equalities use the actual strict term translation, including its argument
bindings. Only original primitive supports are inputs; no support condition on
the canonical composite's generated Law proofs is required.
-/

universe u

namespace SHIGURE.SemanticChanges.SetTheory

open DeclarationContext

variable {P Q W : PrimitivePresentation.{u}}
  {I : Interpretation P.theory Q.theory} {K : Interpretation Q.theory W.theory}
  {U : DeclarationContext P} {V : DeclarationContext Q} {Z : DeclarationContext W}

/-- A supported original graph retains the term's complete input context. -/
theorem graphInputSupport {A : PrimitivePresentation.{u}} {C : DeclarationContext A}
    {Γ : List A.signature.SortType} {s : A.signature.SortType} (t : Term A.signature Γ s)
    (hg : Declaration.formulaSupport t.graph ⊆ C.declarations) :
    Declaration.sorts Γ ⊆ C.declarations :=
  (tailSortsSubset s Γ).trans ((Declaration.sorts_subset_formulaSupport t.graph).trans hg)

/-- Setting 7.1 graph helper. The result sort heads the graph context, so retaining the formula
supplies its output declaration for typed substitution. -/
theorem graphOutputSupport {A : PrimitivePresentation.{u}} {C : DeclarationContext A}
    {Γ : List A.signature.SortType} {s : A.signature.SortType} (t : Term A.signature Γ s)
    (hg : Declaration.formulaSupport t.graph ⊆ C.declarations) :
    Declaration.sort s ∈ C.declarations :=
  hg ((Declaration.sorts_subset_formulaSupport t.graph)
    (Declaration.sort_mem_sorts List.mem_cons_self))

/-- Every primitive and intermediate binder of a term occurs in its actual value graph. -/
theorem graphTermSupport {A : PrimitivePresentation.{u}} {C : DeclarationContext A}
    {Γ : List A.signature.SortType} {s : A.signature.SortType} (t : Term A.signature Γ s)
    (hg : Declaration.formulaSupport t.graph ⊆ C.declarations) :
    Selected.termReferences t ⊆ C.declarations :=
  (Selected.termReferences_subset_graph t).trans (Set.subset_union_right.trans hg)

/-- Root-context transport preserves the original term references. -/
private theorem termReferences_cast {A : PrimitivePresentation.{u}}
    {Γ Δ : List A.signature.SortType} {s : A.signature.SortType}
    (same : Γ = Δ) (t : Term A.signature Γ s) :
    Selected.termReferences (P := A) (t.castContext same) = Selected.termReferences t := by
  cases same
  rfl

/-- Root-context transport preserves the formula's declarations. -/
private theorem formulaSupport_cast {A : PrimitivePresentation.{u}}
    {Γ Δ : List A.signature.SortType} (same : Γ = Δ) (p : Formula A.signature Γ) :
    Declaration.formulaSupport (P := A) (p.castContext same) = Declaration.formulaSupport p := by
  cases same
  rfl

/-- Selecting a transported term keeps the same selected original syntax. -/
private theorem selectTerm_cast {A : PrimitivePresentation.{u}} {C : DeclarationContext A}
    {Γ Δ : List A.signature.SortType} {s : A.signature.SortType}
    (same : Γ = Δ) (t : Term A.signature Γ s)
    (hΓ : Declaration.sorts Γ ⊆ C.declarations) (hΔ : Declaration.sorts Δ ⊆ C.declarations)
    (hs : Declaration.sort s ∈ C.declarations)
    (ht : Selected.termReferences t ⊆ C.declarations)
    (ht' : Selected.termReferences (t.castContext same) ⊆ C.declarations) :
    HEq (Selected.selectTerm (t.castContext same) hΔ hs ht')
      (Selected.selectTerm t hΓ hs ht) := by
  cases same
  rfl

/-- Selecting a transported formula keeps the same selected original syntax. -/
private theorem selectFormula_cast {A : PrimitivePresentation.{u}} {C : DeclarationContext A}
    {Γ Δ : List A.signature.SortType} (same : Γ = Δ) (p : Formula A.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ C.declarations)
    (hp' : Declaration.formulaSupport (p.castContext same) ⊆ C.declarations) :
    HEq (Selected.selectFormula (p.castContext same) hp') (Selected.selectFormula p hp) := by
  cases same
  rfl

/-- Term translation respects root transport without altering the original program. -/
private theorem translatedTerm_cast {A B : Signature.{u}} {f : A.SortType → B.SortType}
    (tr : Translation A B f) {Γ Δ : List A.SortType} {s : A.SortType}
    (same : Γ = Δ) (t : Term A Γ s) :
    HEq (tr.term (t.castContext same)) (tr.term t) := by
  cases same
  rfl

/-- Formula translation respects root transport without altering the original program. -/
private theorem translatedFormula_cast {A B : Signature.{u}} {f : A.SortType → B.SortType}
    (tr : Translation A B f) {Γ Δ : List A.SortType}
    (same : Γ = Δ) (p : Formula A Γ) :
    HEq (tr.formula (p.castContext same)) (tr.formula p) := by
  cases same
  rfl

/-- Translating equal typed terms respects the given input and result identifications. -/
private theorem translatedTerm_heq {A B : Signature.{u}} {f : A.SortType → B.SortType}
    (tr : Translation A B f) {Γ Δ : List A.SortType} {s t : A.SortType}
    (contexts : Γ = Δ) (results : s = t)
    {x : Term A Γ s} {y : Term A Δ t} (same : HEq x y) :
    HEq (tr.term x) (tr.term y) := by
  cases contexts
  cases results
  exact heq_of_eq (congrArg tr.term (eq_of_heq same))

namespace RepresentativeSupported

/-- Each retained operation replacement is precisely the selected original term. -/
theorem translation_operation_heq (h : RepresentativeSupported I U V)
    (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations) :
    HEq (h.translation.operation (Selected.operation op kept)) (h.operation op kept) := by
  cases op <;> rfl

/-- The actual composite's operation is selected from the original strict composite program. -/
theorem composite_operation_select (hi : RepresentativeSupported I U V)
    (hk : RepresentativeSupported K V Z) (op : Operation P.signature)
    (kept : Declaration.ofOperation op ∈ U.declarations)
    (hg : Declaration.formulaSupport ((K.comp I).translation.operation op).graph ⊆ Z.declarations) :
    HEq ((hk.restrictedInterpretation.comp hi.restrictedInterpretation).translation.operation
        (Selected.operation op kept))
      (Selected.selectTerm ((K.comp I).translation.operation op)
        (graphInputSupport _ hg) (graphOutputSupport _ hg) (graphTermSupport _ hg)) := by
  let body := I.translation.operation op
  let translated := K.translation.term body
  have targetRefs : Selected.termReferences translated ⊆ Z.declarations := by
    have refs := graphTermSupport ((K.comp I).translation.operation op) hg
    change Selected.termReferences (translated.castContext List.map_map) ⊆ Z.declarations at refs
    rw [termReferences_cast] at refs
    exact refs
  have natural := hk.translation_selectTerm body
    (hi.mapSortsSupported (operationInputs op kept))
    (hi.sorts op.arity.output (operationOutput op kept))
    (hi.operationReferences op kept) targetRefs
  have primitive := translatedTerm_heq hk.translation
    (congrArg (List.map hi.onSort) (Selected.operation_selectedInputs (keep := kept) rfl))
    (congrArg hi.onSort (Selected.operation_selectedOutput (keep := kept) rfl))
    (hi.translation_operation_heq op kept)
  have removeInputCast := translatedTerm_cast hk.translation
    (hi.context_map op.arity.inputs (operationInputs op kept)).symm
    (Selected.selectTerm body (hi.mapSortsSupported (operationInputs op kept))
      (hi.sorts op.arity.output (operationOutput op kept)) (hi.operationReferences op kept))
  have selectFlattened := selectTerm_cast
    (List.map_map (l := op.arity.inputs) (f := I.onSort) (g := K.onSort)) translated
    (hk.mapSortsSupported (hi.mapSortsSupported (operationInputs op kept)))
    (graphInputSupport ((K.comp I).translation.operation op) hg)
    (graphOutputSupport ((K.comp I).translation.operation op) hg) targetRefs (graphTermSupport _ hg)
  have flatten : HEq
      ((hk.restrictedInterpretation.comp hi.restrictedInterpretation).translation.operation
        (Selected.operation op kept))
      (hk.translation.term (hi.translation.operation (Selected.operation op kept))) :=
    cast_heq _ _
  exact flatten.trans (primitive.trans (removeInputCast.trans
    (((cast_heq _ _).symm.trans (heq_of_eq natural)).trans selectFlattened.symm)))

/-- The actual composite's relation is selected from the original successively translated formula. -/
theorem composite_relation_select (hi : RepresentativeSupported I U V)
    (hk : RepresentativeSupported K V Z) (r : P.signature.Rel)
    (kept : Declaration.relation r ∈ U.declarations)
    (hr : Declaration.formulaSupport ((K.comp I).translation.relation r) ⊆ Z.declarations) :
    HEq ((hk.restrictedInterpretation.comp hi.restrictedInterpretation).translation.relation ⟨r, kept⟩)
      (Selected.selectFormula ((K.comp I).translation.relation r) hr) := by
  let body := I.translation.relation r
  let translated := K.translation.formula body
  have targetSupport : Declaration.formulaSupport translated ⊆ Z.declarations := by
    have support := hr
    change Declaration.formulaSupport (translated.castContext List.map_map) ⊆ Z.declarations at support
    rw [formulaSupport_cast] at support
    exact support
  have natural := hk.translation_selectFormula body (hi.relations r kept) targetSupport
  have removeInputCast := translatedFormula_cast hk.translation
    (hi.context_map (P.signature.relInputs r) (relationInputs r kept)).symm
    (Selected.selectFormula body (hi.relations r kept))
  have selectFlattened := selectFormula_cast
    (List.map_map (l := P.signature.relInputs r) (f := I.onSort) (g := K.onSort))
    translated targetSupport hr
  have flatten : HEq
      ((hk.restrictedInterpretation.comp hi.restrictedInterpretation).translation.relation ⟨r, kept⟩)
      (hk.translation.formula (hi.translation.relation ⟨r, kept⟩)) := cast_heq _ _
  exact flatten.trans (removeInputCast.trans
    (((cast_heq _ _).symm.trans (heq_of_eq natural)).trans selectFlattened.symm))

/-- Both designated-domain directions use the same literally restricted composite-domain formula. -/
theorem composite_partialDomain_select (hi : RepresentativeSupported I U V)
    (hk : RepresentativeSupported K V Z) (p : P.signature.Partial)
    (kept : Declaration.partialOp p ∈ U.declarations)
    (hp : Declaration.formulaSupport ((K.comp I).translation.partialDomain p) ⊆ Z.declarations) :
    HEq ((hk.restrictedInterpretation.comp hi.restrictedInterpretation).translation.partialDomain ⟨p, kept⟩)
      (Selected.selectFormula ((K.comp I).translation.partialDomain p) hp) := by
  let body := I.translation.partialDomain p
  let translated := K.translation.formula body
  have targetSupport : Declaration.formulaSupport translated ⊆ Z.declarations := by
    have support := hp
    change Declaration.formulaSupport (translated.castContext List.map_map) ⊆ Z.declarations at support
    rw [formulaSupport_cast] at support
    exact support
  have natural := hk.translation_selectFormula body (hi.domains p kept) targetSupport
  have removeInputCast := translatedFormula_cast hk.translation
    (hi.context_map (P.signature.partialArity p).inputs
      (operationInputs (.partialOp p) (Declaration.ofOperation_partialOp_mem p kept))).symm
    (Selected.selectFormula body (hi.domains p kept))
  have selectFlattened := selectFormula_cast
    (List.map_map (l := (P.signature.partialArity p).inputs) (f := I.onSort) (g := K.onSort))
    translated targetSupport hp
  have flatten : HEq
      ((hk.restrictedInterpretation.comp hi.restrictedInterpretation).translation.partialDomain ⟨p, kept⟩)
      (hk.translation.formula (hi.translation.partialDomain ⟨p, kept⟩)) := cast_heq _ _
  exact flatten.trans (removeInputCast.trans
    (((cast_heq _ _).symm.trans (heq_of_eq natural)).trans selectFlattened.symm))

end RepresentativeSupported
end SHIGURE.SemanticChanges.SetTheory
