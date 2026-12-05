import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeRestrictionSyntax
import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeFormulaNaturality
import Formal.SHIGURE.Part1.CompositionComparison

/-! # Original proof trees of a restricted set representative

Each primitive proof is obtained by selecting the actual tree stored in the
original representative and transporting its root context. No new proof-tree
choice or semantic preservation hypothesis is introduced.
-/

universe u

namespace SHIGURE.SemanticChanges.SetTheory

open DeclarationContext

variable {P Q : PrimitivePresentation.{u}}
  {I : Interpretation P.theory Q.theory}
  {U : DeclarationContext P} {V : DeclarationContext Q}

namespace RepresentativeSupported

/-- Select the original totality tree, preserving its required-Law leaves. -/
noncomputable def selectedTotal (h : RepresentativeSupported I U V) (f : Selected.Total U) :
    Derivation (Selected.theory V) .truth (h.translation.operation (.total f)).defined := by
  let op : Operation P.signature := .total f.val
  have kept : Declaration.ofOperation op ∈ U.declarations := f.property
  let d := Selected.selectDerivation (U := V) (I.total f.val) (h.total f.val f.property)
  have selected : Derivation (Selected.theory V) .truth
      (Selected.selectTerm (I.translation.operation op)
        (h.mapSortsSupported (operationInputs op kept))
        (h.sorts op.arity.output (operationOutput op kept))
        (h.operationReferences op kept)).defined := by
    rw [← Selected.selectFormula_defined (I.translation.operation op)
      (h.mapSortsSupported (operationInputs op kept))
      (h.sorts op.arity.output (operationOutput op kept))
      (h.operationReferences op kept)
      (Selected.derivation_result (I.total f.val) (h.total f.val f.property))]
    simpa only [Selected.selectFormula_truth] using d
  have moved := selected.castContext (h.context_map op.arity.inputs (operationInputs op kept)).symm
  simpa only [translation_total, operation, Term.castContext_defined, Formula.castContext_truth] using moved

/-- Select the original quantity-totality tree with its original inference rules. -/
noncomputable def selectedQuantity (h : RepresentativeSupported I U V) (q : Selected.Quantity U) :
    Derivation (Selected.theory V) .truth (h.translation.operation (.quantity q)).defined := by
  let op : Operation P.signature := .quantity q.val
  have kept : Declaration.ofOperation op ∈ U.declarations := q.property
  let d := Selected.selectDerivation (U := V) (I.quantity q.val) (h.quantity q.val q.property)
  have selected : Derivation (Selected.theory V) .truth
      (Selected.selectTerm (I.translation.operation op)
        (h.mapSortsSupported (operationInputs op kept))
        (h.sorts op.arity.output (operationOutput op kept))
        (h.operationReferences op kept)).defined := by
    rw [← Selected.selectFormula_defined (I.translation.operation op)
      (h.mapSortsSupported (operationInputs op kept))
      (h.sorts op.arity.output (operationOutput op kept))
      (h.operationReferences op kept)
      (Selected.derivation_result (I.quantity q.val) (h.quantity q.val q.property))]
    simpa only [Selected.selectFormula_truth] using d
  have moved := selected.castContext (h.context_map op.arity.inputs (operationInputs op kept)).symm
  simpa only [translation_quantity, operation, Term.castContext_defined, Formula.castContext_truth] using moved

/-- Select the original designated-domain-to-defined tree. -/
noncomputable def selectedPartialDefined (h : RepresentativeSupported I U V) (p : Selected.Partial U) :
    Derivation (Selected.theory V) (h.translation.partialDomain p)
      (h.translation.operation (.partialOp p)).defined := by
  let op : Operation P.signature := .partialOp p.val
  have kept : Declaration.ofOperation op ∈ U.declarations := p.property
  let d := Selected.selectDerivation (U := V) (I.partialDefined p.val)
    (h.partialDefined p.val p.property)
  have selected : Derivation (Selected.theory V)
      (Selected.selectFormula (I.translation.partialDomain p.val) (h.domains p.val p.property))
      (Selected.selectTerm (I.translation.operation op)
        (h.mapSortsSupported (operationInputs op kept))
        (h.sorts op.arity.output (operationOutput op kept))
        (h.operationReferences op kept)).defined := by
    rw [← Selected.selectFormula_defined (I.translation.operation op)
      (h.mapSortsSupported (operationInputs op kept))
      (h.sorts op.arity.output (operationOutput op kept))
      (h.operationReferences op kept)
      (Selected.derivation_result (I.partialDefined p.val) (h.partialDefined p.val p.property))]
    exact d
  have moved := selected.castContext (h.context_map op.arity.inputs (operationInputs op kept)).symm
  simpa only [translation, partialDomain, operation, Term.castContext_defined] using moved

/-- Select the original converse defined-to-designated-domain tree. -/
noncomputable def selectedDefinedPartial (h : RepresentativeSupported I U V) (p : Selected.Partial U) :
    Derivation (Selected.theory V) (h.translation.operation (.partialOp p)).defined
      (h.translation.partialDomain p) := by
  let op : Operation P.signature := .partialOp p.val
  have kept : Declaration.ofOperation op ∈ U.declarations := p.property
  let d := Selected.selectDerivation (U := V) (I.definedPartial p.val)
    (h.definedPartial p.val p.property)
  have selected : Derivation (Selected.theory V)
      (Selected.selectTerm (I.translation.operation op)
        (h.mapSortsSupported (operationInputs op kept))
        (h.sorts op.arity.output (operationOutput op kept))
        (h.operationReferences op kept)).defined
      (Selected.selectFormula (I.translation.partialDomain p.val) (h.domains p.val p.property)) := by
    rw [← Selected.selectFormula_defined (I.translation.operation op)
      (h.mapSortsSupported (operationInputs op kept))
      (h.sorts op.arity.output (operationOutput op kept))
      (h.operationReferences op kept)
      (Selected.derivation_input (I.definedPartial p.val) (h.definedPartial p.val p.property))]
    exact d
  have moved := selected.castContext (h.context_map op.arity.inputs (operationInputs op kept)).symm
  simpa only [translation, partialDomain, operation, Term.castContext_defined] using moved

/-- A selected required Law refers to the same original required Law name. -/
def originalLaw (l : (Selected.theory U).LawName) : P.theory.LawName :=
  ⟨l.val.val, l.property⟩

/-- The selected required Law has exactly the original written context and formulas selected. -/
theorem originalLaw_selected (l : (Selected.theory U).LawName) :
    (Selected.theory U).law l = Selected.selectLaw (P.theory.law (originalLaw l))
      (Declaration.lawBody_subset_of_mem l.val.property) := rfl

/-- The original chosen preservation tree of a selected required Law is available unchanged. -/
noncomputable def selectedLawTree (h : RepresentativeSupported I U V)
    (l : (Selected.theory U).LawName) :
    Derivation (Selected.theory V)
      (Selected.selectFormula (I.translation.formula (P.theory.law (originalLaw l)).input)
        (Selected.derivation_input (I.preserves (originalLaw l))
          (h.preserves (originalLaw l) l.val.property)))
      (Selected.selectFormula (I.translation.formula (P.theory.law (originalLaw l)).conclusion)
        (Selected.derivation_result (I.preserves (originalLaw l))
          (h.preserves (originalLaw l) l.val.property))) :=
  Selected.selectDerivation (U := V) (I.preserves (originalLaw l))
    (h.preserves (originalLaw l) l.val.property)

/-- Restrict the original preservation tree at its original required Law. -/
noncomputable def selectedPreserves (h : RepresentativeSupported I U V)
    (l : (Selected.theory U).LawName) :
    Derivation (Selected.theory V)
      (h.translation.formula ((Selected.theory U).law l).input)
      (h.translation.formula ((Selected.theory U).law l).conclusion) := by
  let source := P.theory.law (originalLaw l)
  have keepBody : Declaration.lawBody source ⊆ U.declarations :=
    Declaration.lawBody_subset_of_mem l.val.property
  have keepInput : Declaration.formulaSupport source.input ⊆ U.declarations :=
    (Declaration.formulaSupport_input_subset_lawBody source).trans keepBody
  have keepConclusion : Declaration.formulaSupport source.conclusion ⊆ U.declarations :=
    (Declaration.formulaSupport_conclusion_subset_lawBody source).trans keepBody
  change Derivation (Selected.theory V)
    (h.translation.formula (Selected.selectFormula source.input keepInput))
    (h.translation.formula (Selected.selectFormula source.conclusion keepConclusion))
  have input := h.translation_selectFormula source.input keepInput
    (Selected.derivation_input (I.preserves (originalLaw l))
      (h.preserves (originalLaw l) l.val.property))
  have conclusion := h.translation_selectFormula source.conclusion keepConclusion
    (Selected.derivation_result (I.preserves (originalLaw l))
      (h.preserves (originalLaw l) l.val.property))
  have d := h.selectedLawTree l
  rw [← input, ← conclusion] at d
  have moved := d.castContext (h.context_map source.context
    ((Declaration.sorts_subset_formulaSupport source.input).trans keepInput)).symm
  simpa only [Formula.castContext, cast_cast, cast_eq] using moved

/-- The actual interpretation on the selected theories, generated from the original trees. -/
noncomputable def restrictedInterpretation (h : RepresentativeSupported I U V) :
    Interpretation (Selected.theory U) (Selected.theory V) where
  onSort := h.onSort
  translation := h.translation
  total := h.selectedTotal
  quantity := h.selectedQuantity
  partialDefined := h.selectedPartialDefined
  definedPartial := h.selectedDefinedPartial
  preserves := h.selectedPreserves

/-- Restriction retains the original sort map on every retained sort. -/
@[simp] theorem restrictedInterpretation_onSort (h : RepresentativeSupported I U V)
    (s : Selected.SortName U) :
    (h.restrictedInterpretation.onSort s).val = I.onSort s.val := rfl

/-- The replacement data are exactly the previously constructed selected original syntax. -/
theorem restrictedInterpretation_translation (h : RepresentativeSupported I U V) :
    h.restrictedInterpretation.translation = h.translation := rfl

/-- The totality field is generated by selecting the original totality tree. -/
theorem restrictedInterpretation_total (h : RepresentativeSupported I U V)
    (f : Selected.Total U) :
    h.restrictedInterpretation.total f = h.selectedTotal f := rfl

/-- The quantity field is generated by selecting the original quantity tree. -/
theorem restrictedInterpretation_quantity (h : RepresentativeSupported I U V)
    (q : Selected.Quantity U) :
    h.restrictedInterpretation.quantity q = h.selectedQuantity q := rfl

/-- The forward partial-domain field is the selected original tree. -/
theorem restrictedInterpretation_partialDefined (h : RepresentativeSupported I U V)
    (p : Selected.Partial U) :
    h.restrictedInterpretation.partialDefined p = h.selectedPartialDefined p := rfl

/-- The converse partial-domain field is the selected original tree. -/
theorem restrictedInterpretation_definedPartial (h : RepresentativeSupported I U V)
    (p : Selected.Partial U) :
    h.restrictedInterpretation.definedPartial p = h.selectedDefinedPartial p := rfl

/-- The required-Law field comes from the original stored preservation tree. -/
theorem restrictedInterpretation_preserves (h : RepresentativeSupported I U V)
    (l : (Selected.theory U).LawName) :
    h.restrictedInterpretation.preserves l = h.selectedPreserves l := rfl

end RepresentativeSupported
end SHIGURE.SemanticChanges.SetTheory
