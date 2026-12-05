import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeRestriction
import Formal.SHIGURE.Part1.ModelSemantics

/-! # A genuine partial translation through an auxiliary operation and quantity

Two different presentations have proper selected contexts. The same original
partial representative uses a binary auxiliary operation and a nullary quantity.
Its two domain proofs are the original, separately named required-Law leaves.
Removing the backward leaf leaves all primitive syntax available but rejects
the original interpretation support.
-/

universe u

namespace SHIGURE.SemanticChanges.SetTheory.AuxiliaryPartialExamples

open DeclarationContext

/-- Only the false source sort carries the partial primitive; the other sort is discarded. -/
def sourceSignature : Signature where
  SortType := Bool
  Total := Empty
  totalArity e := nomatch e
  Rel := Empty
  relInputs e := nomatch e
  Partial := Unit
  partialArity _ := ⟨[false], false⟩
  Quantity := Empty
  quantityArity e := nomatch e

/-- The source imposes no extra Laws on its nonempty partial vocabulary. -/
def source : PrimitivePresentation where
  signature := sourceSignature
  laws := ⟨Empty, Empty.elim, Empty.elim⟩
  derived e := nomatch e

/-- The target has a binary auxiliary operation, one unused binary operation, and a nullary quantity. -/
def targetSignature : Signature where
  SortType := Unit
  Total := Bool
  totalArity _ := ⟨[(), ()], ()⟩
  Rel := Unit
  relInputs _ := [()]
  Partial := Empty
  partialArity e := nomatch e
  Quantity := Unit
  quantityArity _ := ⟨[], ()⟩

/-- The actual nullary quantity used inside the partial replacement. -/
def oneTerm : Term targetSignature [()] () := .app (.quantity ()) (fun {_} i => nomatch i)

/-- The translated value is the actual nested term auxiliary(x, quantity). -/
def valueTerm : Term targetSignature [()] () :=
  .app (.total false) ((Term.var .here).argsCons (oneTerm.argsCons Term.argsNil))

/-- The designated partial domain is a named unary target relation. -/
def domainFormula : Formula targetSignature [()] := .atom (.rel () (fun i => i))

/-- False names domain-to-defined and true names defined-to-domain. -/
def domainLaw (backward : Bool) : Law targetSignature :=
  if backward then ⟨[()], valueTerm.defined, domainFormula⟩
  else ⟨[()], domainFormula, valueTerm.defined⟩

/-- The two required clauses have distinct original Law names and actual compound formulas. -/
def target : PrimitivePresentation where
  signature := targetSignature
  laws := ⟨Bool, domainLaw, fun _ => .required⟩
  derived _ role := by cases role

/-- The original source sort map collapses the unused sort without changing the retained input. -/
def translation : Translation sourceSignature targetSignature (fun _ => ()) where
  operation op := by
    cases op with
    | total e => exact nomatch e
    | quantity e => exact nomatch e
    | partialOp p => cases p; exact valueTerm
  relation e := nomatch e
  partialDomain _ := domainFormula

/-- The two original partial proofs are literal required leaves, not semantic certificates. -/
def representative : Interpretation source.theory target.theory where
  onSort _ := ()
  translation := translation
  total e := nomatch e
  quantity e := nomatch e
  partialDefined p := by
    cases p
    exact Derivation.required (T := target.theory) (⟨false, rfl⟩ : target.theory.LawName)
  definedPartial p := by
    cases p
    exact Derivation.required (T := target.theory) (⟨true, rfl⟩ : target.theory.LawName)
  preserves e := nomatch e.val

/-- Keep the actual source partial primitive and its input/output sort, dropping the spare sort. -/
def sourceContext : DeclarationContext source where
  declarations := {d | d = .sort false ∨ d = .partialOp ()}
  closed kept := by
    rcases kept with rfl | rfl
    · rw [Declaration.sort_dependencies]
      exact Set.empty_subset _
    · simp [Declaration.partial_dependencies, source, sourceSignature, Declaration.sorts_eq_image]

/-- The fixed target declaration set differs only in the backward Law name. -/
def targetKept (keepBackward : Bool) : Set (Declaration target) :=
  {d | d = .sort () ∨ d = .total false ∨ d = .quantity () ∨
    d = .relation () ∨ d = .law false ∨ keepBackward = true ∧ d = .law true}

/-- Every target sort position is retained in both contexts. -/
private theorem targetSorts_kept (b : Bool) (Γ : List target.signature.SortType) :
    Declaration.sorts (P := target) Γ ⊆ targetKept b := by
  rintro _ ⟨s, _hs, rfl⟩
  cases s
  exact Or.inl rfl

/-- The compound graph never calls the unused target operation. -/
private theorem valueGraph_no_unused :
    Declaration.total true ∉ Declaration.formula (P := target) valueTerm.graph := by
  simp [valueTerm, oneTerm, Term.graph, Term.graphAt, Operation.arity, targetSignature,
    Term.argsCons, Formula.existsMany, Formula.conjoin, Declaration.formula,
    Declaration.atomic, Declaration.ofOperation]

/-- Neither domain clause uses the spare total symbol in its written body. -/
private theorem lawBody_no_unused (name : Bool) :
    Declaration.total true ∉ Declaration.lawBody (P := target) (domainLaw name) := by
  cases name <;>
    simp [domainLaw, Declaration.lawBody, Declaration.sorts, Declaration.formula,
      Declaration.atomic, domainFormula, Term.defined, valueGraph_no_unused]

/-- Both directions have the same retained primitive body; their required names remain separate. -/
private theorem targetLawBody_kept (b name : Bool) :
    Declaration.lawBody (P := target) (domainLaw name) ⊆ targetKept b := by
  intro d used
  cases d with
  | sort s => cases s; exact Or.inl rfl
  | total f =>
    cases f with
    | false => exact Or.inr (Or.inl rfl)
    | true => exact (lawBody_no_unused name used).elim
  | quantity q => cases q; simp [targetKept]
  | relation r => cases r; simp [targetKept]
  | partialOp p => exact nomatch p
  | law l => exact (Declaration.law_notMem_lawBody l (domainLaw name) used).elim

/-- The target keeps the compound term's names and exactly the specified original Law leaves. -/
def targetContext (keepBackward : Bool) : DeclarationContext target where
  declarations := targetKept keepBackward
  closed kept := by
    rcases kept with rfl | rfl | rfl | rfl | rfl | ⟨_hb, rfl⟩
    · rw [Declaration.sort_dependencies]
      exact Set.empty_subset _
    · rw [Declaration.total_dependencies]
      exact targetSorts_kept _ _
    · rw [Declaration.quantity_dependencies]
      exact targetSorts_kept _ _
    · rw [Declaration.relation_dependencies]
      exact targetSorts_kept _ _
    · rw [Declaration.nonderived_dependencies_of_no_coefficient (P := target) false
        (by simp [target]) rfl]
      exact targetLawBody_kept _ false
    · rw [Declaration.nonderived_dependencies_of_no_coefficient (P := target) true
        (by simp [target]) rfl]
      exact targetLawBody_kept _ true

/-- Both contexts are proper, even when both required domain leaves are retained. -/
theorem contexts_proper :
    Declaration.sort true ∉ sourceContext.declarations ∧
      Declaration.total true ∉ (targetContext true).declarations := by
  simp [sourceContext, targetContext, targetKept]

/-- The omitted backward leaf is the only membership difference on Law-free declarations. -/
theorem primitive_membership_unchanged (d : Declaration target)
    (primitive : ∀ name, d ≠ .law name) :
    d ∈ (targetContext true).declarations ↔ d ∈ (targetContext false).declarations := by
  simp [targetContext, targetKept, primitive false, primitive true]

/-- Keeping the forward Law already retains the whole original value graph, including its auxiliary names. -/
theorem valueGraph_supported (b : Bool) :
    Declaration.formulaSupport (P := target) valueTerm.graph ⊆ (targetContext b).declarations := by
  have body := Declaration.lawBody_subset_of_mem
    (U := targetContext b) (name := false) (by simp [targetContext, targetKept])
  exact (Declaration.formulaSupport_ex_body (P := target) valueTerm.graph).trans
    ((Declaration.formulaSupport_conclusion_subset_lawBody (P := target) (domainLaw false)).trans body)

/-- The named domain remains available after removal of the backward proof leaf. -/
theorem domain_supported (b : Bool) :
    Declaration.formulaSupport (P := target) domainFormula ⊆ (targetContext b).declarations := by
  have body := Declaration.lawBody_subset_of_mem
    (U := targetContext b) (name := false) (by simp [targetContext, targetKept])
  exact (Declaration.formulaSupport_input_subset_lawBody (P := target) (domainLaw false)).trans body

/-- The proper contexts retain the actual compound translation and both original partial proof trees. -/
theorem supported : RepresentativeSupported representative sourceContext (targetContext true) where
  sorts _ _ := by simp [targetContext, targetKept, representative]
  operations op _ := by
    cases op with
    | total e => exact nomatch e
    | quantity e => exact nomatch e
    | partialOp p => cases p; exact valueGraph_supported true
  relations e := nomatch e
  domains _ _ := domain_supported true
  total e := nomatch e
  quantity e := nomatch e
  partialDefined p _ := by
    cases p
    change Declaration.lawBody (P := target) (domainLaw false) ∪ {Declaration.law false} ⊆ _
    exact Set.union_subset
      (Declaration.lawBody_subset_of_mem (U := targetContext true) (name := false)
        (by simp [targetContext, targetKept])) (by simp [targetContext, targetKept])
  definedPartial p _ := by
    cases p
    change Declaration.lawBody (P := target) (domainLaw true) ∪ {Declaration.law true} ⊆ _
    exact Set.union_subset
      (Declaration.lawBody_subset_of_mem (U := targetContext true) (name := true)
        (by simp [targetContext, targetKept])) (by simp [targetContext, targetKept])
  preserves e := nomatch e.val

/-- Dropping only the backward required leaf rejects the same original representative despite unchanged primitive syntax. -/
theorem unsupported_without_backward :
    ¬ RepresentativeSupported representative sourceContext (targetContext false) := by
  intro h
  have used := h.definedPartial () (by simp [sourceContext])
    (Declaration.required_mem_derivation (P := target) (⟨true, rfl⟩ : target.theory.LawName))
  simp [targetContext, targetKept] at used

/-- The original target interprets the auxiliary as addition and the nullary quantity as one. -/
def integerStructure : Structure targetSignature where
  carrier _ := ℤ
  total _ xs := xs .here + xs (.there .here)
  quantity _ _ := 1
  relation _ := Set.univ
  partialDomain p := nomatch p
  partialValue p := nomatch p

/-- The target's value terms use no partial symbols, so their evaluation is total. -/
instance targetNoPartial : IsEmpty targetSignature.Partial := inferInstanceAs (IsEmpty Empty)

/-- The actual integer structure satisfies both distinct required domain clauses. -/
def integerModel : Model target.theory where
  obj := integerStructure
  property name := by
    rcases name with ⟨b, _role⟩
    cases b with
    | false =>
      change (domainLaw false).Holds integerStructure
      intro xs _held
      exact (Term.holds_defined valueTerm integerStructure xs).2
        ⟨_, Term.evaluates_totalValue integerStructure valueTerm xs⟩
    | true =>
      change (domainLaw true).Holds integerStructure
      intro xs _held
      trivial

/-- Restrict the actual integer structure by the native primitive-name embedding. -/
def selectedIntegerStructure : Structure (Selected.signature (targetContext true)) :=
  (Selected.names (targetContext true)).restrict integerStructure

/-- The selected target likewise has no hidden partial symbols. -/
instance selectedTargetNoPartial : IsEmpty (Selected.signature (targetContext true)).Partial :=
  ⟨fun p => nomatch p.val⟩

/-- The same empty partial vocabulary is exposed under the native selected theory head. -/
instance selectedTheoryNoPartial : IsEmpty (Selected.theory (targetContext true)).signature.Partial :=
  ⟨fun p => nomatch p.val⟩

/-- The compound selected value term keeps all its original primitive references. -/
private theorem valueTermReferences :
    Selected.termReferences (P := target) valueTerm ⊆ (targetContext true).declarations :=
  supported.operationReferences (.partialOp ()) (by simp [sourceContext, Declaration.ofOperation])

/-- The native named reduct is an actual model of the selected required Laws. -/
def selectedIntegerModel : Model (Selected.theory (targetContext true)) where
  obj := selectedIntegerStructure
  property name := by
    rcases name with ⟨⟨b, _kept⟩, _role⟩
    cases b with
    | false =>
      change (Selected.selectLaw (P := target) (domainLaw false)
        (targetLawBody_kept true false)).Holds selectedIntegerStructure
      intro xs _held
      have hg : Declaration.formulaSupport (P := target) valueTerm.defined ⊆
          (targetContext true).declarations :=
        (Declaration.formulaSupport_conclusion_subset_lawBody (P := target) (domainLaw false)).trans
          (targetLawBody_kept true false)
      change (Selected.selectFormula (P := target) (U := targetContext true)
        valueTerm.defined hg).Holds selectedIntegerStructure xs
      rw [Selected.selectFormula_defined (P := target) (U := targetContext true)
        (Γ := [()]) (s := ()) valueTerm (targetSorts_kept true [()])
        (by simp [targetContext, targetKept]) valueTermReferences hg]
      exact (Term.holds_defined _ selectedIntegerStructure xs).2
        ⟨_, Term.evaluates_totalValue selectedIntegerStructure _ xs⟩
    | true =>
      change (Selected.selectLaw (P := target) (domainLaw true)
        (targetLawBody_kept true true)).Holds selectedIntegerStructure
      intro xs _held
      change (Selected.selectFormula (P := target) domainFormula
        ((Declaration.formulaSupport_conclusion_subset_lawBody (P := target) (domainLaw true)).trans
          (targetLawBody_kept true true))).Holds selectedIntegerStructure xs
      change True
      trivial

/-- This model uses the whole native primitive reduct of the original integer structure. -/
theorem selectedIntegerModel_obj :
    selectedIntegerModel.obj = (Selected.names (targetContext true)).restrict integerModel.obj := rfl

/-- The retained partial name is still the original source primitive's index. -/
def selectedPartial : Selected.Partial sourceContext := ⟨(), by simp [sourceContext]⟩

/-- The actual selected interpretation is generated from the same original representative and its supported trees. -/
noncomputable def restricted : Interpretation (Selected.theory sourceContext)
    (Selected.theory (targetContext true)) := supported.restrictedInterpretation

/-- The retained partial name recovers its original index without selecting a different translation. -/
theorem selectedPartial_index : selectedPartial.val = () := rfl

/-- The actual partial replacement is the supported selection of the original compound operation. -/
theorem restricted_operation :
    restricted.translation.operation (.partialOp selectedPartial) =
      supported.operation (.partialOp ()) (by simp [sourceContext, Declaration.ofOperation]) := rfl

/-- The actual partial domain is the supported selection of the original named relation. -/
theorem restricted_domain_formula :
    restricted.translation.partialDomain selectedPartial =
      supported.partialDomain () (by simp [sourceContext]) := rfl

/-- Domain-to-defined uses the construction selecting the original forward required leaf. -/
theorem restricted_forward_tree :
    restricted.partialDefined selectedPartial = supported.selectedPartialDefined selectedPartial := rfl

/-- Defined-to-domain uses the construction selecting the original backward required leaf. -/
theorem restricted_backward_tree :
    restricted.definedPartial selectedPartial = supported.selectedDefinedPartial selectedPartial := rfl

/-- The actual Part I pullback model has the selected source theory as its base. -/
noncomputable def pulledIntegerModel : Model (Selected.theory sourceContext) :=
  restricted.pullback.obj selectedIntegerModel

/-- The retained unary input carries the original integer value in the pulled-back native carrier. -/
def integerInput (x : ℤ) : Assignment pulledIntegerModel.obj.carrier
    ((Selected.signature sourceContext).partialArity selectedPartial).inputs :=
  Assignment.cons x Assignment.empty

/-- Every integer input lies in the actual native pullback's designated domain. -/
theorem integerInput_in_domain (x : ℤ) :
    integerInput x ∈ pulledIntegerModel.obj.partialDomain selectedPartial := by
  change (restricted.translation.partialDomain selectedPartial).Holds selectedIntegerModel.obj
    ((integerInput x).mapSorts restricted.onSort)
  change True
  trivial

/-- The selected original compound term computes addition by one, with no partial-value choice unfolded. -/
private theorem restricted_totalValue (x : ℤ) :
    (restricted.translation.operation (.partialOp selectedPartial)).totalValue selectedIntegerModel.obj
        ((integerInput x).mapSorts restricted.onSort) = x + 1 := rfl

/-- The actual translated term evaluates to the original auxiliary/quantity computation. -/
theorem restricted_evaluates (x : ℤ) :
    (restricted.translation.operation (.partialOp selectedPartial)).Evaluates selectedIntegerModel.obj
      ((integerInput x).mapSorts restricted.onSort) (x + 1) := by
  have evaluated := Term.evaluates_totalValue selectedIntegerModel.obj
    (restricted.translation.operation (.partialOp selectedPartial))
    ((integerInput x).mapSorts restricted.onSort)
  rw [restricted_totalValue x] at evaluated
  exact evaluated

/-- The native partial map returns the auxiliary-operation value, by the existing interpreted graph theorem. -/
theorem pulled_partialValue (x : ℤ) :
    pulledIntegerModel.obj.partialValue selectedPartial ⟨integerInput x, integerInput_in_domain x⟩ =
      x + 1 := by
  have graph := (restricted.pullback_graph_iff selectedIntegerModel.obj selectedIntegerModel.property
    (.partialOp selectedPartial) (integerInput x) (x + 1)).2 (restricted_evaluates x)
  obtain ⟨_domain, value⟩ :=
    (Structure.graph_partial_iff pulledIntegerModel.obj selectedPartial (integerInput x) (x + 1)).1 graph
  exact value

/-- The nonempty proper-context pullback has the concrete partial value three maps to four. -/
theorem pulled_partialValue_three :
    pulledIntegerModel.obj.partialValue selectedPartial ⟨integerInput 3, integerInput_in_domain 3⟩ = (4 : ℤ) := by
  simpa using pulled_partialValue (3 : ℤ)

end SHIGURE.SemanticChanges.SetTheory.AuxiliaryPartialExamples
