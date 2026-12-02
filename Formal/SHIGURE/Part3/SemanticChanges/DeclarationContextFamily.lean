import Formal.SHIGURE.Part3.SemanticChanges.SelectedInterpretationDerivations
import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily
import Formal.SHIGURE.Part2.Recovery.PresentationRestriction

/-!
# Declaration contexts for a category of theories

Setting 7.1 fixes representatives and the proof trees used to compare their
units and composites. A context must retain those actual trees as well as
the translated primitives. The comparison object itself never stores such
proof-tree choices.

## Implementation notes

The support comes from `Declaration.derivation`, including required Law
leaves. An arbitrary set advertised as the support would fail to ensure
that the original derivations survive restriction.
-/

open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u j v

namespace SHIGURE.SemanticChanges

/-- The selected translation with its five original derivation fields,
restricted by the Part I selection algorithm. -/
noncomputable def restrictedInterpretation {P Q : PrimitivePresentation.{u}}
    (u : Interpretation P.theory Q.theory) (U₀ : DeclarationContext P) (U₁ : DeclarationContext Q)
    (closed : IsTranslationContextPair u U₀ U₁) :
    Interpretation (DeclarationContext.Selected.theory U₀) (DeclarationContext.Selected.theory U₁) :=
  SelectedInterpretation.representative u U₀ U₁ closed

open DeclarationContext.Selected

/-- Retype both indices of a selected term for comparison of its ambient syntax. -/
private def moveTerm {S : Signature.{u}} {Γ Δ : List S.SortType} {s t : S.SortType}
    (x : Term S Γ s) (e : Γ = Δ) (d : s = t) : Term S Δ t := by
  cases e
  cases d
  exact x

/-- Reading the ambient names of a retyped selected term keeps its complete written syntax. -/
private theorem namedMovedTerm {Q : PrimitivePresentation.{u}} (V : DeclarationContext Q)
    {Γ : List Q.signature.SortType} {s} (x : Term Q.signature Γ s)
    (ks : Declaration.sort s ∈ V.declarations) (kc : Declaration.sorts Γ ⊆ V.declarations)
    (kt : termReferences x ⊆ V.declarations) {Δ t} (e : context Γ kc = Δ) (d : (⟨s, ks⟩ : SortName V) = t) :
    HEq ((names V).term (moveTerm (selectTerm x kc ks kt) e d)) x := by
  cases e
  cases d
  have same := names_selectTerm x kc ks kt
  exact (cast_heq (congrArg (fun ctx => Term Q.signature ctx s) (map_context Γ kc)) _).symm.trans (heq_of_eq same)

/-- Reading the ambient names of a transported selected formula keeps its written body. -/
private theorem namedMovedFormula {Q : PrimitivePresentation.{u}} (V : DeclarationContext Q)
    {Γ : List Q.signature.SortType} (p : Formula Q.signature Γ) (kp : Declaration.formulaSupport p ⊆ V.declarations)
    {Δ} (e : context Γ ((Declaration.sorts_subset_formulaSupport p).trans kp) = Δ) :
    HEq ((names V).formula ((selectFormula p kp).castContext e)) p := by
  cases e
  have same := names_selectFormula p kp
  exact (cast_heq (congrArg (Formula Q.signature) (map_context Γ _)) _).symm.trans (heq_of_eq same)

/-- Reading the operation replacement of the actual restricted representative recovers the original term. -/
theorem restrictedInterpretation_operation {P Q : PrimitivePresentation.{u}}
    (u : Interpretation P.theory Q.theory) (U : DeclarationContext P) (V : DeclarationContext Q)
    (h : IsTranslationContextPair u U V) (op : Operation (signature U)) :
    HEq ((names V).term ((restrictedInterpretation u U V h).translation.operation op))
      (u.translation.operation ((names U).operation op)) := by
  apply namedMovedTerm

/-- Selecting a supported interpretation retains exactly its original
primitive terms, relation formulas and domain formulas after the selected
names are embedded back into the ambient presentation. -/
theorem restrictedInterpretation_exists {P Q : PrimitivePresentation.{u}}
    (u : Interpretation P.theory Q.theory) (U₀ : DeclarationContext P) (U₁ : DeclarationContext Q)
    (closed : IsTranslationContextPair u U₀ U₁) :
    ∃ v : Interpretation (DeclarationContext.Selected.theory U₀)
        (DeclarationContext.Selected.theory U₁),
      (∀ s, (v.onSort s).val = u.onSort s.val) ∧
      (∀ op, HEq
        ((DeclarationContext.Selected.names U₁).term (v.translation.operation op))
        (u.translation.operation ((DeclarationContext.Selected.names U₀).operation op))) ∧
      (∀ r, HEq
        ((DeclarationContext.Selected.names U₁).formula (v.translation.relation r))
        (u.translation.relation ((DeclarationContext.Selected.names U₀).onRel r))) ∧
      (∀ p, HEq
        ((DeclarationContext.Selected.names U₁).formula (v.translation.partialDomain p))
        (u.translation.partialDomain ((DeclarationContext.Selected.names U₀).onPartial p))) := by
  refine ⟨restrictedInterpretation u U₀ U₁ closed, fun _ => rfl, ?_, ?_, ?_⟩
  · exact restrictedInterpretation_operation u U₀ U₁ closed
  · intro r
    exact namedMovedFormula U₁ _ (SelectedInterpretation.relation_root u U₀ U₁ closed r)
      (SelectedInterpretation.mapped_context u U₀ U₁ closed _ (DeclarationContext.relationInputs r.val r.property))
  · intro p
    exact namedMovedFormula U₁ _ (SelectedInterpretation.domain_root u U₀ U₁ closed p)
      (SelectedInterpretation.operation_context u U₀ U₁ closed (.partialOp p))

/-- Restricted interpretation retains the sort map, including empty contexts. -/
theorem restrictedInterpretation_onSort {P Q : PrimitivePresentation.{u}}
    (u : Interpretation P.theory Q.theory) (U₀ : DeclarationContext P) (U₁ : DeclarationContext Q)
    (closed : IsTranslationContextPair u U₀ U₁) (s : (DeclarationContext.Selected.signature U₀).SortType) :
    ((restrictedInterpretation u U₀ U₁ closed).onSort s).val = u.onSort s.val :=
  rfl

section RepresentativeTrees

open DeclarationContext.Selected SelectedInterpretation

variable {P Q : PrimitivePresentation.{u}} (u : Interpretation P.theory Q.theory)
  (U : DeclarationContext P) (V : DeclarationContext Q) (h : IsTranslationContextPair u U V)

/-- Re-embedding the selected `total` tree recovers the original record. -/
theorem restrictedInterpretation_total_record (n : (signature U).Total) :
    recordSelected V ((restrictedInterpretation u U V h).total n) =
      recordAmbient (Q := Q) (u.total n.val) := by
  apply record_retypeTree

/-- Re-embedding the selected `quantity` tree recovers the original record. -/
theorem restrictedInterpretation_quantity_record (n : (signature U).Quantity) :
    recordSelected V ((restrictedInterpretation u U V h).quantity n) =
      recordAmbient (Q := Q) (u.quantity n.val) := by
  apply record_retypeTree

/-- At a retained partial operation, the root definedness formula is the existential of its selected graph. -/
private theorem selectedPartialRoot (n : (signature U).Partial) :
    (selectFormula (u.translation.operation (.partialOp n.val)).defined
      (derivation_result (u.partialDefined n.val) (h.2.2.2.1 n.val n.property).1)).castContext
      (operation_context u U V h (.partialOp n)) = ((translation u U V h).operation (.partialOp n)).defined := by
  simpa only [Term.defined_eq_ex_graph, selectFormula_ex, Formula.castContext_ex] using
    congrArg Formula.ex (operation_graph u U V h (.partialOp n))

/-- Re-embedding the selected `partialDefined` tree recovers the original record. -/
theorem restrictedInterpretation_partialDefined_record (n : (signature U).Partial) :
    recordSelected V ((restrictedInterpretation u U V h).partialDefined n) =
      recordAmbient (Q := Q) (u.partialDefined n.val) := by
  exact record_retypeTree (Q := Q) V (u.partialDefined n.val) (h.2.2.2.1 n.val n.property).1
    (operation_context u U V h (.partialOp n)) rfl (selectedPartialRoot u U V h n)

/-- Re-embedding the selected `definedPartial` tree recovers the original record. -/
theorem restrictedInterpretation_definedPartial_record (n : (signature U).Partial) :
    recordSelected V ((restrictedInterpretation u U V h).definedPartial n) =
      recordAmbient (Q := Q) (u.definedPartial n.val) := by
  exact record_retypeTree (Q := Q) V (u.definedPartial n.val) (h.2.2.2.1 n.val n.property).2
    (operation_context u U V h (.partialOp n)) (selectedPartialRoot u U V h n) rfl

/-- Re-embedding the selected `preserves` tree recovers the original record. -/
theorem restrictedInterpretation_preserves_record (n : (theory U).LawName) :
    recordSelected V ((restrictedInterpretation u U V h).preserves n) =
      recordAmbient (Q := Q) (u.preserves (sourceLaw n)) := by
  apply record_retypeTree

end RepresentativeTrees

/-- Align a representative translation along its equality of sort maps. -/
def alignTranslation {P Q : PrimitivePresentation.{u}}
    (left right : Interpretation P.theory Q.theory) (same : left.onSort = right.onSort) :
    Translation P.signature Q.signature right.onSort := same ▸ left.translation

/-- A selected pair of actual proof trees, rather than the proposition that
two formulas are mutually derivable. -/
structure DerivationPair (P : PrimitivePresentation.{u}) {Γ : List P.signature.SortType}
    (p q : Formula P.signature Γ) where
  /-- The selected forward inference tree. -/
  forward : Derivation P.theory p q
  /-- The selected backward inference tree. -/
  backward : Derivation P.theory q p

/-- All declarations and required Law leaves used by either selected tree. -/
def DerivationPair.support {P : PrimitivePresentation.{u}} {Γ : List P.signature.SortType}
    {p q : Formula P.signature Γ} (proof : DerivationPair P p q) : Set (Declaration P) :=
  Declaration.derivation proof.forward ∪ Declaration.derivation proof.backward

/-- Chosen representative-identification trees in Setting 7.1. -/
structure InterpretationWitness {P Q : PrimitivePresentation.{u}}
    (left right : Interpretation P.theory Q.theory) where
  /-- Representatives agree on the sort translation. -/
  sortEq : left.onSort = right.onSort
  /-- The selected two-way value-graph derivations for every primitive operation. -/
  operation (op : Operation P.signature) : DerivationPair Q
    ((alignTranslation left right sortEq).operation op).graph
    (right.translation.operation op).graph
  /-- The selected two-way derivations for every relation. -/
  relation (r : P.signature.Rel) : DerivationPair Q
    ((alignTranslation left right sortEq).relation r) (right.translation.relation r)
  /-- The selected two-way derivations for every specified partial domain. -/
  domain (p : P.signature.Partial) : DerivationPair Q
    ((alignTranslation left right sortEq).partialDomain p) (right.translation.partialDomain p)

/-- Support of a representative-identification proof, indexed by the retained
source declaration to which the tree is relevant. -/
def InterpretationWitness.support {P Q : PrimitivePresentation.{u}}
    {left right : Interpretation P.theory Q.theory} (proof : InterpretationWitness left right) :
    Declaration P → Set (Declaration Q)
  | .sort s => {Declaration.sort (right.onSort s)}
  | .total f => (proof.operation (.total f)).support
  | .relation r => (proof.relation r).support
  | .partialOp p => (proof.operation (.partialOp p)).support ∪ (proof.domain p).support
  | .quantity q => (proof.operation (.quantity q)).support
  | .law _ => ∅

/-- The actual selected proof trees establish the usual representative
equivalence used by the Part I quotient category of theories. -/
theorem InterpretationWitness.equivalent {P Q : PrimitivePresentation.{u}}
    {left right : Interpretation P.theory Q.theory} (proof : InterpretationWitness left right) :
    left.Equivalent right := by
  exact ⟨proof.sortEq, fun op => ⟨⟨(proof.operation op).forward⟩, ⟨(proof.operation op).backward⟩⟩,
    fun r => ⟨⟨(proof.relation r).forward⟩, ⟨(proof.relation r).backward⟩⟩,
    fun p => ⟨⟨(proof.domain p).forward⟩, ⟨(proof.domain p).backward⟩⟩⟩

/-- Setting 7.1's fixed representative family, including the concrete unit
and composition identification trees. -/
structure TheoryPresentationData (J : Type j) [Category.{v} J] where
  /-- A presentation for every permitted theory. -/
  presentation : J → PrimitivePresentation.{u}
  /-- The chosen syntactic representative of each permitted interpretation. -/
  representative {i j : J} (f : i ⟶ j) :
    Interpretation (presentation i).theory (presentation j).theory
  /-- The common fixed observation/parameter subsignature, possibly empty. -/
  fixedSignature : Signature.{u}
  /-- Its genuine closed embedding in each independently presented theory. -/
  fixedNames (i : J) : Subsignature fixedSignature (presentation i).signature
  /-- Every allowed interpretation preserves the shared fixed sorts. -/
  fixedSorts {i j : J} (f : i ⟶ j) (s : fixedSignature.SortType) :
    (representative f).onSort ((fixedNames i).val.onSort s) = (fixedNames j).val.onSort s
  /-- The unit is compared using these fixed derivation trees. -/
  identityWitness (i : J) :
    InterpretationWitness (representative (𝟙 i)) (Interpretation.identity (presentation i).theory)
  /-- Composition is compared using these fixed derivation trees. -/
  compositionWitness {i j k : J} (f : i ⟶ j) (g : j ⟶ k) :
    InterpretationWitness (representative (f ≫ g))
      ((representative g).comp (representative f))

namespace ComparisonContext

/-- The common fixed vocabulary has no required Laws of its own. -/
def fixedPresentation (F : Signature.{u}) : PrimitivePresentation where
  signature := F
  laws :=
    { LawName := PEmpty
      statement := fun n => nomatch n
      role := fun n => nomatch n }
  derived n := nomatch n

/-- An embedding of primitive names determines the ambient declaration of every common name. -/
def fixedName {F : Signature.{u}} {P : PrimitivePresentation.{u}} (n : SignatureNames F P.signature) :
    Declaration (fixedPresentation F) → Declaration P := Declaration.renameNames n (fun l => nomatch l)

end ComparisonContext

namespace TheoryPresentationData

variable {J : Type j} [Category.{v} J] (D : TheoryPresentationData J)

/-- All components of the declaration context family, before closure tests. -/
abbrev ContextData := ∀ i : J, DeclarationContext (D.presentation i)

/-- Every shared primitive declaration, including all input/output sorts
forced by the closed fixed subsignature of Definition 2.2. -/
def fixedSupport (i : J) : Set (Declaration (D.presentation i)) :=
  Set.range (fun s => Declaration.sort ((D.fixedNames i).val.onSort s)) ∪
  Set.range (fun f => Declaration.total ((D.fixedNames i).val.onTotal f)) ∪
  Set.range (fun r => Declaration.relation ((D.fixedNames i).val.onRel r)) ∪
  Set.range (fun p => Declaration.partialOp ((D.fixedNames i).val.onPartial p)) ∪
  Set.range (fun q => Declaration.quantity ((D.fixedNames i).val.onQuantity q))

/-- Setting 7.1: retain translation proofs and all relevant unit/composition
proof trees, not just dependencies of the comparison signature. -/
def IsContextFamily (U : D.ContextData) : Prop :=
  (∀ {i j : J} (f : i ⟶ j), IsTranslationContextPair (D.representative f) (U i) (U j)) ∧
  (∀ i (d : Declaration (D.presentation i)), d ∈ (U i).declarations →
    (D.identityWitness i).support d ⊆ (U i).declarations) ∧
  (∀ {i j k : J} (f : i ⟶ j) (g : j ⟶ k) (d : Declaration (D.presentation i)),
    d ∈ (U i).declarations → (D.compositionWitness f g).support d ⊆ (U k).declarations)

/-- The ordered context families `Ctx(Tσ)` of Setting 7.1. -/
abbrev Ctx := {U : D.ContextData // D.IsContextFamily U}

/-- Construction 7.5 adds retention of the common fixed declarations to the
basic context-family conditions of Setting 7.1. -/
def IsComparisonContextFamily (U : D.ContextData) : Prop :=
  D.IsContextFamily U ∧ ∀ i, D.fixedSupport i ⊆ (U i).declarations

/-- Context families for restriction of the full shared comparison presentation. -/
abbrev ComparisonCtx := {U : D.ContextData // D.IsComparisonContextFamily U}

/-- A comparison context is a basic context, without imposing its stronger
fixed-retention condition on every context of Setting 7.1. -/
def ComparisonCtx.toCtx (U : D.ComparisonCtx) : D.Ctx := ⟨U.val, U.property.1⟩

/-- The fixed signature as primitive declaration data; fixing a structure
does not add required Laws to this auxiliary reduct presentation. -/
def fixedPresentation : PrimitivePresentation :=
  ComparisonContext.fixedPresentation D.fixedSignature

/-- The actual fixed declaration names inside a chosen theory presentation. -/
def fixedDeclarationName (i : J) : Declaration D.fixedPresentation → Declaration (D.presentation i) :=
  ComparisonContext.fixedName (D.fixedNames i).val

/-- Pulling back a retained primitive operation retains every sort in its profile. -/
private theorem fixedOperationSorts (U : D.Ctx) (i : J) (op : Operation D.fixedSignature)
    (kept : Declaration.ofOperation ((D.fixedNames i).val.operation op) ∈ (U.val i).declarations) :
    Declaration.sorts (P := D.fixedPresentation) (op.arity.output :: op.arity.inputs) ⊆
      D.fixedDeclarationName i ⁻¹' (U.val i).declarations := by
  rintro _ ⟨s, member, rfl⟩
  apply (U.val i).closed kept (Declaration.operationSorts_subset_dependsOn _ ?_)
  apply Declaration.sort_mem_sorts
  let n := (D.fixedNames i).val
  have shape := congrArg (fun a : Arity (D.presentation i).signature.SortType => a.output :: a.inputs)
    (n.operationArity op)
  change n.onSort s ∈ (fun a : Arity _ => a.output :: a.inputs) (n.operation op).arity
  rw [← shape]
  exact List.mem_map_of_mem (f := n.onSort) member

/-- A basic context may remove fixed declarations. Its actual retained fixed
reduct is the inverse image of the context under the closed fixed embedding. -/
def selectedFixedContext (U : D.Ctx) (i : J) : DeclarationContext D.fixedPresentation where
  declarations := D.fixedDeclarationName i ⁻¹' (U.val i).declarations
  closed := by
    intro a ha
    cases a with
    | sort s => exact Set.empty_subset _
    | total n => exact D.fixedOperationSorts U i (.total n) ha
    | quantity n => exact D.fixedOperationSorts U i (.quantity n) ha
    | relation r =>
      rintro _ ⟨s, member, rfl⟩
      apply DeclarationContext.relationInputs _ ha
      apply Declaration.sort_mem_sorts
      exact (D.fixedNames i).val.relInputs r ▸ List.mem_map_of_mem member
    | partialOp n =>
      intro d member
      rcases member with profile | extra
      · exact D.fixedOperationSorts U i (.partialOp n) ha profile
      · exact False.elim extra
    | law n => exact nomatch n

/-- The selected fixed subsignature is the existing Part I Selected
signature of the actual retained fixed declaration context. -/
abbrev selectedFixedSignature (U : D.Ctx) (i : J) :=
  DeclarationContext.Selected.signature (D.selectedFixedContext U i)

/-- Selecting the sorts of a fixed profile commutes with its inclusion in the larger signature. -/
private theorem mappedFixedContext (U : D.Ctx) (i : J) (Γ : List D.fixedSignature.SortType)
    (keep : Declaration.sorts Γ ⊆ (D.selectedFixedContext U i).declarations)
    (Δ : List (D.presentation i).signature.SortType) (kept : Declaration.sorts Δ ⊆ (U.val i).declarations)
    (shape : Γ.map (D.fixedNames i).val.onSort = Δ) :
    (context Γ keep).map (fun s : SortName (D.selectedFixedContext U i) =>
      (⟨(D.fixedNames i).val.onSort s.val, s.property⟩ : SortName (U.val i))) =
      context Δ kept := by
  apply List.map_injective_iff.2 Subtype.val_injective
  rw [List.map_map, map_context]
  change (context (U := D.selectedFixedContext U i) Γ keep).map
    ((D.fixedNames i).val.onSort ∘ (Subtype.val : SortName (D.selectedFixedContext U i) → D.fixedSignature.SortType)) = Δ
  rw [← List.map_map, map_context, shape]

/-- The lifted fixed input and output profiles name the actual arity of the ambient operation. -/
private theorem mappedFixedArity (U : D.Ctx) (i : J) (op : Operation D.fixedSignature)
    (keep : Declaration.ofOperation op ∈ (D.selectedFixedContext U i).declarations)
    (kept : Declaration.ofOperation ((D.fixedNames i).val.operation op) ∈ (U.val i).declarations) :
    (⟨(arity (U := D.selectedFixedContext U i) op keep).inputs.map (fun s : SortName (D.selectedFixedContext U i) =>
      (⟨(D.fixedNames i).val.onSort s.val, s.property⟩ : SortName (U.val i))),
      ⟨(D.fixedNames i).val.onSort (arity (U := D.selectedFixedContext U i) op keep).output.val, (arity (U := D.selectedFixedContext U i) op keep).output.property⟩⟩ :
      Arity (SortName (U.val i))) = arity (U := U.val i) ((D.fixedNames i).val.operation op) kept :=
  congrArg₂ Arity.mk (D.mappedFixedContext U i _ _ _ _ (congrArg Arity.inputs ((D.fixedNames i).val.operationArity op)))
    (Subtype.ext (congrArg Arity.output ((D.fixedNames i).val.operationArity op)))

/-- The actual closed embedding of the selected fixed reduct into the
selected theory signature, retaining every original primitive name. -/
def selectedFixedNames (U : D.Ctx) (i : J) :
    SignatureNames (D.selectedFixedSignature U i) (DeclarationContext.Selected.signature (U.val i)) where
  onSort s := ⟨(D.fixedNames i).val.onSort s.val, s.property⟩
  onTotal f := ⟨(D.fixedNames i).val.onTotal f.val, f.property⟩
  onRel r := ⟨(D.fixedNames i).val.onRel r.val, r.property⟩
  onPartial p := ⟨(D.fixedNames i).val.onPartial p.val, p.property⟩
  onQuantity q := ⟨(D.fixedNames i).val.onQuantity q.val, q.property⟩
  totalArity n := D.mappedFixedArity U i (.total n.val) n.property n.property
  relInputs r := D.mappedFixedContext U i _ _ _ _ ((D.fixedNames i).val.relInputs r.val)
  partialArity n := D.mappedFixedArity U i (.partialOp n.val) n.property n.property
  quantityArity n := D.mappedFixedArity U i (.quantity n.val) n.property n.property

/-- Selecting genuine fixed embeddings retains injectivity of all name families. -/
theorem selectedFixedNames_isInclusion (U : D.Ctx) (i : J) :
    (D.selectedFixedNames U i).IsInclusion := by
  obtain ⟨hs, ht, hr, hp, hq⟩ := (D.fixedNames i).property
  exact ⟨fun _ _ e => Subtype.ext (hs (congrArg Subtype.val e)),
    fun _ _ e => Subtype.ext (ht (congrArg Subtype.val e)), fun _ _ e => Subtype.ext (hr (congrArg Subtype.val e)),
    fun _ _ e => Subtype.ext (hp (congrArg Subtype.val e)), fun _ _ e => Subtype.ext (hq (congrArg Subtype.val e))⟩

/-- The selected fixed declarations form a genuine Part I subsignature. -/
def selectedFixedSubsignature (U : D.Ctx) (i : J) :
    Subsignature (D.selectedFixedSignature U i) (DeclarationContext.Selected.signature (U.val i)) :=
  ⟨D.selectedFixedNames U i, D.selectedFixedNames_isInclusion U i⟩

/-- Restrict the specified fixed structure itself, rather than keeping
values at declarations that the basic context removed. -/
def selectedFixedData (U : D.Ctx) (i : J) (M : Structure D.fixedSignature) :
    Structure (D.selectedFixedSignature U i) :=
  (DeclarationContext.Selected.names (D.selectedFixedContext U i)).restrict M

/-- The actual fixed-data semantic category at a basic context, with its
possibly smaller retained fixed subsignature and its restricted structure. -/
abbrev SelectedFixedModels (U : D.Ctx) (i : J) (M : Structure D.fixedSignature) :=
  FixedModel (DeclarationContext.Selected.theory (U.val i))
    (D.selectedFixedSubsignature U i) (D.selectedFixedData U i M)

/-- Retained fixed sorts agree exactly with the selected fixed reduct. -/
theorem selectedFixedSort_iff (U : D.Ctx) (i : J) (s : D.fixedSignature.SortType) :
    Declaration.sort s ∈ (D.selectedFixedContext U i).declarations ↔
      Declaration.sort ((D.fixedNames i).val.onSort s) ∈ (U.val i).declarations := Iff.rfl

/-- Restricting a basic context also restricts its actual fixed reduct. -/
theorem selectedFixedContext_mono {U V : D.Ctx} (inside : U ≤ V) (i : J) :
    D.selectedFixedContext U i ≤ D.selectedFixedContext V i := by
  intro declaration kept
  exact inside i kept

/-- The fixed-reduct restriction is directly the existing Part I selected
model restriction, with no blanket retention assumption. -/
noncomputable def selectedFixedRestriction {U V : D.Ctx} (inside : U ≤ V) (i : J) :
    Model (DeclarationContext.Selected.theory (D.selectedFixedContext V i)) ⥤
      Model (DeclarationContext.Selected.theory (D.selectedFixedContext U i)) :=
  DeclarationContext.Selected.modelRestriction (D.selectedFixedContext_mono inside i)

/-- The additional condition of Construction 7.5 keeps the whole common
fixed signature, while the basic context family can have a smaller reduct. -/
theorem selectedFixedContext_comparison (U : D.ComparisonCtx) (i : J) :
    D.selectedFixedContext (ComparisonCtx.toCtx D U) i = DeclarationContext.full D.fixedPresentation := by
  apply le_antisymm (fun _ _ => Set.mem_univ _)
  intro d _
  apply U.property.2 i
  cases d with
  | sort s => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨s, rfl⟩)))
  | total n => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨n, rfl⟩)))
  | relation r => exact Or.inl (Or.inl (Or.inr ⟨r, rfl⟩))
  | partialOp p => exact Or.inl (Or.inr ⟨p, rfl⟩)
  | quantity q => exact Or.inr ⟨q, rfl⟩
  | law n => exact nomatch n

/-- The order is componentwise declaration inclusion. -/
theorem contextFamily_le_iff (U V : D.Ctx) :
    U ≤ V ↔ ∀ i, (U.val i).declarations ⊆ (V.val i).declarations := Iff.rfl

/-- The full declaration family retains every chosen derivation tree. -/
theorem full_isContextFamily :
    D.IsContextFamily (fun i => DeclarationContext.full (D.presentation i)) :=
  ⟨fun f => full_translationContextPair (D.representative f),
    fun _ _ _ _ _ => Set.mem_univ _, fun _ _ _ _ _ _ => Set.mem_univ _⟩

/-- The full context family is always available, including empty signatures. -/
def full : D.Ctx := ⟨fun i => DeclarationContext.full (D.presentation i), D.full_isContextFamily⟩

/-- The full declaration family also satisfies the additional shared-data
retention conditions used for comparison presentations. -/
def fullComparison : D.ComparisonCtx :=
  ⟨fun i => DeclarationContext.full (D.presentation i),
    D.full_isContextFamily, fun _ _ _ => Set.mem_univ _⟩

section FunctorTrees

open DeclarationContext.Selected
open SelectedInterpretation (mapped_context formula_natural operation_graph)

/-- Keeping the free context in the pair permits substitution across the sort-map
equalities appearing in the unit and composite witnesses of Setting 7.1. -/
private abbrev IndexedFormula (S : Signature.{u}) := Σ Γ, Formula S Γ

/-- Record the context against which a retained formula is to be read. -/
private abbrev indexedFormula {S : Signature.{u}} {Γ : List S.SortType}
    (p : Formula S Γ) : IndexedFormula S := ⟨Γ, p⟩

/-- Changing the displayed free context preserves the indexed formula. -/
private theorem indexedFormula_cast {S : Signature.{u}} {Γ Δ : List S.SortType}
    (e : Γ = Δ) (p : Formula S Γ) : indexedFormula (p.castContext e) = indexedFormula p := by
  cases e
  rfl

/-- Read a formula supported by the actual root of an identification tree. -/
private def ReadsFormula {P : PrimitivePresentation.{u}} (U : DeclarationContext P)
    (p : IndexedFormula P.signature) (p' : IndexedFormula (signature U)) : Prop :=
  ∀ keep : Declaration.formulaSupport p.2 ⊆ U.declarations,
    indexedFormula (selectFormula p.2 keep) = p'

/-- Context transport leaves the selected formula and its free context together. -/
private theorem readsFormula_cast {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    {Γ : List P.signature.SortType} {p : Formula P.signature Γ}
    {Δ : List (signature U).SortType} {p' : Formula (signature U) Δ}
    (keep : Declaration.formulaSupport p ⊆ U.declarations)
    {e : context Γ ((Declaration.sorts_subset_formulaSupport p).trans keep) = Δ}
    (same : (selectFormula p keep).castContext e = p') :
    ReadsFormula U (indexedFormula p) (indexedFormula p') := by
  intro _
  exact (indexedFormula_cast e _).symm.trans (congrArg indexedFormula same)

/-- Retyping either end of a sequent does not alter its identification tree. -/
private theorem root_cast {S : Signature.{u}} {Γ Δ : List S.SortType}
    {p : Formula S Γ} {q : Formula S Δ} (same : indexedFormula p = indexedFormula q)
    (e : Γ = Δ) : p.castContext e = q := by
  cases e
  exact eq_of_heq (Sigma.mk.inj same).2

/-- Select each of the two specified trees using precisely the support of that pair.
The two root transports give the sequent of the restricted representative. -/
private theorem selectWitnessPair {P : PrimitivePresentation.{u}} (U : DeclarationContext P)
    {Γ : List P.signature.SortType} {p q : Formula P.signature Γ}
    {Δ : List (signature U).SortType} {p' q' : Formula (signature U) Δ}
    (d : DerivationPair P p q) (kept : d.support ⊆ U.declarations)
    (hp : ReadsFormula U (indexedFormula p) (indexedFormula p'))
    (hq : ReadsFormula U (indexedFormula q) (indexedFormula q')) :
    Derivation.Equivalent (theory U) p' q' := by
  have one {a b : Formula P.signature Γ} {x y : Formula (signature U) Δ}
      (tree : Derivation P.theory a b) (src : Declaration.derivation tree ⊆ U.declarations)
      (hx : ReadsFormula U (indexedFormula a) (indexedFormula x))
      (hy : ReadsFormula U (indexedFormula b) (indexedFormula y)) :
      Nonempty (Derivation (theory U) x y) := by
    have first := hx (derivation_input tree src)
    have last := hy (derivation_result tree src)
    let e := congrArg Sigma.fst first
    exact ⟨SelectedInterpretation.retypeTree (selectDerivation tree src) e (root_cast first e)
      (root_cast last e)⟩
  exact ⟨one d.forward (Set.subset_union_left.trans kept) hp hq,
    one d.backward (Set.subset_union_right.trans kept) hq hp⟩

/-- Componentwise reading of a translation uses its operation graphs, relation
replacements and partial domains, as in the Part I equivalence of representatives. -/
private structure ReadsTranslation {P Q : PrimitivePresentation.{u}}
    (U : DeclarationContext P) (V : DeclarationContext Q)
    {f : P.signature.SortType → Q.signature.SortType}
    {g : (signature U).SortType → (signature V).SortType}
    (t : Translation P.signature Q.signature f) (t' : Translation (signature U) (signature V) g) : Prop where
  /-- The chosen output sort retains the original sort name. -/
  sorts (s) : (g s).val = f s.val
  /-- Read the replacement value graph of a retained operation. -/
  graph (op) : ReadsFormula V (indexedFormula (t.operation ((names U).operation op)).graph)
    (indexedFormula (t'.operation op).graph)
  /-- Read a retained relation's designated positive formula. -/
  rel (r : Rel U) : ReadsFormula V (indexedFormula (t.relation r.val)) (indexedFormula (t'.relation r))
  /-- Read the designated domain formula of a retained partial operation. -/
  dom (n : Partial U) : ReadsFormula V (indexedFormula (t.partialDomain n.val)) (indexedFormula (t'.partialDomain n))

/-- Retyping the two sort maps preserves the three statements about their primitive syntax. -/
private theorem readsTranslation_transport {P Q : PrimitivePresentation.{u}}
    {U : DeclarationContext P} {V : DeclarationContext Q}
    {f f' : P.signature.SortType → Q.signature.SortType}
    {g g' : (signature U).SortType → (signature V).SortType}
    {t : Translation P.signature Q.signature f} {v : Translation (signature U) (signature V) g}
    (e : f = f') (d : g = g') (h : ReadsTranslation U V t v) :
    ReadsTranslation U V (e ▸ t) (d ▸ v) := by
  cases e
  cases d
  exact h

/-- The chosen restriction of an interpretation reads all three primitive formula families. -/
private theorem readsRepresentative {P Q : PrimitivePresentation.{u}}
    (u : Interpretation P.theory Q.theory) (U : DeclarationContext P) (V : DeclarationContext Q)
    (h : IsTranslationContextPair u U V) :
    ReadsTranslation U V u.translation (restrictedInterpretation u U V h).translation where
  sorts _ := rfl
  graph op := readsFormula_cast _ (operation_graph u U V h op)
  rel r := readsFormula_cast (SelectedInterpretation.relation_root u U V h r)
    (e := mapped_context u U V h _ (DeclarationContext.relationInputs r.val r.property)) rfl
  dom n := readsFormula_cast (SelectedInterpretation.domain_root u U V h n)
    (e := mapped_context u U V h _ (DeclarationContext.operationInputs (.partialOp n.val) n.property)) rfl

/-- A retained ambient comparison gives equivalence of the selected representatives
by selecting its actual unit or composite identification tree for each primitive. -/
private theorem equivalentOfRetainedWitness {P Q : PrimitivePresentation.{u}}
    {U : DeclarationContext P} {V : DeclarationContext Q}
    {a b : Interpretation P.theory Q.theory} {a' b' : Interpretation (theory U) (theory V)}
    (proof : InterpretationWitness a b)
    (keep : ∀ d ∈ U.declarations, proof.support d ⊆ V.declarations)
    (ha : ReadsTranslation U V a.translation a'.translation)
    (hb : ReadsTranslation U V b.translation b'.translation) :
    a'.Equivalent b' := by
  have sortEq : a'.onSort = b'.onSort := by
    funext s
    exact Subtype.ext ((ha.sorts s).trans ((congrFun proof.sortEq s.val).trans (hb.sorts s).symm))
  have aligned := readsTranslation_transport proof.sortEq sortEq ha
  refine Interpretation.Equivalent.of_translation sortEq (Translation.Equivalent.of_primitives ?_ ?_ ?_)
  · intro op
    apply selectWitnessPair V (proof.operation ((names U).operation op)) _ (aligned.graph op) (hb.graph op)
    cases op with
    | total x => exact keep (.total x.val) x.property
    | partialOp x => exact Set.subset_union_left.trans (keep (.partialOp x.val) x.property)
    | quantity x => exact keep (.quantity x.val) x.property
  · intro r
    exact selectWitnessPair V (proof.relation r.val) (keep (.relation r.val) r.property)
      (aligned.rel r) (hb.rel r)
  · intro n
    exact selectWitnessPair V (proof.domain n.val) (Set.subset_union_right.trans (keep (.partialOp n.val) n.property))
      (aligned.dom n) (hb.dom n)

/-- Keep both indices of the primitive replacement term when comparing the
literal inputs of composable interpretations. -/
private abbrev IndexedTerm (S : Signature.{u}) := Σ Γ, Σ s, Term S Γ s

/-- The packed term exposes enough typing data to transport its graph. -/
private abbrev indexedTerm {S : Signature.{u}} {Γ : List S.SortType} {s : S.SortType}
    (t : Term S Γ s) : IndexedTerm S := ⟨Γ, s, t⟩

/-- A transport of the free context changes only the displayed type. -/
private theorem indexedTerm_cast {S : Signature.{u}} {Γ Δ : List S.SortType} {s : S.SortType}
    (e : Γ = Δ) (t : Term S Γ s) : indexedTerm (t.castContext e) = indexedTerm t := by
  cases e
  rfl

/-- A selected term retains its name, binder and argument syntax at the same
positions for any proof of retention of its references. -/
private def ReadsTerm {P : PrimitivePresentation.{u}} (U : DeclarationContext P)
    (x : IndexedTerm P.signature) (y : IndexedTerm (signature U)) : Prop :=
  ∀ (free : Declaration.sorts x.1 ⊆ U.declarations) (out : Declaration.sort x.2.1 ∈ U.declarations)
    (refs : termReferences x.2.2 ⊆ U.declarations), indexedTerm (selectTerm x.2.2 free out refs) = y

/-- A selected term gives the selected value graph, by the Part I graph expansion. -/
private theorem readsTerm_graph {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    {Γ : List P.signature.SortType} {s : P.signature.SortType} {x : Term P.signature Γ s}
    {Δ : List (signature U).SortType} {t : (signature U).SortType} {y : Term (signature U) Δ t}
    (reads : ReadsTerm U (indexedTerm x) (indexedTerm y)) :
    ReadsFormula U (indexedFormula x.graph) (indexedFormula y.graph) := by
  intro keep
  have sorts := (Declaration.sorts_subset_formulaSupport x.graph).trans keep
  let free := (DeclarationContext.tailSortsSubset s Γ).trans sorts
  let out := sorts (Declaration.sort_mem_sorts List.mem_cons_self)
  let refs := (termReferences_subset_graph x).trans (Set.subset_union_right.trans keep)
  have source := selectFormula_graphAt x (fun i => .there i) .here free sorts refs keep
  have shifted : (selectTerm x free out refs).graphAt (selectRenaming free sorts (fun i => .there i))
      (selectVar sorts Var.here) = (selectTerm x free out refs).graph :=
    congrArg (fun ρ : Renaming (context Γ free) (context (s :: Γ) sorts) =>
      (selectTerm x free out refs).graphAt (@ρ) (selectVar sorts Var.here)) (selectRenaming_there out free)
  have written := congrArg (fun z : IndexedTerm (signature U) => indexedFormula z.2.2.graph) (reads free out refs)
  exact (congrArg indexedFormula (source.trans shifted)).trans written

/-- Read an unshifted primitive term before the identity translation transports
its free context along the identity sort function. -/
private def primitiveTerm {S : Signature.{u}} (op : Operation S) : Term S op.arity.inputs op.arity.output :=
  .app op (fun i => .var i)

/-- The identity operation has precisely the unshifted variable arguments. -/
private theorem identityTerm_input {S : Signature.{u}} (op : Operation S) :
    indexedTerm ((Translation.identity S).operation op) = indexedTerm (primitiveTerm op) := by
  let e := (List.map_id op.arity.inputs).symm
  have move {Δ : List S.SortType} (d : op.arity.inputs = Δ) :
      (primitiveTerm op).castContext d = .app op (fun i => .var (Renaming.castContext d i)) := by
    cases d
    rfl
  refine Eq.trans ?_ (indexedTerm_cast e _)
  apply congrArg indexedTerm
  rw [move]
  change Term.app op (fun i => .var (i.mapSorts id)) =
    Term.app op (fun i => .var (Renaming.castContext e i))
  apply congrArg (Term.app op)
  funext s i
  exact congrArg Term.var (congrFun (congrFun Renaming.mapSorts_id_eq_castContext s) i)

/-- Reading a variable-input operation uses the original argument order and
the inverse laws for the selected and ambient variable positions. -/
private theorem readsPrimitiveTerm {P : PrimitivePresentation.{u}} (U : DeclarationContext P)
    (op : Operation (signature U)) :
    ReadsTerm U (indexedTerm (primitiveTerm ((names U).operation op))) (indexedTerm (primitiveTerm op)) := by
  intro free out refs
  cases op <;> apply congrArg indexedTerm <;> unfold primitiveTerm <;> rw [selectTerm_app] <;>
    apply congrArg (Term.app _) <;> funext s i <;> exact congrArg Term.var (selectVar_ambientVar _ i)

/-- Selecting the ambient graph of a retained primitive keeps its name, input positions, and result position. -/
theorem selected_primitive_graph {P : PrimitivePresentation.{u}} (V : DeclarationContext P)
    (op : Operation (signature V))
    (kept : Declaration.formulaSupport (Term.app ((names V).operation op) (fun i => .var i)).graph ⊆ V.declarations) :
    HEq (selectFormula (Term.app ((names V).operation op) (fun i => .var i)).graph kept)
      (Term.app op (fun i => .var i)).graph :=
  (Sigma.mk.inj ((readsTerm_graph (readsPrimitiveTerm V op)) kept)).2

/-- The relation replacement of an identity is its atom on the original variables. -/
private theorem identityRel_input {S : Signature.{u}} (r : S.Rel) :
    indexedFormula ((Translation.identity S).relation r) =
      indexedFormula (Formula.atom (.rel r (fun i => i))) := by
  refine Eq.trans ?_ (indexedFormula_cast (List.map_id _).symm _)
  apply congrArg indexedFormula
  rw [Formula.castContext_eq_rename, Formula.rename_atom, Atomic.rename_rel, Translation.identity_relation,
    Renaming.mapSorts_id_eq_castContext]

/-- The domain replacement of an identity is the original designated domain atom. -/
private theorem identityDom_input {S : Signature.{u}} (p : S.Partial) :
    indexedFormula ((Translation.identity S).partialDomain p) =
      indexedFormula (Formula.atom (.domain p (fun i => i))) := by
  refine Eq.trans ?_ (indexedFormula_cast (List.map_id _).symm _)
  apply congrArg indexedFormula
  rw [Formula.castContext_eq_rename, Formula.rename_atom, Atomic.rename_domain, Translation.identity_domain,
    Renaming.mapSorts_id_eq_castContext]

/-- Both identities use the same primitive names in the same variable positions. -/
private theorem readsIdentity {P : PrimitivePresentation.{u}} (U : DeclarationContext P) :
    ReadsTranslation U U (Translation.identity P.signature) (Translation.identity (signature U)) where
  sorts _ := rfl
  graph op := by
    apply readsTerm_graph
    rw [identityTerm_input, identityTerm_input]
    exact readsPrimitiveTerm U op
  rel r := by
    rw [identityRel_input, identityRel_input]
    intro keep
    apply congrArg indexedFormula
    simp only [selectFormula_atom, selectAtomic_rel, selectRenaming_id]
    rfl
  dom p := by
    rw [identityDom_input, identityDom_input]
    intro keep
    apply congrArg indexedFormula
    simp only [selectFormula_atom, selectAtomic_domain]
    exact congrArg (fun ρ : Renaming ((signature U).partialArity p).inputs ((signature U).partialArity p).inputs =>
      Formula.atom (Atomic.domain (sig := signature U) p (@ρ))) (selectRenaming_id (DeclarationContext.operationInputs (.partialOp p.val) p.property))

/-- Selecting a successively translated relation or partial domain can be done
in the intermediate theory and then in the target theory. -/
private theorem readsTranslatedFormula {P Q : PrimitivePresentation.{u}}
    (v : Interpretation P.theory Q.theory) (U : DeclarationContext P) (V : DeclarationContext Q)
    (h : IsTranslationContextPair v U V) {Γ : List P.signature.SortType}
    (p : Formula P.signature Γ) (keep : Declaration.formulaSupport p ⊆ U.declarations)
    {Δ : List (signature U).SortType} (q : Formula (signature U) Δ)
    (read : ReadsFormula U (indexedFormula p) (indexedFormula q)) :
    ReadsFormula V (indexedFormula (v.translation.formula p))
      (indexedFormula ((SelectedInterpretation.translation v U V h).formula q)) := by
  intro dst
  have natural := formula_natural v U V h p keep dst
  exact ((indexedFormula_cast _ _).symm.trans (congrArg indexedFormula natural)).trans
    (congrArg (fun z : IndexedFormula (signature U) =>
      indexedFormula ((SelectedInterpretation.translation v U V h).formula z.2)) (read keep))

/-- The associative context cast on a composite formula preserves its indexed syntax. -/
private theorem compositeRel_inputs {S T W : Signature.{u}} {f : S.SortType → T.SortType}
    {g : T.SortType → W.SortType} (a : Translation S T f) (b : Translation T W g) (r : S.Rel) :
    indexedFormula ((b.comp a).relation r) = indexedFormula (b.formula (a.relation r)) :=
  indexedFormula_cast List.map_map _

/-- The associative context cast retains the composite partial domain's syntax. -/
private theorem compositeDom_inputs {S T W : Signature.{u}} {f : S.SortType → T.SortType}
    {g : T.SortType → W.SortType} (a : Translation S T f) (b : Translation T W g) (p : S.Partial) :
    indexedFormula ((b.comp a).partialDomain p) = indexedFormula (b.formula (a.partialDomain p)) :=
  indexedFormula_cast List.map_map _

/-- Count a variable's position from the front, independently of its sort and context casts. -/
private def varDepth {K : Type u} : {Γ : List K} → {s : K} → Var Γ s → Nat
  | _, _, .here => 0
  | _, _, .there i => (varDepth i).succ

/-- Retyping the variables embedded by the selected signature keeps their depths. -/
private theorem depth_map {S T : Type u} (f : S → T) {Γ : List S} {s : S} (i : Var Γ s) :
    varDepth (i.mapSorts f) = varDepth i := by induction i <;> simp_all [varDepth, Var.mapSorts]

/-- Position is unchanged by transport along equal argument lists. -/
private theorem depth_cast {K : Type u} {Γ Δ : List K} {s : K} (e : Γ = Δ) (i : Var Γ s) :
    varDepth (Renaming.castContext e i) = varDepth i := by cases e; rfl

/-- A position in a fixed list determines both its sort and typed variable. -/
private theorem depth_ext {K : Type u} {Γ : List K} {s t : K} (i : Var Γ s) (j : Var Γ t)
    (same : varDepth i = varDepth j) : (⟨s, i⟩ : Σ a, Var Γ a) = ⟨t, j⟩ := by
  induction i generalizing t with
  | here => cases j <;> simp_all [varDepth]
  | @there Γ s a i ih =>
    cases j with
    | here => simp [varDepth] at same
    | there j =>
      exact congrArg (fun z : Σ t, Var Γ t => (⟨z.1, Var.there (t := a) z.2⟩ : Σ t, Var (a :: Γ) t))
        (ih j (Nat.succ.inj same))

/-- Every syntactically selected variable refers to the same depth in its original context. -/
private theorem depth_selected {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    {Γ : List P.signature.SortType} (keep : Declaration.sorts Γ ⊆ U.declarations)
    {s : P.signature.SortType} (i : Var Γ s) :
    varDepth (selectVar keep i) = varDepth i := by
  induction i with
  | here => rfl
  | there i ih => exact congrArg Nat.succ (ih _)

/-- A selected variable read back in the ambient context has its original depth. -/
private theorem depth_ambient {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    {Γ : List P.signature.SortType} (keep : Declaration.sorts Γ ⊆ U.declarations)
    {s : SortName U} (i : Var (context Γ keep) s) : varDepth (ambientVar keep i) = varDepth i := by
  exact (depth_selected keep _).symm.trans (congrArg varDepth (selectVar_ambientVar keep i))

/-- Match a term over the selected names with a term over ambient names one
constructor at a time. Positional equality makes strict argument blocks independent
of the casts of their input lists. -/
private inductive SameTerm {P : PrimitivePresentation.{u}} (U : DeclarationContext P) :
    {Γ : List P.signature.SortType} → {s : P.signature.SortType} → Term P.signature Γ s →
    {Δ : List (signature U).SortType} → {t : (signature U).SortType} → Term (signature U) Δ t → Prop where
  | var {Γ Δ s t} {i : Var Γ s} {j : Var Δ t} (depth : varDepth i = varDepth j) :
      SameTerm U (.var i) (.var j)
  | app {Γ Δ} {op : Operation P.signature} {op' : Operation (signature U)}
      {xs : ∀ {a}, Var op.arity.inputs a → Term P.signature Γ a}
      {ys : ∀ {a}, Var op'.arity.inputs a → Term (signature U) Δ a}
      (name : op = (names U).operation op')
      (args : ∀ {s t} (i : Var op.arity.inputs s) (j : Var op'.arity.inputs t),
        varDepth i = varDepth j → SameTerm U (xs i) (ys j)) :
      SameTerm U (.app op xs) (.app op' ys)
  | bind {Γ Δ a b s t} {x : Term P.signature Γ a} {y : Term (signature U) Δ b}
      {p : Term P.signature (a :: Γ) s} {q : Term (signature U) (b :: Δ) t}
      (bound : a = b.val) (first : SameTerm U x y) (body : SameTerm U p q) :
      SameTerm U (.letBind x p) (.letBind y q)

/-- At fixed indices, equality of packed terms gives ordinary syntax equality. -/
private theorem unpack_term {S : Signature.{u}} {Γ : List S.SortType} {s : S.SortType}
    {x y : Term S Γ s} (eqn : indexedTerm x = indexedTerm y) : x = y :=
  eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj eqn).2)).2

/-- Reading a constructor-wise matched term gives equality with the Part I
selection algorithm, including under each strict binder. -/
private theorem readsTerm_of_same {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    {Γ : List P.signature.SortType} {s : P.signature.SortType} {x : Term P.signature Γ s}
    {Δ : List (signature U).SortType} {t : (signature U).SortType} {y : Term (signature U) Δ t}
    (freeEq : Δ.map Subtype.val = Γ) (outEq : t.val = s) (same : SameTerm U x y) :
    ReadsTerm U (indexedTerm x) (indexedTerm y) := by
  have contexts {Γ : List P.signature.SortType} {Δ : List (signature U).SortType}
      (keep : Declaration.sorts Γ ⊆ U.declarations) (same : Δ.map Subtype.val = Γ) : context Γ keep = Δ :=
    List.map_injective_iff.2 Subtype.val_injective ((map_context Γ keep).trans same.symm)
  have vars {A B : List (signature U).SortType} {s t} (i : Var A s) (j : Var B t)
      (ctx : A = B) (dep : varDepth i = varDepth j) :
      indexedTerm (Term.var (sig := signature U) i) = indexedTerm (Term.var j) := by
    cases ctx
    exact congrArg (fun z : Σ s, Var A s => indexedTerm (Term.var (sig := signature U) z.2)) (depth_ext i j dep)
  have apps {A B : List (signature U).SortType} (op : Operation (signature U))
      (xs : ∀ {t}, Var op.arity.inputs t → Term (signature U) A t)
      (ys : ∀ {t}, Var op.arity.inputs t → Term (signature U) B t) (ctx : A = B)
      (equal : ∀ {t} (j : Var op.arity.inputs t), indexedTerm (xs j) = indexedTerm (ys j)) :
      indexedTerm (Term.app op xs) = indexedTerm (Term.app op ys) := by
    cases ctx
    apply congrArg indexedTerm
    apply congrArg (Term.app op)
    funext t j
    exact unpack_term (equal j)
  have binds {A B : List (signature U).SortType} {a b s t}
      (x : Term (signature U) A a) (y : Term (signature U) B b)
      (p : Term (signature U) (a :: A) s) (q : Term (signature U) (b :: B) t)
      (ctx : A = B) (bound : a = b) (result : s = t)
      (first : indexedTerm x = indexedTerm y) (body : indexedTerm p = indexedTerm q) :
      indexedTerm (x.letBind p) = indexedTerm (y.letBind q) := by
    cases ctx
    cases bound
    cases result
    exact congrArg indexedTerm (congrArg₂ Term.letBind (unpack_term first) (unpack_term body))
  induction same with
  | var d =>
    intro free out refs
    exact vars _ _ (contexts free freeEq) ((depth_selected free _).trans d)
  | @app Γ Δ op op' xs ys name _ ih =>
    intro free out refs
    subst op
    cases op' <;> apply apps _ _ _ (contexts free freeEq) <;> intro t j <;>
      exact ih (ambientVar _ j) j (depth_ambient _ j) freeEq rfl free t.property _
  | bind bound _ _ ix ib =>
    intro free out refs
    exact binds _ _ _ _ (contexts free freeEq) (Subtype.ext bound) (Subtype.ext outEq.symm)
      (ix freeEq bound.symm _ _ _) (ib (congrArg₂ List.cons bound.symm freeEq) outEq _ _ _)

/-- Compare renamings by their action on the same variable position.
The free and bound sort lists may lie in different signatures. -/
private def SamePositions {S T : Type u} {Γ Λ : List S} {Δ Ξ : List T}
    (ρ : Renaming Γ Λ) (σ : Renaming Δ Ξ) : Prop :=
  ∀ {a b} (i : Var Γ a) (j : Var Δ b), varDepth i = varDepth j → varDepth (ρ i) = varDepth (σ j)

/-- Lifting a pair of positional renamings fixes the head and lifts the tail. -/
private theorem same_lift {S T : Type u} {Γ Λ : List S} {Δ Ξ : List T}
    {ρ : Renaming Γ Λ} {σ : Renaming Δ Ξ} (same : SamePositions ρ σ) (a : S) (b : T) :
    SamePositions (Renaming.lift (s := a) ρ) (Renaming.lift (s := b) σ) := by
  intro s t i j dep
  cases i <;> cases j <;> simp_all [Renaming.lift, varDepth, SamePositions]
  exact same _ _ dep

/-- Constructor-wise term comparison is preserved under matching renamings,
including the lifted renaming in the body of a strict binder. -/
private theorem same_rename {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    {Γ : List P.signature.SortType} {s : P.signature.SortType} {x : Term P.signature Γ s}
    {Δ : List (signature U).SortType} {t : (signature U).SortType} {y : Term (signature U) Δ t}
    (same : SameTerm U x y) :
    ∀ {Λ Ξ} (ρ : Renaming Γ Λ) (σ : Renaming Δ Ξ), SamePositions ρ σ →
      SameTerm U (x.rename ρ) (y.rename σ) := by
  induction same with
  | var dep => exact fun ρ σ h => .var (h _ _ dep)
  | app e _ ih => exact fun ρ σ h => .app e (fun i j d => ih i j d ρ σ h)
  | bind e _ _ ix ib => exact fun ρ σ h => .bind e (ix ρ σ h) (ib _ _ (same_lift h _ _))

/-- Appending older variables leaves the position of each variable in the leading block unchanged. -/
private theorem depth_inLeft {K : Type u} {Γ : List K} {s : K} (i : Var Γ s) (Δ : List K) :
    varDepth (i.inLeft Δ) = varDepth i := by
  induction i with
  | here => rfl
  | there i ih => exact congrArg Nat.succ ih

/-- Shifting behind a prefix adds the number of inserted variables to the depth. -/
private theorem depth_shift {K : Type u} {Γ : List K} {s : K} (i : Var Γ s) (Λ : List K) :
    varDepth (i.shift Λ) = Λ.length + varDepth i := by
  induction Λ with
  | nil => simp [Var.shift]
  | cons a Λ ih => simpa [Var.shift, varDepth, Nat.succ_add] using congrArg Nat.succ ih

/-- Insertion after two equally long prefixes has the same effect on variable depths. -/
private theorem same_insert {K L : Type u} {Γ : List K} {Δ : List L}
    (f : L → K) (Λ : List L) (s : K) (t : L) :
    SamePositions (Renaming.insertAfter (Γ := Γ) (s := s) (Λ.map f))
      (Renaming.insertAfter (Γ := Δ) (s := t) Λ) := by
  induction Λ with
  | nil => exact fun i j dep => congrArg Nat.succ dep
  | cons a Λ ih => exact same_lift ih _ _

/-- Moving the newest variable behind a prefix uses the same permutation in both signatures. -/
private theorem same_move {K L : Type u} {Γ : List K} {Δ : List L}
    (f : L → K) (Λ : List L) (s : K) (t : L) :
    SamePositions (Renaming.moveHead (Γ := Γ) (s := s) (Λ.map f))
      (Renaming.moveHead (Γ := Δ) (s := t) Λ) := by
  intro a b i j dep
  cases i with
  | here =>
    cases j with
    | here => simp [Renaming.moveHead, depth_shift, varDepth]
    | there j => simp [varDepth] at dep
  | there i =>
    cases j with
    | here => simp [varDepth] at dep
    | there j => exact same_insert f Λ s t i j (Nat.succ.inj dep)

/-- Strict binding consumes the same argument positions in order. Its recursive
case weakens the remaining terms and moves the current variable past the prefix. -/
private theorem same_letArguments {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    (Λ : List (signature U).SortType) :
    ∀ {Γ Δ s t}
      (xs : ∀ {a}, Var (Λ.map Subtype.val) a → Term P.signature Γ a)
      (ys : ∀ {b}, Var Λ b → Term (signature U) Δ b)
      (p : Term P.signature (Λ.map Subtype.val ++ Γ) s)
      (q : Term (signature U) (Λ ++ Δ) t),
      (∀ {a b} (i : Var (Λ.map Subtype.val) a) (j : Var Λ b), varDepth i = varDepth j → SameTerm U (xs i) (ys j)) →
      SameTerm U p q → SameTerm U (Term.letArguments xs p) (Term.letArguments ys q) := by
  induction Λ with
  | nil => exact fun _ _ _ _ _ body => body
  | cons a Λ ih =>
    intro Γ Δ s t xs ys p q args body
    refine .bind rfl (args .here .here rfl) (ih _ _ _ _ ?_ (same_rename body _ _ (same_move _ Λ _ _)))
    intro k l i j dep
    exact same_rename (args (.there i) (.there j) (congrArg Nat.succ dep)) _ _
      (fun i j d => congrArg Nat.succ d)

/-- Strict application preserves the structural comparison, including replacement
terms that do not use every supplied argument. -/
private theorem same_applyStrict {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    {Λ Γ : List P.signature.SortType} {Ξ Δ : List (signature U).SortType}
    {s : P.signature.SortType} {t : (signature U).SortType} {p : Term P.signature Λ s} {q : Term (signature U) Ξ t}
    (inputs : Ξ.map Subtype.val = Λ) (body : SameTerm U p q)
    (xs : ∀ {a}, Var Λ a → Term P.signature Γ a)
    (ys : ∀ {a}, Var Ξ a → Term (signature U) Δ a)
    (args : ∀ {a b} (i : Var Λ a) (j : Var Ξ b), varDepth i = varDepth j → SameTerm U (xs i) (ys j)) :
    SameTerm U (p.applyStrict xs) (q.applyStrict ys) := by
  subst Λ
  exact same_letArguments Ξ xs ys _ _ args (same_rename body _ _ (fun i j d =>
    (depth_inLeft _ _).trans (d.trans (depth_inLeft _ _).symm)))

/-- Forgetting subtype proofs in a selected term preserves the position, tag,
and binder of each constructor. -/
private theorem same_named {P : PrimitivePresentation.{u}} (U : DeclarationContext P)
    {Γ : List (signature U).SortType} {s : (signature U).SortType} (x : Term (signature U) Γ s) :
    SameTerm U ((names U).term x) x := by
  induction x with
  | var i => exact .var (depth_map _ _)
  | letBind x b hx hb => exact .bind rfl hx hb
  | @app Γ op xs ih =>
    let e := congrArg Arity.inputs ((names U).operationArity op)
    let terms : ∀ {t}, Var (op.arity.inputs.map (names U).onSort) t → Term P.signature (Γ.map Subtype.val) t :=
      Var.reindex (names U).onSort (fun i => (names U).term (xs i))
    have child {s t} (i : Var ((names U).operation op).arity.inputs s) (j : Var op.arity.inputs t)
        (dep : varDepth i = varDepth j) : SameTerm U (terms (Renaming.castContext e.symm i)) (xs j) := by
      let z := Renaming.castContext e.symm i
      have all : ∀ {s} (v : Var (op.arity.inputs.map (names U).onSort) s),
          varDepth v = varDepth j → SameTerm U (terms v) (xs j) := fun v =>
        Var.forall_mapSorts (names U).onSort (P := fun {_} w =>
          varDepth w = varDepth j → SameTerm U (terms w) (xs j)) (by
            intro s k equal
            have eqv := depth_ext k j ((depth_map _ k).symm.trans equal)
            simp only [terms, Var.reindex_mapSorts]
            exact (congrArg (fun a : Σ s, Var op.arity.inputs s =>
              SameTerm U ((names U).term (xs k)) (xs a.2)) eqv).mp (ih k)) v
      exact all z ((depth_cast _ _).trans dep)
    cases op <;> exact .app rfl (fun i j d => child i j d)

/-- The selected replacement's retyped inputs have the ambient replacement's free context. -/
private theorem readInputs {P Q : PrimitivePresentation.{u}} (a : Interpretation P.theory Q.theory)
    (U : DeclarationContext P) (V : DeclarationContext Q) (h : IsTranslationContextPair a U V)
    (op : Operation (signature U)) :
    (op.arity.inputs.map (SelectedInterpretation.onSort a U V h)).map Subtype.val =
      ((names U).operation op).arity.inputs.map a.onSort := by
  calc
    _ = (op.arity.inputs.map (names U).onSort).map a.onSort := by simp only [List.map_map]; rfl
    _ = _ := congrArg (List.map a.onSort) (congrArg Arity.inputs ((names U).operationArity op))

/-- Recover the constructor comparison for a restricted primitive directly from
the original operation replacement read back under ambient names. -/
private theorem same_replacement {P Q : PrimitivePresentation.{u}}
    (a : Interpretation P.theory Q.theory) (U : DeclarationContext P) (V : DeclarationContext Q)
    (h : IsTranslationContextPair a U V) (op : Operation (signature U)) :
    SameTerm V (a.translation.operation ((names U).operation op))
      ((restrictedInterpretation a U V h).translation.operation op) := by
  have carry {Γ Δ : List Q.signature.SortType} {s t : Q.signature.SortType}
      {x : Term Q.signature Γ s} {y : Term Q.signature Δ t}
      {E : List (signature V).SortType} {b : (signature V).SortType} {z : Term (signature V) E b}
      (e : Γ = Δ) (d : s = t) (same : HEq x y) (old : SameTerm V x z) : SameTerm V y z := by
    cases e
    cases d
    cases eq_of_heq same
    exact old
  apply carry (readInputs a U V h op) _ (restrictedInterpretation_operation a U V h op)
    (same_named V _)
  exact congrArg a.onSort (congrArg Arity.output ((names U).operationArity op))

/-- Translate related terms by corresponding replacements, preserving every strict
argument even when the replacement does not use its corresponding variable. -/
private theorem same_translated {P Q : PrimitivePresentation.{u}}
    (v : Interpretation P.theory Q.theory) (U : DeclarationContext P) (V : DeclarationContext Q)
    (h : IsTranslationContextPair v U V)
    {Γ : List P.signature.SortType} {s : P.signature.SortType} {x : Term P.signature Γ s}
    {Δ : List (signature U).SortType} {t : (signature U).SortType} {y : Term (signature U) Δ t}
    (same : SameTerm U x y) :
    SameTerm V (v.translation.term x) ((restrictedInterpretation v U V h).translation.term y) := by
  let g := SelectedInterpretation.onSort v U V h
  induction same with
  | var eqv => exact .var ((depth_map _ _).trans (eqv.trans (depth_map _ _).symm))
  | @app Γ Δ op op' xs ys name children ih =>
    subst op
    refine same_applyStrict (readInputs v U V h op') (same_replacement v U V h op') _ _ ?_
    intro s t i j
    refine Var.forall_mapSorts v.onSort (P := fun {_} k => varDepth k = varDepth j →
      SameTerm V (Var.reindex v.onSort (fun z => v.translation.term (xs z)) k)
        (Var.reindex g (fun z => (restrictedInterpretation v U V h).translation.term (ys z)) j)) ?_ i
    intro a k
    refine Var.forall_mapSorts g (P := fun {_} l => varDepth (k.mapSorts v.onSort) = varDepth l →
      SameTerm V (Var.reindex v.onSort (fun z => v.translation.term (xs z)) (k.mapSorts v.onSort))
        (Var.reindex g (fun z => (restrictedInterpretation v U V h).translation.term (ys z)) l)) ?_ j
    intro b l dep
    simp only [Var.reindex_mapSorts]
    exact ih k l ((depth_map _ _).symm.trans (dep.trans (depth_map _ _)))
  | bind e _ _ ix ib => exact .bind (congrArg v.onSort e) ix ib

/-- Associative context transports retain literally the same indexed composite replacement. -/
private theorem compositeOp_inputs {S T W : Signature.{u}} {f : S.SortType → T.SortType}
    {g : T.SortType → W.SortType} (a : Translation S T f) (b : Translation T W g) (op : Operation S) :
    indexedTerm ((b.comp a).operation op) = indexedTerm (b.term (a.operation op)) :=
  indexedTerm_cast List.map_map _

/-- Both ways of composing the written translations select the same syntax in
each of the three primitive comparison families. -/
private theorem readsComposite {P Q R : PrimitivePresentation.{u}} (a : Interpretation P.theory Q.theory)
    (b : Interpretation Q.theory R.theory) (U : DeclarationContext P) (V : DeclarationContext Q)
    (W : DeclarationContext R) (h : IsTranslationContextPair a U V) (k : IsTranslationContextPair b V W) :
    ReadsTranslation U W (b.translation.comp a.translation)
      ((SelectedInterpretation.translation b V W k).comp (SelectedInterpretation.translation a U V h)) where
  sorts _ := rfl
  graph op := by
    apply readsTerm_graph
    rw [compositeOp_inputs, compositeOp_inputs]
    apply readsTerm_of_same _ _ (same_translated b V W k (same_replacement a U V h op))
    · calc
        _ = ((op.arity.inputs.map (SelectedInterpretation.onSort a U V h)).map Subtype.val).map b.onSort := by
          simp only [List.map_map]; rfl
        _ = _ := congrArg (List.map b.onSort) (readInputs a U V h op)
    · exact congrArg (b.onSort ∘ a.onSort) (congrArg Arity.output ((names U).operationArity op))
  rel r := by
    rw [compositeRel_inputs, compositeRel_inputs]
    exact readsTranslatedFormula b V W k _ (SelectedInterpretation.relation_root a U V h r) _
      ((readsRepresentative a U V h).rel r)
  dom p := by
    rw [compositeDom_inputs, compositeDom_inputs]
    exact readsTranslatedFormula b V W k _ (SelectedInterpretation.domain_root a U V h p) _
      ((readsRepresentative a U V h).dom p)

end FunctorTrees



/-- The restricted theory category keeps the original interpretation index
and uses the retained representative trees for functoriality. -/
noncomputable def restrictedTheoryFunctor (U : D.Ctx) : J ⥤ Theory where
  obj i := DeclarationContext.Selected.theory (U.val i)
  map f := Theory.ofInterpretation
    (restrictedInterpretation (D.representative f) _ _ (U.property.1 f))
  map_id i := by
    apply (Theory.ofInterpretation_eq_iff _ (Interpretation.identity _)).2
    exact equivalentOfRetainedWitness (D.identityWitness i) (U.property.2.1 i)
      (readsRepresentative _ _ _ (U.property.1 (𝟙 i))) (readsIdentity (U.val i))
  map_comp f g := by
    apply (Theory.ofInterpretation_eq_iff _ ((restrictedInterpretation (D.representative g) _ _ (U.property.1 g)).comp
      (restrictedInterpretation (D.representative f) _ _ (U.property.1 f)))).2
    exact equivalentOfRetainedWitness (D.compositionWitness f g) (U.property.2.2 f g)
      (readsRepresentative _ _ _ (U.property.1 (f ≫ g)))
      (readsComposite _ _ _ _ _ (U.property.1 f) (U.property.1 g))

/-- The set realization of the restricted theory family, directly connected
to the existing Part I quotient-independent model semantics. -/
noncomputable def restrictedSemantics (U : D.Ctx) : TheorySemantics J :=
  ((D.restrictedTheoryFunctor U).op ⋙ Theory.modelSemantics).toPseudoFunctor'

/-- The actual Part I restriction functor at each theory component. -/
noncomputable def restriction {U V : D.Ctx} (inside : U ≤ V) (i : J) :
    Model (DeclarationContext.Selected.theory (V.val i)) ⥤
      Model (DeclarationContext.Selected.theory (U.val i)) :=
  DeclarationContext.Selected.modelRestriction (inside i)

/-- Mapping the primitive input and output profile along two successive sort maps preserves its shape. -/
private theorem nameArityComp {S T R : Type u} (f : S → T) (g : T → R)
    {a : Arity S} {b : Arity T} {c : Arity R}
    (e : (⟨a.inputs.map f, f a.output⟩ : Arity T) = b)
    (d : (⟨b.inputs.map g, g b.output⟩ : Arity R) = c) :
    (⟨a.inputs.map (g ∘ f), g (f a.output)⟩ : Arity R) = c := by
  subst b c
  exact congrArg (fun xs => (⟨xs, g (f a.output)⟩ : Arity R)) List.map_map.symm

/-- Compose two typed families of primitive names, retaining the original profile at each stage. -/
def composeNames {S T R : Signature.{u}} (f : SignatureNames S T) (g : SignatureNames T R) :
    SignatureNames S R where
  onSort := g.onSort ∘ f.onSort
  onTotal := g.onTotal ∘ f.onTotal
  onRel := g.onRel ∘ f.onRel
  onPartial := g.onPartial ∘ f.onPartial
  onQuantity := g.onQuantity ∘ f.onQuantity
  totalArity n := nameArityComp _ _ (f.totalArity n) (g.totalArity _)
  relInputs n := List.map_map.symm.trans ((congrArg (List.map g.onSort) (f.relInputs n)).trans (g.relInputs _))
  partialArity n := nameArityComp _ _ (f.partialArity n) (g.partialArity _)
  quantityArity n := nameArityComp _ _ (f.quantityArity n) (g.quantityArity _)

/-- Pulling a tuple along a context equality is transport in the opposite direction. -/
private theorem tuplePullEq {S : Type u} {X : S → Type u} {Γ Δ : List S}
    (e : Γ = Δ) (a : Assignment X Δ) : a.pull (Renaming.castContext e) = e.symm ▸ a := by
  cases e
  rfl

/-- The named argument tuple at a double reduct equals its tuple at the composite inclusion. -/
private theorem namedTupleComp {S T R : Type u} (f : S → T) (g : T → R) {X : R → Type u}
    {Γ : List S} {Δ : List T} {Ξ : List R} (a : Assignment (X ∘ g ∘ f) Γ)
    (e : Γ.map f = Δ) (d : Δ.map g = Ξ) (c : Γ.map (g ∘ f) = Ξ) :
    (d ▸ (e ▸ a.mapSorts f : Assignment (X ∘ g) Δ).mapSorts g : Assignment X Ξ) =
      c ▸ a.mapSorts (g ∘ f) := by
  cases e
  cases d
  exact (Assignment.mapSorts_comp_pull f g a).symm.trans (tuplePullEq List.map_map _)

/-- Reindexing the output value twice carries the same value to the composite result sort. -/
private theorem namedResultComp {S T R : Type u} (f : S → T) (g : T → R) {X : R → Type u}
    {s : S} {t : T} {r : R} (x : X (g (f s))) (e : f s = t) (d : g t = r) (c : g (f s) = r) :
    cast (congrArg X d) (cast (congrArg (X ∘ g) e) x) = cast (congrArg X c) x := by
  cases e
  cases d
  rfl

/-- Successive named reducts restrict relations, domains and value graphs on the same tuples. -/
theorem reduct_comp {S T R : Signature.{u}} (f : SignatureNames S T) (g : SignatureNames T R)
    (A : Structure R) : f.restrict (g.restrict A) = (composeNames f g).restrict A := by
  apply Structure.eq_of_graphs (A := f.restrict (g.restrict A)) (B := (composeNames f g).restrict A) rfl
  · intro n a
    change a ∈ (f.restrict (g.restrict A)).relation n ↔ a ∈ ((composeNames f g).restrict A).relation n
    simp only [SignatureNames.restrict_relation_mem_iff]
    rw [namedTupleComp f.onSort g.onSort a (f.relInputs n) (g.relInputs _) ((composeNames f g).relInputs n)]
    rfl
  · intro n a
    change a ∈ (f.restrict (g.restrict A)).partialDomain n ↔ a ∈ ((composeNames f g).restrict A).partialDomain n
    simp only [SignatureNames.restrict_partialDomain_mem_iff]
    rw [namedTupleComp f.onSort g.onSort a (congrArg Arity.inputs (f.partialArity n))
      (congrArg Arity.inputs (g.partialArity _)) (congrArg Arity.inputs ((composeNames f g).partialArity n))]
    rfl
  · intro op a y
    change (f.restrict (g.restrict A)).Graph op a y ↔ ((composeNames f g).restrict A).Graph op a y
    simp only [SignatureNames.restrict_graph_iff]
    have first := f.operationArity op
    have second := g.operationArity (f.operation op)
    have composite := (composeNames f g).operationArity op
    cases op <;>
      rw [namedTupleComp f.onSort g.onSort a (congrArg Arity.inputs first)
        (congrArg Arity.inputs second) (congrArg Arity.inputs composite),
        namedResultComp f.onSort g.onSort y (congrArg Arity.output first)
          (congrArg Arity.output second) (congrArg Arity.output composite)] <;> rfl

/-- On fixed models, the two inclusions of retained fixed names induce the same reduct of the structure. -/
private theorem restrictedModelFixed {U V : D.Ctx} (inside : U ≤ V) (i : J) (M : Structure D.fixedSignature)
    (A : D.SelectedFixedModels V i M) :
    (D.selectedFixedNames U i).restrict ((D.restriction inside i).obj A.model).obj = D.selectedFixedData U i M := by
  let k := D.selectedFixedContext_mono inside i
  change (D.selectedFixedNames U i).restrict ((modelRestriction (inside i)).obj A.model).obj = _
  rw [← Copying.restrictNativePresentation_eq]
  change (D.selectedFixedNames U i).restrict ((namesOfLE (inside i)).restrict A.model.obj) = _
  rw [reduct_comp]
  change (composeNames (namesOfLE k) (D.selectedFixedNames V i)).restrict A.model.obj = _
  rw [← reduct_comp]
  rw [show (D.selectedFixedNames V i).restrict A.model.obj = D.selectedFixedData V i M from A.fixed]
  exact reduct_comp (namesOfLE k) (names (D.selectedFixedContext V i)) M

/-- The typed native reduct maps a fixed arrow to its original map on each retained fixed sort. -/
private theorem fixedMapAlong {U V : D.Ctx} (inside : U ≤ V) (i : J) (M : Structure D.fixedSignature)
    {A B : D.SelectedFixedModels V i M} (f : A ⟶ B)
    (F : Model (theory (V.val i)) ⥤ Model (theory (U.val i)))
    (same : F = Copying.restrictNativePresentation (inside i))
    (lhs : (D.selectedFixedNames U i).restrict (F.obj A.model).obj = D.selectedFixedData U i M)
    (rhs : (D.selectedFixedNames U i).restrict (F.obj B.model).obj = D.selectedFixedData U i M) :
    FixedModel.FixesCarriers (names := D.selectedFixedSubsignature U i)
      ⟨F.obj A.model, lhs⟩ ⟨F.obj B.model, rhs⟩ (F.map (FixedModel.Hom.modelHom f)) := by
  subst F
  intro s x
  exact FixedModel.Hom.fixes f ((namesOfLE (D.selectedFixedContext_mono inside i)).onSort s) x

/-- Basic context restriction also transports the actual selected fixed
structure and every identity-on-fixed-data semantic map. -/
noncomputable def fixedRestriction {U V : D.Ctx} (inside : U ≤ V) (i : J)
    (M : Structure D.fixedSignature) : D.SelectedFixedModels V i M ⥤ D.SelectedFixedModels U i M where
  obj A := ⟨(D.restriction inside i).obj A.model, D.restrictedModelFixed inside i M A⟩
  map f := FixedModel.Hom.mk ((D.restriction inside i).map (FixedModel.Hom.modelHom f))
    (D.fixedMapAlong inside i M f _ (Copying.restrictNativePresentation_eq (inside i)).symm _ _)
  map_id A := FixedModel.Hom.ext ((D.restriction inside i).map_id A.model)
  map_comp f g := FixedModel.Hom.ext ((D.restriction inside i).map_comp (FixedModel.Hom.modelHom f) (FixedModel.Hom.modelHom g))

/-- Context restriction is the identity on an unchanged declaration family. -/
theorem restriction_id (U : D.Ctx) (i : J) : D.restriction (le_refl U) i = 𝟭 _ :=
  modelRestriction_id _

/-- Two successive declaration restrictions are the actual composite functor. -/
theorem restriction_comp {U V W : D.Ctx} (inside : U ≤ V) (larger : V ≤ W) (i : J) :
    D.restriction (inside.trans larger) i = D.restriction larger i ⋙ D.restriction inside i :=
  (modelRestriction_comp (larger i) (inside i)).symm

section NestedRestriction

open DeclarationContext.Selected

/-- Including a selected supported formula gives its selection in the larger context.
Apply the existing inclusion result to the two equal sides of the reflexive sequent. -/
private theorem include_selected_formula {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
    (inside : U ≤ V) {Γ : List P.signature.SortType} (p : Formula P.signature Γ)
    (keep : Declaration.formulaSupport p ⊆ U.declarations) :
    indexedFormula ((namesOfLE inside).formula (selectFormula p keep)) =
      indexedFormula (selectFormula p (keep.trans inside)) := by
  let l : Law P.signature := ⟨Γ, p, p⟩
  have kept : Declaration.lawBody l ⊆ U.declarations :=
    Set.union_subset keep (Set.subset_union_right.trans keep)
  exact congrArg (fun law : Law (signature V) => indexedFormula law.input) (namesOfLE_selectLaw inside l kept)

/-- The representative and both name inclusions read the same supported ambient formula. -/
private theorem nested_formula_of_selected {P Q : PrimitivePresentation.{u}}
    (u : Interpretation P.theory Q.theory) {U U' : DeclarationContext P} {V V' : DeclarationContext Q}
    (i : U ≤ U') (j : V ≤ V') (h : IsTranslationContextPair u U V) (h' : IsTranslationContextPair u U' V')
    {Γ : List P.signature.SortType} (p : Formula P.signature Γ)
    (src : Declaration.formulaSupport p ⊆ U.declarations)
    (dst : Declaration.formulaSupport (u.translation.formula p) ⊆ V.declarations) :
    indexedFormula ((restrictedInterpretation u U' V' h').translation.formula
      ((namesOfLE i).formula (selectFormula p src))) =
    indexedFormula ((namesOfLE j).formula
      ((restrictedInterpretation u U V h).translation.formula (selectFormula p src))) := by
  let tr := (restrictedInterpretation u U' V' h').translation
  have big := SelectedInterpretation.formula_natural u U' V' h' p (src.trans i) (dst.trans j)
  have small := SelectedInterpretation.formula_natural u U V h p src dst
  have readsBig := (indexedFormula_cast _ _).symm.trans (congrArg indexedFormula big)
  have readsSmall := (indexedFormula_cast _ _).symm.trans (congrArg indexedFormula small)
  exact (congrArg (fun w : IndexedFormula (signature U') => indexedFormula (tr.formula w.2))
    (include_selected_formula i p src)).trans (readsBig.symm.trans
    ((include_selected_formula j _ dst).symm.trans
      (congrArg (fun w : IndexedFormula (signature V) => indexedFormula ((namesOfLE j).formula w.2)) readsSmall)))

/-- Each context of selected variables comes from a supported list of ambient sorts. -/
private theorem exists_original_context {P : PrimitivePresentation.{u}} (U : DeclarationContext P)
    (Γ : List (signature U).SortType) :
    ∃ (Δ : List P.signature.SortType) (kept : Declaration.sorts Δ ⊆ U.declarations), context Δ kept = Γ := by
  induction Γ with
  | nil => exact ⟨[], by simp [Declaration.sorts], rfl⟩
  | cons s Γ ih =>
    obtain ⟨Δ, k, rfl⟩ := ih
    exact ⟨s.val :: Δ, Declaration.sorts_cons_subset s.property k, rfl⟩

/-- Recover the original variables of a tuple between two selected contexts. -/
private def unselectTuple {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    {Γ Δ : List P.signature.SortType} (src : Declaration.sorts Γ ⊆ U.declarations)
    (dst : Declaration.sorts Δ ⊆ U.declarations) (ρ : Renaming (context Γ src) (context Δ dst)) : Renaming Γ Δ :=
  fun i => ambientVar dst (ρ (selectVar src i))

/-- Every tuple is recovered at its precise positions when its underlying tuple is selected again. -/
private theorem select_unselectTuple {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    {Γ Δ : List P.signature.SortType} (src : Declaration.sorts Γ ⊆ U.declarations)
    (dst : Declaration.sorts Δ ⊆ U.declarations) (ρ : Renaming (context Γ src) (context Δ dst)) :
    @selectRenaming P U Γ Δ src dst (unselectTuple src dst ρ) = @ρ := by
  funext s i
  simp only [selectRenaming_apply, unselectTuple, selectVar_ambientVar]

/-- Every selected atom is the selection of an ambient atom with its actual support. -/
private theorem exists_original_atom {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    {Γ : List P.signature.SortType} (keep : Declaration.sorts Γ ⊆ U.declarations)
    (a : Atomic (signature U) (context Γ keep)) :
    ∃ (b : Atomic P.signature Γ) (k : Declaration.atomicSupport b ⊆ U.declarations), selectAtomic b k = a := by
  cases a with
  | eq x y =>
    exact ⟨.eq (ambientVar keep x) (ambientVar keep y), Set.union_subset keep (Set.empty_subset _), by
      simp only [selectAtomic_eq, selectVar_ambientVar]⟩
  | rel r ρ =>
    exact ⟨.rel r.val (unselectTuple _ keep ρ), Set.union_subset keep (Set.singleton_subset_iff.mpr r.property), by
      simp only [selectAtomic_rel, select_unselectTuple]
      rfl⟩
  | domain p ρ =>
    exact ⟨.domain p.val (unselectTuple _ keep ρ), Set.union_subset keep (Set.singleton_subset_iff.mpr p.property), by
      simp only [selectAtomic_domain, select_unselectTuple]
      rfl⟩
  | graph op ρ y =>
    cases op with
    | total n =>
      exact ⟨.graph (.total n.val) (unselectTuple _ keep ρ) (ambientVar keep y),
        Set.union_subset keep (Set.singleton_subset_iff.mpr n.property), by
        simp only [selectAtomic_graph, selectGraph_total, select_unselectTuple, selectVar_ambientVar]
        rfl⟩
    | partialOp n =>
      exact ⟨.graph (.partialOp n.val) (unselectTuple _ keep ρ) (ambientVar keep y),
        Set.union_subset keep (Set.singleton_subset_iff.mpr n.property), by
        simp only [selectAtomic_graph, selectGraph_partialOp, select_unselectTuple, selectVar_ambientVar]
        rfl⟩
    | quantity n =>
      exact ⟨.graph (.quantity n.val) (unselectTuple _ keep ρ) (ambientVar keep y),
        Set.union_subset keep (Set.singleton_subset_iff.mpr n.property), by
        simp only [selectAtomic_graph, selectGraph_quantity, select_unselectTuple, selectVar_ambientVar]
        rfl⟩

/-- The retained primitive trees supply every declaration in the translation of an atom. -/
private theorem translated_atom_kept {P Q : PrimitivePresentation.{u}}
    (u : Interpretation P.theory Q.theory) {U : DeclarationContext P} {V : DeclarationContext Q}
    (h : IsTranslationContextPair u U V) {Γ : List P.signature.SortType}
    (a : Atomic P.signature Γ) (k : Declaration.atomicSupport a ⊆ U.declarations) :
    Declaration.formulaSupport (u.translation.atomic a) ⊆ V.declarations := by
  refine Set.union_subset (SelectedInterpretation.mapped_sorts u U V h Γ (Set.subset_union_left.trans k)) ?_
  cases a with
  | eq x y => exact Set.empty_subset _
  | rel r ρ =>
    rw [Translation.atomic_rel (S := P.signature) (T := Q.signature) u.translation r ρ, Declaration.formula_rename]
    exact h.2.2.1 r (k (Declaration.relation_mem_atomicSupport r ρ))
  | domain p ρ =>
    rw [Translation.atomic_domain (S := P.signature) (T := Q.signature) u.translation p ρ, Declaration.formula_rename]
    exact Set.subset_union_right.trans (SelectedInterpretation.domain_root u U V h
      ⟨p, k (Declaration.domain_mem_atomicSupport p ρ)⟩)
  | graph op ρ y =>
    rw [Translation.atomic_graph (S := P.signature) (T := Q.signature) u.translation op ρ y, Declaration.formula_rename]
    have kept := k (Declaration.graph_mem_atomicSupport op ρ y)
    refine Set.subset_union_right.trans (existsSupport (p := (u.translation.operation op).graph) ?_)
    cases op with
    | total n => exact derivation_result (u.total n) (h.2.1 n kept)
    | partialOp n => exact derivation_result (u.partialDefined n) (h.2.2.2.1 n kept).1
    | quantity n => exact derivation_result (u.quantity n) (h.2.2.2.2.1 n kept)

/-- Reindexing a binary connective respects equality of both positioned operands. -/
private theorem nested_binary {S : Signature.{u}}
    (op : ∀ {Γ}, Formula S Γ → Formula S Γ → Formula S Γ)
    {Γ Δ : List S.SortType} {a b : Formula S Γ} {c d : Formula S Δ}
    (ac : indexedFormula a = indexedFormula c) (bd : indexedFormula b = indexedFormula d) :
    indexedFormula (op a b) = indexedFormula (op c d) := by
  obtain rfl : Γ = Δ := congrArg Sigma.fst ac
  rw [eq_of_heq (Sigma.mk.inj ac).2, eq_of_heq (Sigma.mk.inj bd).2]

/-- Existential binding respects equality of the positioned bodies at a common bound sort. -/
private theorem nested_ex {S : Signature.{u}} {s : S.SortType} {Γ Δ : List S.SortType}
    (e : Γ = Δ) {p : Formula S (s :: Γ)} {q : Formula S (s :: Δ)}
    (same : indexedFormula p = indexedFormula q) : indexedFormula p.ex = indexedFormula q.ex := by
  subst Δ
  rw [eq_of_heq (Sigma.mk.inj same).2]

/-- Translation of every retained positive formula commutes with the inclusions of nested contexts.
The comparison includes all variable positions, relation and domain tests, and operation value graphs. -/
theorem restrictedInterpretation_formula_inclusion {P Q : PrimitivePresentation.{u}}
    (u : Interpretation P.theory Q.theory) {U U' : DeclarationContext P} {V V' : DeclarationContext Q}
    (i : U ≤ U') (j : V ≤ V') (h : IsTranslationContextPair u U V) (h' : IsTranslationContextPair u U' V')
    {Γ : List (signature U).SortType} (p : Formula (signature U) Γ) :
    HEq ((restrictedInterpretation u U' V' h').translation.formula ((namesOfLE i).formula p))
      ((namesOfLE j).formula ((restrictedInterpretation u U V h).translation.formula p)) := by
  let a := (restrictedInterpretation u U' V' h').onSort
  let b := (restrictedInterpretation u U V h).onSort
  have ctx (Δ : List (signature U).SortType) :
      (Δ.map (namesOfLE i).onSort).map a = (Δ.map b).map (namesOfLE j).onSort := by
    simp only [List.map_map]
    rfl
  suffices e : indexedFormula ((restrictedInterpretation u U' V' h').translation.formula ((namesOfLE i).formula p)) =
      indexedFormula ((namesOfLE j).formula ((restrictedInterpretation u U V h).translation.formula p)) from
    (Sigma.mk.inj e).2
  induction p with
  | @atom Γ at₀ =>
    obtain ⟨Δ, k, rfl⟩ := exists_original_context U Γ
    obtain ⟨at₁, kept, rfl⟩ := exists_original_atom k at₀
    exact nested_formula_of_selected u i j h h' (.atom at₁) kept (translated_atom_kept u h at₁ kept)
  | @truth Γ =>
    exact congrArg (fun Δ => indexedFormula (Formula.truth (sig := signature V') (Γ := Δ))) (ctx Γ)
  | @falsehood Γ =>
    exact congrArg (fun Δ => indexedFormula (Formula.falsehood (sig := signature V') (Γ := Δ))) (ctx Γ)
  | conj p q hp hq => exact nested_binary (fun p q => p.conj q) hp hq
  | disj p q hp hq => exact nested_binary (fun p q => p.disj q) hp hq
  | @ex Γ s p ih => exact nested_ex (ctx Γ) ih

/-- Transporting a variable context leaves the original assignment unchanged up to its type. -/
private theorem nested_assignment_cast {K : Type u} {X : K → Type u} {Γ Δ : List K}
    (e : Γ = Δ) (xs : Assignment X Δ) : HEq (xs.pull (Renaming.castContext e)) xs := by
  subst Δ
  exact heq_of_eq (Assignment.ext fun _ => rfl)

/-- Factoring a sort map preserves every variable lookup in the resulting assignment. -/
private theorem nested_assignment {A B C : Type u} (X : C → Type u)
    (f : A → B) (g : B → C) {Γ : List A} (xs : Assignment (X ∘ g ∘ f) Γ) :
    HEq ((xs.mapSorts f).mapSorts g) (xs.mapSorts (g ∘ f)) :=
  (heq_of_eq (Assignment.mapSorts_comp_pull f g xs)).symm.trans (nested_assignment_cast _ _)

/-- Satisfaction transports together with the free context, its formula, and its assignment. -/
private theorem nested_holds {S : Signature.{u}} (M : Structure S) {Γ Δ : List S.SortType}
    (e : Γ = Δ) {p : Formula S Γ} {q : Formula S Δ} (pq : HEq p q)
    {xs : Assignment M.carrier Γ} {ys : Assignment M.carrier Δ} (xy : HEq xs ys) :
    p.Holds M xs ↔ q.Holds M ys := by
  subst Δ
  rw [eq_of_heq pq, eq_of_heq xy]

end NestedRestriction

/-- Setting 7.1: retaining the required supports makes declaration restriction
commute with the actual restricted theory pullback on all objects and maps. -/
theorem restriction_pullback_eq {U V : D.Ctx} (inside : U ≤ V) {i j : J} (f : i ⟶ j) :
    (Theory.modelPullback ((D.restrictedTheoryFunctor V).map f)) ⋙ D.restriction inside i =
      D.restriction inside j ⋙ (Theory.modelPullback ((D.restrictedTheoryFunctor U).map f)) := by
  let v := restrictedInterpretation (D.representative f) _ _ (V.property.1 f)
  let u := restrictedInterpretation (D.representative f) _ _ (U.property.1 f)
  let n := DeclarationContext.Selected.namesOfLE (inside i)
  let m := DeclarationContext.Selected.namesOfLE (inside j)
  change v.pullback ⋙ DeclarationContext.Selected.modelRestriction (inside i) =
    DeclarationContext.Selected.modelRestriction (inside j) ⋙ u.pullback
  rw [← Copying.restrictNativePresentation_eq, ← Copying.restrictNativePresentation_eq]
  let F := v.pullback ⋙ Copying.restrictNativePresentation (inside i)
  let G := Copying.restrictNativePresentation (inside j) ⋙ u.pullback
  have obj (M : Model (DeclarationContext.Selected.theory (V.val j))) : F.obj M = G.obj M := by
    apply ObjectProperty.FullSubcategory.ext
    refine Structure.eq_of_formula_holds_iff (A := (F.obj M).obj) (B := (G.obj M).obj) rfl ?_
    intro Γ p xs
    simp only [cast_eq]
    let M' := (Copying.restrictNativePresentation (inside j)).obj M
    have left := (n.restrict_formula_iff (v.pullback.obj M).obj p xs).trans
      (v.pullback_formula_iff M.obj M.property (n.formula p)
        (Assignment.mapSorts (X := (v.pullback.obj M).obj.carrier) n.onSort xs))
    have right := (u.pullback_formula_iff M'.obj M'.property p xs).trans
      (m.restrict_formula_iff M.obj (u.translation.formula p)
        (Assignment.mapSorts (X := M'.obj.carrier) u.onSort xs))
    have positions := (nested_assignment M.obj.carrier n.onSort v.onSort xs).trans
      (nested_assignment M.obj.carrier u.onSort m.onSort xs).symm
    have types : (Γ.map n.onSort).map v.onSort = (Γ.map u.onSort).map m.onSort := by
      simp only [List.map_map]
      rfl
    exact left.trans ((nested_holds M.obj types
      (restrictedInterpretation_formula_inclusion (D.representative f) (inside i) (inside j)
        (U.property.1 f) (V.property.1 f) p) positions).trans right.symm)
  refine CategoryTheory.Functor.ext (F := F) (G := G) obj ?_
  intro A B g
  apply Model.hom_ext
  intro s x
  simp only [Model.comp_apply, Model.eqToHom_apply, cast_eq]
  rfl


/-- The actual restriction/pullback comparison, obtained from the equality of
the retained primitive evaluations. -/
noncomputable def restriction_pullback_comm {U V : D.Ctx} (inside : U ≤ V) {i j : J} (f : i ⟶ j) :
    (Theory.modelPullback ((D.restrictedTheoryFunctor V).map f)) ⋙ D.restriction inside i ≅
      D.restriction inside j ⋙ (Theory.modelPullback ((D.restrictedTheoryFunctor U).map f)) :=
  eqToIso (D.restriction_pullback_eq inside f)

/-- The comparison between the Cat morphisms sends the same functor equality to its identity transport. -/
private theorem cat_isoMk_of_eq {C E : Type j} [Category.{v} C] [Category.{v} E]
    {F G : C ⥤ E} (h : F = G) :
    Cat.Hom.isoMk (eqToIso h) = eqToIso (congrArg Functor.toCatHom h) := by
  cases h
  rfl

/-- All context-restriction comparison squares, with their unit and
composition coherence, form a strong transformation of theory semantics. -/
noncomputable def contextRestriction {U V : D.Ctx} (inside : U ≤ V) :
    D.restrictedSemantics V ⟶ D.restrictedSemantics U where
  app i := (D.restriction inside i.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (D.restriction_pullback_comm inside f.as.unop)
  naturality_naturality := by
    intro a b f g θ
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    have e : θ = 𝟙 _ := Subsingleton.elim _ _
    rw [e]
    simp
  naturality_id := by
    intro X
    simp only [restrictedSemantics, restriction_pullback_comm, cat_isoMk_of_eq, Functor.toPseudoFunctor'_mapId,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight, eqToHom_trans]
  naturality_comp := by
    intro X Y Z f g
    simp only [restrictedSemantics, restriction_pullback_comm, cat_isoMk_of_eq, Functor.toPseudoFunctor'_mapComp,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
      Bicategory.eqToHom_whiskerRight, eqToHom_trans]

end TheoryPresentationData

end SHIGURE.SemanticChanges
