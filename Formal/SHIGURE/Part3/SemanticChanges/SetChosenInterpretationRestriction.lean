import Formal.SHIGURE.Part3.SemanticChanges.SetChosenInterpretations
import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeTermNaturality
import Formal.SHIGURE.Part3.SemanticChanges.SetIdentityRestrictionSyntax
import Formal.SHIGURE.Part3.SemanticChanges.SetCompositeRestrictionSyntax

/-! # Restricting the actual chosen comparison trees

The original forward and backward derivations are selected directly. Syntactic
root equalities align them with the actual restricted interpretations; no new
derivability witness is selected from the quotient relation.
-/

open CategoryTheory

universe u j h

namespace SHIGURE.SemanticChanges.SetTheory

open DeclarationContext

variable {P Q : PrimitivePresentation.{u}}
  {I K : Interpretation P.theory Q.theory}
  {U : DeclarationContext P} {V : DeclarationContext Q}

/-- The public graph-at selection API gives the selected original graph at its own root. -/
private theorem selectedTerm_graph {Γ : List Q.signature.SortType} {s : Q.signature.SortType}
    (t : Term Q.signature Γ s) (hΓ : Declaration.sorts Γ ⊆ V.declarations)
    (hs : Declaration.sort s ∈ V.declarations)
    (ht : Selected.termReferences t ⊆ V.declarations)
    (hg : Declaration.formulaSupport t.graph ⊆ V.declarations) :
    (Selected.selectFormula t.graph hg).castContext
        (Selected.context_cons s Γ (Declaration.sorts_cons_subset hs hΓ)) =
      (Selected.selectTerm t hΓ hs ht).graph := by
  simp only [Term.graph_eq_graphAt] at hg ⊢
  let hΔ := Declaration.sorts_cons_subset hs hΓ
  let alignment := Selected.context_cons s Γ hΔ
  let name : Selected.SortName V := ⟨s, hs⟩
  have graph := Selected.selectFormula_graphAt t (fun i => .there i) .here hΓ hΔ ht hg
  have moved := congrArg (cast (congrArg (Formula (Selected.signature V)) alignment)) graph
  rw [Term.graphAt_cast_context rfl alignment] at moved
  have shifted := Selected.selectRenaming_there_cast hs hΓ hΓ (fun i => i)
  simp only [Selected.selectRenaming_id] at shifted
  exact moved.trans (congrArg₂ (fun (mapVars : Renaming (Selected.context Γ hΓ)
      (name :: Selected.context Γ hΓ))
    (out : Var (name :: Selected.context Γ hΓ) name) =>
      (Selected.selectTerm t hΓ hs ht).graphAt mapVars out)
    shifted (Selected.selectVar_cast_here hΔ))

namespace RepresentativeSupported

/-- The graph root uses the retained result followed by the original ordered arguments. -/
def graphContext (hi : RepresentativeSupported I U V)
    (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations)
    (hg : Declaration.formulaSupport (I.translation.operation op).graph ⊆ V.declarations) :
    (hi.onSort ⟨op.arity.output, operationOutput op kept⟩ ::
        (Selected.context op.arity.inputs (operationInputs op kept)).map hi.onSort) =
      Selected.context (I.onSort op.arity.output :: op.arity.inputs.map I.onSort)
        ((Declaration.sorts_subset_formulaSupport (I.translation.operation op).graph).trans hg) :=
  (congrArg (List.cons _) (hi.context_map op.arity.inputs (operationInputs op kept))).trans
    (Selected.context_cons (U := V) (I.onSort op.arity.output)
      (op.arity.inputs.map I.onSort)
      ((Declaration.sorts_subset_formulaSupport (I.translation.operation op).graph).trans hg)).symm

/-- Graph reembedding changes only the root context of the selected original replacement. -/
theorem operation_graph_select (hi : RepresentativeSupported I U V)
    (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations)
    (hg : Declaration.formulaSupport (I.translation.operation op).graph ⊆ V.declarations) :
    (hi.operation op kept).graph.castContext (hi.graphContext op kept hg) =
      Selected.selectFormula (I.translation.operation op).graph hg := by
  have selected := selectedTerm_graph (I.translation.operation op)
    (hi.mapSortsSupported (operationInputs op kept))
    (hi.sorts op.arity.output (operationOutput op kept)) (hi.operationReferences op kept) hg
  unfold operation
  rw [Term.castContext_graph, ← selected]
  simp only [Formula.castContext, cast_cast, cast_eq]

end RepresentativeSupported

/-- Select both specifically given original trees, then transport only their root formulas. -/
noncomputable def restrictTreePair {Γ : List Q.signature.SortType}
    {p q : Formula Q.signature Γ}
    (trees : Derivation Q.theory p q × Derivation Q.theory q p)
    (forward : Declaration.derivation trees.1 ⊆ V.declarations)
    (backward : Declaration.derivation trees.2 ⊆ V.declarations)
    {Δ : List (Selected.SortName V)} (p' q' : Formula (Selected.signature V) Δ)
    (context : Δ = Selected.context Γ
      ((Declaration.sorts_subset_formulaSupport p).trans (Selected.derivation_input trees.1 forward)))
    (left : p'.castContext context = Selected.selectFormula p (Selected.derivation_input trees.1 forward))
    (right : q'.castContext context = Selected.selectFormula q (Selected.derivation_result trees.1 forward)) :
    Derivation (Selected.theory V) p' q' × Derivation (Selected.theory V) q' p' := by
  have f := Selected.selectDerivation trees.1 forward
  have g := Selected.selectDerivation trees.2 backward
  rw [← left, ← right] at f
  rw [← right, ← left] at g
  exact ⟨by simpa only [Formula.castContext, cast_cast, cast_eq] using f.castContext context.symm,
    by simpa only [Formula.castContext, cast_cast, cast_eq] using g.castContext context.symm⟩

section TreeReadout

variable {Γ : List Q.signature.SortType} {p q : Formula Q.signature Γ}
  (trees : Derivation Q.theory p q × Derivation Q.theory q p)
  (forward : Declaration.derivation trees.1 ⊆ V.declarations)
  (backward : Declaration.derivation trees.2 ⊆ V.declarations)
  {Δ : List (Selected.SortName V)} (p' q' : Formula (Selected.signature V) Δ)
  (context : Δ = Selected.context Γ
    ((Declaration.sorts_subset_formulaSupport p).trans (Selected.derivation_input trees.1 forward)))
  (left : p'.castContext context = Selected.selectFormula p (Selected.derivation_input trees.1 forward))
  (right : q'.castContext context = Selected.selectFormula q (Selected.derivation_result trees.1 forward))

/-- Root transport keeps precisely the selected original forward derivation. -/
theorem restrictTreePair_forward_tree :
    HEq (restrictTreePair trees forward backward p' q' context left right).1
      (Selected.selectDerivation trees.1 forward) := by
  cases context
  cases left
  cases right
  rfl

/-- Root transport keeps precisely the selected original backward derivation. -/
theorem restrictTreePair_backward_tree :
    HEq (restrictTreePair trees forward backward p' q' context left right).2
      (Selected.selectDerivation trees.2 backward) := by
  cases context
  cases left
  cases right
  rfl

/-- Both fields of a transported pair retain their specifically selected original trees. -/
theorem restrictTreePair_tree_readout :
    HEq (restrictTreePair trees forward backward p' q' context left right).1
        (Selected.selectDerivation trees.1 forward) ∧
      HEq (restrictTreePair trees forward backward p' q' context left right).2
        (Selected.selectDerivation trees.2 backward) :=
  ⟨restrictTreePair_forward_tree trees forward backward p' q' context left right,
    restrictTreePair_backward_tree trees forward backward p' q' context left right⟩

end TreeReadout

/-- The restricted comparison uses exactly the two selected original trees at every primitive. -/
noncomputable def ComparisonWitness.restrict (w : ComparisonWitness I K)
    (hi : RepresentativeSupported I U V) (hk : RepresentativeSupported K U V)
    (hw : ComparisonSupported w U V) :
    ComparisonWitness (P := Selected.presentation U) (Q := Selected.presentation V)
      hi.restrictedInterpretation hk.restrictedInterpretation := by
  rcases I with ⟨f, it, itot, iq, ipd, idp, il⟩
  rcases K with ⟨g, kt, ktot, kq, kpd, kdp, kl⟩
  rcases w with ⟨sorts, operations, relations, domains⟩
  change f = g at sorts
  subst g
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro op
    cases op with
    | total a =>
      have kept : Declaration.ofOperation (.total a.val) ∈ U.declarations := a.property
      have leftSupport := Selected.derivation_input (operations (.total a.val)).1
        (hw.operation (.total a.val) kept).1
      have rightSupport := Selected.derivation_result (operations (.total a.val)).1
        (hw.operation (.total a.val) kept).1
      exact restrictTreePair (operations (.total a.val))
        (hw.operation (.total a.val) kept).1 (hw.operation (.total a.val) kept).2
        (hi.operation (.total a.val) kept).graph (hk.operation (.total a.val) kept).graph
        (hi.graphContext (.total a.val) kept leftSupport)
        (hi.operation_graph_select (.total a.val) kept leftSupport)
        (hk.operation_graph_select (.total a.val) kept rightSupport)
    | partialOp a =>
      have kept : Declaration.ofOperation (.partialOp a.val) ∈ U.declarations := a.property
      have leftSupport := Selected.derivation_input (operations (.partialOp a.val)).1
        (hw.operation (.partialOp a.val) kept).1
      have rightSupport := Selected.derivation_result (operations (.partialOp a.val)).1
        (hw.operation (.partialOp a.val) kept).1
      exact restrictTreePair (operations (.partialOp a.val))
        (hw.operation (.partialOp a.val) kept).1 (hw.operation (.partialOp a.val) kept).2
        (hi.operation (.partialOp a.val) kept).graph (hk.operation (.partialOp a.val) kept).graph
        (hi.graphContext (.partialOp a.val) kept leftSupport)
        (hi.operation_graph_select (.partialOp a.val) kept leftSupport)
        (hk.operation_graph_select (.partialOp a.val) kept rightSupport)
    | quantity a =>
      have kept : Declaration.ofOperation (.quantity a.val) ∈ U.declarations := a.property
      have leftSupport := Selected.derivation_input (operations (.quantity a.val)).1
        (hw.operation (.quantity a.val) kept).1
      have rightSupport := Selected.derivation_result (operations (.quantity a.val)).1
        (hw.operation (.quantity a.val) kept).1
      exact restrictTreePair (operations (.quantity a.val))
        (hw.operation (.quantity a.val) kept).1 (hw.operation (.quantity a.val) kept).2
        (hi.operation (.quantity a.val) kept).graph (hk.operation (.quantity a.val) kept).graph
        (hi.graphContext (.quantity a.val) kept leftSupport)
        (hi.operation_graph_select (.quantity a.val) kept leftSupport)
        (hk.operation_graph_select (.quantity a.val) kept rightSupport)
  · intro r
    exact restrictTreePair (relations r.val)
      (hw.relation r.val r.property).1 (hw.relation r.val r.property).2
      (hi.relation r.val r.property) (hk.relation r.val r.property)
      (hi.context_map _ _)
      (hi.relation_recover r.val r.property) (hk.relation_recover r.val r.property)
  · intro p
    exact restrictTreePair (domains p.val)
      (hw.partialDomain p.val p.property).1 (hw.partialDomain p.val p.property).2
      (hi.partialDomain p.val p.property) (hk.partialDomain p.val p.property)
      (hi.context_map _ _)
      (hi.partialDomain_recover p.val p.property) (hk.partialDomain_recover p.val p.property)

/-- The resulting comparison is a Part I equivalence of the actual restricted interpretations. -/
theorem ComparisonWitness.restrict_equivalent (w : ComparisonWitness I K)
    (hi : RepresentativeSupported I U V) (hk : RepresentativeSupported K U V)
    (hw : ComparisonSupported w U V) :
    hi.restrictedInterpretation.Equivalent hk.restrictedInterpretation :=
  (w.restrict hi hk hw).equivalent

/-- Every primitive comparison uses exactly the selected original forward and backward trees. -/
theorem ComparisonWitness.restrict_tree_readout (w : ComparisonWitness I K)
    (hi : RepresentativeSupported I U V) (hk : RepresentativeSupported K U V)
    (hw : ComparisonSupported w U V) :
    let result := w.restrict hi hk hw
    let original := w
    let retained := hw
    (∀ (op : Operation (P).signature) (kept : Declaration.ofOperation op ∈ (U).declarations),
      HEq (result.operation (Selected.operation op kept)).1
          (Selected.selectDerivation (original.operation op).1 (retained.operation op kept).1) ∧
        HEq (result.operation (Selected.operation op kept)).2
          (Selected.selectDerivation (original.operation op).2 (retained.operation op kept).2)) ∧
    (∀ (r : (P).signature.Rel) (kept : Declaration.relation r ∈ (U).declarations),
      HEq (result.relation ⟨r, kept⟩).1
          (Selected.selectDerivation (original.relation r).1 (retained.relation r kept).1) ∧
        HEq (result.relation ⟨r, kept⟩).2
          (Selected.selectDerivation (original.relation r).2 (retained.relation r kept).2)) ∧
    (∀ (p : (P).signature.Partial) (kept : Declaration.partialOp p ∈ (U).declarations),
      HEq (result.partialDomain ⟨p, kept⟩).1
          (Selected.selectDerivation (original.partialDomain p).1 (retained.partialDomain p kept).1) ∧
        HEq (result.partialDomain ⟨p, kept⟩).2
          (Selected.selectDerivation (original.partialDomain p).2 (retained.partialDomain p kept).2)) := by
  rcases I with ⟨f, it, itot, iq, ipd, idp, il⟩
  rcases K with ⟨g, kt, ktot, kq, kpd, kdp, kl⟩
  rcases w with ⟨sorts, operations, relations, domains⟩
  change f = g at sorts
  subst g
  refine ⟨?_, ?_, ?_⟩
  · intro op kept
    cases op with
    | total c =>
      dsimp only [ComparisonWitness.restrict, Selected.operation]
      let original : Operation P.signature := .total c
      have leftSupport := Selected.derivation_input (operations original).1 (hw.operation original kept).1
      have rightSupport := Selected.derivation_result (operations original).1 (hw.operation original kept).1
      exact restrictTreePair_tree_readout (operations original)
        (hw.operation original kept).1 (hw.operation original kept).2
        (hi.operation original kept).graph (hk.operation original kept).graph
        (hi.graphContext original kept leftSupport)
        (hi.operation_graph_select original kept leftSupport)
        (hk.operation_graph_select original kept rightSupport)
    | partialOp c =>
      dsimp only [ComparisonWitness.restrict, Selected.operation]
      let original : Operation P.signature := .partialOp c
      have leftSupport := Selected.derivation_input (operations original).1 (hw.operation original kept).1
      have rightSupport := Selected.derivation_result (operations original).1 (hw.operation original kept).1
      exact restrictTreePair_tree_readout (operations original)
        (hw.operation original kept).1 (hw.operation original kept).2
        (hi.operation original kept).graph (hk.operation original kept).graph
        (hi.graphContext original kept leftSupport)
        (hi.operation_graph_select original kept leftSupport)
        (hk.operation_graph_select original kept rightSupport)
    | quantity c =>
      dsimp only [ComparisonWitness.restrict, Selected.operation]
      let original : Operation P.signature := .quantity c
      have leftSupport := Selected.derivation_input (operations original).1 (hw.operation original kept).1
      have rightSupport := Selected.derivation_result (operations original).1 (hw.operation original kept).1
      exact restrictTreePair_tree_readout (operations original)
        (hw.operation original kept).1 (hw.operation original kept).2
        (hi.operation original kept).graph (hk.operation original kept).graph
        (hi.graphContext original kept leftSupport)
        (hi.operation_graph_select original kept leftSupport)
        (hk.operation_graph_select original kept rightSupport)
  · intro r kept
    dsimp only [ComparisonWitness.restrict]
    exact restrictTreePair_tree_readout (relations r) (hw.relation r kept).1 (hw.relation r kept).2
      (hi.relation r kept) (hk.relation r kept)
      (hi.context_map (P.signature.relInputs r) (relationInputs r kept))
      (hi.relation_recover r kept) (hk.relation_recover r kept)
  · intro p kept
    dsimp only [ComparisonWitness.restrict]
    exact restrictTreePair_tree_readout (domains p) (hw.partialDomain p kept).1 (hw.partialDomain p kept).2
      (hi.partialDomain p kept) (hk.partialDomain p kept)
      (hi.context_map (P.signature.partialArity p).inputs
        (operationInputs (.partialOp p) (Declaration.ofOperation_partialOp_mem p kept)))
      (hi.partialDomain_recover p kept) (hk.partialDomain_recover p kept)

/-- A literal sort square induces the context equality used to transport selected roots. -/
private theorem contextOfSortSquare
    (f : P.signature.SortType → Q.signature.SortType)
    (a : Selected.SortName U → Selected.SortName V)
    (square : ∀ s, (a s).val = f s.val)
    (Γ : List P.signature.SortType) (kept : Declaration.sorts Γ ⊆ U.declarations)
    (target : Declaration.sorts (Γ.map f) ⊆ V.declarations) :
    (Selected.context Γ kept).map a = Selected.context (Γ.map f) target := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  simp only [List.map_map, Selected.map_context]
  change (Selected.context Γ kept).map (fun s => (a s).val) = Γ.map f
  rw [show (fun s => (a s).val) = f ∘ Subtype.val from funext square,
    ← List.map_map, Selected.map_context]

/-- A syntactic heterogeneous equality gives the exact root transport of the original tree. -/
private theorem castFormulaOfHEq {Γ Δ : List (Selected.SortName V)}
    (context : Γ = Δ) {p : Formula (Selected.signature V) Γ}
    {q : Formula (Selected.signature V) Δ} (same : HEq p q) :
    p.castContext context = q :=
  eq_of_heq ((cast_heq (congrArg (Formula (Selected.signature V)) context) p).trans same)

/-- Restrict the chosen original trees along four kinds of literal program squares.
The native right endpoint may be an actual identity or composite; its canonical proof
fields are not required as extra support inputs. -/
private noncomputable def comparisonBySquares (w : ComparisonWitness I K)
    (hw : ComparisonSupported w U V)
    (smallI smallK : Interpretation (Selected.theory U) (Selected.theory V))
    (sortSquares :
      (∀ s, (smallI.onSort s).val = I.onSort s.val) ∧
      (∀ s, (smallK.onSort s).val = K.onSort s.val))
    (operationSquares :
      (∀ (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations)
        (hg : Declaration.formulaSupport (I.translation.operation op).graph ⊆ V.declarations),
        HEq (smallI.translation.operation (Selected.operation op kept)).graph
          (Selected.selectFormula (I.translation.operation op).graph hg)) ∧
      (∀ (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations)
        (hg : Declaration.formulaSupport (K.translation.operation op).graph ⊆ V.declarations),
        HEq (smallK.translation.operation (Selected.operation op kept)).graph
          (Selected.selectFormula (K.translation.operation op).graph hg)))
    (relationSquares :
      (∀ (r : P.signature.Rel) (kept : Declaration.relation r ∈ U.declarations)
        (hr : Declaration.formulaSupport (I.translation.relation r) ⊆ V.declarations),
        HEq (smallI.translation.relation ⟨r, kept⟩)
          (Selected.selectFormula (I.translation.relation r) hr)) ∧
      (∀ (r : P.signature.Rel) (kept : Declaration.relation r ∈ U.declarations)
        (hr : Declaration.formulaSupport (K.translation.relation r) ⊆ V.declarations),
        HEq (smallK.translation.relation ⟨r, kept⟩)
          (Selected.selectFormula (K.translation.relation r) hr)))
    (domainSquares :
      (∀ (p : P.signature.Partial) (kept : Declaration.partialOp p ∈ U.declarations)
        (hp : Declaration.formulaSupport (I.translation.partialDomain p) ⊆ V.declarations),
        HEq (smallI.translation.partialDomain ⟨p, kept⟩)
          (Selected.selectFormula (I.translation.partialDomain p) hp)) ∧
      (∀ (p : P.signature.Partial) (kept : Declaration.partialOp p ∈ U.declarations)
        (hp : Declaration.formulaSupport (K.translation.partialDomain p) ⊆ V.declarations),
        HEq (smallK.translation.partialDomain ⟨p, kept⟩)
          (Selected.selectFormula (K.translation.partialDomain p) hp))) :
    ComparisonWitness (P := Selected.presentation U) (Q := Selected.presentation V) smallI smallK := by
  rcases I with ⟨f, it, itot, iq, ipd, idp, il⟩
  rcases K with ⟨g, kt, ktot, kq, kpd, kdp, kl⟩
  rcases w with ⟨originalSorts, operations, relations, domains⟩
  change f = g at originalSorts
  subst g
  rcases smallI with ⟨a, atomicTerm, atot, aq, apd, adp, al⟩
  rcases smallK with ⟨b, bt, btot, bq, bpd, bdp, bl⟩
  have sameSmall : a = b := by
    funext s
    exact Subtype.ext ((sortSquares.1 s).trans (sortSquares.2 s).symm)
  subst b
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro op
    cases op with
    | total c =>
      let original : Operation P.signature := .total c.val
      have kept : Declaration.ofOperation original ∈ U.declarations := c.property
      have leftSupport := Selected.derivation_input (operations original).1 (hw.operation original kept).1
      have rightSupport := Selected.derivation_result (operations original).1 (hw.operation original kept).1
      let context := contextOfSortSquare f a sortSquares.1
        (original.arity.output :: original.arity.inputs)
        (Declaration.sorts_cons_subset (operationOutput original kept) (operationInputs original kept))
        ((Declaration.sorts_subset_formulaSupport (it.operation original).graph).trans leftSupport)
      exact restrictTreePair (operations original) (hw.operation original kept).1
        (hw.operation original kept).2 (atomicTerm.operation (.total c)).graph (bt.operation (.total c)).graph
        context (castFormulaOfHEq context (operationSquares.1 original kept leftSupport))
        (castFormulaOfHEq context (operationSquares.2 original kept rightSupport))
    | partialOp c =>
      let original : Operation P.signature := .partialOp c.val
      have kept : Declaration.ofOperation original ∈ U.declarations := c.property
      have leftSupport := Selected.derivation_input (operations original).1 (hw.operation original kept).1
      have rightSupport := Selected.derivation_result (operations original).1 (hw.operation original kept).1
      let context := contextOfSortSquare f a sortSquares.1
        (original.arity.output :: original.arity.inputs)
        (Declaration.sorts_cons_subset (operationOutput original kept) (operationInputs original kept))
        ((Declaration.sorts_subset_formulaSupport (it.operation original).graph).trans leftSupport)
      exact restrictTreePair (operations original) (hw.operation original kept).1
        (hw.operation original kept).2 (atomicTerm.operation (.partialOp c)).graph (bt.operation (.partialOp c)).graph
        context (castFormulaOfHEq context (operationSquares.1 original kept leftSupport))
        (castFormulaOfHEq context (operationSquares.2 original kept rightSupport))
    | quantity c =>
      let original : Operation P.signature := .quantity c.val
      have kept : Declaration.ofOperation original ∈ U.declarations := c.property
      have leftSupport := Selected.derivation_input (operations original).1 (hw.operation original kept).1
      have rightSupport := Selected.derivation_result (operations original).1 (hw.operation original kept).1
      let context := contextOfSortSquare f a sortSquares.1
        (original.arity.output :: original.arity.inputs)
        (Declaration.sorts_cons_subset (operationOutput original kept) (operationInputs original kept))
        ((Declaration.sorts_subset_formulaSupport (it.operation original).graph).trans leftSupport)
      exact restrictTreePair (operations original) (hw.operation original kept).1
        (hw.operation original kept).2 (atomicTerm.operation (.quantity c)).graph (bt.operation (.quantity c)).graph
        context (castFormulaOfHEq context (operationSquares.1 original kept leftSupport))
        (castFormulaOfHEq context (operationSquares.2 original kept rightSupport))
  · intro r
    have leftSupport := Selected.derivation_input (relations r.val).1 (hw.relation r.val r.property).1
    have rightSupport := Selected.derivation_result (relations r.val).1 (hw.relation r.val r.property).1
    let context := contextOfSortSquare f a sortSquares.1 (P.signature.relInputs r.val)
      (relationInputs r.val r.property)
      ((Declaration.sorts_subset_formulaSupport (it.relation r.val)).trans leftSupport)
    exact restrictTreePair (relations r.val) (hw.relation r.val r.property).1
      (hw.relation r.val r.property).2 (atomicTerm.relation r) (bt.relation r) context
      (castFormulaOfHEq context (relationSquares.1 r.val r.property leftSupport))
      (castFormulaOfHEq context (relationSquares.2 r.val r.property rightSupport))
  · intro p
    have leftSupport := Selected.derivation_input (domains p.val).1 (hw.partialDomain p.val p.property).1
    have rightSupport := Selected.derivation_result (domains p.val).1 (hw.partialDomain p.val p.property).1
    let context := contextOfSortSquare f a sortSquares.1 (P.signature.partialArity p.val).inputs
      (operationInputs (.partialOp p.val) (Declaration.ofOperation_partialOp_mem p.val p.property))
      ((Declaration.sorts_subset_formulaSupport (it.partialDomain p.val)).trans leftSupport)
    exact restrictTreePair (domains p.val) (hw.partialDomain p.val p.property).1
      (hw.partialDomain p.val p.property).2 (atomicTerm.partialDomain p) (bt.partialDomain p) context
      (castFormulaOfHEq context (domainSquares.1 p.val p.property leftSupport))
      (castFormulaOfHEq context (domainSquares.2 p.val p.property rightSupport))

/-- Every primitive retains the selected original forward and backward comparison trees. -/
private theorem comparisonBySquares_tree_readout (w : ComparisonWitness I K)
    (hw : ComparisonSupported w U V)
    (smallI smallK : Interpretation (Selected.theory U) (Selected.theory V))
    (sortSquares :
      (∀ s, (smallI.onSort s).val = I.onSort s.val) ∧
      (∀ s, (smallK.onSort s).val = K.onSort s.val))
    (operationSquares :
      (∀ (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations)
        (hg : Declaration.formulaSupport (I.translation.operation op).graph ⊆ V.declarations),
        HEq (smallI.translation.operation (Selected.operation op kept)).graph
          (Selected.selectFormula (I.translation.operation op).graph hg)) ∧
      (∀ (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations)
        (hg : Declaration.formulaSupport (K.translation.operation op).graph ⊆ V.declarations),
        HEq (smallK.translation.operation (Selected.operation op kept)).graph
          (Selected.selectFormula (K.translation.operation op).graph hg)))
    (relationSquares :
      (∀ (r : P.signature.Rel) (kept : Declaration.relation r ∈ U.declarations)
        (hr : Declaration.formulaSupport (I.translation.relation r) ⊆ V.declarations),
        HEq (smallI.translation.relation ⟨r, kept⟩)
          (Selected.selectFormula (I.translation.relation r) hr)) ∧
      (∀ (r : P.signature.Rel) (kept : Declaration.relation r ∈ U.declarations)
        (hr : Declaration.formulaSupport (K.translation.relation r) ⊆ V.declarations),
        HEq (smallK.translation.relation ⟨r, kept⟩)
          (Selected.selectFormula (K.translation.relation r) hr)))
    (domainSquares :
      (∀ (p : P.signature.Partial) (kept : Declaration.partialOp p ∈ U.declarations)
        (hp : Declaration.formulaSupport (I.translation.partialDomain p) ⊆ V.declarations),
        HEq (smallI.translation.partialDomain ⟨p, kept⟩)
          (Selected.selectFormula (I.translation.partialDomain p) hp)) ∧
      (∀ (p : P.signature.Partial) (kept : Declaration.partialOp p ∈ U.declarations)
        (hp : Declaration.formulaSupport (K.translation.partialDomain p) ⊆ V.declarations),
        HEq (smallK.translation.partialDomain ⟨p, kept⟩)
          (Selected.selectFormula (K.translation.partialDomain p) hp))) :
    let result := comparisonBySquares w hw smallI smallK sortSquares operationSquares relationSquares domainSquares
    (∀ (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations),
      HEq (result.operation (Selected.operation op kept)).1
          (Selected.selectDerivation (w.operation op).1 (hw.operation op kept).1) ∧
        HEq (result.operation (Selected.operation op kept)).2
          (Selected.selectDerivation (w.operation op).2 (hw.operation op kept).2)) ∧
    (∀ (r : P.signature.Rel) (kept : Declaration.relation r ∈ U.declarations),
      HEq (result.relation ⟨r, kept⟩).1
          (Selected.selectDerivation (w.relation r).1 (hw.relation r kept).1) ∧
        HEq (result.relation ⟨r, kept⟩).2
          (Selected.selectDerivation (w.relation r).2 (hw.relation r kept).2)) ∧
    (∀ (p : P.signature.Partial) (kept : Declaration.partialOp p ∈ U.declarations),
      HEq (result.partialDomain ⟨p, kept⟩).1
          (Selected.selectDerivation (w.partialDomain p).1 (hw.partialDomain p kept).1) ∧
        HEq (result.partialDomain ⟨p, kept⟩).2
          (Selected.selectDerivation (w.partialDomain p).2 (hw.partialDomain p kept).2)) := by
  rcases I with ⟨f, it, itot, iq, ipd, idp, il⟩
  rcases K with ⟨g, kt, ktot, kq, kpd, kdp, kl⟩
  rcases w with ⟨originalSorts, operations, relations, domains⟩
  change f = g at originalSorts
  subst g
  rcases smallI with ⟨a, smallTerm, atot, aq, apd, adp, al⟩
  rcases smallK with ⟨b, otherTerm, btot, bq, bpd, bdp, bl⟩
  have sameSmall : a = b := by
    funext s
    exact Subtype.ext ((sortSquares.1 s).trans (sortSquares.2 s).symm)
  subst b
  refine ⟨?_, ?_, ?_⟩
  · intro op kept
    cases op with
    | total c =>
      dsimp only [comparisonBySquares, Selected.operation]
      let original : Operation P.signature := .total c
      have leftSupport := Selected.derivation_input (operations original).1 (hw.operation original kept).1
      have rightSupport := Selected.derivation_result (operations original).1 (hw.operation original kept).1
      let context := contextOfSortSquare f a sortSquares.1
        (original.arity.output :: original.arity.inputs)
        (Declaration.sorts_cons_subset (operationOutput original kept) (operationInputs original kept))
        ((Declaration.sorts_subset_formulaSupport (it.operation original).graph).trans leftSupport)
      exact restrictTreePair_tree_readout (operations original)
        (hw.operation original kept).1 (hw.operation original kept).2
        (smallTerm.operation (Selected.operation original kept)).graph
        (otherTerm.operation (Selected.operation original kept)).graph context
        (castFormulaOfHEq context (operationSquares.1 original kept leftSupport))
        (castFormulaOfHEq context (operationSquares.2 original kept rightSupport))
    | partialOp c =>
      dsimp only [comparisonBySquares, Selected.operation]
      let original : Operation P.signature := .partialOp c
      have leftSupport := Selected.derivation_input (operations original).1 (hw.operation original kept).1
      have rightSupport := Selected.derivation_result (operations original).1 (hw.operation original kept).1
      let context := contextOfSortSquare f a sortSquares.1
        (original.arity.output :: original.arity.inputs)
        (Declaration.sorts_cons_subset (operationOutput original kept) (operationInputs original kept))
        ((Declaration.sorts_subset_formulaSupport (it.operation original).graph).trans leftSupport)
      exact restrictTreePair_tree_readout (operations original)
        (hw.operation original kept).1 (hw.operation original kept).2
        (smallTerm.operation (Selected.operation original kept)).graph
        (otherTerm.operation (Selected.operation original kept)).graph context
        (castFormulaOfHEq context (operationSquares.1 original kept leftSupport))
        (castFormulaOfHEq context (operationSquares.2 original kept rightSupport))
    | quantity c =>
      dsimp only [comparisonBySquares, Selected.operation]
      let original : Operation P.signature := .quantity c
      have leftSupport := Selected.derivation_input (operations original).1 (hw.operation original kept).1
      have rightSupport := Selected.derivation_result (operations original).1 (hw.operation original kept).1
      let context := contextOfSortSquare f a sortSquares.1
        (original.arity.output :: original.arity.inputs)
        (Declaration.sorts_cons_subset (operationOutput original kept) (operationInputs original kept))
        ((Declaration.sorts_subset_formulaSupport (it.operation original).graph).trans leftSupport)
      exact restrictTreePair_tree_readout (operations original)
        (hw.operation original kept).1 (hw.operation original kept).2
        (smallTerm.operation (Selected.operation original kept)).graph
        (otherTerm.operation (Selected.operation original kept)).graph context
        (castFormulaOfHEq context (operationSquares.1 original kept leftSupport))
        (castFormulaOfHEq context (operationSquares.2 original kept rightSupport))
  · intro r kept
    dsimp only [comparisonBySquares]
    have leftSupport := Selected.derivation_input (relations r).1 (hw.relation r kept).1
    have rightSupport := Selected.derivation_result (relations r).1 (hw.relation r kept).1
    let context := contextOfSortSquare f a sortSquares.1 (P.signature.relInputs r)
      (relationInputs r kept) ((Declaration.sorts_subset_formulaSupport (it.relation r)).trans leftSupport)
    exact restrictTreePair_tree_readout (relations r) (hw.relation r kept).1 (hw.relation r kept).2
      (smallTerm.relation ⟨r, kept⟩) (otherTerm.relation ⟨r, kept⟩) context
      (castFormulaOfHEq context (relationSquares.1 r kept leftSupport))
      (castFormulaOfHEq context (relationSquares.2 r kept rightSupport))
  · intro p kept
    dsimp only [comparisonBySquares]
    have leftSupport := Selected.derivation_input (domains p).1 (hw.partialDomain p kept).1
    have rightSupport := Selected.derivation_result (domains p).1 (hw.partialDomain p kept).1
    let context := contextOfSortSquare f a sortSquares.1 (P.signature.partialArity p).inputs
      (operationInputs (.partialOp p) (Declaration.ofOperation_partialOp_mem p kept))
      ((Declaration.sorts_subset_formulaSupport (it.partialDomain p)).trans leftSupport)
    exact restrictTreePair_tree_readout (domains p) (hw.partialDomain p kept).1 (hw.partialDomain p kept).2
      (smallTerm.partialDomain ⟨p, kept⟩) (otherTerm.partialDomain ⟨p, kept⟩) context
      (castFormulaOfHEq context (domainSquares.1 p kept leftSupport))
      (castFormulaOfHEq context (domainSquares.2 p kept rightSupport))

/-- Recover the retained replacement graph from its original representative. -/
private theorem representativeOperationSquare (hi : RepresentativeSupported I U V)
    (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations)
    (hg : Declaration.formulaSupport (I.translation.operation op).graph ⊆ V.declarations) :
    HEq (hi.restrictedInterpretation.translation.operation (Selected.operation op kept)).graph
      (Selected.selectFormula (I.translation.operation op).graph hg) := by
  cases op with
  | total f =>
    exact (cast_heq _ _).symm.trans (heq_of_eq (hi.operation_graph_select (.total f) kept hg))
  | partialOp p =>
    exact (cast_heq _ _).symm.trans (heq_of_eq (hi.operation_graph_select (.partialOp p) kept hg))
  | quantity q =>
    exact (cast_heq _ _).symm.trans (heq_of_eq (hi.operation_graph_select (.quantity q) kept hg))

/-- Recover the exact original selected relation formula. -/
private theorem representativeRelationSquare (hi : RepresentativeSupported I U V)
    (r : P.signature.Rel) (kept : Declaration.relation r ∈ U.declarations)
    (hr : Declaration.formulaSupport (I.translation.relation r) ⊆ V.declarations) :
    HEq (hi.restrictedInterpretation.translation.relation ⟨r, kept⟩)
      (Selected.selectFormula (I.translation.relation r) hr) :=
  (cast_heq _ _).symm.trans (heq_of_eq (hi.relation_recover r kept))

/-- Recover the exact original selected domain formula. -/
private theorem representativeDomainSquare (hi : RepresentativeSupported I U V)
    (p : P.signature.Partial) (kept : Declaration.partialOp p ∈ U.declarations)
    (hp : Declaration.formulaSupport (I.translation.partialDomain p) ⊆ V.declarations) :
    HEq (hi.restrictedInterpretation.translation.partialDomain ⟨p, kept⟩)
      (Selected.selectFormula (I.translation.partialDomain p) hp) :=
  (cast_heq _ _).symm.trans (heq_of_eq (hi.partialDomain_recover p kept))

/-- A typed term selection determines the selection of its original value graph. -/
private theorem graphOfSelectedTerm {A : PrimitivePresentation.{u}} {C : DeclarationContext A}
    {Γ : List A.signature.SortType} {s : A.signature.SortType}
    (t : Term A.signature Γ s) (hg : Declaration.formulaSupport t.graph ⊆ C.declarations)
    {Δ : List (Selected.SortName C)} {r : Selected.SortName C}
    {actual : Term (Selected.signature C) Δ r}
    (contexts : Δ = Selected.context Γ (graphInputSupport t hg))
    (results : r = ⟨s, graphOutputSupport t hg⟩)
    (same : HEq actual (Selected.selectTerm t (graphInputSupport t hg)
      (graphOutputSupport t hg) (graphTermSupport t hg))) :
    HEq actual.graph (Selected.selectFormula t.graph hg) := by
  cases contexts
  cases results
  have graphs := congrArg Term.graph (eq_of_heq same)
  have selected := selectedTerm_graph (Q := A) (V := C) t (graphInputSupport t hg)
    (graphOutputSupport t hg) (graphTermSupport t hg) hg
  exact (heq_of_eq graphs).trans ((heq_of_eq selected).symm.trans (cast_heq _ _))

/-- The actual restricted composite has precisely the selected original primitive graph. -/
private theorem compositeOperationSquare {T : PrimitivePresentation.{u}}
    {L : Interpretation Q.theory T.theory} {Y : DeclarationContext T}
    (hi : RepresentativeSupported I U V) (hk : RepresentativeSupported L V Y)
    (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations)
    (hg : Declaration.formulaSupport ((L.comp I).translation.operation op).graph ⊆ Y.declarations) :
    HEq ((hk.restrictedInterpretation.comp hi.restrictedInterpretation).translation.operation
        (Selected.operation op kept)).graph
      (Selected.selectFormula ((L.comp I).translation.operation op).graph hg) := by
  let original := L.comp I
  let actual := hk.restrictedInterpretation.comp hi.restrictedInterpretation
  let t := original.translation.operation op
  have sorts : ∀ s, (actual.onSort s).val = original.onSort s.val := fun _ => rfl
  have contexts := contextOfSortSquare original.onSort actual.onSort sorts op.arity.inputs
    (operationInputs op kept) (graphInputSupport t hg)
  have results : actual.onSort ⟨op.arity.output, operationOutput op kept⟩ =
      ⟨original.onSort op.arity.output, graphOutputSupport t hg⟩ := Subtype.ext rfl
  have terms := hi.composite_operation_select hk op kept hg
  cases op <;> exact graphOfSelectedTerm t hg contexts results terms

namespace ChosenInterpretations

variable {J : Type j} [Category.{h} J]

/-- Restrict all fixed representatives and the original chosen comparison trees. -/
noncomputable def restrict (D : ChosenInterpretations.{u} J)
    (U : ∀ i, DeclarationContext (D.presentation i)) (closed : D.Closed U) :
    ChosenInterpretations.{u} J where
  presentation i := Selected.presentation (U i)
  rep f := (closed.representative f).restrictedInterpretation
  unit i := comparisonBySquares (D.unit i) (closed.unit i)
    (closed.representative (𝟙 i)).restrictedInterpretation
    (Interpretation.identity (Selected.theory (U i)))
    ⟨fun _ => rfl, identity_onSort_square (U i)⟩
    ⟨representativeOperationSquare (closed.representative (𝟙 i)), identity_operation_select (U i)⟩
    ⟨representativeRelationSquare (closed.representative (𝟙 i)), identity_relation_select (U i)⟩
    ⟨representativeDomainSquare (closed.representative (𝟙 i)), identity_partialDomain_select (U i)⟩
  composition f g := comparisonBySquares (D.composition f g) (closed.composition f g)
    (closed.representative (f ≫ g)).restrictedInterpretation
    ((closed.representative g).restrictedInterpretation.comp
      (closed.representative f).restrictedInterpretation)
    ⟨fun _ => rfl, fun _ => rfl⟩
    ⟨representativeOperationSquare (closed.representative (f ≫ g)),
      compositeOperationSquare (closed.representative f) (closed.representative g)⟩
    ⟨representativeRelationSquare (closed.representative (f ≫ g)),
      (closed.representative f).composite_relation_select (closed.representative g)⟩
    ⟨representativeDomainSquare (closed.representative (f ≫ g)),
      (closed.representative f).composite_partialDomain_select (closed.representative g)⟩
  identificationIndex := D.identificationIndex
  identificationSource := D.identificationSource
  identificationTarget := D.identificationTarget
  identificationLeft a := (closed.identificationLeft a).restrictedInterpretation
  identificationRight a := (closed.identificationRight a).restrictedInterpretation
  identification a := (D.identification a).restrict
    (closed.identificationLeft a) (closed.identificationRight a) (closed.identification a)

/-- The restricted theory functor has the same theory-arrow index category. -/
noncomputable def restrictedTheoryFunctor (D : ChosenInterpretations.{u} J)
    (U : ∀ i, DeclarationContext (D.presentation i)) (closed : D.Closed U) :
    J ⥤ Theory.{u} := (D.restrict U closed).theoryFunctor

/-- The restricted functor's objects are the actual selected theories. -/
@[simp] theorem restrictedTheoryFunctor_obj (D : ChosenInterpretations.{u} J)
    (U : ∀ i, DeclarationContext (D.presentation i)) (closed : D.Closed U) (i : J) :
    (D.restrictedTheoryFunctor U closed).obj i = Selected.theory (U i) := rfl

/-- The same original arrow index acts by its actual restricted representative. -/
@[simp] theorem restrictedTheoryFunctor_map (D : ChosenInterpretations.{u} J)
    (U : ∀ i, DeclarationContext (D.presentation i)) (closed : D.Closed U)
    {i m : J} (f : i ⟶ m) :
    (D.restrictedTheoryFunctor U closed).map f =
      Theory.ofInterpretation (closed.representative f).restrictedInterpretation := rfl

/-- Every retained representative is the actual previously constructed Interpretation. -/
theorem restrict_rep (D : ChosenInterpretations.{u} J)
    (U : ∀ i, DeclarationContext (D.presentation i)) (closed : D.Closed U)
    {i m : J} (f : i ⟶ m) :
    (D.restrict U closed).rep f = (closed.representative f).restrictedInterpretation := rfl

/-- Declaration restriction keeps every original identification index. -/
theorem restrict_identificationIndex (D : ChosenInterpretations.{u} J)
    (U : ∀ i, DeclarationContext (D.presentation i)) (closed : D.Closed U) :
    (D.restrict U closed).identificationIndex = D.identificationIndex := rfl

/-- The original source endpoint is retained at every original index. -/
theorem restrict_identificationSource (D : ChosenInterpretations.{u} J)
    (U : ∀ i, DeclarationContext (D.presentation i)) (closed : D.Closed U)
    (a : D.identificationIndex) :
    (D.restrict U closed).identificationSource a = D.identificationSource a := rfl

/-- The original target endpoint is retained at every original index. -/
theorem restrict_identificationTarget (D : ChosenInterpretations.{u} J)
    (U : ∀ i, DeclarationContext (D.presentation i)) (closed : D.Closed U)
    (a : D.identificationIndex) :
    (D.restrict U closed).identificationTarget a = D.identificationTarget a := rfl

/-- The left endpoint is the actual restriction of the same declared representative. -/
theorem restrict_identificationLeft (D : ChosenInterpretations.{u} J)
    (U : ∀ i, DeclarationContext (D.presentation i)) (closed : D.Closed U)
    (a : D.identificationIndex) :
    (D.restrict U closed).identificationLeft a =
      (closed.identificationLeft a).restrictedInterpretation := rfl

/-- The right endpoint is the actual restriction of the same declared representative. -/
theorem restrict_identificationRight (D : ChosenInterpretations.{u} J)
    (U : ∀ i, DeclarationContext (D.presentation i)) (closed : D.Closed U)
    (a : D.identificationIndex) :
    (D.restrict U closed).identificationRight a =
      (closed.identificationRight a).restrictedInterpretation := rfl

/-- Each declared identification uses precisely the previously constructed original-tree restriction. -/
theorem restrict_identification (D : ChosenInterpretations.{u} J)
    (U : ∀ i, DeclarationContext (D.presentation i)) (closed : D.Closed U)
    (a : D.identificationIndex) :
    (D.restrict U closed).identification a = (D.identification a).restrict
      (closed.identificationLeft a) (closed.identificationRight a) (closed.identification a) := rfl

/-- Every chosen unit retains both original trees at every retained primitive. -/
theorem restrict_unit_trees (D : ChosenInterpretations.{u} J)
    (U : ∀ i, DeclarationContext (D.presentation i)) (closed : D.Closed U) (i : J) :
    let result := (D.restrict U closed).unit i
    let original := D.unit i
    let retained := closed.unit i
    (∀ (op : Operation (D.presentation i).signature) (kept : Declaration.ofOperation op ∈ (U i).declarations),
      HEq (result.operation (Selected.operation op kept)).1
          (Selected.selectDerivation (original.operation op).1 (retained.operation op kept).1) ∧
        HEq (result.operation (Selected.operation op kept)).2
          (Selected.selectDerivation (original.operation op).2 (retained.operation op kept).2)) ∧
    (∀ (r : (D.presentation i).signature.Rel) (kept : Declaration.relation r ∈ (U i).declarations),
      HEq (result.relation ⟨r, kept⟩).1
          (Selected.selectDerivation (original.relation r).1 (retained.relation r kept).1) ∧
        HEq (result.relation ⟨r, kept⟩).2
          (Selected.selectDerivation (original.relation r).2 (retained.relation r kept).2)) ∧
    (∀ (p : (D.presentation i).signature.Partial) (kept : Declaration.partialOp p ∈ (U i).declarations),
      HEq (result.partialDomain ⟨p, kept⟩).1
          (Selected.selectDerivation (original.partialDomain p).1 (retained.partialDomain p kept).1) ∧
        HEq (result.partialDomain ⟨p, kept⟩).2
          (Selected.selectDerivation (original.partialDomain p).2 (retained.partialDomain p kept).2)) := by
  exact comparisonBySquares_tree_readout (D.unit i) (closed.unit i)
    (closed.representative (𝟙 i)).restrictedInterpretation
    (Interpretation.identity (Selected.theory (U i)))
    ⟨fun _ => rfl, identity_onSort_square (U i)⟩
    ⟨representativeOperationSquare (closed.representative (𝟙 i)), identity_operation_select (U i)⟩
    ⟨representativeRelationSquare (closed.representative (𝟙 i)), identity_relation_select (U i)⟩
    ⟨representativeDomainSquare (closed.representative (𝟙 i)), identity_partialDomain_select (U i)⟩

/-- Every chosen compositor retains both original trees at every retained primitive. -/
theorem restrict_composition_trees (D : ChosenInterpretations.{u} J)
    (U : ∀ i, DeclarationContext (D.presentation i)) (closed : D.Closed U)
    {i m n : J} (f : i ⟶ m) (g : m ⟶ n) :
    let result := (D.restrict U closed).composition f g
    let original := D.composition f g
    let retained := closed.composition f g
    (∀ (op : Operation (D.presentation i).signature) (kept : Declaration.ofOperation op ∈ (U i).declarations),
      HEq (result.operation (Selected.operation op kept)).1
          (Selected.selectDerivation (original.operation op).1 (retained.operation op kept).1) ∧
        HEq (result.operation (Selected.operation op kept)).2
          (Selected.selectDerivation (original.operation op).2 (retained.operation op kept).2)) ∧
    (∀ (r : (D.presentation i).signature.Rel) (kept : Declaration.relation r ∈ (U i).declarations),
      HEq (result.relation ⟨r, kept⟩).1
          (Selected.selectDerivation (original.relation r).1 (retained.relation r kept).1) ∧
        HEq (result.relation ⟨r, kept⟩).2
          (Selected.selectDerivation (original.relation r).2 (retained.relation r kept).2)) ∧
    (∀ (p : (D.presentation i).signature.Partial) (kept : Declaration.partialOp p ∈ (U i).declarations),
      HEq (result.partialDomain ⟨p, kept⟩).1
          (Selected.selectDerivation (original.partialDomain p).1 (retained.partialDomain p kept).1) ∧
        HEq (result.partialDomain ⟨p, kept⟩).2
          (Selected.selectDerivation (original.partialDomain p).2 (retained.partialDomain p kept).2)) := by
  exact comparisonBySquares_tree_readout (D.composition f g) (closed.composition f g)
    (closed.representative (f ≫ g)).restrictedInterpretation
    ((closed.representative g).restrictedInterpretation.comp
      (closed.representative f).restrictedInterpretation)
    ⟨fun _ => rfl, fun _ => rfl⟩
    ⟨representativeOperationSquare (closed.representative (f ≫ g)),
      compositeOperationSquare (closed.representative f) (closed.representative g)⟩
    ⟨representativeRelationSquare (closed.representative (f ≫ g)),
      (closed.representative f).composite_relation_select (closed.representative g)⟩
    ⟨representativeDomainSquare (closed.representative (f ≫ g)),
      (closed.representative f).composite_partialDomain_select (closed.representative g)⟩

/-- Every declared identification keeps both original trees at every retained primitive. -/
theorem restrict_identification_trees (D : ChosenInterpretations.{u} J)
    (U : ∀ i, DeclarationContext (D.presentation i)) (closed : D.Closed U)
    (a : D.identificationIndex) :
    let result := (D.restrict U closed).identification a
    let original := D.identification a
    let retained := closed.identification a
    (∀ (op : Operation (D.presentation (D.identificationSource a)).signature) (kept : Declaration.ofOperation op ∈ (U (D.identificationSource a)).declarations),
      HEq (result.operation (Selected.operation op kept)).1
          (Selected.selectDerivation (original.operation op).1 (retained.operation op kept).1) ∧
        HEq (result.operation (Selected.operation op kept)).2
          (Selected.selectDerivation (original.operation op).2 (retained.operation op kept).2)) ∧
    (∀ (r : (D.presentation (D.identificationSource a)).signature.Rel) (kept : Declaration.relation r ∈ (U (D.identificationSource a)).declarations),
      HEq (result.relation ⟨r, kept⟩).1
          (Selected.selectDerivation (original.relation r).1 (retained.relation r kept).1) ∧
        HEq (result.relation ⟨r, kept⟩).2
          (Selected.selectDerivation (original.relation r).2 (retained.relation r kept).2)) ∧
    (∀ (p : (D.presentation (D.identificationSource a)).signature.Partial) (kept : Declaration.partialOp p ∈ (U (D.identificationSource a)).declarations),
      HEq (result.partialDomain ⟨p, kept⟩).1
          (Selected.selectDerivation (original.partialDomain p).1 (retained.partialDomain p kept).1) ∧
        HEq (result.partialDomain ⟨p, kept⟩).2
          (Selected.selectDerivation (original.partialDomain p).2 (retained.partialDomain p kept).2)) :=
  (D.identification a).restrict_tree_readout
    (closed.identificationLeft a) (closed.identificationRight a) (closed.identification a)

end ChosenInterpretations

end SHIGURE.SemanticChanges.SetTheory
