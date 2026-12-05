import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeTermNaturality
import Formal.SHIGURE.Part1.CompositionComparison

/-! # Raw syntax of the canonical identity under declaration restriction

## Implementation notes

The canonical identity is compared directly on its primitive terms and atoms.
Only the original graph or formula support is consumed. No totality, domain,
quantity, or required-Law proof tree of the canonical identity is requested.
The context transports keep the original ordered variable positions.
-/

universe u

namespace SHIGURE.SemanticChanges.SetTheory
open DeclarationContext

variable {P : PrimitivePresentation.{u}}

/-- Selecting an identity-mapped context keeps the same ordered sort names. -/
private theorem identity_context_map {U : DeclarationContext P}
    {Γ : List P.signature.SortType} (hΓ : Declaration.sorts Γ ⊆ U.declarations)
    (hm : Declaration.sorts (Γ.map id) ⊆ U.declarations) :
    (Selected.context Γ hΓ).map id = Selected.context (Γ.map id) hm := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    exact congrArg (List.cons _) (ih ((tailSortsSubset a Γ).trans hΓ)
      ((tailSortsSubset a (Γ.map id)).trans hm))

/-- Context transport keeps the head variable in the head position. -/
private theorem castVar_here {S : Type u} {Γ Δ : List S} {s : S} (same : Γ = Δ) :
    cast (congrArg (fun ctx => Var ctx s) (congrArg (List.cons s) same)) Var.here = Var.here := by
  cases same
  rfl

/-- Context transport keeps an older variable below the same head. -/
private theorem castVar_there {S : Type u} {Γ Δ : List S} {s t : S} (same : Γ = Δ) (i : Var Γ s) :
    cast (congrArg (fun ctx => Var ctx s) (congrArg (List.cons t) same)) (.there i) =
      .there (cast (congrArg (fun ctx => Var ctx s) same) i) := by
  cases same
  rfl

/-- Identity retyping commutes with selecting each original variable position. -/
private theorem identity_selectVar {U : DeclarationContext P}
    {Γ : List P.signature.SortType} (hΓ : Declaration.sorts Γ ⊆ U.declarations)
    (hm : Declaration.sorts (Γ.map id) ⊆ U.declarations) {s} (i : Var Γ s) :
    cast (congrArg (fun ctx => Var ctx (⟨s, varKept hΓ i⟩ : Selected.SortName U))
      (identity_context_map hΓ hm)) ((Selected.selectVar hΓ i).mapSorts id) =
        Selected.selectVar hm (i.mapSorts id) := by
  induction i with
  | @here Γ s =>
    let tail := (tailSortsSubset s Γ).trans hΓ
    let mapped := (tailSortsSubset s (Γ.map id)).trans hm
    change cast (congrArg (fun ctx => Var ctx (⟨s, _⟩ : Selected.SortName U))
      (congrArg (List.cons (⟨s, _⟩ : Selected.SortName U)) (identity_context_map tail mapped)))
        Var.here = Var.here
    exact castVar_here (identity_context_map tail mapped)
  | @there Γ s t i ih =>
    let tail := (tailSortsSubset t Γ).trans hΓ
    let mapped := (tailSortsSubset t (Γ.map id)).trans hm
    change cast (congrArg (fun ctx => Var ctx (⟨s, _⟩ : Selected.SortName U))
      (congrArg (List.cons (⟨t, _⟩ : Selected.SortName U)) (identity_context_map tail mapped)))
        (Var.there ((Selected.selectVar tail i).mapSorts id)) =
      Var.there (Selected.selectVar mapped (i.mapSorts id))
    rw [castVar_there (identity_context_map tail mapped)]
    exact congrArg Var.there (ih tail mapped)

/-- Transporting a term application transports every argument while retaining its operation. -/
private theorem cast_app {sig : Signature.{u}} {Γ Δ : List sig.SortType} (same : Γ = Δ)
    (op : Operation sig) (args : ∀ {s}, Var op.arity.inputs s → Term sig Γ s) :
    (Term.app op args).castContext same = .app op (fun i => (args i).castContext same) := by
  cases same
  rfl

/-- Transporting a variable term transports exactly its variable position. -/
private theorem cast_var {sig : Signature.{u}} {Γ Δ : List sig.SortType} {s}
    (same : Γ = Δ) (i : Var Γ s) :
    (Term.var (sig := sig) i).castContext same =
      .var (cast (congrArg (fun ctx => Var ctx s) same) i) := by
  cases same
  rfl

/-- A context transport is heterogeneously equal to the original formula. -/
private theorem castFormula_heq {sig : Signature.{u}} {Γ Δ : List sig.SortType}
    (same : Γ = Δ) (p : Formula sig Γ) : HEq (p.castContext same) p := by
  cases same
  rfl

/-- Select the original value graph at its own original output and argument positions. -/
private theorem selectedTerm_graph {U : DeclarationContext P}
    {Γ : List P.signature.SortType} {s} (t : Term P.signature Γ s)
    (hΓ : Declaration.sorts Γ ⊆ U.declarations) (hs : Declaration.sort s ∈ U.declarations)
    (ht : Selected.termReferences t ⊆ U.declarations)
    (hg : Declaration.formulaSupport t.graph ⊆ U.declarations) :
    (Selected.selectFormula t.graph hg).castContext
      (Selected.context_cons s Γ (Declaration.sorts_cons_subset hs hΓ)) =
        (Selected.selectTerm t hΓ hs ht).graph := by
  simp only [Term.graph_eq_graphAt] at hg ⊢
  let hΔ := Declaration.sorts_cons_subset hs hΓ
  let alignment := Selected.context_cons s Γ hΔ
  let name : Selected.SortName U := ⟨s, hs⟩
  have graph := Selected.selectFormula_graphAt t (fun i => .there i) .here hΓ hΔ ht hg
  have moved := congrArg (cast (congrArg (Formula (Selected.signature U)) alignment)) graph
  rw [Term.graphAt_cast_context rfl alignment] at moved
  have shifted := Selected.selectRenaming_there_cast hs hΓ hΓ (fun i => i)
  simp only [Selected.selectRenaming_id] at shifted
  exact moved.trans (congrArg₂ (fun (r : Renaming (Selected.context Γ hΓ)
      (name :: Selected.context Γ hΓ)) (out : Var (name :: Selected.context Γ hΓ) name) =>
        (Selected.selectTerm t hΓ hs ht).graphAt @r out) shifted (Selected.selectVar_cast_here hΔ))

/-- The actual identity sort map commutes with forgetting the selected sort's retention proof. -/
theorem identity_onSort_square (U : DeclarationContext P) (s : Selected.SortName U) :
    ((Interpretation.identity (Selected.theory U)).onSort s).val =
      (Interpretation.identity P.theory).onSort s.val := rfl

/-- The selected identity graph is the selection of the original identity graph at every operation. -/
theorem identity_operation_select (U : DeclarationContext P) (op : Operation P.signature)
    (kept : Declaration.ofOperation op ∈ U.declarations)
    (hg : Declaration.formulaSupport ((Interpretation.identity P.theory).translation.operation op).graph ⊆
      U.declarations) :
    HEq (((Interpretation.identity (Selected.theory U)).translation.operation
      (Selected.operation op kept)).graph)
      (Selected.selectFormula ((Interpretation.identity P.theory).translation.operation op).graph hg) := by
  let hInputs := operationInputs op kept
  have hm : Declaration.sorts (op.arity.inputs.map id) ⊆ U.declarations := by
    simpa only [List.map_id] using hInputs
  let hs := operationOutput op kept
  let original := (Interpretation.identity P.theory).translation.operation op
  let small := (Interpretation.identity (Selected.theory U)).translation.operation (Selected.operation op kept)
  let ht := (Selected.termReferences_subset_graph original).trans (Set.subset_union_right.trans hg)
  let chosen := Selected.selectTerm original hm hs ht
  have graph := selectedTerm_graph original hm hs ht hg
  let outputName : Selected.SortName U := ⟨op.arity.output, hs⟩
  let inputAlignment := identity_context_map hInputs hm
  let graphAlignment := Selected.context_cons op.arity.output (op.arity.inputs.map id)
    (Declaration.sorts_cons_subset hs hm)
  cases op
  all_goals
    have terms : small.castContext inputAlignment = chosen := by
      simp only [small, chosen, original, Interpretation.identity_translation, Translation.identity,
        Selected.operation_total, Selected.operation_partialOp,
        Selected.operation_quantity, cast_app, cast_var]
      congr 1
      funext s i
      exact congrArg (Term.var (sig := Selected.signature U)) (by
        simpa only [Selected.selectVar_ambientVar] using
          identity_selectVar hInputs hm (Selected.ambientVar hInputs i))
    have graphs := congrArg Term.graph terms
    rw [Term.castContext_graph] at graphs
    have aligned := graphs.trans graph.symm
    exact (castFormula_heq (congrArg (List.cons outputName) inputAlignment) small.graph).symm.trans
      ((heq_of_eq aligned).trans (castFormula_heq graphAlignment (Selected.selectFormula original.graph hg)))

/-- Transport of a relation atom retains its name and all of its typed variable arguments. -/
private theorem cast_relation {sig : Signature.{u}} {Γ Δ : List sig.SortType} (same : Γ = Δ)
    (r : sig.Rel) (ρ : Renaming (sig.relInputs r) Γ) :
    (Formula.atom (.rel r ρ)).castContext same =
      .atom (.rel r (fun i => cast (congrArg (fun ctx => Var ctx _) same) (ρ i))) := by
  cases same
  rfl

/-- Transport of a domain atom retains its partial symbol and typed variable arguments. -/
private theorem cast_domain {sig : Signature.{u}} {Γ Δ : List sig.SortType} (same : Γ = Δ)
    (p : sig.Partial) (ρ : Renaming (sig.partialArity p).inputs Γ) :
    (Formula.atom (.domain p ρ)).castContext same =
      .atom (.domain p (fun i => cast (congrArg (fun ctx => Var ctx _) same) (ρ i))) := by
  cases same
  rfl

/-- Identity restriction selects the original relation atom without a proof-tree support premise. -/
theorem identity_relation_select (U : DeclarationContext P) (r : P.signature.Rel)
    (kept : Declaration.relation r ∈ U.declarations)
    (hr : Declaration.formulaSupport ((Interpretation.identity P.theory).translation.relation r) ⊆
      U.declarations) :
    HEq ((Interpretation.identity (Selected.theory U)).translation.relation ⟨r, kept⟩)
      (Selected.selectFormula ((Interpretation.identity P.theory).translation.relation r) hr) := by
  let hInputs := relationInputs r kept
  let hm := (Declaration.sorts_subset_formulaSupport
    ((Interpretation.identity P.theory).translation.relation r)).trans hr
  let small := (Interpretation.identity (Selected.theory U)).translation.relation ⟨r, kept⟩
  have selected : small.castContext (identity_context_map hInputs hm) =
      Selected.selectFormula ((Interpretation.identity P.theory).translation.relation r) hr := by
    simp only [small, Interpretation.identity_translation, Translation.identity_relation,
      cast_relation, Selected.selectFormula_atom]
    congr 2
    funext s i
    simpa only [Selected.selectRenaming_apply, Selected.selectVar_ambientVar] using
      identity_selectVar hInputs hm (Selected.ambientVar hInputs i)
  exact (castFormula_heq (identity_context_map hInputs hm) small).symm.trans (heq_of_eq selected)

/-- Identity restriction selects the original domain atom without a proof-tree support premise. -/
theorem identity_partialDomain_select (U : DeclarationContext P) (p : P.signature.Partial)
    (kept : Declaration.partialOp p ∈ U.declarations)
    (hp : Declaration.formulaSupport ((Interpretation.identity P.theory).translation.partialDomain p) ⊆
      U.declarations) :
    HEq ((Interpretation.identity (Selected.theory U)).translation.partialDomain ⟨p, kept⟩)
      (Selected.selectFormula ((Interpretation.identity P.theory).translation.partialDomain p) hp) := by
  let hInputs := operationInputs (.partialOp p) (Declaration.ofOperation_partialOp_mem p kept)
  let hm := (Declaration.sorts_subset_formulaSupport
    ((Interpretation.identity P.theory).translation.partialDomain p)).trans hp
  let small := (Interpretation.identity (Selected.theory U)).translation.partialDomain ⟨p, kept⟩
  have selected : small.castContext (identity_context_map hInputs hm) =
      Selected.selectFormula ((Interpretation.identity P.theory).translation.partialDomain p) hp := by
    simp only [small, Interpretation.identity_translation, Translation.identity_domain,
      cast_domain, Selected.selectFormula_atom]
    congr 2
    funext s i
    simpa only [Selected.selectRenaming_apply, Selected.selectVar_ambientVar] using
      identity_selectVar hInputs hm (Selected.ambientVar hInputs i)
  exact (castFormula_heq (identity_context_map hInputs hm) small).symm.trans (heq_of_eq selected)

end SHIGURE.SemanticChanges.SetTheory
