import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeRestrictionSyntax
import Formal.SHIGURE.Part1.PositiveTranslation

/-! # Selection commutes with the original representative's formula translation

The proof uses the original replacement formulas and term graphs. Context
transports only identify the same ordered variable positions.
-/

universe u

namespace SHIGURE.SemanticChanges.SetTheory

open DeclarationContext

variable {P Q : PrimitivePresentation.{u}}
  {I : Interpretation P.theory Q.theory}
  {U : DeclarationContext P} {V : DeclarationContext Q}

namespace RepresentativeSupported

/-- Transporting a context equality retains the newest variable position. -/
private theorem castVar_here {S : Type u} {Γ Δ : List S} {s : S} (same : Γ = Δ) :
    cast (congrArg (fun ctx => Var ctx s) (congrArg (List.cons s) same)) Var.here = Var.here := by
  cases same
  rfl

/-- Transporting an older variable commutes with extending its context. -/
private theorem castVar_there {S : Type u} {Γ Δ : List S} {s t : S}
    (same : Γ = Δ) (i : Var Γ s) :
    cast (congrArg (fun ctx => Var ctx s) (congrArg (List.cons t) same)) (.there i) =
      .there (cast (congrArg (fun ctx => Var ctx s) same) i) := by
  cases same
  rfl

/-- The comparison of selected contexts identifies the same translated variable position. -/
theorem mapSorts_selectVar (h : RepresentativeSupported I U V)
    {Γ : List P.signature.SortType} (kept : Declaration.sorts Γ ⊆ U.declarations)
    {s : P.signature.SortType} (i : Var Γ s) :
    cast (congrArg (fun ctx => Var ctx (h.onSort ⟨s, varKept kept i⟩))
      (h.context_map Γ kept)) ((Selected.selectVar kept i).mapSorts h.onSort) =
      Selected.selectVar (h.mapSortsSupported kept) (i.mapSorts I.onSort) := by
  induction i with
  | @here Γ s =>
    let tail := (tailSortsSubset s Γ).trans kept
    change cast (congrArg (fun ctx => Var ctx (h.onSort ⟨s, _⟩))
      (congrArg (List.cons (h.onSort ⟨s, _⟩)) (h.context_map Γ tail))) Var.here = Var.here
    exact castVar_here (h.context_map Γ tail)
  | @there Γ s t i ih =>
    let tail := (tailSortsSubset t Γ).trans kept
    change cast (congrArg (fun ctx => Var ctx (h.onSort ⟨s, _⟩))
      (congrArg (List.cons (h.onSort ⟨t, _⟩)) (h.context_map Γ tail)))
        (Var.there ((Selected.selectVar tail i).mapSorts h.onSort)) =
      Var.there (Selected.selectVar (h.mapSortsSupported tail) (i.mapSorts I.onSort))
    rw [castVar_there (h.context_map Γ tail)]
    exact congrArg Var.there (ih tail)

/-- A renamed formula can be transported by transporting its renaming. -/
private theorem cast_rename {sig : Signature.{u}} {Γ Γ' Δ Δ' : List sig.SortType}
    (source : Γ = Γ') (target : Δ = Δ') (p : Formula sig Γ) (ρ : Renaming Γ Δ) :
    (p.rename ρ).castContext target =
      (p.castContext source).rename (@cast _ _ (congrArg₂ Renaming source target) @ρ) := by
  cases source
  cases target
  rfl

/-- Pointwise equality after sort retyping identifies the entire transported renaming. -/
private theorem cast_map_renaming {S T : Type u} (f : S → T) {Γ : List S}
    {Γ' Δ Δ' : List T} (source : Γ.map f = Γ') (target : Δ = Δ')
    (ρ : Renaming (Γ.map f) Δ) (τ : Renaming Γ' Δ')
    (square : ∀ {s} (i : Var Γ s),
      cast (congrArg (fun ctx => Var ctx (f s)) target) (ρ (i.mapSorts f)) =
        τ (cast (congrArg (fun ctx => Var ctx (f s)) source) (i.mapSorts f))) :
    @cast _ _ (congrArg₂ Renaming source target) @ρ = @τ := by
  cases source
  cases target
  exact Renaming.ext_mapSorts f square

/-- The representative's sort map and selection commute on every variable renaming. -/
theorem mapSorts_selectRenaming (h : RepresentativeSupported I U V)
    {Γ Δ : List P.signature.SortType}
    (keepΓ : Declaration.sorts Γ ⊆ U.declarations)
    (keepΔ : Declaration.sorts Δ ⊆ U.declarations) (ρ : Renaming Γ Δ) :
    @cast _ _ (congrArg₂ Renaming (h.context_map Γ keepΓ) (h.context_map Δ keepΔ))
      (Renaming.mapSorts h.onSort (@Selected.selectRenaming _ _ _ _ keepΓ keepΔ @ρ)) =
        @Selected.selectRenaming _ _ _ _ (h.mapSortsSupported keepΓ) (h.mapSortsSupported keepΔ)
          (Renaming.mapSorts I.onSort @ρ) := by
  refine cast_map_renaming h.onSort (h.context_map Γ keepΓ) (h.context_map Δ keepΔ) _ _ ?_
  intro s i
  conv_lhs => rw [← Selected.selectVar_ambientVar keepΓ i]
  conv_rhs => rw [← Selected.selectVar_ambientVar keepΓ i]
  simp only [Renaming.mapSorts_apply, Selected.renaming_selectVar]
  rw [h.mapSorts_selectVar keepΔ (ρ (Selected.ambientVar keepΓ i)),
    h.mapSorts_selectVar keepΓ (Selected.ambientVar keepΓ i),
    Selected.renaming_selectVar, Renaming.mapSorts_apply]

/-- Selection of the original replacement graph agrees at every retained input and output. -/
theorem operation_graphAt_select (h : RepresentativeSupported I U V)
    (op : Operation P.signature) (keepOp : Declaration.ofOperation op ∈ U.declarations)
    {Γ : List P.signature.SortType} (keepΓ : Declaration.sorts Γ ⊆ U.declarations)
    (ρ : Renaming op.arity.inputs Γ) (y : Var Γ op.arity.output)
    (hq : Declaration.formulaSupport ((I.translation.operation op).graphAt
      (ρ.mapSorts I.onSort) (y.mapSorts I.onSort)) ⊆ V.declarations) :
    ((h.operation op keepOp).graphAt
      (Renaming.mapSorts h.onSort
        (@Selected.selectRenaming _ _ _ _ (operationInputs op keepOp) keepΓ @ρ))
      ((Selected.selectVar keepΓ y).mapSorts h.onSort)).castContext (h.context_map Γ keepΓ) =
      Selected.selectFormula ((I.translation.operation op).graphAt
        (ρ.mapSorts I.onSort) (y.mapSorts I.onSort)) hq := by
  have moved := Term.graphAt_cast_context
    (h.context_map op.arity.inputs (operationInputs op keepOp)) (h.context_map Γ keepΓ)
    (h.operation op keepOp)
    (Renaming.mapSorts h.onSort
      (@Selected.selectRenaming _ _ _ _ (operationInputs op keepOp) keepΓ @ρ))
    ((Selected.selectVar keepΓ y).mapSorts h.onSort)
  change _ = ((h.operation op keepOp).castContext (h.context_map _ _)).graphAt _ _ at moved
  rw [h.operation_recover] at moved
  let selectedTerm := Selected.selectTerm (I.translation.operation op)
    (h.mapSortsSupported (operationInputs op keepOp))
    (h.sorts op.arity.output (operationOutput op keepOp)) (h.operationReferences op keepOp)
  let source := Selected.context (op.arity.inputs.map I.onSort)
    (h.mapSortsSupported (operationInputs op keepOp))
  let target := Selected.context (Γ.map I.onSort) (h.mapSortsSupported keepΓ)
  have renamed := h.mapSorts_selectRenaming (operationInputs op keepOp) keepΓ @ρ
  have output := h.mapSorts_selectVar keepΓ y
  have adjusted := congrArg₂
    (fun (r : Renaming source target)
      (v : Var target (h.onSort ⟨op.arity.output, operationOutput op keepOp⟩)) =>
        selectedTerm.graphAt @r v) renamed output
  exact moved.trans (adjusted.trans (Selected.selectFormula_graphAt (I.translation.operation op)
    (ρ.mapSorts I.onSort) (y.mapSorts I.onSort)
    (h.mapSortsSupported (operationInputs op keepOp)) (h.mapSortsSupported keepΓ)
    (h.operationReferences op keepOp) hq).symm)

/-- Context transport retains the original equality atom and its typed terms. -/
private theorem cast_eq_atom {sig : Signature.{u}} {Γ Δ : List sig.SortType} {s : sig.SortType}
    (same : Γ = Δ) (x y : Var Γ s) :
    (Formula.atom (.eq x y)).castContext same =
      .atom (.eq (cast (congrArg (fun ctx => Var ctx s) same) x)
        (cast (congrArg (fun ctx => Var ctx s) same) y)) := by
  cases same
  rfl

/-- Equal supported original formulas have identical selected formulas after context transport. -/
private theorem selectFormula_congr {Γ : List Q.signature.SortType}
    {p q : Formula Q.signature Γ} (same : p = q)
    (hp : Declaration.formulaSupport p ⊆ V.declarations)
    (hq : Declaration.formulaSupport q ⊆ V.declarations) :
    Selected.selectFormula p hp = Selected.selectFormula q hq := by
  cases same
  rfl

/-- Every atomic translation is the selection of its original translated syntax. -/
theorem translation_selectAtomic (h : RepresentativeSupported I U V)
    {Γ : List P.signature.SortType} (a : Atomic P.signature Γ)
    (hp : Declaration.atomicSupport a ⊆ U.declarations)
    (hq : Declaration.formulaSupport (I.translation.atomic a) ⊆ V.declarations) :
    (h.translation.atomic (Selected.selectAtomic a hp)).castContext
      (h.context_map Γ ((Declaration.sorts_subset_atomicSupport a).trans hp)) =
        Selected.selectFormula (I.translation.atomic a) hq := by
  cases a with
  | eq x y =>
    simp only [Selected.selectAtomic_eq, Translation.atomic_eq,
      Selected.selectFormula_atom, Selected.selectAtomic_eq, cast_eq_atom, h.mapSorts_selectVar]
  | rel r ρ =>
    let keepR := hp (Declaration.relation_mem_atomicSupport r ρ)
    let keepΓ := (Declaration.sorts_subset_atomicSupport (.rel r ρ)).trans hp
    change ((h.relation r keepR).rename
      (Renaming.mapSorts h.onSort
        (@Selected.selectRenaming _ _ _ _ (relationInputs r keepR) keepΓ @ρ))).castContext
        (h.context_map Γ keepΓ) = _
    rw [cast_rename (h.context_map _ (relationInputs r keepR)), h.relation_recover,
      h.mapSorts_selectRenaming]
    exact (Selected.selectFormula_rename (I.translation.relation r) (ρ.mapSorts I.onSort)
      (h.relations r keepR) hq).symm
  | domain p ρ =>
    let keepP := hp (Declaration.domain_mem_atomicSupport p ρ)
    let keepInputs := operationInputs (.partialOp p) (Declaration.ofOperation_partialOp_mem p keepP)
    let keepΓ := (Declaration.sorts_subset_atomicSupport (.domain p ρ)).trans hp
    change ((h.partialDomain p keepP).rename
      (Renaming.mapSorts h.onSort
        (@Selected.selectRenaming _ _ _ _ keepInputs keepΓ @ρ))).castContext
        (h.context_map Γ keepΓ) = _
    rw [cast_rename (h.context_map _ keepInputs), h.partialDomain_recover,
      h.mapSorts_selectRenaming]
    exact (Selected.selectFormula_rename (I.translation.partialDomain p) (ρ.mapSorts I.onSort)
      (h.domains p keepP) hq).symm
  | graph op ρ y =>
    let keepOp := hp (Declaration.graph_mem_atomicSupport op ρ y)
    let keepΓ := (Declaration.sorts_subset_atomicSupport (.graph op ρ y)).trans hp
    have original : I.translation.atomic (.graph op ρ y) =
        (I.translation.operation op).graphAt (ρ.mapSorts I.onSort) (y.mapSorts I.onSort) :=
      I.translation.atomic_graphAt op ρ y
    have keptGraph : Declaration.formulaSupport ((I.translation.operation op).graphAt
        (ρ.mapSorts I.onSort) (y.mapSorts I.onSort)) ⊆ V.declarations := original ▸ hq
    have natural := h.operation_graphAt_select op keepOp keepΓ ρ y keptGraph
    have selectedOriginal := selectFormula_congr original hq keptGraph
    have joined := natural.trans selectedOriginal.symm
    cases op <;>
      simpa only [Selected.selectAtomic_graph, Selected.selectGraph_total,
        Selected.selectGraph_partialOp, Selected.selectGraph_quantity,
        Translation.atomic_graphAt, translation_total, translation_partial,
        translation_quantity] using joined

/-- Setting 7.1 formula induction. Eliminate the equality of translated contexts to handle truth
without any primitive support obligations. -/
private theorem cast_truth {sig : Signature.{u}} {Γ Δ : List sig.SortType} (same : Γ = Δ) :
    (Formula.truth (sig := sig) (Γ := Γ)).castContext same = .truth := by
  cases same
  rfl

/-- Setting 7.1 formula induction. Falsehood has no arguments to reindex, so eliminating the context
equality settles this constant case. -/
private theorem cast_falsehood {sig : Signature.{u}} {Γ Δ : List sig.SortType} (same : Γ = Δ) :
    (Formula.falsehood (sig := sig) (Γ := Γ)).castContext same = .falsehood := by
  cases same
  rfl

/-- Context transport commutes with conjunction of the two original formulas. -/
private theorem cast_conj {sig : Signature.{u}} {Γ Δ : List sig.SortType}
    (same : Γ = Δ) (p q : Formula sig Γ) :
    (p.conj q).castContext same = (p.castContext same).conj (q.castContext same) := by
  cases same
  rfl

/-- Context transport commutes with disjunction of the two original formulas. -/
private theorem cast_disj {sig : Signature.{u}} {Γ Δ : List sig.SortType}
    (same : Γ = Δ) (p q : Formula sig Γ) :
    (p.disj q).castContext same = (p.castContext same).disj (q.castContext same) := by
  cases same
  rfl

/-- Context transport commutes with the original existential binder. -/
private theorem cast_ex {sig : Signature.{u}} {Γ Δ : List sig.SortType} {s : sig.SortType}
    (same : Γ = Δ) (p : Formula sig (s :: Γ)) :
    p.ex.castContext same = (p.castContext (congrArg (List.cons s) same)).ex := by
  cases same
  rfl

/-- Selecting a supported formula commutes with the original representative's translation.
The target support is read from the original translated formula, rather than an equality premise. -/
theorem translation_selectFormula (h : RepresentativeSupported I U V)
    {Γ : List P.signature.SortType} (p : Formula P.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ U.declarations)
    (hq : Declaration.formulaSupport (I.translation.formula p) ⊆ V.declarations) :
    (h.translation.formula (Selected.selectFormula p hp)).castContext
      (h.context_map Γ ((Declaration.sorts_subset_formulaSupport p).trans hp)) =
        Selected.selectFormula (I.translation.formula p) hq := by
  induction p with
  | atom a =>
    simp only [Selected.selectFormula_atom, Translation.formula_atom]
    exact h.translation_selectAtomic a ((Declaration.formulaSupport_atom a).ge.trans hp) hq
  | truth =>
    simp only [Selected.selectFormula_truth, Translation.formula_truth, cast_truth]
  | falsehood =>
    simp only [Selected.selectFormula_falsehood, Translation.formula_falsehood, cast_falsehood]
  | conj p q ihp ihq =>
    simp only [Translation.formula_conj] at hq
    simp only [Selected.selectFormula_conj, Translation.formula_conj, cast_conj]
    exact congrArg₂ Formula.conj
      (ihp ((Declaration.binarySupport_left (Declaration.formula_conj p q)).trans hp)
        ((Declaration.binarySupport_left (Declaration.formula_conj _ _)).trans hq))
      (ihq ((Declaration.binarySupport_right (Declaration.formula_conj p q)).trans hp)
        ((Declaration.binarySupport_right (Declaration.formula_conj _ _)).trans hq))
  | disj p q ihp ihq =>
    simp only [Translation.formula_disj] at hq
    simp only [Selected.selectFormula_disj, Translation.formula_disj, cast_disj]
    exact congrArg₂ Formula.disj
      (ihp ((Declaration.binarySupport_left (Declaration.formula_disj p q)).trans hp)
        ((Declaration.binarySupport_left (Declaration.formula_disj _ _)).trans hq))
      (ihq ((Declaration.binarySupport_right (Declaration.formula_disj p q)).trans hp)
        ((Declaration.binarySupport_right (Declaration.formula_disj _ _)).trans hq))
  | ex body ih =>
    simp only [Translation.formula_ex] at hq
    simp only [Selected.selectFormula_ex, Translation.formula_ex, cast_ex]
    exact congrArg Formula.ex (ih (Selected.existsSupport hp) (Selected.existsSupport hq))

end RepresentativeSupported
end SHIGURE.SemanticChanges.SetTheory
