import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeRestriction
import Formal.SHIGURE.Part2.Recovery.SelectedLaws
import Formal.SHIGURE.Part1.Reading

/-! # Nested declaration contexts of an actual set representative

The syntax square compares two restrictions of one original interpretation.
The support assumptions are the original retained declarations and original
proof trees. Formula compatibility is constructed rather than supplied.

## Implementation notes

The private erasure of selected syntax uses the original variable positions.
It supplies preimages of arbitrary selected formulas, so the public square
applies to the actual selected signatures, including open formulas.
-/

universe u

namespace SHIGURE.SemanticChanges.SetTheory

open DeclarationContext

variable {P Q : PrimitivePresentation.{u}}
  {I : Interpretation P.theory Q.theory}
  {U Ub : DeclarationContext P} {V Vb : DeclarationContext Q}

/-- API helper for the selected signature: erasing a list retains its original sort declarations. -/
private theorem erased_context_supported (Γ : List (Selected.SortName U)) :
    Declaration.sorts (Γ.map Subtype.val) ⊆ U.declarations := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact t.property

/-- API helper for selection: selecting the erased list restores every original position. -/
private theorem context_erased (Γ : List (Selected.SortName U))
    (keep : Declaration.sorts (Γ.map Subtype.val) ⊆ U.declarations) :
    Selected.context (Γ.map Subtype.val) keep = Γ := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  exact Selected.map_context _ keep

/-- API helper for positional selection: transport of a head uses the same head position. -/
private theorem cast_var_here {S : Type u} {Γ Δ : List S} {s : S} (same : Γ = Δ) :
    cast (congrArg (fun ctx => Var ctx s) (congrArg (List.cons s) same)) Var.here = Var.here := by
  cases same
  rfl

/-- API helper for positional selection: transport commutes with a tail position. -/
private theorem cast_var_there {S : Type u} {Γ Δ : List S} {s t : S}
    (same : Γ = Δ) (i : Var Γ s) :
    cast (congrArg (fun ctx => Var ctx s) (congrArg (List.cons t) same)) (.there i) =
      .there (cast (congrArg (fun ctx => Var ctx s) same) i) := by
  cases same
  rfl

/-- API helper for selection: erasure and selection preserve the original variable, not just its sort. -/
private theorem select_erased_var {Γ : List (Selected.SortName U)}
    (keep : Declaration.sorts (Γ.map Subtype.val) ⊆ U.declarations)
    {s : Selected.SortName U} (i : Var Γ s) :
    cast (congrArg (fun ctx => Var ctx s) (context_erased Γ keep))
      (Selected.selectVar keep (i.mapSorts Subtype.val)) = i := by
  induction i with
  | @here Γ s =>
    change cast (congrArg (fun ctx => Var ctx s)
      (congrArg (List.cons s) (context_erased Γ _))) Var.here = Var.here
    exact cast_var_here (context_erased Γ ((tailSortsSubset s.val _).trans keep))
  | @there Γ s t i ih =>
    change cast (congrArg (fun ctx => Var ctx s)
      (congrArg (List.cons t) (context_erased Γ _)))
        (Var.there (Selected.selectVar _ (i.mapSorts Subtype.val))) = Var.there i
    rw [cast_var_there (context_erased Γ ((tailSortsSubset t.val _).trans keep))]
    exact congrArg Var.there (ih _)

/-- API helper for selected syntax: erase primitive names using the inverse maps of their argument positions. -/
private def erasedAtomic {Γ : List (Selected.SortName U)} :
    Atomic (Selected.signature U) Γ → Atomic P.signature (Γ.map Subtype.val)
  | .eq x y => .eq (x.mapSorts Subtype.val) (y.mapSorts Subtype.val)
  | .rel r args => .rel r.val (fun i =>
      (args (Selected.selectVar (relationInputs r.val r.property) i)).mapSorts Subtype.val)
  | .domain p args => .domain p.val (fun i =>
      (args (Selected.selectVar (operationInputs (.partialOp p.val)
        (Declaration.ofOperation_partialOp_mem p.val p.property)) i)).mapSorts Subtype.val)
  | .graph (.total f) args y => .graph (.total f.val) (fun i =>
      (args (Selected.selectVar (operationInputs (.total f.val)
        (Declaration.ofOperation_total_mem f.val f.property)) i)).mapSorts Subtype.val)
      (y.mapSorts Subtype.val)
  | .graph (.partialOp p) args y => .graph (.partialOp p.val) (fun i =>
      (args (Selected.selectVar (operationInputs (.partialOp p.val)
        (Declaration.ofOperation_partialOp_mem p.val p.property)) i)).mapSorts Subtype.val)
      (y.mapSorts Subtype.val)
  | .graph (.quantity q) args y => .graph (.quantity q.val) (fun i =>
      (args (Selected.selectVar (operationInputs (.quantity q.val)
        (Declaration.ofOperation_quantity_mem q.val q.property)) i)).mapSorts Subtype.val)
      (y.mapSorts Subtype.val)

/-- API helper for erasure: each erased primitive was already retained in the selected signature. -/
private theorem erasedAtomic_supported {Γ : List (Selected.SortName U)}
    (a : Atomic (Selected.signature U) Γ) :
    Declaration.atomicSupport (erasedAtomic a) ⊆ U.declarations := by
  apply Set.union_subset (erased_context_supported Γ)
  cases a with
  | eq x y => exact Set.empty_subset _
  | rel r args => exact Set.singleton_subset_iff.mpr r.property
  | domain p args => exact Set.singleton_subset_iff.mpr p.property
  | graph op args y =>
    cases op with
    | total f => exact Set.singleton_subset_iff.mpr f.property
    | partialOp p => exact Set.singleton_subset_iff.mpr p.property
    | quantity q => exact Set.singleton_subset_iff.mpr q.property

/-- API helper for erasure: selecting its atom restores the actual selected names and variable positions. -/
private theorem select_erasedAtomic {Γ : List (Selected.SortName U)}
    (a : Atomic (Selected.signature U) Γ)
    (keep : Declaration.atomicSupport (erasedAtomic a) ⊆ U.declarations) :
    (Formula.atom (Selected.selectAtomic (erasedAtomic a) keep)).castContext
      (context_erased Γ ((Declaration.sorts_subset_atomicSupport _).trans keep)) = .atom a := by
  rw [Formula.castContext_eq_rename]
  let keepΓ := erased_context_supported Γ
  cases a with
  | @eq s x y =>
    change Formula.atom (.eq
      (cast (congrArg (fun ctx => Var ctx s) (context_erased Γ keepΓ))
        (Selected.selectVar keepΓ (x.mapSorts Subtype.val)))
      (cast (congrArg (fun ctx => Var ctx s) (context_erased Γ keepΓ))
        (Selected.selectVar keepΓ (y.mapSorts Subtype.val)))) = _
    rw [select_erased_var, select_erased_var]
  | rel r args =>
    change Formula.atom (.rel r (fun i =>
      cast (congrArg (fun ctx => Var ctx _) (context_erased Γ _))
        (Selected.selectVar _ ((args (Selected.selectVar _ (Selected.ambientVar _ i))).mapSorts Subtype.val)))) = _
    congr 2
    funext s i
    rw [Selected.selectVar_ambientVar, select_erased_var]
  | domain p args =>
    change Formula.atom (.domain p (fun i =>
      cast (congrArg (fun ctx => Var ctx _) (context_erased Γ _))
        (Selected.selectVar _ ((args (Selected.selectVar _ (Selected.ambientVar _ i))).mapSorts Subtype.val)))) = _
    congr 2
    funext s i
    rw [Selected.selectVar_ambientVar, select_erased_var]
  | graph op args y =>
    cases op with
    | total f =>
      let inputs := operationInputs (.total f.val)
        (Declaration.ofOperation_total_mem f.val f.property)
      change Formula.atom (.graph (.total f)
        (fun {s : Selected.SortName U} (i : Var (Selected.context _ inputs) s) =>
          cast (congrArg (fun ctx => Var ctx s) (context_erased Γ keepΓ))
            (Selected.selectVar keepΓ
              ((args (Selected.selectVar inputs (Selected.ambientVar inputs i))).mapSorts Subtype.val)))
        (cast (congrArg (fun ctx => Var ctx ((Selected.signature U).totalArity f).output)
          (context_erased Γ keepΓ)) (Selected.selectVar keepΓ (y.mapSorts Subtype.val)))) = _
      congr 2
      · funext t i
        rw [Selected.selectVar_ambientVar, select_erased_var]
      · exact select_erased_var keepΓ y
    | partialOp f =>
      let inputs := operationInputs (.partialOp f.val)
        (Declaration.ofOperation_partialOp_mem f.val f.property)
      change Formula.atom (.graph (.partialOp f)
        (fun {s : Selected.SortName U} (i : Var (Selected.context _ inputs) s) =>
          cast (congrArg (fun ctx => Var ctx s) (context_erased Γ keepΓ))
            (Selected.selectVar keepΓ
              ((args (Selected.selectVar inputs (Selected.ambientVar inputs i))).mapSorts Subtype.val)))
        (cast (congrArg (fun ctx => Var ctx ((Selected.signature U).partialArity f).output)
          (context_erased Γ keepΓ)) (Selected.selectVar keepΓ (y.mapSorts Subtype.val)))) = _
      congr 2
      · funext t i
        rw [Selected.selectVar_ambientVar, select_erased_var]
      · exact select_erased_var keepΓ y
    | quantity f =>
      let inputs := operationInputs (.quantity f.val)
        (Declaration.ofOperation_quantity_mem f.val f.property)
      change Formula.atom (.graph (.quantity f)
        (fun {s : Selected.SortName U} (i : Var (Selected.context _ inputs) s) =>
          cast (congrArg (fun ctx => Var ctx s) (context_erased Γ keepΓ))
            (Selected.selectVar keepΓ
              ((args (Selected.selectVar inputs (Selected.ambientVar inputs i))).mapSorts Subtype.val)))
        (cast (congrArg (fun ctx => Var ctx ((Selected.signature U).quantityArity f).output)
          (context_erased Γ keepΓ)) (Selected.selectVar keepΓ (y.mapSorts Subtype.val)))) = _
      congr 2
      · funext t i
        rw [Selected.selectVar_ambientVar, select_erased_var]
      · exact select_erased_var keepΓ y

/-- API helper for selected formulas: erase names without changing positive syntax or binder order. -/
private def erasedFormula : {Γ : List (Selected.SortName U)} →
    Formula (Selected.signature U) Γ → Formula P.signature (Γ.map Subtype.val)
  | _, .atom a => .atom (erasedAtomic a)
  | _, .truth => .truth
  | _, .falsehood => .falsehood
  | _, .conj p q => .conj (erasedFormula p) (erasedFormula q)
  | _, .disj p q => .disj (erasedFormula p) (erasedFormula q)
  | _, .ex p => .ex (erasedFormula p)

/-- API helper for erasure: every erased formula reference comes from its actual selected name. -/
private theorem erasedFormula_references :
    {Γ : List (Selected.SortName U)} → (p : Formula (Selected.signature U) Γ) →
      Declaration.formula (erasedFormula p) ⊆ U.declarations
  | _, .atom a => Set.subset_union_right.trans (erasedAtomic_supported a)
  | _, .truth => Set.empty_subset _
  | _, .falsehood => Set.empty_subset _
  | _, .conj p q => Set.union_subset (erasedFormula_references p) (erasedFormula_references q)
  | _, .disj p q => Set.union_subset (erasedFormula_references p) (erasedFormula_references q)
  | _, @Formula.ex _ _ a p =>
    Set.union_subset (Set.singleton_subset_iff.mpr a.property) (erasedFormula_references p)

/-- API helper for erasure: the original selected free variables are retained along with all formula references. -/
private theorem erasedFormula_supported {Γ : List (Selected.SortName U)}
    (p : Formula (Selected.signature U) Γ) :
    Declaration.formulaSupport (erasedFormula p) ⊆ U.declarations :=
  Set.union_subset (erased_context_supported Γ) (erasedFormula_references p)

/-- API helper for erasure: every selected formula is the selection of the original-name formula constructed above. -/
private theorem select_erasedFormula :
    {Γ : List (Selected.SortName U)} → (p : Formula (Selected.signature U) Γ) →
    (keep : Declaration.formulaSupport (erasedFormula p) ⊆ U.declarations) →
    (Selected.selectFormula (erasedFormula p) keep).castContext
      (context_erased Γ ((Declaration.sorts_subset_formulaSupport _).trans keep)) = p
  | _, .atom a, _ => select_erasedAtomic a _
  | _, .truth, _ => by
    simp only [erasedFormula, Selected.selectFormula_truth, Formula.castContext_truth]
  | _, .falsehood, _ => by
    simp only [erasedFormula, Selected.selectFormula_falsehood, Formula.castContext_falsehood]
  | _, .conj p q, _ => by
    simp only [erasedFormula, Selected.selectFormula_conj, Formula.castContext_conj]
    exact congrArg₂ Formula.conj (select_erasedFormula p _) (select_erasedFormula q _)
  | _, .disj p q, _ => by
    simp only [erasedFormula, Selected.selectFormula_disj, Formula.castContext_disj]
    exact congrArg₂ Formula.disj (select_erasedFormula p _) (select_erasedFormula q _)
  | _, .ex p, _ => by
    simp only [erasedFormula, Selected.selectFormula_ex, Formula.castContext_ex]
    exact congrArg Formula.ex (select_erasedFormula p _)

/-- API helper for formula support: positive formulas contain no required-Law declaration leaves. -/
private theorem law_not_mem_formula {Γ : List P.signature.SortType}
    (p : Formula P.signature Γ) (l : P.laws.LawName) :
    Declaration.law l ∉ Declaration.formula p := by
  induction p with
  | atom a =>
    cases a with
    | eq x y => exact Set.notMem_empty _
    | rel r args => simp only [Declaration.formula_atom, Declaration.atomic_rel, Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true]
    | domain p args => simp only [Declaration.formula_atom, Declaration.atomic_domain, Set.mem_singleton_iff, reduceCtorEq, not_false_eq_true]
    | graph op args y =>
      cases op <;> simp [Declaration.formula_atom, Declaration.atomic_graph, Declaration.ofOperation]
  | truth => exact Set.notMem_empty _
  | falsehood => exact Set.notMem_empty _
  | conj p q hp hq => exact fun h => h.elim hp hq
  | disj p q hp hq => exact fun h => h.elim hp hq
  | ex p ih =>
    rintro (h | h)
    · cases h
    · exact ih h

/-- API helper for the original representative: primitive translation support follows from its retained syntax and trees. -/
private theorem translated_nonlaw_supported (h : RepresentativeSupported I U V)
    (d : Declaration P) (kept : d ∈ U.declarations)
    (notLaw : ∀ l, d ≠ Declaration.law l) :
    Declaration.translatedSupport I d ⊆ V.declarations := by
  cases d with
  | sort a => exact Set.singleton_subset_iff.mpr (h.sorts a kept)
  | total f =>
    exact Set.union_subset (h.mapSortsSupported (operationInputs (.total f) kept))
      (Set.union_subset (Set.subset_union_right.trans (h.operations (.total f) kept)) (h.total f kept))
  | relation r => exact h.relations r kept
  | partialOp p =>
    exact Set.union_subset (h.mapSortsSupported (operationInputs (.partialOp p) kept))
      (Set.union_subset (Set.subset_union_right.trans (h.operations (.partialOp p) kept))
        (Set.union_subset (Set.subset_union_right.trans (h.domains p kept))
          (Set.union_subset (h.partialDefined p kept) (h.definedPartial p kept))))
  | quantity q =>
    exact Set.union_subset (h.mapSortsSupported (operationInputs (.quantity q) kept))
      (Set.union_subset (Set.subset_union_right.trans (h.operations (.quantity q) kept)) (h.quantity q kept))
  | law l => exact False.elim (notLaw l rfl)

namespace RepresentativeSupported

/-- API for restriction of an actual representative: every supported positive formula has supported translated syntax.
The premises are exactly retained source syntax and the original representative's support record. -/
theorem formula_supported (h : RepresentativeSupported I U V)
    {Γ : List P.signature.SortType} (p : Formula P.signature Γ)
    (keep : Declaration.formulaSupport p ⊆ U.declarations) :
    Declaration.formulaSupport (I.translation.formula p) ⊆ V.declarations := by
  apply Set.union_subset (h.mapSortsSupported ((Declaration.sorts_subset_formulaSupport p).trans keep))
  apply Declaration.translated_formula_support I p V.declarations
  intro d hd
  apply translated_nonlaw_supported h d (keep (Or.inr hd))
  intro l same
  subst d
  exact law_not_mem_formula p l hd

end RepresentativeSupported

/-- API helper for selected Laws: equality of sequents retains their actual input formulas under heterogeneous equality. -/
private theorem law_input_heq {sig : Signature.{u}} {l k : Law sig} (same : l = k) :
    HEq l.input k.input := by
  cases same
  rfl

/-- API helper for the existing selected-Law comparison: its input is the desired selected-formula comparison. -/
private theorem names_selectFormula_heq (inside : U ≤ Ub)
    {Γ : List P.signature.SortType} (p : Formula P.signature Γ)
    (keep : Declaration.formulaSupport p ⊆ U.declarations) :
    HEq ((Selected.namesOfLE inside).formula (Selected.selectFormula p keep))
      (Selected.selectFormula p (keep.trans inside)) := by
  have body : Declaration.lawBody (⟨Γ, p, p⟩ : Law P.signature) ⊆ U.declarations :=
    Set.union_subset keep (Set.subset_union_right.trans keep)
  exact law_input_heq (Selected.namesOfLE_selectLaw inside ⟨Γ, p, p⟩ body)

/-- API helper for dependent syntax: a context cast has the same formula under heterogeneous equality. -/
private theorem formula_cast_heq {sig : Signature.{u}} {Γ Δ : List sig.SortType}
    (same : Γ = Δ) (p : Formula sig Γ) : HEq (p.castContext same) p := by
  cases same
  rfl

/-- API helper for translations: equal transported source syntax gives equal transported translated syntax. -/
private theorem translation_formula_heq {S T : Signature.{u}} {f : S.SortType → T.SortType}
    (tr : Translation S T f) {Γ Δ : List S.SortType} (same : Γ = Δ)
    (p : Formula S Γ) (q : Formula S Δ) (equal : HEq p q) :
    HEq (tr.formula p) (tr.formula q) := by
  cases same
  cases eq_of_heq equal
  rfl

/-- API helper for names: equality of actual source syntax is preserved by the typed name map. -/
private theorem names_formula_heq {S T : Signature.{u}} (n : SignatureNames S T)
    {Γ Δ : List S.SortType} (same : Γ = Δ)
    (p : Formula S Γ) (q : Formula S Δ) (equal : HEq p q) :
    HEq (n.formula p) (n.formula q) := by
  cases same
  cases eq_of_heq equal
  rfl

namespace RepresentativeSupported

/-- API for nested restrictions: both sort paths retain the original representative's same ambient sort.
Only context inclusions and the two original support records are used. -/
theorem nested_sort_square (small : RepresentativeSupported I U V)
    (large : RepresentativeSupported I Ub Vb) (hU : U ≤ Ub) (hV : V ≤ Vb)
    (s : Selected.SortName U) :
    large.restrictedInterpretation.onSort ((Selected.namesOfLE hU).onSort s) =
      (Selected.namesOfLE hV).onSort (small.restrictedInterpretation.onSort s) := by
  apply Subtype.ext
  rfl

/-- API helper for nested restrictions: a selected ambient formula gives the same syntax by either route. -/
private theorem nested_selected_formula_square (small : RepresentativeSupported I U V)
    (large : RepresentativeSupported I Ub Vb) (hU : U ≤ Ub) (hV : V ≤ Vb)
    {Γ : List P.signature.SortType} (p : Formula P.signature Γ)
    (keep : Declaration.formulaSupport p ⊆ U.declarations) :
    HEq (large.restrictedInterpretation.translation.formula
        ((Selected.namesOfLE hU).formula (Selected.selectFormula p keep)))
      ((Selected.namesOfLE hV).formula
        (small.restrictedInterpretation.translation.formula (Selected.selectFormula p keep))) := by
  let targetKeep := small.formula_supported p keep
  have source := translation_formula_heq large.translation
    (Selected.namesOfLE_context hU Γ ((Declaration.sorts_subset_formulaSupport p).trans keep))
    _ _ (names_selectFormula_heq hU p keep)
  have big := large.translation_selectFormula p (keep.trans hU) (targetKeep.trans hV)
  have left := source.trans ((formula_cast_heq _ _).symm.trans (heq_of_eq big))
  have little := small.translation_selectFormula p keep targetKeep
  have right := names_formula_heq (Selected.namesOfLE hV)
    (small.context_map Γ ((Declaration.sorts_subset_formulaSupport p).trans keep)) _ _
    ((formula_cast_heq _ _).symm.trans (heq_of_eq little))
  have target := names_selectFormula_heq hV (I.translation.formula p) targetKeep
  exact left.trans (right.trans target).symm

/-- API helper for the nested square: replacing a source formula by its context transport preserves the square. -/
private theorem nested_formula_square_of_cast (small : RepresentativeSupported I U V)
    (large : RepresentativeSupported I Ub Vb) (hU : U ≤ Ub) (hV : V ≤ Vb)
    {Γ Δ : List (Selected.SortName U)} (same : Γ = Δ)
    (p : Formula (Selected.signature U) Γ) (q : Formula (Selected.signature U) Δ)
    (equal : p.castContext same = q)
    (square : HEq (large.restrictedInterpretation.translation.formula ((Selected.namesOfLE hU).formula p))
      ((Selected.namesOfLE hV).formula (small.restrictedInterpretation.translation.formula p))) :
    HEq (large.restrictedInterpretation.translation.formula ((Selected.namesOfLE hU).formula q))
      ((Selected.namesOfLE hV).formula (small.restrictedInterpretation.translation.formula q)) := by
  cases same
  change p = q at equal
  subst q
  exact square

/-- The actual syntax square for nested declaration contexts, on every positive formula in the small selected signature.
This supplies the retained-formula input of the native set and copying model context squares; its support premises
come from the original representative, without a formula square, semantic equivalence, or closed-context premise. -/
theorem nested_formula_square (small : RepresentativeSupported I U V)
    (large : RepresentativeSupported I Ub Vb) (hU : U ≤ Ub) (hV : V ≤ Vb)
    {Γ : List (Selected.SortName U)} (p : Formula (Selected.signature U) Γ) :
    HEq (large.restrictedInterpretation.translation.formula ((Selected.namesOfLE hU).formula p))
      ((Selected.namesOfLE hV).formula (small.restrictedInterpretation.translation.formula p)) := by
  let keep := erasedFormula_supported p
  exact nested_formula_square_of_cast small large hU hV (context_erased Γ _)
    (Selected.selectFormula (erasedFormula p) keep) p (select_erasedFormula p keep)
    (nested_selected_formula_square small large hU hV (erasedFormula p) keep)

/-- API for the actual selected signatures: the ordered translated contexts of the nested square agree position by position. -/
theorem nested_context_square (small : RepresentativeSupported I U V)
    (large : RepresentativeSupported I Ub Vb) (hU : U ≤ Ub) (hV : V ≤ Vb)
    (Γ : List (Selected.SortName U)) :
    (Γ.map (Selected.namesOfLE hU).onSort).map large.restrictedInterpretation.onSort =
      (Γ.map small.restrictedInterpretation.onSort).map (Selected.namesOfLE hV).onSort := by
  rw [List.map_map, List.map_map]
  exact congrArg (fun f => Γ.map f) (funext (small.nested_sort_square large hU hV))

/-- Ordinary-context readout of the nested syntax square, using its constructed ordered-context equality. -/
theorem nested_formula_square_cast (small : RepresentativeSupported I U V)
    (large : RepresentativeSupported I Ub Vb) (hU : U ≤ Ub) (hV : V ≤ Vb)
    {Γ : List (Selected.SortName U)} (p : Formula (Selected.signature U) Γ) :
    (large.restrictedInterpretation.translation.formula ((Selected.namesOfLE hU).formula p)).castContext
        (small.nested_context_square large hU hV Γ) =
      (Selected.namesOfLE hV).formula (small.restrictedInterpretation.translation.formula p) := by
  exact eq_of_heq ((formula_cast_heq _ _).trans (small.nested_formula_square large hU hV p))

end RepresentativeSupported
end SHIGURE.SemanticChanges.SetTheory
