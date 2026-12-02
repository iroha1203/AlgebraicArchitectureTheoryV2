import Formal.SHIGURE.Part3.SemanticChanges.ComparisonPresentation
import Formal.SHIGURE.Part3.SemanticChanges.SelectedDerivationRecords

/-! # Selecting the written representative and its five derivation fields

An interpretation contains proof trees in Type. Each retained field is
obtained by selecting the original term, formula or tree. Transport of the
root sequent identifies its selected syntax with the root required by the
selected translation.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.SelectedInterpretation

open DeclarationContext.Selected

variable {P Q : PrimitivePresentation.{u}} (u : Interpretation P.theory Q.theory)
  (U : DeclarationContext P) (V : DeclarationContext Q) (h : IsTranslationContextPair u U V)

/-- Retype a term without changing its syntax. -/
private def retypeTerm {S : Signature.{u}} {Γ Δ : List S.SortType} {s t : S.SortType}
    (x : Term S Γ s) (e : Γ = Δ) (d : s = t) : Term S Δ t := by
  cases e
  cases d
  exact x

/-- A selected sort retains the original retyping. -/
def onSort (s : (signature U).SortType) : (signature V).SortType :=
  ⟨u.onSort s.val, h.1 s.val s.property⟩

include h in
/-- Mapping the original free context preserves all retained sort declarations. -/
theorem mapped_sorts (Γ : List P.signature.SortType)
    (keep : Declaration.sorts Γ ⊆ U.declarations) :
    Declaration.sorts (Γ.map u.onSort) ⊆ V.declarations := by
  rintro _ ⟨_, ht, rfl⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact h.1 s (keep (Declaration.sort_mem_sorts hs))

/-- Selecting the retyped context keeps the order of its translated variables. -/
theorem mapped_context (Γ : List P.signature.SortType)
    (keep : Declaration.sorts Γ ⊆ U.declarations) :
    context (Γ.map u.onSort) (mapped_sorts u U V h Γ keep) =
      (context Γ keep).map (onSort u U V h) := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih => exact congrArg (List.cons _) (ih _)

include h in
/-- Each retained operation has a supported proof of definedness at its root. -/
private theorem operationRoot (op : Operation (signature U)) :
    Declaration.formulaSupport (u.translation.operation ((names U).operation op)).defined ⊆ V.declarations := by
  cases op with
  | total n => exact derivation_result (u.total n.val) (h.2.1 n.val n.property)
  | partialOp n => exact derivation_result (u.partialDefined n.val) (h.2.2.2.1 n.val n.property).1
  | quantity n => exact derivation_result (u.quantity n.val) (h.2.2.2.2.1 n.val n.property)

include h in
/-- The existential value graph contains every reference of the replacement term. -/
private theorem operationRefs (op : Operation (signature U)) :
    termReferences (u.translation.operation ((names U).operation op)) ⊆ V.declarations :=
  (termReferences_subset_graph _).trans
    (Set.subset_union_right.trans ((Declaration.formulaSupport_ex_body _).trans (operationRoot u U V h op)))

/-- The selected operation replacement uses the retyped retained input profile. -/
theorem operation_context (op : Operation (signature U)) :
    context (((names U).operation op).arity.inputs.map u.onSort)
      ((Declaration.sorts_subset_formulaSupport _).trans (operationRoot u U V h op)) =
      op.arity.inputs.map (onSort u U V h) := by
  cases op with
  | total n => exact mapped_context u U V h _ (DeclarationContext.operationInputs (.total n.val) n.property)
  | partialOp n => exact mapped_context u U V h _ (DeclarationContext.operationInputs (.partialOp n.val) n.property)
  | quantity n => exact mapped_context u U V h _ (DeclarationContext.operationInputs (.quantity n.val) n.property)

/-- The result of a retained operation has its original translated sort. -/
private theorem operationOutputEq (op : Operation (signature U)) :
    (⟨u.onSort ((names U).operation op).arity.output,
      operationRoot u U V h op (Declaration.boundSort_mem_formulaSupport _)⟩ : SortName V) =
      onSort u U V h op.arity.output := by
  cases op <;> rfl

include h in
/-- A selected relation's replacement retains its free sorts as well as its references. -/
theorem relation_root (n : Rel U) :
    Declaration.formulaSupport (u.translation.relation n.val) ⊆ V.declarations :=
  Set.union_subset (mapped_sorts u U V h _ (DeclarationContext.relationInputs n.val n.property))
    (h.2.2.1 n.val n.property)

include h in
/-- A partial domain is the antecedent of its chosen definedness proof. -/
theorem domain_root (n : Partial U) :
    Declaration.formulaSupport (u.translation.partialDomain n.val) ⊆ V.declarations :=
  derivation_input (u.partialDefined n.val) (h.2.2.2.1 n.val n.property).1

/-- Select each replacement term and formula on its actual retained names. -/
def translation : Translation (signature U) (signature V) (onSort u U V h) where
  operation op := retypeTerm
    (selectTerm (U := V) (u.translation.operation ((names U).operation op))
      ((Declaration.sorts_subset_formulaSupport _).trans (operationRoot u U V h op))
      (operationRoot u U V h op (Declaration.boundSort_mem_formulaSupport _))
      (operationRefs u U V h op)) (operation_context u U V h op) (operationOutputEq u U V h op)
  relation n := (selectFormula (u.translation.relation n.val) (relation_root u U V h n)).castContext
    (mapped_context u U V h _ (DeclarationContext.relationInputs n.val n.property))
  partialDomain n := (selectFormula (u.translation.partialDomain n.val) (domain_root u U V h n)).castContext
    (mapped_context u U V h _ (DeclarationContext.operationInputs (.partialOp n.val) n.property))

/-- Selection of a required source Law remembers both its name and its role. -/
def sourceLaw {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
    (n : (theory U).LawName) : P.theory.LawName := ⟨n.val.val, n.property⟩

/-- Retype the root only, preserving the inference tree. -/
def retypeTree {T : Theory.{u}} {Γ Δ : List T.signature.SortType}
    {p q : Formula T.signature Γ} {p' q' : Formula T.signature Δ}
    (d : Derivation T p q) (e : Γ = Δ) (hp : p.castContext e = p') (hq : q.castContext e = q') :
    Derivation T p' q' := by
  subst p'
  subst q'
  exact d.castContext e

/-- Retyping a term transports its definedness formula along the context equality. -/
private theorem retypeTerm_defined {S : Signature.{u}} {Γ Δ : List S.SortType} {s t : S.SortType}
    (x : Term S Γ s) (e : Γ = Δ) (d : s = t) :
    (retypeTerm x e d).defined = x.defined.castContext e := by
  cases e
  cases d
  rfl

/-- The root formula for a selected operation is definedness of the selected replacement. -/
private theorem operationDefined (op : Operation (signature U)) :
    (selectFormula (u.translation.operation ((names U).operation op)).defined (operationRoot u U V h op)).castContext
      (operation_context u U V h op) = ((translation u U V h).operation op).defined := by
  unfold translation
  rw [retypeTerm_defined, selectFormula_defined _ _ _ (operationRefs u U V h op)]

/-- Selection and translation retain the same position in the mapped free context. -/
private theorem mappedVar {Γ : List P.signature.SortType} (keep : Declaration.sorts Γ ⊆ U.declarations)
    {s : P.signature.SortType} (i : Var Γ s) :
    Renaming.castContext (mapped_context u U V h Γ keep)
        (selectVar (mapped_sorts u U V h Γ keep) (i.mapSorts u.onSort)) =
      (selectVar keep i).mapSorts (onSort u U V h) := by
  induction i with
  | @here Γ s =>
    let e := mapped_context u U V h Γ ((DeclarationContext.tailSortsSubset s Γ).trans keep)
    change Renaming.castContext (congrArg (List.cons _) e) Var.here = Var.here
    exact congrFun (congrFun (Renaming.castContext_cons e) _) Var.here
  | @there Γ s t i ih =>
    let e := mapped_context u U V h Γ ((DeclarationContext.tailSortsSubset t Γ).trans keep)
    change Renaming.castContext (congrArg (List.cons _) e) (Var.there _) = Var.there _
    rw [Renaming.castContext_cons e]
    exact congrArg Var.there (ih _)

/-- The square of retained renamings commutes at every mapped input position. -/
private theorem mappedRenaming {Γ Δ : List P.signature.SortType}
    (src : Declaration.sorts Γ ⊆ U.declarations) (dst : Declaration.sorts Δ ⊆ U.declarations)
    (ρ : Renaming Γ Δ) :
    @Renaming.comp (SortName V) _ _ _ (Renaming.castContext (mapped_context u U V h Δ dst))
      (selectRenaming (mapped_sorts u U V h Γ src) (mapped_sorts u U V h Δ dst) (ρ.mapSorts u.onSort)) =
    @Renaming.comp (SortName V) _ _ _ (Renaming.mapSorts (onSort u U V h) (selectRenaming src dst ρ))
      (Renaming.castContext (mapped_context u U V h Γ src)) := by
  let l : Renaming _ _ := @Renaming.comp (SortName V) _ _ _ (Renaming.castContext (mapped_context u U V h Δ dst))
    (selectRenaming (mapped_sorts u U V h Γ src) (mapped_sorts u U V h Δ dst) (ρ.mapSorts u.onSort))
  let r : Renaming _ _ := @Renaming.comp (SortName V) _ _ _ (Renaming.mapSorts (onSort u U V h) (selectRenaming src dst ρ))
    (Renaming.castContext (mapped_context u U V h Γ src))
  change @l = @r
  funext s i
  let free := mapped_sorts u U V h Γ src
  let j := ambientVar free i
  change l i = r i
  rw [← selectVar_ambientVar free i]
  refine Var.forall_mapSorts u.onSort (P := fun {_} x => l (selectVar free x) = r (selectVar free x)) ?_ j
  intro s i
  simp only [l, r, Renaming.comp_apply, renaming_selectVar, Renaming.mapSorts_apply, mappedVar]
  rw [Renaming.mapSorts_apply u.onSort ρ i]
  exact mappedVar u U V h dst (ρ i)

/-- Selecting a renamed replacement formula agrees with renaming the selected replacement. -/
private theorem mappedFormulaRename {Γ Δ : List P.signature.SortType}
    (src : Declaration.sorts Γ ⊆ U.declarations) (dst : Declaration.sorts Δ ⊆ U.declarations)
    (p : Formula Q.signature (Γ.map u.onSort)) (ρ : Renaming Γ Δ)
    (kept : Declaration.formulaSupport p ⊆ V.declarations)
    (renamed : Declaration.formulaSupport (p.rename (ρ.mapSorts u.onSort)) ⊆ V.declarations) :
    (selectFormula (p.rename (ρ.mapSorts u.onSort)) renamed).castContext (mapped_context u U V h Δ dst) =
      ((selectFormula p kept).castContext (mapped_context u U V h Γ src)).rename
        (Renaming.mapSorts (onSort u U V h) (selectRenaming src dst ρ)) := by
  rw [selectFormula_rename p _ kept renamed]
  exact Formula.rename_castContext_comm _ _ _ _ _ (mappedRenaming u U V h src dst ρ)

/-- Selecting a renaming with a specified first argument selects its head and its tail. -/
private theorem selectCons {Γ Δ : List P.signature.SortType} {s : P.signature.SortType}
    (src : Declaration.sorts Γ ⊆ U.declarations) (dst : Declaration.sorts Δ ⊆ U.declarations)
    (y : Var Δ s) (ρ : Renaming Γ Δ) :
    @selectRenaming P U _ _ (Declaration.sorts_cons_subset (DeclarationContext.varKept dst y) src)
        dst (Renaming.cons y ρ) =
      @Renaming.cons (SortName U) _ _ _ (selectVar dst y) (selectRenaming src dst ρ) := by
  funext t i
  cases i <;> rfl

/-- The bodies of two existential formulas at the same bound sort are determined by equality. -/
private theorem body_eq {S : Signature.{u}} {Γ : List S.SortType} {s : S.SortType}
    {p q : Formula S (s :: Γ)} (same : p.ex = q.ex) : p = q := by
  injection same

/-- Selecting a translated operation's value graph retains the same witnesses as the selected term. -/
theorem operation_graph (op : Operation (signature U)) :
    (selectFormula (u.translation.operation ((names U).operation op)).graph
      (existsSupport (operationRoot u U V h op))).castContext
      (show _ = onSort u U V h op.arity.output :: op.arity.inputs.map (onSort u U V h) by
        cases op <;> exact congrArg (List.cons _) (operation_context u U V h _)) =
      ((translation u U V h).operation op).graph := by
  have same := operationDefined u U V h op
  cases op <;> apply body_eq <;>
    simpa only [Term.defined_eq_ex_graph, selectFormula_ex, Formula.castContext_ex] using same

/-- Selecting the application of a relation or domain replacement preserves the translated arguments. -/
private theorem atomicNatural {Γ : List P.signature.SortType} (a : Atomic P.signature Γ)
    (src : Declaration.atomicSupport a ⊆ U.declarations)
    (dst : Declaration.formulaSupport (u.translation.atomic a) ⊆ V.declarations) :
    (selectFormula (u.translation.atomic a) dst).castContext
        (mapped_context u U V h Γ ((Declaration.sorts_subset_atomicSupport a).trans src)) =
      (translation u U V h).atomic (selectAtomic a src) := by
  cases a with
  | eq x y =>
    simp only [Translation.atomic_eq, selectFormula_atom, selectAtomic_eq, Formula.castContext_eq_rename,
      Formula.rename_atom, Atomic.rename_eq]
    let keep := (Declaration.sorts_subset_atomicSupport _).trans src
    exact congrArg Formula.atom (congrArg₂ Atomic.eq (mappedVar u U V h keep x) (mappedVar u U V h keep y))
  | rel r ρ =>
    let retained := src (Declaration.relation_mem_atomicSupport r ρ)
    exact mappedFormulaRename u U V h (DeclarationContext.relationInputs r retained)
      ((Declaration.sorts_subset_atomicSupport _).trans src) _ ρ
      (relation_root u U V h ⟨r, retained⟩) dst
  | domain n ρ =>
    let retained := src (Declaration.domain_mem_atomicSupport n ρ)
    exact mappedFormulaRename u U V h (DeclarationContext.operationInputs (.partialOp n) retained)
      ((Declaration.sorts_subset_atomicSupport _).trans src) _ ρ
      (domain_root u U V h ⟨n, retained⟩) dst
  | graph op ρ y =>
    let retained := src (Declaration.graph_mem_atomicSupport op ρ y)
    let arg := DeclarationContext.operationInputs op retained
    let out := DeclarationContext.operationOutput op retained
    let head := Declaration.sorts_cons_subset out arg
    let term := u.translation.operation op
    have selected : Declaration.formulaSupport term.graph ⊆ V.declarations := by
      cases op with
      | total n => exact existsSupport (operationRoot u U V h (.total ⟨n, retained⟩))
      | partialOp n => exact existsSupport (operationRoot u U V h (.partialOp ⟨n, retained⟩))
      | quantity n => exact existsSupport (operationRoot u U V h (.quantity ⟨n, retained⟩))
    let kept := (Declaration.sorts_subset_atomicSupport _).trans src
    let f := onSort u U V h
    have applyMap (g : P.signature.SortType → Q.signature.SortType)
        (p : Formula Q.signature ((op.arity.output :: op.arity.inputs).map g)) :
        p.rename (Renaming.mapSorts g (Renaming.cons y ρ)) =
          p.rename (Renaming.cons (y.mapSorts g) (ρ.mapSorts g)) :=
      congrArg (fun r : Renaming _ _ => p.rename @r) (Renaming.mapSorts_cons g y ρ)
    have same := applyMap u.onSort term.graph
    have applied : Declaration.formulaSupport (term.graph.rename (Renaming.mapSorts u.onSort (Renaming.cons y ρ))) ⊆
        V.declarations := same.symm ▸ dst
    have step := mappedFormulaRename u U V h head kept term.graph (Renaming.cons y ρ) selected applied
    let move : Renaming _ _ := Renaming.cons ((selectVar kept y).mapSorts f)
      (Renaming.mapSorts f (selectRenaming arg kept ρ))
    have moved : @Renaming.mapSorts _ _ _ _ f (selectRenaming head kept (Renaming.cons y ρ)) = @move :=
      (congrArg (fun r : Renaming _ _ => @Renaming.mapSorts _ _ _ _ f (@r))
        (selectCons U arg kept y ρ)).trans (Renaming.mapSorts_cons f _ _)
    have fixInput (p q : Formula Q.signature (Γ.map u.onSort)) (e : p = q)
        (kp : Declaration.formulaSupport p ⊆ V.declarations) (kq : Declaration.formulaSupport q ⊆ V.declarations) :
        selectFormula p kp = selectFormula q kq := by cases e; rfl
    have first := congrArg (fun p => Formula.castContext (mapped_context u U V h Γ kept) p)
      (fixInput _ _ same.symm dst applied)
    have finalStep := step.trans (congrArg (fun r : Renaming _ _ =>
      ((selectFormula term.graph selected).castContext (mapped_context u U V h _ head)).rename @r) moved)
    cases op with
    | total n =>
      exact first.trans (finalStep.trans (congrArg (Formula.rename (@move)) (operation_graph u U V h (.total ⟨n, retained⟩))))
    | partialOp n =>
      exact first.trans (finalStep.trans (congrArg (Formula.rename (@move)) (operation_graph u U V h (.partialOp ⟨n, retained⟩))))
    | quantity n =>
      exact first.trans (finalStep.trans (congrArg (Formula.rename (@move)) (operation_graph u U V h (.quantity ⟨n, retained⟩))))

/-- Selection commutes with translation throughout a retained positive formula, including under binders. -/
theorem formula_natural {Γ : List P.signature.SortType} (p : Formula P.signature Γ)
    (src : Declaration.formulaSupport p ⊆ U.declarations)
    (dst : Declaration.formulaSupport (u.translation.formula p) ⊆ V.declarations) :
    (selectFormula (u.translation.formula p) dst).castContext
        (mapped_context u U V h Γ ((Declaration.sorts_subset_formulaSupport p).trans src)) =
      (translation u U V h).formula (selectFormula p src) := by
  induction p with
  | atom a => exact atomicNatural u U V h a src dst
  | truth => simp only [Translation.formula_truth, selectFormula_truth, Formula.castContext_truth]
  | falsehood => simp only [Translation.formula_falsehood, selectFormula_falsehood, Formula.castContext_falsehood]
  | conj p q hp hq =>
    simp only [Translation.formula_conj, selectFormula_conj, Formula.castContext_conj]
    rw [hp, hq]
  | disj p q hp hq =>
    simp only [Translation.formula_disj, selectFormula_disj, Formula.castContext_disj]
    rw [hp, hq]
  | ex p ih =>
    simp only [Translation.formula_ex, selectFormula_ex, Formula.castContext_ex]
    exact congrArg Formula.ex (ih (existsSupport src) (existsSupport dst))

/-- The selected interpretation uses the given trees for totality, quantities,
both directions of partial definedness, and each retained required Law. -/
def representative : Interpretation (theory U) (theory V) where
  onSort := onSort u U V h
  translation := translation u U V h
  total n := retypeTree (selectDerivation (U := V) (u.total n.val) (h.2.1 n.val n.property))
    (operation_context u U V h (.total n)) (by rw [selectFormula_truth, Formula.castContext_truth])
    (operationDefined u U V h (.total n))
  quantity n := retypeTree (selectDerivation (U := V) (u.quantity n.val) (h.2.2.2.2.1 n.val n.property))
    (operation_context u U V h (.quantity n)) (by rw [selectFormula_truth, Formula.castContext_truth])
    (operationDefined u U V h (.quantity n))
  partialDefined n := retypeTree
    (selectDerivation (U := V) (u.partialDefined n.val) (h.2.2.2.1 n.val n.property).1)
    (operation_context u U V h (.partialOp n)) rfl (operationDefined u U V h (.partialOp n))
  definedPartial n := retypeTree
    (selectDerivation (U := V) (u.definedPartial n.val) (h.2.2.2.1 n.val n.property).2)
    (operation_context u U V h (.partialOp n)) (operationDefined u U V h (.partialOp n)) rfl
  preserves n := retypeTree (selectDerivation (U := V) (u.preserves (sourceLaw n))
    (h.2.2.2.2.2 (sourceLaw n) n.val.property))
    (mapped_context u U V h _ ((Declaration.sorts_subset_lawBody _).trans
      (Declaration.lawBody_subset_of_mem n.val.property)))
    (formula_natural u U V h _
      (DeclarationContext.lawInputSupport (Declaration.lawBody_subset_of_mem n.val.property))
      (derivation_input _ (h.2.2.2.2.2 (sourceLaw n) n.val.property)))
    (formula_natural u U V h _
      (DeclarationContext.lawConclusionSupport (Declaration.lawBody_subset_of_mem n.val.property))
      (derivation_result _ (h.2.2.2.2.2 (sourceLaw n) n.val.property)))

/-- Record every rule, sequent, premise and required name of a selected
tree back in its ambient vocabulary. -/
def recordSelected {Q : PrimitivePresentation.{u}} (V : DeclarationContext Q)
    {Γ : List (signature V).SortType} {p q : Formula (signature V) Γ}
    (d : Derivation (theory V) p q) : RecordedDerivation Q.signature Q.laws.LawName :=
  Derivation.record (T := theory V) (names V) (fun n => n.val.val) d

/-- The ambient record under original names. -/
def recordAmbient {Q : PrimitivePresentation.{u}} {Γ : List Q.signature.SortType}
    {p q : Formula Q.signature Γ} (d : Derivation Q.theory p q) : RecordedDerivation Q.signature Q.laws.LawName :=
  Derivation.record (T := Q.theory) (SignatureNames.identity Q.signature) Subtype.val d

/-- Transporting the root sequent erases to the same recorded proof tree. -/
private theorem record_root_transport {T : Theory.{u}} {S : Signature.{u}} {I : Type u}
    (embed : SignatureNames T.signature S) (label : T.LawName → I)
    {Γ Δ : List T.signature.SortType} {p q : Formula T.signature Γ} {p' q' : Formula T.signature Δ}
    (d : Derivation T p q) (e : Γ = Δ) (hp : p.castContext e = p') (hq : q.castContext e = q') :
    Derivation.record embed label (retypeTree d e hp hq) = Derivation.record embed label d := by
  cases e
  cases hp
  cases hq
  rfl

/-- Selecting a supported tree and retyping its root recovers the original
record, including all named Law leaves and the order of premises. -/
theorem record_retypeTree {Q : PrimitivePresentation.{u}} (V : DeclarationContext Q)
    {Γ : List Q.signature.SortType} {p q : Formula Q.signature Γ}
    (d : Derivation Q.theory p q) (kept : Declaration.derivation d ⊆ V.declarations)
    {Δ : List (signature V).SortType} {p' q' : Formula (signature V) Δ}
    (e : context Γ ((Declaration.sorts_subset_formulaSupport p).trans (derivation_input d kept)) = Δ)
    (hp : (selectFormula p (derivation_input d kept)).castContext e = p')
    (hq : (selectFormula q (derivation_result d kept)).castContext e = q') :
    recordSelected V (retypeTree (selectDerivation d kept) e hp hq) = recordAmbient (Q := Q) d := by
  unfold recordSelected recordAmbient
  rw [record_root_transport]
  exact record_selectDerivation V d kept

end SHIGURE.SemanticChanges.SelectedInterpretation
end
