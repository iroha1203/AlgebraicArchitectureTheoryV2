import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeFormulaNaturality

/-! # Terms of a restricted original representative

Strict argument binding is retained syntactically, including every argument's
references, before the general translation comparison is formed.
-/

universe u

namespace SHIGURE.SemanticChanges.SetTheory
open DeclarationContext

variable {P Q : PrimitivePresentation.{u}}
  {I : Interpretation P.theory Q.theory}
  {U : DeclarationContext P} {V : DeclarationContext Q}

/-- Every actual strict argument occurs in the original binding tree. -/
private theorem argument_references {Γ Λ : List P.signature.SortType} {s}
    (args : ∀ {t}, Var Λ t → Term P.signature Γ t) (body : Term P.signature (Λ ++ Γ) s)
    {t} (i : Var Λ t) :
    Selected.termReferences (args i) ⊆ Selected.termReferences (Term.letArguments args body) := by
  induction Λ generalizing Γ with
  | nil => exact nomatch i
  | cons a Λ ih =>
    rw [Term.letArguments_cons, Selected.termReferences_letBind]
    cases i with
    | here => exact Set.subset_union_left.trans Set.subset_union_right
    | there i =>
      have tail := ih (fun j => (args (.there j)).rename (fun k => .there k))
        (body.rename (Renaming.moveHead Λ)) i
      rw [Selected.termReferences_rename] at tail
      exact tail.trans (Set.subset_union_right.trans Set.subset_union_right)

/-- The strict block retains the primitive references of its original body. -/
private theorem body_references {Γ Λ : List P.signature.SortType} {s}
    (args : ∀ {t}, Var Λ t → Term P.signature Γ t) (body : Term P.signature (Λ ++ Γ) s) :
    Selected.termReferences body ⊆ Selected.termReferences (Term.letArguments args body) := by
  induction Λ generalizing Γ with
  | nil => exact Set.Subset.rfl
  | cons a Λ ih =>
    rw [Term.letArguments_cons, Selected.termReferences_letBind]
    have tail := ih (fun j => (args (.there j)).rename (fun k => .there k))
      (body.rename (Renaming.moveHead Λ))
    rw [Selected.termReferences_rename] at tail
    exact tail.trans (Set.subset_union_right.trans Set.subset_union_right)

/-- Retaining both input blocks retains their concatenation. -/
private theorem appendSupport {Γ Δ : List P.signature.SortType}
    (hΓ : Declaration.sorts Γ ⊆ U.declarations) (hΔ : Declaration.sorts Δ ⊆ U.declarations) :
    Declaration.sorts (Γ ++ Δ) ⊆ U.declarations := by
  rintro _ ⟨s, hs, rfl⟩
  exact (List.mem_append.mp hs).elim
    (fun left => hΓ ⟨s, left, rfl⟩) (fun right => hΔ ⟨s, right, rfl⟩)

/-- Selected concatenation has the original block order. -/
private theorem context_append {Γ Δ : List P.signature.SortType}
    (hΓ : Declaration.sorts Γ ⊆ U.declarations) (hΔ : Declaration.sorts Δ ⊆ U.declarations) :
    Selected.context (Γ ++ Δ) (appendSupport hΓ hΔ) =
      Selected.context Γ hΓ ++ Selected.context Δ hΔ := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih => exact congrArg (List.cons _) (ih ((tailSortsSubset s Γ).trans hΓ))

/-- Selection preserves the number of variable positions. -/
private theorem context_length {Γ : List P.signature.SortType}
    (hΓ : Declaration.sorts Γ ⊆ U.declarations) : (Selected.context Γ hΓ).length = Γ.length := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih => exact congrArg Nat.succ (ih ((tailSortsSubset s Γ).trans hΓ))

/-- A context equality leaves a variable's numerical position unchanged. -/
private theorem position_cast {S : Type u} {Γ Δ : List S} {s : S} (same : Γ = Δ) (i : Var Γ s) :
    (cast (congrArg (fun ctx => Var ctx s) same) i).position = i.position := by
  cases same
  rfl

/-- Selection leaves a variable's numerical position unchanged. -/
private theorem position_selectVar {Γ : List P.signature.SortType}
    (kept : Declaration.sorts Γ ⊆ U.declarations) {s} (i : Var Γ s) :
    (Selected.selectVar kept i).position = i.position := by
  induction i with
  | here => rfl
  | there i ih => exact congrArg Nat.succ (ih _)

/-- Reading a selected position leaves its numerical position unchanged. -/
private theorem position_ambientVar {Γ : List P.signature.SortType}
    (kept : Declaration.sorts Γ ⊆ U.declarations) {s : Selected.SortName U}
    (i : Var (Selected.context Γ kept) s) : (Selected.ambientVar kept i).position = i.position := by
  induction Γ with
  | nil => exact nomatch i
  | cons a Γ ih =>
    cases i with
    | here => rfl
    | there i => exact congrArg Nat.succ (ih _ i)

/-- The numerical position determines a variable of a fixed sort in a fixed context. -/
private theorem var_eq_of_position {S : Type u} {Γ : List S} {s : S} {i j : Var Γ s}
    (same : i.position = j.position) : i = j := by
  have paired : (⟨s, i⟩ : Σ s, Var Γ s) = ⟨s, j⟩ := Var.position_injective Γ same
  exact eq_of_heq (Sigma.mk.inj paired).2

/-- Appending a free context preserves a leading variable's position. -/
private theorem position_inLeft {S : Type u} {Γ : List S} {s : S} (i : Var Γ s) (Δ : List S) :
    (i.inLeft Δ).position = i.position := by
  induction i with
  | here => rfl
  | there i ih => exact congrArg Nat.succ ih

/-- The position transformation for inserting a variable after a fixed prefix. -/
private def insertedPosition : Nat → Nat → Nat
  | 0, n => n + 1
  | _ + 1, 0 => 0
  | k + 1, n + 1 => (insertedPosition k n) + 1

/-- Insertion transforms numerical positions independently of their sort names. -/
private theorem position_insertAfter {S : Type u} {Γ : List S} {s t : S}
    (Λ : List S) (i : Var (Λ ++ Γ) t) :
    (Renaming.insertAfter (s := s) Λ i).position = insertedPosition Λ.length i.position := by
  induction Λ with
  | nil => rfl
  | cons a Λ ih =>
    cases i with
    | here => rfl
    | there i => exact congrArg Nat.succ (ih i)

/-- Moving the head transforms positions independently of sort names. -/
private theorem position_moveHead {S : Type u} {Γ : List S} {s t : S}
    (Λ : List S) (i : Var (s :: (Λ ++ Γ)) t) :
    (Renaming.moveHead Λ i).position =
      match i.position with | 0 => Λ.length | n + 1 => insertedPosition Λ.length n := by
  cases i with
  | here =>
    change (Var.shift Λ (Var.here : Var (s :: Γ) s)).position = Λ.length
    induction Λ with
    | nil => rfl
    | cons a Λ ih => exact congrArg Nat.succ ih
  | there i => exact position_insertAfter Λ i

/-- Selected inclusion of the argument block preserves its original variable positions. -/
private theorem selectRenaming_inLeft {Γ Δ : List P.signature.SortType}
    (hΓ : Declaration.sorts Γ ⊆ U.declarations) (hΔ : Declaration.sorts Δ ⊆ U.declarations) :
    @cast _ _ (congrArg₂ Renaming rfl (context_append hΓ hΔ))
      (@Selected.selectRenaming _ _ _ _ hΓ (appendSupport hΓ hΔ) (Var.inLeft Δ)) =
        (fun {_} (i : Var (Selected.context Γ hΓ) _) => i.inLeft (Selected.context Δ hΔ)) := by
  funext s i
  apply var_eq_of_position
  have applied := Renaming.cast_context_apply rfl (context_append hΓ hΔ)
    (@Selected.selectRenaming _ _ _ _ hΓ (appendSupport hΓ hΔ) (Var.inLeft Δ)) i
  have outer := position_cast (context_append hΓ hΔ)
    (Selected.selectRenaming hΓ (appendSupport hΓ hΔ) (Var.inLeft Δ) i)
  have consumed := (congrArg Var.position applied).trans outer
  simp only [Selected.selectRenaming_apply, position_selectVar, position_inLeft,
    position_ambientVar] at consumed
  exact consumed.trans (position_inLeft i (Selected.context Δ hΔ)).symm

/-- Moving a retained head past a retained prefix is the original positional permutation. -/
private theorem selectRenaming_moveHead {Γ Λ : List P.signature.SortType} {a : P.signature.SortType}
    (hΓ : Declaration.sorts Γ ⊆ U.declarations) (hΛ : Declaration.sorts Λ ⊆ U.declarations)
    (ha : Declaration.sort a ∈ U.declarations) :
    @cast _ _ (congrArg₂ Renaming (context_append (Declaration.sorts_cons_subset ha hΛ) hΓ)
      (context_append hΛ (Declaration.sorts_cons_subset ha hΓ)))
      (@Selected.selectRenaming _ _ _ _ (appendSupport (Declaration.sorts_cons_subset ha hΛ) hΓ)
        (appendSupport hΛ (Declaration.sorts_cons_subset ha hΓ)) (Renaming.moveHead Λ)) =
      @Renaming.moveHead (Selected.SortName U) (Selected.context Γ hΓ) ⟨a, ha⟩
        (Selected.context Λ hΛ) := by
  funext s i
  apply var_eq_of_position
  have applied := Renaming.cast_context_apply
    (context_append (Declaration.sorts_cons_subset ha hΛ) hΓ)
    (context_append hΛ (Declaration.sorts_cons_subset ha hΓ))
    (@Selected.selectRenaming _ _ _ _ (appendSupport (Declaration.sorts_cons_subset ha hΛ) hΓ)
      (appendSupport hΛ (Declaration.sorts_cons_subset ha hΓ)) (Renaming.moveHead Λ)) i
  let source := context_append (Declaration.sorts_cons_subset ha hΛ) hΓ
  let target := context_append hΛ (Declaration.sorts_cons_subset ha hΓ)
  have outer := position_cast target
    (Selected.selectRenaming (appendSupport (Declaration.sorts_cons_subset ha hΛ) hΓ)
      (appendSupport hΛ (Declaration.sorts_cons_subset ha hΓ)) (Renaming.moveHead Λ)
      (cast (congrArg (fun ctx => Var ctx s) source.symm) i))
  have consumed := (congrArg Var.position applied).trans outer
  simp only [Selected.selectRenaming_apply, position_selectVar, position_moveHead,
    position_ambientVar] at consumed
  have inner := position_cast source.symm i
  rw [inner] at consumed
  exact consumed.trans (by simp only [position_moveHead, context_length])

/-- Selecting the complete original strict block selects every argument and the original body. -/
private theorem selectTerm_letArguments {Γ Λ : List P.signature.SortType} {s}
    (args : ∀ {t}, Var Λ t → Term P.signature Γ t) (body : Term P.signature (Λ ++ Γ) s)
    (hΓ : Declaration.sorts Γ ⊆ U.declarations) (hΛ : Declaration.sorts Λ ⊆ U.declarations)
    (hs : Declaration.sort s ∈ U.declarations)
    (hArgs : ∀ {t} (i : Var Λ t), Selected.termReferences (args i) ⊆ U.declarations)
    (hBody : Selected.termReferences body ⊆ U.declarations)
    (hAll : Selected.termReferences (Term.letArguments args body) ⊆ U.declarations) :
    Selected.selectTerm (Term.letArguments args body) hΓ hs hAll =
      Term.letArguments
        (fun {t : Selected.SortName U} (i : Var (Selected.context Λ hΛ) t) =>
          Selected.selectTerm (args (Selected.ambientVar hΛ i)) hΓ t.property (hArgs _))
        ((Selected.selectTerm body (appendSupport hΛ hΓ) hs hBody).castContext
          (context_append hΛ hΓ)) := by
  induction Λ generalizing Γ with
  | nil => rfl
  | cons a Λ ih =>
    let ha := hΛ (Declaration.sort_mem_sorts List.mem_cons_self)
    let hTail := (tailSortsSubset a Λ).trans hΛ
    let hΓ' := Declaration.sorts_cons_subset ha hΓ
    let args' := fun {t} (i : Var Λ t) => (args (.there i)).rename (fun j => Var.there (t := a) j)
    let body' := body.rename (Renaming.moveHead Λ)
    have keptTail : Selected.termReferences (Term.letArguments args' body') ⊆ U.declarations := by
      intro d hd
      apply hAll
      rw [Term.letArguments_cons, Selected.termReferences_letBind]
      exact Or.inr (Or.inr hd)
    have keptArgs : ∀ {t} (i : Var Λ t), Selected.termReferences (args' i) ⊆ U.declarations := by
      intro t i
      simpa only [args', Selected.termReferences_rename] using hArgs (.there i)
    have keptBody : Selected.termReferences body' ⊆ U.declarations := by
      simpa only [body', Selected.termReferences_rename] using hBody
    have tail := ih args' body' hΓ' hTail keptArgs keptBody keptTail
    let oldBody := (Selected.selectTerm body (appendSupport hΛ hΓ) hs hBody).castContext
      (context_append hΛ hΓ)
    have movedBody := Selected.selectTerm_rename body (Renaming.moveHead Λ)
      (appendSupport hΛ hΓ) (appendSupport hTail hΓ') hs hBody keptBody
    have carried := congrArg (fun (t : Term (Selected.signature U)
      (Selected.context (Λ ++ a :: Γ) (appendSupport hTail hΓ')) ⟨s, hs⟩) =>
        t.castContext (context_append hTail hΓ')) movedBody
    have crossing := Term.rename_cast_context (context_append hΛ hΓ) (context_append hTail hΓ')
      (@Selected.selectRenaming _ _ _ _ (appendSupport hΛ hΓ) (appendSupport hTail hΓ')
        (Renaming.moveHead Λ)) (Selected.selectTerm body (appendSupport hΛ hΓ) hs hBody)
    have permutation := selectRenaming_moveHead hΓ hTail ha
    have bodySame := (carried.trans crossing).trans (congrArg
      (fun (r : Renaming (⟨a, ha⟩ :: (Selected.context Λ hTail ++ Selected.context Γ hΓ))
        (Selected.context Λ hTail ++ ⟨a, ha⟩ :: Selected.context Γ hΓ)) => oldBody.rename @r) permutation)
    let selectedArgs' : ∀ {t : Selected.SortName U}, Var (Selected.context Λ hTail) t →
        Term (Selected.signature U) (Selected.context (a :: Γ) hΓ') t :=
      fun {t} i => Selected.selectTerm (args' (Selected.ambientVar hTail i)) hΓ' t.property (keptArgs _)
    let shiftedArgs := fun {t} (i : Var (Selected.context Λ hTail) t) =>
      (Selected.selectTerm (args (.there (Selected.ambientVar hTail i))) hΓ t.property (hArgs _)).rename
        (fun j => .there (t := (⟨a, ha⟩ : Selected.SortName U)) j)
    have argsSame : @selectedArgs' = @shiftedArgs := by
      funext t i
      have moved := Selected.selectTerm_rename (args (.there (Selected.ambientVar hTail i)))
        (fun j => .there j) hΓ hΓ' t.property (hArgs _) (keptArgs _)
      exact moved.trans (congrArg (fun (r : Renaming (Selected.context Γ hΓ)
        (⟨a, ha⟩ :: Selected.context Γ hΓ)) =>
          (Selected.selectTerm (args (.there (Selected.ambientVar hTail i))) hΓ t.property (hArgs _)).rename @r)
            (Selected.selectRenaming_there ha hΓ))
    change _ = Term.letArguments (sig := Selected.signature U)
      (Γ := Selected.context (a :: Γ) hΓ') (Λ := Selected.context Λ hTail) @selectedArgs' _ at tail
    rw [argsSame] at tail
    have changedBody := congrArg
      (fun (b : Term (Selected.signature U)
        (Selected.context Λ hTail ++ Selected.context (a :: Γ) hΓ') ⟨s, hs⟩) =>
          Term.letArguments (sig := Selected.signature U)
            (Γ := Selected.context (a :: Γ) hΓ') (Λ := Selected.context Λ hTail) @shiftedArgs b) bodySame
    have completeTail := tail.trans changedBody
    simpa only [Term.letArguments_cons, Selected.selectTerm_letBind] using
      congrArg (Term.letBind (Selected.selectTerm (args .here) hΓ ha (hArgs .here))) completeTail

/-- Selection of strict application retains its argument bindings and replacement body. -/
private theorem selectTerm_applyStrict {Γ Λ : List P.signature.SortType} {s}
    (body : Term P.signature Λ s) (args : ∀ {t}, Var Λ t → Term P.signature Γ t)
    (hΓ : Declaration.sorts Γ ⊆ U.declarations) (hΛ : Declaration.sorts Λ ⊆ U.declarations)
    (hs : Declaration.sort s ∈ U.declarations)
    (hArgs : ∀ {t} (i : Var Λ t), Selected.termReferences (args i) ⊆ U.declarations)
    (hBody : Selected.termReferences body ⊆ U.declarations)
    (hAll : Selected.termReferences (body.applyStrict args) ⊆ U.declarations) :
    Selected.selectTerm (body.applyStrict args) hΓ hs hAll =
      (Selected.selectTerm body hΛ hs hBody).applyStrict
        (fun {t : Selected.SortName U} (i : Var (Selected.context Λ hΛ) t) =>
          Selected.selectTerm (args (Selected.ambientVar hΛ i)) hΓ t.property (hArgs _)) := by
  have kept : Selected.termReferences (body.rename (Var.inLeft Γ)) ⊆ U.declarations := by
    simpa only [Selected.termReferences_rename] using hBody
  have selected := selectTerm_letArguments args (body.rename (Var.inLeft Γ)) hΓ hΛ hs hArgs kept hAll
  have renamed := Selected.selectTerm_rename body (Var.inLeft Γ) hΛ (appendSupport hΛ hΓ) hs hBody kept
  have moved := congrArg (fun (t : Term (Selected.signature U)
    (Selected.context (Λ ++ Γ) (appendSupport hΛ hΓ)) ⟨s, hs⟩) =>
      t.castContext (context_append hΛ hΓ)) renamed
  have crossing := Term.rename_cast_context rfl (context_append hΛ hΓ)
    (@Selected.selectRenaming _ _ _ _ hΛ (appendSupport hΛ hΓ) (Var.inLeft Γ))
    (Selected.selectTerm body hΛ hs hBody)
  have inside := (moved.trans crossing).trans (congrArg (fun (r : Renaming (Selected.context Λ hΛ)
      (Selected.context Λ hΛ ++ Selected.context Γ hΓ)) =>
        (Selected.selectTerm body hΛ hs hBody).rename @r) (selectRenaming_inLeft hΛ hΓ))
  exact selected.trans (congrArg (fun t => Term.letArguments
    (fun {s : Selected.SortName U} (i : Var (Selected.context Λ hΛ) s) =>
      Selected.selectTerm (args (Selected.ambientVar hΛ i)) hΓ s.property (hArgs _)) t) inside)

/-- Retyping strict application retypes the body and every argument at the same positions. -/
private theorem cast_applyStrict {sig : Signature.{u}} {Γ Γ' Λ Λ' : List sig.SortType} {s}
    (source : Λ = Λ') (target : Γ = Γ') (body : Term sig Λ s)
    (args : ∀ {t}, Var Λ t → Term sig Γ t) :
    (body.applyStrict args).castContext target = (body.castContext source).applyStrict
      (fun {t} i => (args (cast (congrArg (fun ctx => Var ctx t) source.symm) i)).castContext target) := by
  cases source
  cases target
  rfl

/-- Mapped positions determine every dependent argument tuple after context transport. -/
private theorem mappedArgs_ext {S T : Type u} (f : S → T) {Γ : List S} {Γ' : List T}
    {D : T → Type u} (same : Γ.map f = Γ')
    (left right : ∀ {t}, Var Γ' t → D t)
    (agree : ∀ {s} (i : Var Γ s),
      left (cast (congrArg (fun ctx => Var ctx (f s)) same) (i.mapSorts f)) =
        right (cast (congrArg (fun ctx => Var ctx (f s)) same) (i.mapSorts f))) :
    @left = @right := by
  cases same
  funext s i
  exact @Var.forall_mapSorts S T Γ f
    (fun {t} (j : Var (Γ.map f) t) => left j = right j) @agree s i

/-- A variable term is retyped by retyping its original position. -/
private theorem cast_var {sig : Signature.{u}} {Γ Δ : List sig.SortType} {s}
    (same : Γ = Δ) (i : Var Γ s) :
    (Term.var (sig := sig) i).castContext same =
      .var (cast (congrArg (fun ctx => Var ctx s) same) i) := by
  cases same
  rfl

/-- Retyping strict binding retypes its initializer and body. -/
private theorem cast_letBind {sig : Signature.{u}} {Γ Δ : List sig.SortType} {a s}
    (same : Γ = Δ) (init : Term sig Γ a) (body : Term sig (a :: Γ) s) :
    (init.letBind body).castContext same =
      (init.castContext same).letBind (body.castContext (congrArg (List.cons a) same)) := by
  cases same
  rfl

namespace RepresentativeSupported

/-- Selection commutes with the original term translation, including all strict argument bindings. -/
theorem translation_selectTerm (h : RepresentativeSupported I U V)
    {Γ : List P.signature.SortType} {s : P.signature.SortType} (t : Term P.signature Γ s)
    (hΓ : Declaration.sorts Γ ⊆ U.declarations) (hs : Declaration.sort s ∈ U.declarations)
    (ht : Selected.termReferences t ⊆ U.declarations)
    (htr : Selected.termReferences (I.translation.term t) ⊆ V.declarations) :
    (h.translation.term (Selected.selectTerm t hΓ hs ht)).castContext (h.context_map Γ hΓ) =
      Selected.selectTerm (I.translation.term t) (h.mapSortsSupported hΓ) (h.sorts s hs) htr := by
  induction t with
  | var i =>
    simp only [Selected.selectTerm_var, Translation.term_var, cast_var]
    exact congrArg (Term.var (sig := Selected.signature V)) (h.mapSorts_selectVar hΓ i)
  | @app Γ op args ih =>
    have refs := (Selected.termReferences_app op args).ge.trans ht
    let keepOp := refs (Or.inl (Set.mem_singleton (Declaration.ofOperation op)))
    let hInputs := operationInputs op keepOp
    have hArgs : ∀ {t} (i : Var op.arity.inputs t), Selected.termReferences (args i) ⊆ U.declarations :=
      fun i _ hd => refs (Or.inr ⟨_, i, hd⟩)
    let targetArgs : ∀ {t}, Var (op.arity.inputs.map I.onSort) t → Term Q.signature (Γ.map I.onSort) t :=
      Var.reindex I.onSort (fun i => I.translation.term (args i))
    have targetRefs : ∀ {t} (i : Var (op.arity.inputs.map I.onSort) t),
        Selected.termReferences (targetArgs i) ⊆ V.declarations :=
      fun i => (argument_references targetArgs ((I.translation.operation op).rename (Var.inLeft _)) i).trans htr
    let smallArgs : ∀ {t}, Var ((Selected.context op.arity.inputs hInputs).map h.onSort) t →
        Term (Selected.signature V) ((Selected.context Γ hΓ).map h.onSort) t :=
      Var.reindex h.onSort (fun {t} i => h.translation.term
        (Selected.selectTerm (args (Selected.ambientVar hInputs i)) hΓ t.property (hArgs _)))
    let selectedArgs : ∀ {t}, Var (Selected.context (op.arity.inputs.map I.onSort)
        (h.mapSortsSupported hInputs)) t →
        Term (Selected.signature V) (Selected.context (Γ.map I.onSort) (h.mapSortsSupported hΓ)) t :=
      fun {t} i => Selected.selectTerm (targetArgs (Selected.ambientVar (h.mapSortsSupported hInputs) i))
        (h.mapSortsSupported hΓ) t.property (targetRefs _)
    let carriedArgs : ∀ {t}, Var (Selected.context (op.arity.inputs.map I.onSort)
        (h.mapSortsSupported hInputs)) t →
        Term (Selected.signature V) (Selected.context (Γ.map I.onSort) (h.mapSortsSupported hΓ)) t :=
      fun {t} i => (smallArgs (cast (congrArg (fun ctx => Var ctx t)
        (h.context_map op.arity.inputs hInputs).symm) i)).castContext (h.context_map Γ hΓ)
    have argsSame : @carriedArgs = @selectedArgs := by
      refine mappedArgs_ext h.onSort (h.context_map op.arity.inputs hInputs) @carriedArgs @selectedArgs ?_
      intro t i
      have position := h.mapSorts_selectVar hInputs (Selected.ambientVar hInputs i)
      simp only [Selected.selectVar_ambientVar] at position
      simp only [carriedArgs, cast_cast, cast_eq, smallArgs, Var.reindex_mapSorts]
      rw [position]
      simp only [selectedArgs, Selected.ambientVar_selectVar, targetArgs, Var.reindex_mapSorts]
      have kept : Selected.termReferences (I.translation.term (args (Selected.ambientVar hInputs i))) ⊆
          V.declarations := by
        simpa only [targetArgs, Var.reindex_mapSorts] using
          targetRefs ((Selected.ambientVar hInputs i).mapSorts I.onSort)
      exact ih (Selected.ambientVar hInputs i) hΓ t.property (hArgs _) kept
    have moved := cast_applyStrict (h.context_map op.arity.inputs hInputs) (h.context_map Γ hΓ)
      (h.operation op keepOp) smallArgs
    change _ = ((h.operation op keepOp).castContext (h.context_map _ _)).applyStrict carriedArgs at moved
    rw [h.operation_recover, argsSame] at moved
    have selected := selectTerm_applyStrict (I.translation.operation op) targetArgs
      (h.mapSortsSupported hΓ) (h.mapSortsSupported hInputs) (h.sorts op.arity.output hs)
      targetRefs (h.operationReferences op keepOp) htr
    have natural := moved.trans selected.symm
    cases op <;>
      simpa only [Selected.selectTerm_app, Selected.operation_total, Selected.operation_partialOp,
        Selected.operation_quantity, Term.reindexedApp_rfl, Translation.term_app,
        translation_total, translation_partial, translation_quantity] using natural
  | @letBind Γ a s init body hi hb =>
    have refs := (Selected.termReferences_letBind init body).ge.trans ht
    let ha := refs (Or.inl (Set.mem_singleton (Declaration.sort a)))
    have translated := (Selected.termReferences_letBind (I.translation.term init)
      (I.translation.term body)).ge.trans htr
    simp only [Selected.selectTerm_letBind, Translation.term_letBind, cast_letBind]
    exact congrArg₂ (Term.letBind (sig := Selected.signature V))
      (hi hΓ ha (fun _ hd => refs (Or.inr (Or.inl hd)))
        (fun _ hd => translated (Or.inr (Or.inl hd))))
      (hb (Declaration.sorts_cons_subset ha hΓ) hs (fun _ hd => refs (Or.inr (Or.inr hd)))
        (fun _ hd => translated (Or.inr (Or.inr hd))))

end RepresentativeSupported
end SHIGURE.SemanticChanges.SetTheory
