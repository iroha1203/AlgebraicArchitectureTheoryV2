import Formal.SHIGURE.Part1.ContextSelectedTerms
import Formal.SHIGURE.Part1.CompositionComparison

/-!
# Reading selected syntax in the ambient names

The inclusion of a declaration context erases the support proof on each
retained name. Reading terms, formulas and Laws along this inclusion
recovers their original written syntax, including every variable position.
-/

universe u

namespace SHIGURE.DeclarationContext.Selected

variable {P : PrimitivePresentation.{u}} {V : DeclarationContext P}

/-- Erasing the support annotation of a selected position recovers the ambient variable. -/
theorem names_selectVar {Γ : List P.signature.SortType} {s : P.signature.SortType}
    (keep : Declaration.sorts Γ ⊆ V.declarations) (i : Var Γ s) :
    Renaming.castContext (map_context Γ keep) ((selectVar keep i).mapSorts (names V).onSort) = i := by
  induction i with
  | @here Γ s =>
    have shape := map_context Γ ((tailSortsSubset s Γ).trans keep)
    change Renaming.castContext (congrArg (List.cons s) shape) Var.here = Var.here
    exact congrFun (congrFun (Renaming.castContext_cons shape) _) Var.here
  | @there Γ s t i ih =>
    have shape := map_context Γ ((tailSortsSubset t Γ).trans keep)
    change Renaming.castContext (congrArg (List.cons t) shape)
      (Var.there ((selectVar _ i).mapSorts (names V).onSort)) = _
    rw [Renaming.castContext_cons shape]
    exact congrArg Var.there (ih _)

/-- Undo the context transport on an erased argument variable. -/
private theorem castBackPosition {K : Type u} {Γ Δ : List K} {s : K} (h : Γ = Δ)
    (i : Var Γ s) (j : Var Δ s) (forward : Renaming.castContext h i = j) :
    Renaming.castContext h.symm j = i := by
  cases h
  exact forward.symm

/-- The renamed argument family reads the selected variable of the original position. -/
private theorem namedArgument {Λ : List P.signature.SortType} {s : P.signature.SortType}
    (kept : Declaration.sorts Λ ⊆ V.declarations) {X : P.signature.SortType → Type u}
    (xs : ∀ {t : SortName V}, Var (context Λ kept) t → X t.val) (i : Var Λ s) :
    Var.reindex (names V).onSort (C := X) xs (Renaming.castContext (map_context Λ kept).symm i) =
      xs (selectVar kept i) := by
  rw [castBackPosition _ _ _ (names_selectVar kept i), Var.reindex_mapSorts]

/-- Changing the free context of an application transports each argument term. -/
private theorem castApp {S : Signature.{u}} {Γ Δ : List S.SortType} (h : Γ = Δ)
    (op : Operation S) (args : ∀ {s}, Var op.arity.inputs s → Term S Γ s) :
    (Term.app op args).castContext h = .app op (fun i => (args i).castContext h) := by
  cases h
  rfl

/-- Changing the free context of a binding extends the same transport under the binder. -/
private theorem castLet {S : Signature.{u}} {Γ Δ : List S.SortType} {a s : S.SortType} (h : Γ = Δ)
    (x : Term S Γ a) (b : Term S (a :: Γ) s) :
    (Term.letBind x b).castContext h = .letBind (x.castContext h)
      (b.castContext (congrArg (List.cons a) h)) := by
  cases h
  rfl

/-- Transport of a variable term acts only on its position. -/
private theorem castVar {S : Signature.{u}} {Γ Δ : List S.SortType} {s : S.SortType}
    (h : Γ = Δ) (i : Var Γ s) :
    (Term.var (sig := S) i).castContext h = .var (Renaming.castContext h i) := by
  cases h
  rfl

/-- Naming an application selects each embedded subterm by its original argument position. -/
private theorem namedSelectedApp {Γ : List P.signature.SortType} (hΓ : Declaration.sorts Γ ⊆ V.declarations)
    (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ V.declarations)
    (xs : ∀ {s : SortName V}, Var (context op.arity.inputs (operationInputs op kept)) s →
      Term (signature V) (context Γ hΓ) s) :
    ((names V).term (Term.reindexedApp (operation op kept) (operation_arity op kept) xs)).castContext
        (map_context Γ hΓ) = Term.app op (fun i => ((names V).term
          (xs (selectVar (operationInputs op kept) i))).castContext (map_context Γ hΓ)) := by
  let k := operationInputs op kept
  let read : ∀ {s : SortName V}, Var (context op.arity.inputs k) s →
      Term P.signature ((context Γ hΓ).map Subtype.val) s.val := fun i => (names V).term (xs i)
  let args : ∀ {s}, Var op.arity.inputs s → Term P.signature ((context Γ hΓ).map Subtype.val) s :=
    fun i => Var.reindex (names V).onSort read (Renaming.castContext (map_context _ k).symm i)
  have named : (names V).term (Term.reindexedApp (operation op kept) (operation_arity op kept) xs) =
      Term.app op args := by cases op <;> rfl
  rw [named, castApp]
  apply congrArg (fun (a : ∀ {s}, Var op.arity.inputs s → Term P.signature Γ s) => Term.app op a)
  funext s i
  exact congrArg (Term.castContext (map_context Γ hΓ)) (namedArgument k read i)

/-- Re-embedding a supported term recovers its variables, primitive applications and strict lets. -/
theorem names_selectTerm {Γ : List P.signature.SortType} {s : P.signature.SortType}
    (t : Term P.signature Γ s) (hΓ : Declaration.sorts Γ ⊆ V.declarations)
    (hs : Declaration.sort s ∈ V.declarations) (ht : termReferences t ⊆ V.declarations) :
    ((names V).term (selectTerm t hΓ hs ht)).castContext (map_context Γ hΓ) = t := by
  induction t with
  | var i => exact (castVar _ _).trans (congrArg Term.var (names_selectVar hΓ i))
  | app op args ih =>
    have support := (termReferences_app op args).ge.trans ht
    let k := support (Or.inl (Set.mem_singleton (Declaration.ofOperation op)))
    let input := operationInputs op k
    let xs : ∀ {s : SortName V}, Var (context op.arity.inputs input) s → Term (signature V) (context _ hΓ) s :=
      fun {s} j => selectTerm (args (ambientVar input j)) hΓ s.property
        (fun _ hd => support (Or.inr ⟨_, ambientVar input j, hd⟩))
    refine (namedSelectedApp hΓ op k xs).trans ?_
    apply congrArg (fun (terms : ∀ {s}, Var op.arity.inputs s → Term P.signature _ s) => Term.app op terms)
    funext s i
    dsimp only [xs]
    let j := ambientVar input (selectVar input i)
    have subterm := ih j hΓ (varKept input i) (fun _ hd => support (Or.inr ⟨_, j, hd⟩))
    exact subterm.trans (congrArg (fun a => args a) (ambientVar_selectVar input i))
  | letBind x b hx hb =>
    have support := (termReferences_letBind x b).ge.trans ht
    let hk := support (Or.inl (Set.mem_singleton _))
    let hB := Declaration.sorts_cons_subset hk hΓ
    have first := hx hΓ hk (fun _ hd => support (Or.inr (Or.inl hd)))
    have body := hb hB hs (fun _ hd => support (Or.inr (Or.inr hd)))
    exact (castLet _ _ _).trans (congrArg₂ Term.letBind first body)

/-- Transport a renaming from its declared to its named argument context. -/
private def castInputs {K : Type u} {A A' B : List K} (h : A = A')
    (r : Renaming A B) : Renaming A' B := fun {s} => h ▸ (r (s := s))

/-- Transporting both contexts of a commuting square recovers its bottom renaming. -/
private theorem transportRenaming {K : Type u} {A A' B B' : List K} (h : A = A') (k : B = B')
    (r : Renaming A B) (f : Renaming A' B')
    (square : ∀ {s} (i : Var A s), Renaming.castContext k (r i) = f (Renaming.castContext h i)) :
    @Renaming.comp K A' B B' (Renaming.castContext k) (castInputs h r) = @f := by
  cases h
  funext s i
  exact square i

/-- Erasing the support proofs in a selected tuple preserves its argument order. -/
private theorem names_selectArgs {Γ Δ : List P.signature.SortType}
    (hΓ : Declaration.sorts Γ ⊆ V.declarations) (hΔ : Declaration.sorts Δ ⊆ V.declarations)
    (ρ : Renaming Γ Δ) :
    @Renaming.comp P.signature.SortType Γ _ Δ (Renaming.castContext (map_context Δ hΔ))
      (castInputs (map_context Γ hΓ) (Renaming.mapSorts (names V).onSort (selectRenaming hΓ hΔ ρ))) = @ρ := by
  apply transportRenaming
  intro s i
  refine Var.forall_mapSorts (names V).onSort (P := fun {_} j =>
    Renaming.castContext (map_context Δ hΔ) (Renaming.mapSorts (names V).onSort (selectRenaming hΓ hΔ ρ) j) =
      ρ (Renaming.castContext (map_context Γ hΓ) j)) ?_ i
  intro t j
  obtain ⟨a, rfl⟩ : ∃ a : Var Γ t.val, selectVar hΓ a = j :=
    ⟨ambientVar hΓ j, selectVar_ambientVar hΓ j⟩
  rw [Renaming.mapSorts_apply, renaming_selectVar, names_selectVar, names_selectVar]

/-- The primitive name and all positions of each selected atom survive inclusion. -/
private theorem names_selectAtomic {Γ : List P.signature.SortType} (a : Atomic P.signature Γ)
    (keep : Declaration.atomicSupport a ⊆ V.declarations) :
    ((names V).formula (.atom (selectAtomic a keep))).castContext
      (map_context Γ ((Declaration.sorts_subset_atomicSupport a).trans keep)) = .atom a := by
  rw [Formula.castContext_eq_rename]
  let kept := (Declaration.sorts_subset_atomicSupport a).trans keep
  let dst := map_context Γ kept
  cases a with
  | eq x y =>
    change Formula.atom (Atomic.eq (sig := P.signature)
      (Renaming.castContext dst ((selectVar kept x).mapSorts (names V).onSort))
      (Renaming.castContext dst ((selectVar kept y).mapSorts (names V).onSort))) = _
    rw [names_selectVar, names_selectVar]
  | rel r ρ =>
    let args := relationInputs r (keep (Declaration.relation_mem_atomicSupport r ρ))
    change Formula.atom (Atomic.rel (sig := P.signature) r (Renaming.comp (Renaming.castContext dst)
      (castInputs (map_context _ args) (Renaming.mapSorts (names V).onSort (selectRenaming args kept ρ))))) = _
    rw [names_selectArgs]
  | domain p ρ =>
    let args := operationInputs (.partialOp p) (Declaration.ofOperation_partialOp_mem p
      (keep (Declaration.domain_mem_atomicSupport p ρ)))
    change Formula.atom (Atomic.domain (sig := P.signature) p (Renaming.comp (Renaming.castContext dst)
      (castInputs (map_context _ args) (Renaming.mapSorts (names V).onSort (selectRenaming args kept ρ))))) = _
    rw [names_selectArgs]
  | graph op ρ y =>
    let args := operationInputs op (keep (Declaration.graph_mem_atomicSupport op ρ y))
    let moved : Renaming _ _ := castInputs (map_context _ args)
      (Renaming.mapSorts (names V).onSort (selectRenaming args kept ρ))
    have pos := names_selectVar kept y
    have tuple := names_selectArgs args kept ρ
    cases op <;>
      change Formula.atom (.graph _ (Renaming.comp (Renaming.castContext dst) moved)
        (Renaming.castContext dst ((selectVar kept y).mapSorts (names V).onSort))) = _ <;>
      dsimp only [moved] <;> rw [pos, tuple]

/-- Re-embedding a supported formula recovers its written syntax in its original context. -/
theorem names_selectFormula {Γ : List P.signature.SortType} (p : Formula P.signature Γ)
    (keep : Declaration.formulaSupport p ⊆ V.declarations) :
    ((names V).formula (selectFormula p keep)).castContext
      (map_context Γ ((Declaration.sorts_subset_formulaSupport p).trans keep)) = p := by
  induction p with
  | atom a =>
    rw [selectFormula_atom]
    exact names_selectAtomic a _
  | truth => simp only [selectFormula_truth, SignatureNames.formula_truth, Formula.castContext_truth]
  | falsehood => simp only [selectFormula_falsehood, SignatureNames.formula_falsehood, Formula.castContext_falsehood]
  | conj p q hp hq =>
    simp only [selectFormula_conj, SignatureNames.formula_conj, Formula.castContext_conj]
    rw [hp, hq]
  | disj p q hp hq =>
    simp only [selectFormula_disj, SignatureNames.formula_disj, Formula.castContext_disj]
    rw [hp, hq]
  | ex p ih =>
    simp only [selectFormula_ex, SignatureNames.formula_ex, Formula.castContext_ex]
    exact congrArg Formula.ex (ih (existsSupport keep))

/-- Mapping a variable by the identity and transporting its context cancels exactly. -/
private theorem id_position {K : Type u} {Γ : List K} {s : K} (i : Var Γ s) :
    Renaming.castContext (List.map_id Γ) (i.mapSorts id) = i := by
  rw [congrFun (congrFun (@Renaming.mapSorts_id_eq_castContext K Γ) s) i]
  simp only [Renaming.castContext, cast_cast, cast_eq]

/-- Identity names preserve the tuple of positions in a primitive atom. -/
private theorem id_arguments {K : Type u} {Γ Δ : List K} (ρ : Renaming Γ Δ) :
    @Renaming.comp K Γ _ Δ (Renaming.castContext (List.map_id Δ))
      (castInputs (List.map_id Γ) (Renaming.mapSorts id ρ)) = @ρ := by
  apply transportRenaming
  intro s i
  refine Var.forall_mapSorts id (P := fun {_} j =>
    Renaming.castContext (List.map_id Δ) (Renaming.mapSorts id ρ j) =
      ρ (Renaming.castContext (List.map_id Γ) j)) ?_ i
  intro t j
  rw [Renaming.mapSorts_apply, id_position, id_position]

/-- Reading an atom in identity names preserves its primitive tag and positions. -/
private theorem id_atom {S : Signature.{u}} {Γ : List S.SortType} (a : Atomic S Γ) :
    ((SignatureNames.identity S).formula (.atom a)).castContext (List.map_id Γ) = .atom a := by
  rw [Formula.castContext_eq_rename]
  cases a with
  | eq x y =>
    change Formula.atom (Atomic.eq (sig := S) (Renaming.castContext _ (x.mapSorts id))
      (Renaming.castContext _ (y.mapSorts id))) = _
    rw [id_position, id_position]
  | rel r ρ =>
    change Formula.atom (Atomic.rel (sig := S) r (Renaming.comp (Renaming.castContext (List.map_id Γ))
      (castInputs (List.map_id _) (Renaming.mapSorts id ρ)))) = _
    rw [id_arguments]
  | domain p ρ =>
    change Formula.atom (Atomic.domain (sig := S) p (Renaming.comp (Renaming.castContext (List.map_id Γ))
      (castInputs (List.map_id _) (Renaming.mapSorts id ρ)))) = _
    rw [id_arguments]
  | graph op ρ y =>
    cases op <;> change Formula.atom (Atomic.graph (sig := S) _
      (Renaming.comp (Renaming.castContext (List.map_id Γ))
        (castInputs (List.map_id _) (Renaming.mapSorts id ρ)))
      (Renaming.castContext (List.map_id Γ) (y.mapSorts id))) = _ <;> rw [id_arguments, id_position]

/-- Reading a formula in identity names recovers its original expression. -/
theorem identityNames_formula {S : Signature.{u}} {Γ : List S.SortType} (p : Formula S Γ) :
    ((SignatureNames.identity S).formula p).castContext (List.map_id Γ) = p := by
  induction p with
  | atom a => exact id_atom a
  | truth => exact Formula.castContext_truth _
  | falsehood => exact Formula.castContext_falsehood _
  | conj p q hp hq => exact (Formula.castContext_conj _ _ _).trans (congrArg₂ Formula.conj hp hq)
  | disj p q hp hq => exact (Formula.castContext_disj _ _ _).trans (congrArg₂ Formula.disj hp hq)
  | ex p ih => exact (Formula.castContext_ex _ _).trans (congrArg Formula.ex ih)

/-- Transporting the context and its two formulas determines equality of written Laws. -/
private theorem castLaw {S : Signature.{u}} {Γ Δ : List S.SortType} (e : Γ = Δ)
    {p q : Formula S Γ} {p' q' : Formula S Δ}
    (hp : p.castContext e = p') (hq : q.castContext e = q') :
    (⟨Γ, p, q⟩ : Law S) = ⟨Δ, p', q'⟩ := by
  cases e
  rw [← hp, ← hq]
  rfl

/-- The two formulas and context of a selected Law read back in the ambient identity names. -/
theorem names_selectLaw (l : Law P.signature) (keep : Declaration.lawBody l ⊆ V.declarations) :
    (names V).law (selectLaw l keep) = (SignatureNames.identity P.signature).law l := by
  have selected : (names V).law (selectLaw l keep) = l :=
    castLaw (map_context _ ((Declaration.sorts_subset_lawBody l).trans keep))
      (names_selectFormula l.input ((Declaration.formulaSupport_input_subset_lawBody l).trans keep))
      (names_selectFormula l.conclusion ((Declaration.formulaSupport_conclusion_subset_lawBody l).trans keep))
  exact selected.trans (castLaw (List.map_id l.context) (identityNames_formula l.input)
    (identityNames_formula l.conclusion)).symm

end SHIGURE.DeclarationContext.Selected
