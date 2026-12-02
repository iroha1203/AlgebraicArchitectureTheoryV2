import Formal.SHIGURE.Part3.SemanticChanges.ComparisonContextNames

/-! # Written primitive replacements under declaration-context inclusion

The endpoint name maps preserve the input positions of primitive operations,
relations and specified domains. In a nested pair the actual selected term
and formula replacements are the selections of the same ambient syntax.
-/

universe u

namespace SHIGURE.SemanticChanges.ComparisonContext

open DeclarationContext.Selected

/-- Retyping a primitive application on its own variables only changes its displayed profile. -/
private theorem primitiveAtProfile {B : Signature.{u}} (op : Operation B) {a : Arity B.SortType}
    (e : op.arity = a) :
    HEq (Term.reindexedApp op e (Γ := a.inputs) (fun j => .var j)) (SharedSignature.primitiveTerm op) := by
  cases e
  rfl

/-- A name map retains every argument of the primitive term used by the source comparison Law. -/
theorem names_primitiveTerm {A B : Signature.{u}} (n : SignatureNames A B) (op : Operation A) :
    HEq (n.term (SharedSignature.primitiveTerm op)) (SharedSignature.primitiveTerm (n.operation op)) := by
  let Γ := op.arity.inputs.map n.onSort
  have inputs : (fun {s} (i : Var Γ s) => Var.reindex n.onSort
      (C := Term B Γ) (fun j => n.term (.var j)) i) =
      (fun {s} (i : Var Γ s) => Term.var i) := by
    funext s i
    exact Var.forall_mapSorts n.onSort (P := fun j => Var.reindex n.onSort
      (C := Term B Γ) (fun k => n.term (.var k)) j = .var j)
      (fun k => Var.reindex_mapSorts n.onSort (fun j => n.term (.var j)) k) i
  change HEq (Term.reindexedApp (n.operation op) (n.operationArity op).symm
    (Var.reindex n.onSort (fun j => n.term (.var j)))) _
  rw [inputs]
  exact primitiveAtProfile _ _

/-- Transport only the input list of a tuple while keeping its free positions fixed. -/
private def castInputs {K : Type u} {A B C : List K} (h : A = B) (r : Renaming A C) : Renaming B C :=
  fun {s} => h ▸ (r (s := s))

/-- Moving the formal input context of a relation atom preserves the identity tuple. -/
private theorem relationAtProfile {B : Signature.{u}} (r : B.Rel) {Γ : List B.SortType}
    (e : Γ = B.relInputs r) :
    HEq (Formula.atom (Γ := Γ) (.rel r (castInputs e (fun i => i)))) (namedRelation r) := by
  subst Γ
  rfl

/-- Moving the formal input context of a domain atom preserves the identity tuple. -/
private theorem domainAtProfile {B : Signature.{u}} (p : B.Partial) {Γ : List B.SortType}
    (e : Γ = (B.partialArity p).inputs) :
    HEq (Formula.atom (Γ := Γ) (.domain p (castInputs e (fun i => i)))) (namedDomain p) := by
  subst Γ
  rfl

/-- The source relation atom in the comparison presentation retains its declared name and positions. -/
theorem names_namedRelation {A B : Signature.{u}} (n : SignatureNames A B) (r : A.Rel) :
    HEq (n.formula (namedRelation r)) (namedRelation (n.onRel r)) := by
  change HEq (Formula.atom (.rel (n.onRel r) (castInputs (n.relInputs r)
    (Renaming.mapSorts n.onSort (fun {_} (i : Var (A.relInputs r) _) => i))))) _
  rw [Renaming.mapSorts_id]
  exact relationAtProfile _ _

/-- The source domain atom in the comparison presentation retains its specified partial name. -/
theorem names_namedDomain {A B : Signature.{u}} (n : SignatureNames A B) (p : A.Partial) :
    HEq (n.formula (namedDomain p)) (namedDomain (n.onPartial p)) := by
  change HEq (Formula.atom (.domain (n.onPartial p) (castInputs (congrArg Arity.inputs (n.partialArity p))
    (Renaming.mapSorts n.onSort (fun {_} (i : Var (A.partialArity p).inputs _) => i))))) _
  rw [Renaming.mapSorts_id]
  exact domainAtProfile _ _

section Selection

variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}

/-- A change of free context transports the argument terms of an application pointwise. -/
private theorem castApp {B : Signature.{u}} {Γ Δ : List B.SortType} (e : Γ = Δ) (op : Operation B)
    {a : Arity B.SortType} (d : op.arity = a) (xs : ∀ {s}, Var a.inputs s → Term B Γ s) :
    (Term.reindexedApp op d xs).castContext e = Term.reindexedApp op d (fun j => (xs j).castContext e) := by
  cases e
  rfl

/-- A change of free context transports a bound term under its binder. -/
private theorem castLet {B : Signature.{u}} {Γ Δ : List B.SortType} (e : Γ = Δ) {a s : B.SortType}
    (x : Term B Γ a) (b : Term B (a :: Γ) s) :
    (x.letBind b).castContext e = (x.castContext e).letBind (b.castContext (congrArg (List.cons a) e)) := by
  cases e
  rfl

/-- A change of free context transports just the position of a variable term. -/
private theorem castVar {B : Signature.{u}} {Γ Δ : List B.SortType} (e : Γ = Δ) {s : B.SortType} (i : Var Γ s) :
    (Term.var (sig := B) i).castContext e = .var (Renaming.castContext e i) := by
  cases e
  rfl

/-- Read a position in the smaller context by first recovering its original variable. -/
private theorem positionBack (j : U ≤ V) {Γ : List P.signature.SortType}
    (k : Declaration.sorts Γ ⊆ U.declarations) {s : SortName V} (i : Var (context Γ (k.trans j)) s) :
    Renaming.castContext (namesOfLE_context j Γ k).symm i =
      (selectVar k (ambientVar (k.trans j) i)).mapSorts (namesOfLE j).onSort := by
  have reverse {A : Type u} {Λ Δ : List A} {a : A} (e : Λ = Δ) (x : Var Λ a) (y : Var Δ a)
      (same : Renaming.castContext e x = y) : Renaming.castContext e.symm y = x := by
    cases e
    exact same.symm
  apply reverse
  exact (namesOfLE_selectVar j k _).trans (selectVar_ambientVar _ i)

/-- The named application in the larger context reads the original position of each subterm. -/
private theorem includeApp (j : U ≤ V) {Γ : List P.signature.SortType} (kΓ : Declaration.sorts Γ ⊆ U.declarations)
    (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations)
    (xs : ∀ {s : SortName U}, Var (context op.arity.inputs (DeclarationContext.operationInputs op kept)) s →
      Term (signature U) (context Γ kΓ) s) :
    ((namesOfLE j).term (Term.reindexedApp (operation op kept) (operation_arity op kept) xs)).castContext
      (namesOfLE_context j Γ kΓ) =
      Term.reindexedApp (operation op (j kept)) (operation_arity op (j kept)) (fun i =>
        ((namesOfLE j).term (xs (selectVar (DeclarationContext.operationInputs op kept)
          (ambientVar (DeclarationContext.operationInputs op (j kept)) i)))).castContext (namesOfLE_context j Γ kΓ)) := by
  let k := DeclarationContext.operationInputs op kept
  let read : ∀ {s : SortName U}, Var (context op.arity.inputs k) s →
      Term (signature V) ((context Γ kΓ).map (namesOfLE j).onSort) ((namesOfLE j).onSort s) :=
    fun i => (namesOfLE j).term (xs i)
  let args : ∀ {s : SortName V}, Var (context op.arity.inputs (k.trans j)) s →
      Term (signature V) ((context Γ kΓ).map (namesOfLE j).onSort) s :=
    fun i => Var.reindex (namesOfLE j).onSort read (Renaming.castContext (namesOfLE_context j _ k).symm i)
  have named : (namesOfLE j).term (Term.reindexedApp (operation op kept) (operation_arity op kept) xs) =
      Term.reindexedApp (operation op (j kept)) (operation_arity op (j kept)) args := by
    cases op <;> rfl
  rw [named, castApp]
  apply congrArg (fun (ys : ∀ {s : SortName V}, Var (context op.arity.inputs (k.trans j)) s →
      Term (signature V) (context Γ (kΓ.trans j)) s) =>
    Term.reindexedApp (operation op (j kept)) (operation_arity op (j kept)) ys)
  funext s i
  dsimp only [args]
  rw [positionBack, Var.reindex_mapSorts]

/-- Naming a supported term along a context inclusion selects exactly the same term in the larger signature. -/
theorem inclusion_selectTerm (j : U ≤ V) {Γ : List P.signature.SortType} {s : P.signature.SortType}
    (x : Term P.signature Γ s) (kΓ : Declaration.sorts Γ ⊆ U.declarations) (ks : Declaration.sort s ∈ U.declarations)
    (kx : termReferences x ⊆ U.declarations) :
    ((namesOfLE j).term (selectTerm x kΓ ks kx)).castContext (namesOfLE_context j Γ kΓ) =
      selectTerm x (kΓ.trans j) (j ks) (kx.trans j) := by
  induction x with
  | var i => exact (castVar _ _).trans (congrArg Term.var (namesOfLE_selectVar j kΓ i))
  | app op args ih =>
    have support := (termReferences_app op args).ge.trans kx
    let kept := support (Or.inl (Set.mem_singleton (Declaration.ofOperation op)))
    let k := DeclarationContext.operationInputs op kept
    let xs : ∀ {a : SortName U}, Var (context op.arity.inputs k) a → Term (signature U) (context _ kΓ) a :=
      fun {a} i => selectTerm (args (ambientVar k i)) kΓ a.property
        (fun _ hd => support (Or.inr ⟨_, ambientVar k i, hd⟩))
    refine (includeApp j kΓ op kept xs).trans ?_
    rw [selectTerm_app]
    apply congrArg (fun (ys : ∀ {a : SortName V}, Var (context op.arity.inputs (k.trans j)) a →
        Term (signature V) (context _ (kΓ.trans j)) a) =>
      Term.reindexedApp (operation op (j kept)) (operation_arity op (j kept)) ys)
    funext a i
    dsimp only [xs]
    let v := ambientVar (k.trans j) i
    have first := ih (ambientVar k (selectVar k v)) kΓ (DeclarationContext.varKept k v)
      (fun _ hd => support (Or.inr ⟨_, _, hd⟩))
    refine first.trans ?_
    exact selectTerm_congr (congrArg (fun b => args b) (ambientVar_selectVar k v)) _ _ _ _
  | letBind x b hx hb =>
    have support := (termReferences_letBind x b).ge.trans kx
    let ka := support (Or.inl (Set.mem_singleton _))
    let kB := Declaration.sorts_cons_subset ka kΓ
    exact (castLet _ _ _).trans (congrArg₂ Term.letBind
      (hx kΓ ka (fun _ hd => support (Or.inr (Or.inl hd))))
      (hb kB ks (fun _ hd => support (Or.inr (Or.inr hd)))))

/-- Use the antecedent of a reflexive sequent to read the inclusion of a supported positive formula. -/
private theorem inclusion_selectFormula (j : U ≤ V) {Γ : List P.signature.SortType} (p : Formula P.signature Γ)
    (k : Declaration.formulaSupport p ⊆ U.declarations) :
    HEq ((namesOfLE j).formula (selectFormula p k)) (selectFormula p (k.trans j)) := by
  let l : Law P.signature := ⟨Γ, p, p⟩
  have kept : Declaration.lawBody l ⊆ U.declarations := Set.union_subset k (Set.subset_union_right.trans k)
  have same := congrArg (fun law : Law (signature V) => (⟨law.context, law.input⟩ : Σ ctx, Formula (signature V) ctx))
    (namesOfLE_selectLaw j l kept)
  exact (Sigma.mk.inj same).2

/-- Change both displayed indices of a replacement term for the representative's translated profile. -/
private def moveTerm {B : Signature.{u}} {Γ Δ : List B.SortType} {a b : B.SortType}
    (x : Term B Γ a) (e : Γ = Δ) (d : a = b) : Term B Δ b := by
  cases e
  cases d
  exact x

/-- The profile equalities on both selected operation replacements preserve the nested selection equality. -/
private theorem includeMovedTerm (j : U ≤ V) {Γ : List P.signature.SortType} {s : P.signature.SortType}
    (x : Term P.signature Γ s) (kc : Declaration.sorts Γ ⊆ U.declarations)
    (ks : Declaration.sort s ∈ U.declarations) (kx : termReferences x ⊆ U.declarations)
    {Δ t Δ' t'} (e : context Γ kc = Δ) (d : (⟨s, ks⟩ : SortName U) = t)
    (e' : context Γ (kc.trans j) = Δ') (d' : (⟨s, j ks⟩ : SortName V) = t') :
    HEq ((namesOfLE j).term (moveTerm (selectTerm x kc ks kx) e d))
      (moveTerm (selectTerm x (kc.trans j) (j ks) (kx.trans j)) e' d') := by
  cases e
  cases d
  cases e'
  cases d'
  exact (cast_heq (congrArg (fun ctx => Term (signature V) ctx _) (namesOfLE_context j Γ kc)) _).symm.trans
    (heq_of_eq (inclusion_selectTerm j x kc ks kx))

/-- Comparing two selected formulas commutes with both changes to their displayed translated contexts. -/
private theorem includeMovedFormula (j : U ≤ V) {Γ : List P.signature.SortType} (p : Formula P.signature Γ)
    (k : Declaration.formulaSupport p ⊆ U.declarations) {Δ Δ'}
    (e : context Γ ((Declaration.sorts_subset_formulaSupport p).trans k) = Δ)
    (e' : context Γ ((Declaration.sorts_subset_formulaSupport p).trans (k.trans j)) = Δ') :
    HEq ((namesOfLE j).formula ((selectFormula p k).castContext e)) ((selectFormula p (k.trans j)).castContext e') := by
  cases e
  cases e'
  exact inclusion_selectFormula j p k

/-- Reading the ambient names after retyping a selected formula recovers its original syntax. -/
private theorem ambientMovedFormula {Γ : List P.signature.SortType} (p : Formula P.signature Γ)
    (k : Declaration.formulaSupport p ⊆ U.declarations) {Δ}
    (e : context Γ ((Declaration.sorts_subset_formulaSupport p).trans k) = Δ) :
    HEq ((names U).formula ((selectFormula p k).castContext e)) p := by
  cases e
  exact (cast_heq (congrArg (Formula P.signature) (map_context Γ _)) _).symm.trans
    (heq_of_eq (names_selectFormula p k))

end Selection

namespace Pair

variable {P Q : PrimitivePresentation.{u}} {S : SharedSignature P.signature Q.signature}
  {u₀ : Interpretation P.theory Q.theory} (U V : Pair S u₀)

/-- Reading the selected operation in ambient names gives the original representative's written term. -/
theorem ambient_operation (op : Operation (signature U.source)) :
    HEq ((names U.target).term (U.representative.translation.operation op))
      (u₀.translation.operation ((names U.source).operation op)) :=
  restrictedInterpretation_operation u₀ U.source U.target U.translation op

/-- The ambient reading of a selected relation replacement retains its entire positive formula. -/
theorem ambient_relation (r : (signature U.source).Rel) :
    HEq ((names U.target).formula (U.representative.translation.relation r))
      (u₀.translation.relation ((names U.source).onRel r)) := by
  apply ambientMovedFormula
  exact SelectedInterpretation.mapped_context u₀ U.source U.target U.translation _
    (DeclarationContext.relationInputs r.val r.property)

/-- The ambient reading of the selected specified domain retains its entire positive formula. -/
theorem ambient_domain (p : (signature U.source).Partial) :
    HEq ((names U.target).formula (U.representative.translation.partialDomain p))
      (u₀.translation.partialDomain ((names U.source).onPartial p)) := by
  apply ambientMovedFormula
  exact SelectedInterpretation.operation_context u₀ U.source U.target U.translation (.partialOp p)

/-- Including the actual selected operation replacement agrees with selection at the larger pair. -/
theorem inclusion_operation (i : U.source ≤ V.source) (j : U.target ≤ V.target)
    (op : Operation (signature U.source)) :
    HEq ((namesOfLE j).term (U.representative.translation.operation op))
      (V.representative.translation.operation ((namesOfLE i).operation op)) := by
  let a := (names U.source).operation op
  have kept : Declaration.ofOperation a ∈ U.source.declarations := by
    cases op with
    | total n => exact n.property
    | partialOp n => exact n.property
    | quantity n => exact n.property
  let x := u₀.translation.operation a
  have graph := TheoryPresentationData.replacement_graph_kept U.translation a kept
  have sorts := (Declaration.sorts_subset_formulaSupport x.graph).trans graph
  have kc := (DeclarationContext.tailSortsSubset _ _).trans sorts
  have ks := sorts (Declaration.sort_mem_sorts List.mem_cons_self)
  have kx : termReferences x ⊆ U.target.declarations :=
    (termReferences_subset_graph x).trans (Set.subset_union_right.trans graph)
  have small := SelectedInterpretation.operation_context u₀ U.source U.target U.translation op
  have large := SelectedInterpretation.operation_context u₀ V.source V.target V.translation ((namesOfLE i).operation op)
  cases op <;> exact includeMovedTerm j x kc ks kx small rfl large rfl

/-- Including the actual selected relation replacement agrees with selection at the larger pair. -/
theorem inclusion_relation (i : U.source ≤ V.source) (j : U.target ≤ V.target) (r : (signature U.source).Rel) :
    HEq ((namesOfLE j).formula (U.representative.translation.relation r))
      (V.representative.translation.relation ((namesOfLE i).onRel r)) := by
  apply includeMovedFormula
  · exact SelectedInterpretation.mapped_context u₀ U.source U.target U.translation _
      (DeclarationContext.relationInputs r.val r.property)
  · exact SelectedInterpretation.mapped_context u₀ V.source V.target V.translation _
      (DeclarationContext.relationInputs r.val (i r.property))

/-- Including the selected specified domain agrees with selection at the larger pair. -/
theorem inclusion_domain (i : U.source ≤ V.source) (j : U.target ≤ V.target) (p : (signature U.source).Partial) :
    HEq ((namesOfLE j).formula (U.representative.translation.partialDomain p))
      (V.representative.translation.partialDomain ((namesOfLE i).onPartial p)) := by
  apply includeMovedFormula
  · exact SelectedInterpretation.operation_context u₀ U.source U.target U.translation (.partialOp p)
  · exact SelectedInterpretation.operation_context u₀ V.source V.target V.translation (.partialOp ((namesOfLE i).onPartial p))

end Pair
end SHIGURE.SemanticChanges.ComparisonContext
