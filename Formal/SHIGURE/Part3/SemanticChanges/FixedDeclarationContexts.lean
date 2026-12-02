import Formal.SHIGURE.Part3.SemanticChanges.DeclarationContextFamily
import Formal.SHIGURE.Part3.SemanticChanges.FixedSetComparisonGroupoid

/-! # Allowed translations on a shared fixed structure

An allowed representative on the fixed sublanguage translates its named
operations, quantities, relations and partial domains to their target names.
Restricting a declaration family retains precisely the selected part of
this condition, including when different theories retain different reducts.
-/

open CategoryTheory
open SHIGURE.DeclarationContext.Selected
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u j v

noncomputable section

namespace SHIGURE.SemanticChanges

/-- Canonical relation atom at its declared variables. -/
def namedRelation {S : Signature.{u}} (r : S.Rel) : Formula S (S.relInputs r) :=
  .atom (.rel r (fun i => i))

/-- Canonical specified-domain atom at its declared variables. -/
def namedDomain {S : Signature.{u}} (p : S.Partial) : Formula S (S.partialArity p).inputs :=
  .atom (.domain p (fun i => i))

/-- Agreement of the permitted representative on the *named primitive*
fixed sublanguage. Heterogeneous equality compares only the retyped arity
and result sort. In particular a translated nullary operation must still
be the designated target constant. -/
structure FixedPrimitiveTranslation {P Q : Theory.{u}}
    (shared : SharedSignature P.signature Q.signature) (f : Interpretation P Q) : Prop where
  /-- The image of a fixed source sort is its designated target sort. -/
  sorts : shared.FixesSorts f.onSort
  /-- Every fixed operation translates to the named target operation on its variables. -/
  operation (op : Operation shared.signature) :
    HEq (f.translation.operation (shared.left.operation op))
      (SharedSignature.primitiveTerm (shared.right.operation op))
  /-- Each fixed relation translates to its designated target atom. -/
  relation (r : shared.signature.Rel) : HEq (f.translation.relation (shared.left.onRel r))
    (namedRelation (shared.right.onRel r))
  /-- Each fixed partial operation retains its designated domain atom. -/
  domain (p : shared.signature.Partial) : HEq (f.translation.partialDomain (shared.left.onPartial p))
    (namedDomain (shared.right.onPartial p))

namespace FixedPrimitiveTranslation

variable {P Q : Theory.{u}} {shared : SharedSignature P.signature Q.signature}
variable {f : Interpretation P Q} (a : FixedPrimitiveTranslation shared f)
/-- Two formulas agree in a model on matching contexts and corresponding assignments. -/
def Agrees {S : Signature.{u}} (A : Structure S) {Γ Δ : List S.SortType}
    (p : Formula S Γ) (q : Formula S Δ) : Prop :=
  Γ = Δ → ∀ (x : Assignment A.carrier Γ) (y : Assignment A.carrier Δ),
    HEq x y → (p.Holds A x ↔ q.Holds A y)

/-- Heterogeneous equality of written formulas yields agreement in every model. -/
theorem agrees_of_heq {S : Signature.{u}} (A : Structure S) {Γ Δ : List S.SortType}
    {p : Formula S Γ} {q : Formula S Δ} (same : HEq p q) : Agrees A p q := by
  intro e x y pos
  subst Δ
  cases eq_of_heq same
  cases eq_of_heq pos
  rfl

/-- The mapped input profiles for a fixed primitive agree with its target profile. -/
theorem fixed_inputs {S T R : Type u} (l : S → T) (g : T → R) (r : S → R) (sorts : g ∘ l = r)
    {Γ : List S} {Δ : List T} {Ξ : List R} (left : Γ.map l = Δ) (right : Γ.map r = Ξ) : Δ.map g = Ξ := by
  subst Δ Ξ
  rw [List.map_map, sorts]

/-- The output sort of a fixed primitive is the result sort of its target name. -/
theorem fixed_output {S T R : Type u} (l : S → T) (g : T → R) (r : S → R) (sorts : g ∘ l = r)
    {s : S} {t : T} {w : R} (left : l s = t) (right : r s = w) : g t = w :=
  (congrArg g left.symm).trans ((congrFun sorts s).trans right)

/-- Equal typed terms have equal value graphs at their corresponding contexts and result sorts. -/
theorem graph_heq {S : Signature.{u}} {Γ Δ : List S.SortType} {s t : S.SortType}
    {x : Term S Γ s} {y : Term S Δ t} (e : Γ = Δ) (d : s = t) (same : HEq x y) : HEq x.graph y.graph := by
  subst Δ t
  cases eq_of_heq same
  rfl

/-- Transporting an assignment across the entire carrier family preserves the underlying tuple. -/
private theorem tuple_carrier_heq {K : Type u} {X Y : K → Type u} {Γ : List K} (e : X = Y)
    (x : Assignment Y Γ) : HEq (x.map (fun s => cast (congrFun e.symm s))) x := by
  cases e
  rfl

/-- Mapping an assignment through two compatible sort maps retains every variable. -/
private theorem fixed_tuple {S T R : Type u} (Y : R → Type u) (l : S → T) (g : T → R) (r : S → R)
    (sorts : g ∘ l = r) {Γ : List S} {Δ : List T} {Ξ : List R} (left : Γ.map l = Δ) (right : Γ.map r = Ξ)
    (x : Assignment (Y ∘ g ∘ l) Γ) (y : Assignment (Y ∘ r) Γ) (same : HEq x y) :
    HEq (Assignment.mapSorts (X := Y) g (left ▸ Assignment.mapSorts (X := Y ∘ g) l x : Assignment (Y ∘ g) Δ))
      (right ▸ y.mapSorts r : Assignment Y Ξ) := by
  subst r
  cases left
  cases right
  cases eq_of_heq same
  have first := Assignment.mapSorts_comp_pull l g x
  apply (heq_of_eq first.symm).trans
  exact (show ∀ {A B : List R} (h : A = B) (v : Assignment Y B), HEq (v.pull (Renaming.castContext h)) v by
    intro A B h v
    cases h
    rfl) List.map_map _

/-- Adjoining equal graph results to corresponding argument tuples retains the combined assignment. -/
private theorem cons_heq {K : Type u} {X : K → Type u} {Γ Δ : List K} {s t : K}
    {a : Assignment X Γ} {b : Assignment X Δ} {x : X s} {y : X t}
    (e : Γ = Δ) (d : s = t) (hab : HEq a b) (hxy : HEq x y) : HEq (Assignment.cons x a) (Assignment.cons y b) := by
  subst Δ t
  cases eq_of_heq hab
  cases eq_of_heq hxy
  rfl

/-- Evaluation of a named primitive on its own variables is its graph in the given structure. -/
private theorem primitive_graph_iff {S : Signature.{u}} (op : Operation S) (A : Structure S)
    (x : Assignment A.carrier op.arity.inputs) (y : A.carrier op.arity.output) :
    (SharedSignature.primitiveTerm op).graph.Holds A (Assignment.cons y x) ↔ A.Graph op x y :=
  ((Term.holds_graph_iff _ A x y).trans (Term.mem_eval_iff _ A x y)).trans
    (Term.evaluates_app_at op (fun i => .var i) A x x (fun i => (Term.evaluates_var_iff i A x _).2 rfl) y)

/-- The three families of fixed primitive comparisons determine the entire fixed reduct on a target model. -/
theorem reduct_of_agreement (M : Model Q) (sorts : shared.FixesSorts f.onSort)
    (graphs : ∀ op, Agrees M.obj (f.translation.operation (shared.left.operation op)).graph
      (SharedSignature.primitiveTerm (shared.right.operation op)).graph)
    (relations : ∀ n, Agrees M.obj (f.translation.relation (shared.left.onRel n)) (namedRelation (shared.right.onRel n)))
    (domains : ∀ n, Agrees M.obj (f.translation.partialDomain (shared.left.onPartial n)) (namedDomain (shared.right.onPartial n))) :
    shared.left.restrict (f.pullbackModel M).obj = shared.right.restrict M.obj := by
  let l := shared.left
  let r := shared.right
  let L := l.restrict (f.pullbackModel M).obj
  let R := r.restrict M.obj
  have sortMap : f.onSort ∘ l.onSort = r.onSort := funext sorts
  have carriers : L.carrier = R.carrier := funext fun s => congrArg M.obj.carrier (sorts s)
  apply Structure.eq_of_graphs (A := L) (B := R) carriers
  · intro n y
    let x := y.map (fun s => cast (congrFun carriers.symm s))
    rw [SignatureNames.restrict_relation_mem_iff, SignatureNames.restrict_relation_mem_iff]
    apply (f.pullback_relation_iff M.obj M.property _ _).trans
    exact relations n (fixed_inputs _ _ _ sortMap (l.relInputs n) (r.relInputs n)) _ _
      (fixed_tuple M.obj.carrier _ _ _ sortMap (l.relInputs n) (r.relInputs n) x y (tuple_carrier_heq carriers y))
  · intro n y
    let x := y.map (fun s => cast (congrFun carriers.symm s))
    let left := congrArg Arity.inputs (l.partialArity n)
    let right := congrArg Arity.inputs (r.partialArity n)
    rw [SignatureNames.restrict_partialDomain_mem_iff, SignatureNames.restrict_partialDomain_mem_iff]
    apply (f.pullback_partialDomain_iff M.obj M.property _ _).trans
    exact domains n (fixed_inputs _ _ _ sortMap left right) _ _
      (fixed_tuple M.obj.carrier _ _ _ sortMap left right x y (tuple_carrier_heq carriers y))
  · intro op y z
    let left := l.operationArity op
    let right := r.operationArity op
    let i := fixed_inputs _ _ _ sortMap (congrArg Arity.inputs left) (congrArg Arity.inputs right)
    let o := fixed_output _ _ _ sortMap (congrArg Arity.output left) (congrArg Arity.output right)
    rw [SignatureNames.restrict_graph_iff, SignatureNames.restrict_graph_iff]
    refine (f.pullback_graph_iff M.obj M.property (l.operation op) _ _).trans ?_
    rw [← Term.mem_eval_iff, ← Term.holds_graph_iff, ← primitive_graph_iff]
    apply graphs op (congrArg₂ List.cons o i)
    apply cons_heq i o (fixed_tuple M.obj.carrier _ _ _ sortMap _ _ _ _ (tuple_carrier_heq carriers y))
    exact (cast_heq _ _).trans ((cast_heq _ z).trans (cast_heq _ z).symm)

include a in
/-- Evaluating the specified replacement terms and formulas commutes with
taking the fixed reduct, for every target model. -/
theorem pullback_reduct (M : Model Q) :
    shared.left.restrict (f.pullbackModel M).obj = shared.right.restrict M.obj := by
  apply reduct_of_agreement M a.sorts
  · intro op
    have l := shared.left.operationArity op
    have r := shared.right.operationArity op
    exact agrees_of_heq _ (graph_heq
      (fixed_inputs _ _ _ (funext a.sorts) (congrArg Arity.inputs l) (congrArg Arity.inputs r))
      (fixed_output _ _ _ (funext a.sorts) (congrArg Arity.output l) (congrArg Arity.output r)) (a.operation op))
  · exact fun n => agrees_of_heq _ (a.relation n)
  · exact fun n => agrees_of_heq _ (a.domain n)

include a in
/-- Preservation for every choice of fixed structure now follows from the
translations of the primitive names and the fixed-target equation. -/
theorem preservesFixedData {closed : shared.IsSubsignature} (data : Structure shared.signature) :
    PreservesFixedData (closed := closed) (data := data) shared f :=
  fun B => (a.pullback_reduct B.model).trans B.fixed

include a in
/-- A different representative of the same permitted interpretation has
the same fixed reduct, even when its chosen terms are syntactically different. -/
theorem preservesFixedData_of_equivalent {g : Interpretation P Q} (same : g.Equivalent f)
    {closed : shared.IsSubsignature} (data : Structure shared.signature) :
    PreservesFixedData (closed := closed) (data := data) shared g := by
  have pull := Interpretation.pullback_eq_of_equivalent same
  intro B
  have obj := congrArg (fun K : Model Q ⥤ Model P => shared.left.restrict (K.obj B.model).obj) pull
  exact obj.trans (a.preservesFixedData (closed := closed) data B)

/-- The permitted interpretation acts on the actual Part I fixed models. -/
noncomputable def pullback {closed : shared.IsSubsignature} (data : Structure shared.signature) :=
  fixedModelPullback shared f a.sorts (a.preservesFixedData (closed := closed) data)

end FixedPrimitiveTranslation

namespace TheoryPresentationData

variable {J : Type j} [Category.{v} J] (D : TheoryPresentationData J)

/-- The full common fixed vocabulary at an ordered pair of theories. -/
def sharedNames (i k : J) : SharedSignature (D.presentation i).signature (D.presentation k).signature :=
  ⟨D.fixedSignature, (D.fixedNames i).val, (D.fixedNames k).val⟩

/-- Closure of both of the given fixed embeddings. -/
theorem sharedNames_closed (i k : J) : (D.sharedNames i k).IsSubsignature :=
  ⟨(D.fixedNames i).property, (D.fixedNames k).property⟩

/-- The extra input only for settings with prescribed fixed primitive
structure. It is a condition on the actual written representatives. -/
abbrev FixedRepresentatives := ∀ {i k : J} (f : i ⟶ k),
  FixedPrimitiveTranslation (D.sharedNames i k) (D.representative f)

variable (permitted : D.FixedRepresentatives)

/-- The supplied totality or definedness tree retains the full graph of a primitive replacement. -/
theorem replacement_graph_kept {P Q : PrimitivePresentation.{u}} {U : DeclarationContext P}
    {V : DeclarationContext Q} {u : Interpretation P.theory Q.theory} (h : IsTranslationContextPair u U V)
    (op : Operation P.signature) (kept : Declaration.ofOperation op ∈ U.declarations) :
    Declaration.formulaSupport (u.translation.operation op).graph ⊆ V.declarations := by
  apply existsSupport
  cases op with
  | total n => exact derivation_result (u.total n) (h.2.1 n kept)
  | partialOp n => exact derivation_result (u.partialDefined n) (h.2.2.2.1 n kept).1
  | quantity n => exact derivation_result (u.quantity n) (h.2.2.2.2.1 n kept)

/-- The value graph of a single named primitive contains its own declaration, even at arity zero. -/
theorem primitive_mem_graph {P : PrimitivePresentation.{u}} (op : Operation P.signature) :
    Declaration.ofOperation op ∈ Declaration.formulaSupport (SharedSignature.primitiveTerm op).graph := by
  apply Or.inr
  apply termReferences_subset_graph
  rw [SharedSignature.primitiveTerm, termReferences_app]
  exact Or.inl (Set.mem_singleton _)

/-- Direct support is preserved when a formula is written at equal indices. -/
theorem formula_support_heq {P : PrimitivePresentation.{u}} {Γ Δ : List P.signature.SortType}
    {p : Formula P.signature Γ} {q : Formula P.signature Δ} (e : Γ = Δ) (same : HEq p q) :
    Declaration.formulaSupport (P := P) p = Declaration.formulaSupport q := by
  subst Δ
  cases eq_of_heq same
  rfl

/-- The translated value graph and target primitive have the same free context on each fixed operation. -/
theorem fixed_graph_context {P Q : Theory.{u}} (shared : SharedSignature P.signature Q.signature)
    (u : Interpretation P Q) (sorts : shared.FixesSorts u.onSort) (op : Operation shared.signature) :
    u.onSort (shared.left.operation op).arity.output :: ((shared.left.operation op).arity.inputs.map u.onSort) =
      (shared.right.operation op).arity.output :: (shared.right.operation op).arity.inputs :=
  congrArg₂ List.cons
    (FixedPrimitiveTranslation.fixed_output _ _ _ (funext sorts) (congrArg Arity.output (shared.left.operationArity op))
      (congrArg Arity.output (shared.right.operationArity op)))
    (FixedPrimitiveTranslation.fixed_inputs _ _ _ (funext sorts) (congrArg Arity.inputs (shared.left.operationArity op))
      (congrArg Arity.inputs (shared.right.operationArity op)))

/-- Naming a tagged fixed primitive commutes with mapping its underlying declaration. -/
theorem map_fixed_operation (i : J) (op : Operation D.fixedSignature) :
    D.fixedDeclarationName i (Declaration.ofOperation op) =
      Declaration.ofOperation ((D.fixedNames i).val.operation op) := by
  cases op <;> rfl

include permitted in
/-- In a supported context, a retained shared source declaration has its
matching target declaration available, even for a nullary operation. -/
theorem retained_fixedName {i k : J} (U : D.Ctx) (f : i ⟶ k)
    (d : Declaration D.fixedPresentation) (kept : D.fixedDeclarationName i d ∈ (U.val i).declarations) :
    D.fixedDeclarationName k d ∈ (U.val k).declarations := by
  let n := D.sharedNames i k
  let u := D.representative f
  let a := permitted f
  have h := U.property.1 f
  have opKept (op : Operation D.fixedSignature)
      (s : D.fixedDeclarationName i (Declaration.ofOperation op) ∈ (U.val i).declarations) :
      D.fixedDeclarationName k (Declaration.ofOperation op) ∈ (U.val k).declarations := by
    rw [D.map_fixed_operation] at s ⊢
    let shape := fixed_graph_context n u a.sorts op
    have eqn := FixedPrimitiveTranslation.graph_heq (List.cons.inj shape).2 (List.cons.inj shape).1 (a.operation op)
    have supports := formula_support_heq (P := D.presentation k) shape eqn
    exact replacement_graph_kept h _ s (supports.symm ▸ primitive_mem_graph (n.right.operation op))
  cases d with
  | sort s =>
    change Declaration.sort ((D.fixedNames k).val.onSort s) ∈ (U.val k).declarations
    rw [← D.fixedSorts f s]
    exact h.1 _ kept
  | total t => exact opKept (.total t) kept
  | partialOp p => exact opKept (.partialOp p) kept
  | quantity q => exact opKept (.quantity q) kept
  | relation r =>
    have keptR := SelectedInterpretation.relation_root u (U.val i) (U.val k) h ⟨n.left.onRel r, kept⟩
    have eqn := FixedPrimitiveTranslation.fixed_inputs _ _ _ (funext a.sorts) (n.left.relInputs r) (n.right.relInputs r)
    rw [formula_support_heq (P := D.presentation k) eqn (a.relation r)] at keptR
    exact keptR (Declaration.relation_mem_atomicSupport (n.right.onRel r) (fun i => i))
  | law n => exact nomatch n

/-- The selected representative acts on the selected theory, including
when the retained fixed sublanguages at its endpoints differ. -/
noncomputable abbrev selectedRepresentative (U : D.Ctx) {i k : J} (f : i ⟶ k) :=
  restrictedInterpretation (D.representative f) (U.val i) (U.val k) (U.property.1 f)

/-- The shared signature of two restricted endpoints uses the retained fixed source names. -/
def restrictedShared (U : D.Ctx) {i k : J}
    (kept : D.selectedFixedContext U i ≤ D.selectedFixedContext U k) :
    SharedSignature (signature (U.val i)) (signature (U.val k)) :=
  ⟨D.selectedFixedSignature U i, D.selectedFixedNames U i,
    composeNames (namesOfLE kept) (D.selectedFixedNames U k)⟩

/-- A retained fixed source sort is mapped to its explicitly named target sort. -/
theorem restricted_shared_sorts (U : D.Ctx) {i k : J} (f : i ⟶ k)
    (kept : D.selectedFixedContext U i ≤ D.selectedFixedContext U k) :
    (D.restrictedShared U kept).FixesSorts (D.selectedRepresentative U f).onSort :=
  fun s => Subtype.ext (D.fixedSorts f s.val)

/-- The fixed target model has the prescribed data on every smaller fixed source vocabulary. -/
theorem restricted_shared_target (U : D.Ctx) {i k : J}
    (kept : D.selectedFixedContext U i ≤ D.selectedFixedContext U k)
    (M : Structure D.fixedSignature) (B : D.SelectedFixedModels U k M) :
    (D.restrictedShared U kept).right.restrict B.model.obj = D.selectedFixedData U i M := by
  change (composeNames _ _).restrict _ = _
  rw [← reduct_comp]
  rw [show (D.selectedFixedNames U k).restrict B.model.obj = D.selectedFixedData U k M from B.fixed]
  exact reduct_comp (namesOfLE kept) (names (D.selectedFixedContext U k)) M

/-- Changing a formula's free context preserves its underlying syntax. -/
theorem formula_move_heq {S : Signature.{u}} {Γ Δ : List S.SortType} (e : Γ = Δ) (p : Formula S Γ) :
    HEq (p.castContext e) p := by cases e; rfl

/-- Selection of equal ambient formulas at aligned indices produces the same selected formula. -/
theorem select_formula_heq {P : PrimitivePresentation.{u}} {V : DeclarationContext P} {Γ Δ : List P.signature.SortType}
    {p : Formula P.signature Γ} {q : Formula P.signature Δ} (e : Γ = Δ) (same : HEq p q)
    (hp : Declaration.formulaSupport p ⊆ V.declarations) (hq : Declaration.formulaSupport q ⊆ V.declarations) :
    HEq (selectFormula p hp) (selectFormula q hq) := by
  subst Δ
  cases eq_of_heq same
  rfl

/-- The graph of a selected replacement is the original value graph on selected names. -/
theorem reads_replacement_graph {P Q : PrimitivePresentation.{u}} (u : Interpretation P.theory Q.theory)
    (U : DeclarationContext P) (V : DeclarationContext Q) (h : IsTranslationContextPair u U V)
    (op : Operation (signature U))
    (kept : Declaration.formulaSupport (u.translation.operation ((names U).operation op)).graph ⊆ V.declarations) :
    HEq (selectFormula _ kept) ((restrictedInterpretation u U V h).translation.operation op).graph :=
  (formula_move_heq _ _).symm.trans (heq_of_eq (SelectedInterpretation.operation_graph u U V h op))

/-- The selected identity relation atom is the atom of its retained name on the same variables. -/
theorem reads_named_relation {P : PrimitivePresentation.{u}} (V : DeclarationContext P)
    (r : (signature V).Rel) (kept : Declaration.formulaSupport (namedRelation r.val) ⊆ V.declarations) :
    HEq (selectFormula _ kept) (namedRelation (S := signature V) r) := by
  apply heq_of_eq
  unfold namedRelation
  simp only [selectFormula_atom, selectAtomic_rel, selectRenaming_id]
  rfl

/-- The selected specified-domain atom tests the same retained partial name on its own variables. -/
theorem reads_named_domain {P : PrimitivePresentation.{u}} (V : DeclarationContext P)
    (p : (signature V).Partial) (kept : Declaration.formulaSupport (namedDomain p.val) ⊆ V.declarations) :
    HEq (selectFormula _ kept) (namedDomain (S := signature V) p) := by
  apply heq_of_eq
  unfold namedDomain
  simp only [selectFormula_atom, selectAtomic_domain]
  exact congrArg (fun ρ : Renaming ((signature V).partialArity p).inputs ((signature V).partialArity p).inputs =>
    Formula.atom (Atomic.domain (sig := signature V) p (@ρ)))
    (selectRenaming_id (DeclarationContext.operationInputs (.partialOp p.val) p.property))

/-- Retained named replacements have equal selected formulas whenever their written originals agree. -/
private theorem selected_literal {P : PrimitivePresentation.{u}} {V : DeclarationContext P}
    {Γ Δ : List P.signature.SortType} {p : Formula P.signature Γ} {q : Formula P.signature Δ}
    {Γ' Δ' : List (signature V).SortType} {x : Formula (signature V) Γ'} {y : Formula (signature V) Δ'}
    (e : Γ = Δ) (same : HEq p q) (kept : Declaration.formulaSupport p ⊆ V.declarations)
    (left : HEq (selectFormula p kept) x) (right : ∀ keep : Declaration.formulaSupport q ⊆ V.declarations,
      HEq (selectFormula q keep) y) : HEq x y := by
  have keep := (formula_support_heq (P := P) e same) ▸ kept
  exact left.symm.trans ((select_formula_heq e same kept keep).trans (right keep))

/-- Erasing a selected operation produces a name retained in the original declaration context. -/
private theorem erased_operation_kept {P : PrimitivePresentation.{u}} (U : DeclarationContext P)
    (x : Operation (signature U)) : Declaration.ofOperation ((names U).operation x) ∈ U.declarations := by
  cases x with
  | total n => exact n.property
  | partialOp n => exact n.property
  | quantity n => exact n.property

/-- Select both sides of a literal fixed graph comparison at their respective retained names. -/
private theorem selected_graph_of_literal {P Q : PrimitivePresentation.{u}}
    (u : Interpretation P.theory Q.theory) (U : DeclarationContext P) (V : DeclarationContext Q)
    (h : IsTranslationContextPair u U V) (x : Operation (signature U)) (y : Operation (signature V))
    (s : Operation P.signature) (t : Operation Q.signature)
    (left : (names U).operation x = s) (right : (names V).operation y = t)
    (e : u.onSort s.arity.output :: s.arity.inputs.map u.onSort = t.arity.output :: t.arity.inputs)
    (same : HEq (u.translation.operation s).graph (SharedSignature.primitiveTerm t).graph) :
    HEq ((restrictedInterpretation u U V h).translation.operation x).graph (SharedSignature.primitiveTerm y).graph := by
  subst s t
  let kg := replacement_graph_kept h _ (erased_operation_kept U x)
  exact selected_literal e same kg (reads_replacement_graph u U V h x kg) (selected_primitive_graph V y)

/-- Erasing an operation of the selected source fixed signature gives the source fixed primitive. -/
theorem restricted_shared_left_op (U : D.Ctx) {i k : J} (keep : D.selectedFixedContext U i ≤ D.selectedFixedContext U k)
    (op : Operation (D.selectedFixedSignature U i)) :
    (names (U.val i)).operation ((D.restrictedShared U keep).left.operation op) =
      (D.sharedNames i k).left.operation ((names (D.selectedFixedContext U i)).operation op) := by
  cases op <;> rfl

/-- Erasing its selected target name gives that same fixed primitive in the target theory. -/
theorem restricted_shared_right_op (U : D.Ctx) {i k : J} (keep : D.selectedFixedContext U i ≤ D.selectedFixedContext U k)
    (op : Operation (D.selectedFixedSignature U i)) :
    (names (U.val k)).operation ((D.restrictedShared U keep).right.operation op) =
      (D.sharedNames i k).right.operation ((names (D.selectedFixedContext U i)).operation op) := by
  cases op <;> rfl

include permitted in
/-- On the retained fixed sublanguage the actual restricted translation and
the specified fixed structure agree by evaluation of the original symbols. -/
theorem selectedRepresentative_fixed (U : D.Ctx) (M : Structure D.fixedSignature)
    {i k : J} (f : i ⟶ k) (B : D.SelectedFixedModels U k M) :
    (D.selectedFixedNames U i).restrict ((D.selectedRepresentative U f).pullbackModel B.model).obj =
      D.selectedFixedData U i M := by
  let keep : D.selectedFixedContext U i ≤ D.selectedFixedContext U k :=
    fun d kd => D.retained_fixedName permitted U f d kd
  let c := D.restrictedShared U keep
  let n := D.sharedNames i k
  let u := D.representative f
  let v := D.selectedRepresentative U f
  let a := permitted f
  have h := U.property.1 f
  apply Eq.trans (b := c.right.restrict B.model.obj) _ (D.restricted_shared_target U keep M B)
  apply FixedPrimitiveTranslation.reduct_of_agreement (shared := c) (f := v) B.model (D.restricted_shared_sorts U f keep)
  · intro op
    apply FixedPrimitiveTranslation.agrees_of_heq
    let orig := (names (D.selectedFixedContext U i)).operation op
    let e := fixed_graph_context n u a.sorts orig
    have same := FixedPrimitiveTranslation.graph_heq (List.cons.inj e).2 (List.cons.inj e).1 (a.operation orig)
    exact selected_graph_of_literal u (U.val i) (U.val k) h (c.left.operation op) (c.right.operation op)
      (n.left.operation orig) (n.right.operation orig) (D.restricted_shared_left_op U keep op)
      (D.restricted_shared_right_op U keep op) e same
  · intro r
    apply FixedPrimitiveTranslation.agrees_of_heq
    let x := c.left.onRel r
    let y := c.right.onRel r
    apply selected_literal (FixedPrimitiveTranslation.fixed_inputs _ _ _ (funext a.sorts)
      (n.left.relInputs r.val) (n.right.relInputs r.val)) (a.relation r.val) (SelectedInterpretation.relation_root u _ _ h x)
    · exact (formula_move_heq (SelectedInterpretation.mapped_context u (U.val i) (U.val k) h _
        (DeclarationContext.relationInputs x.val x.property)) _).symm
    · exact reads_named_relation (U.val k) y
  · intro p
    apply FixedPrimitiveTranslation.agrees_of_heq
    let x := c.left.onPartial p
    let y := c.right.onPartial p
    apply selected_literal (FixedPrimitiveTranslation.fixed_inputs _ _ _ (funext a.sorts)
      (congrArg Arity.inputs (n.left.partialArity p.val)) (congrArg Arity.inputs (n.right.partialArity p.val)))
      (a.domain p.val) (SelectedInterpretation.domain_root u _ _ h x)
    · exact (formula_move_heq (SelectedInterpretation.operation_context u (U.val i) (U.val k) h (.partialOp x)) _).symm
    · exact reads_named_domain (U.val k) y

/-- A fixed source map is the transported identity when its sort is identified with a specified target sort. -/
theorem fixes_at_sort {T : Theory.{u}} {S : Signature.{u}} {n : Subsignature S T.signature} {M : Structure S}
    {A B : FixedModel T n M} (h : A ⟶ B) (s : S.SortType) (t : T.signature.SortType) (e : t = n.val.onSort s) :
    ∃ eqn : A.model.obj.carrier t = B.model.obj.carrier t, ∀ x, h.val.hom.hom.onSort t x = cast eqn x := by
  subst t
  exact ⟨(A.carrier_eq s).trans (B.carrier_eq s).symm, FixedModel.Hom.fixes h s⟩

/-- Pullback of objects and every identity-on-fixed-carriers semantic map,
using the same quotient-independent underlying theory functor. -/
noncomputable def selectedFixedPullback (U : D.Ctx) (M : Structure D.fixedSignature)
    {i k : J} (f : i ⟶ k) : D.SelectedFixedModels U k M ⥤ D.SelectedFixedModels U i M where
  obj B := ⟨(D.selectedRepresentative U f).pullbackModel B.model,
    D.selectedRepresentative_fixed permitted U M f B⟩
  map h := FixedModel.Hom.mk
    ((D.selectedRepresentative U f).pullback.map (FixedModel.Hom.modelHom h)) (by
      intro s x
      let keep : D.selectedFixedContext U i ≤ D.selectedFixedContext U k :=
        fun d kd => D.retained_fixedName permitted U f d kd
      obtain ⟨_, fixes⟩ := fixes_at_sort h ((namesOfLE keep).onSort s) _ (D.restricted_shared_sorts U f keep s)
      exact fixes x)
  map_id _ := FixedModel.Hom.ext (Model.hom_ext fun _ _ => rfl)
  map_comp _ _ := FixedModel.Hom.ext (Model.hom_ext fun _ _ => rfl)

/-- The selected fixed-model pullback lifts the actual model-theoretic interpretation. -/
theorem selectedFixedPullback_forget (U : D.Ctx) (M : Structure D.fixedSignature)
    {i k : J} (f : i ⟶ k) :
    D.selectedFixedPullback permitted U M f ⋙ FixedModel.forget =
      FixedModel.forget ⋙ (D.selectedRepresentative U f).pullback := rfl

/-- Fixed models are determined by the underlying model, since the fixed-data equation is a proposition. -/
private theorem fixed_ext {T : Theory.{u}} {S : Signature.{u}} {n : Subsignature S T.signature} {M : Structure S}
    {A B : FixedModel T n M} (eqn : A.model = B.model) : A = B := by
  cases A
  cases B
  cases eqn
  rfl

/-- Equality after forgetting the fixed-data equations determines a functor into fixed models. -/
theorem fixed_functor_ext {C : Type*} [Category* C] {T : Theory.{u}} {S : Signature.{u}}
    {n : Subsignature S T.signature} {M : Structure S} {F G : C ⥤ FixedModel T n M}
    (h : F ⋙ FixedModel.forget = G ⋙ FixedModel.forget) : F = G := by
  refine CategoryTheory.Functor.ext (F := F) (G := G) (fun x => fixed_ext (Functor.congr_obj h x)) ?_
  intro A B f
  apply FixedModel.forget.map_injective
  simp only [Functor.map_comp, eqToHom_map]
  exact Functor.congr_hom h f

/-- The underlying model semantics obeys the unit equation for the chosen representative. -/
theorem selected_pullback_id (U : D.Ctx) (i : J) :
    (D.selectedRepresentative U (𝟙 i)).pullback = 𝟭 _ := by
  change Theory.modelPullback ((D.restrictedTheoryFunctor U).map (𝟙 i)) = _
  rw [(D.restrictedTheoryFunctor U).map_id, Theory.modelPullback_id]
  rfl

/-- The underlying model semantics obeys composition for the chosen representatives. -/
theorem selected_pullback_comp (U : D.Ctx) {i k l : J} (f : i ⟶ k) (g : k ⟶ l) :
    (D.selectedRepresentative U (f ≫ g)).pullback =
      (D.selectedRepresentative U g).pullback ⋙ (D.selectedRepresentative U f).pullback := by
  change Theory.modelPullback ((D.restrictedTheoryFunctor U).map (f ≫ g)) = _
  rw [Functor.map_comp, Theory.modelPullback_comp]
  rfl

/-- The strict contravariant action on fixed set models. -/
noncomputable def fixedTheoryFunctor (U : D.Ctx) (M : Structure D.fixedSignature) : Jᵒᵖ ⥤ Cat where
  obj i := Cat.of (D.SelectedFixedModels U i.unop M)
  map f := (D.selectedFixedPullback permitted U M f.unop).toCatHom
  map_id i := by
    apply congrArg Functor.toCatHom
    apply fixed_functor_ext
    exact congrArg (fun F => FixedModel.forget ⋙ F) (D.selected_pullback_id U i.unop)
  map_comp f g := by
    apply congrArg Functor.toCatHom
    apply fixed_functor_ext
    exact congrArg (fun F => FixedModel.forget ⋙ F) (D.selected_pullback_comp U g.unop f.unop)

/-- The actual fixed-data semantics for each context, over the original indices. -/
noncomputable def fixedSemantics (U : D.Ctx) (M : Structure D.fixedSignature) : TheorySemantics J :=
  (D.fixedTheoryFunctor permitted U M).toPseudoFunctor'

/-- The inverse composition comparison on a fixed model transports along the composition
law of the underlying contravariant functor. -/
theorem fixedSemantics_mapComp_inv_app (U : D.Ctx) (M : Structure D.fixedSignature)
    {i k l : J} (f : i ⟶ k) (g : k ⟶ l) (A : D.SelectedFixedModels U l M) :
    ((D.fixedSemantics permitted U M).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app A =
      eqToHom (congrArg (fun F : Cat.of (D.SelectedFixedModels U l M) ⟶
        Cat.of (D.SelectedFixedModels U i M) => F.toFunctor.obj A)
        ((D.fixedTheoryFunctor permitted U M).map_comp g.op f.op).symm) := by
  simp only [fixedSemantics, Functor.toPseudoFunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app]

/-- Restricting declarations commutes with the theory pullback on fixed
objects, the surviving primitive values, and all identity-on-fixed morphisms. -/
theorem fixedRestriction_pullback_eq {U V : D.Ctx} (inside : U ≤ V) (M : Structure D.fixedSignature)
    {i k : J} (f : i ⟶ k) :
    D.selectedFixedPullback permitted V M f ⋙ D.fixedRestriction inside i M =
      D.fixedRestriction inside k M ⋙ D.selectedFixedPullback permitted U M f := by
  apply fixed_functor_ext
  exact congrArg (fun F => FixedModel.forget ⋙ F) (D.restriction_pullback_eq inside f)

/-- The comparison induced by an equality of functors is the transport in the category of categories. -/
theorem fixed_iso_of_eq {C E : Type j} [Category.{v} C] [Category.{v} E]
    {F G : C ⥤ E} (h : F = G) :
    Cat.Hom.isoMk (eqToIso h) = eqToIso (congrArg Functor.toCatHom h) := by
  cases h
  rfl

/-- The comparison squares for fixed objects and maps form the actual
strong declaration-restriction transformation. -/
noncomputable def fixedContextRestriction {U V : D.Ctx} (inside : U ≤ V) (M : Structure D.fixedSignature) :
    D.fixedSemantics permitted V M ⟶ D.fixedSemantics permitted U M where
  app i := (D.fixedRestriction inside i.as.unop M).toCatHom
  naturality f := Cat.Hom.isoMk (eqToIso (D.fixedRestriction_pullback_eq permitted inside M f.as.unop))
  naturality_naturality := by
    intro a b f g θ
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    have e : θ = 𝟙 _ := Subsingleton.elim _ _
    rw [e]
    simp
  naturality_id := by
    intro X
    simp only [fixedSemantics, fixed_iso_of_eq, Functor.toPseudoFunctor'_mapId,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight, eqToHom_trans]
  naturality_comp := by
    intro X Y Z f g
    simp only [fixedSemantics, fixed_iso_of_eq, Functor.toPseudoFunctor'_mapComp,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
      Bicategory.eqToHom_whiskerRight, eqToHom_trans]

end TheoryPresentationData
end SHIGURE.SemanticChanges

end
