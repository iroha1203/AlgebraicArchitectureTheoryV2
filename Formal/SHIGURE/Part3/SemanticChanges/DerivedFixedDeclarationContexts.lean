import Formal.SHIGURE.Part3.SemanticChanges.FixedDeclarationContexts

/-! # Fixed embeddings commuting by chosen derivations

A shared primitive may be translated to a different expression. Its two
comparison trees lie in the target theory. Declaration restriction selects
these trees, including the required Law leaves, together with the already
chosen translation, unit and composition trees.
-/

open CategoryTheory
open SHIGURE.DeclarationContext.Selected
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u j v

noncomputable section

namespace SHIGURE.SemanticChanges

/-- A two-way derivation between formulas written with reindexed contexts. -/
structure FixedFormulaPair (P : PrimitivePresentation.{u}) {Γ Δ : List P.signature.SortType}
    (p : Formula P.signature Γ) (q : Formula P.signature Δ) where
  /-- The two formulas use corresponding free variable positions. -/
  contextEq : Γ = Δ
  /-- The forward and backward derivations at the common context. -/
  trees : DerivationPair P (p.castContext contextEq) q

/-- Reindexing a literal equality uses the two reflexivity trees. -/
def FixedFormulaPair.ofEq {P : PrimitivePresentation.{u}} {Γ Δ : List P.signature.SortType}
    {p : Formula P.signature Γ} {q : Formula P.signature Δ} (e : Γ = Δ)
    (h : p.castContext e = q) : FixedFormulaPair P p q where
  contextEq := e
  trees := by
    subst q
    exact ⟨.refl _, .refl _⟩

/-- The Part I selection algorithm applied to the two original trees. -/
def DerivationPair.select {P : PrimitivePresentation.{u}} {Γ : List P.signature.SortType}
    {p q : Formula P.signature Γ} (t : DerivationPair P p q) (U : DeclarationContext P)
    (h : t.support ⊆ U.declarations) :=
  let f := DeclarationContext.Selected.selectDerivation t.forward (Set.subset_union_left.trans h)
  let b := DeclarationContext.Selected.selectDerivation t.backward (Set.subset_union_right.trans h)
  (f, b)

/-- Chosen commutation trees of the permitted representative with the two
fixed embeddings, on precisely the shared primitive generators. -/
structure FixedTranslationWitness {P Q : PrimitivePresentation.{u}}
    (shared : SharedSignature P.signature Q.signature) (f : Interpretation P.theory Q.theory) where
  /-- Fixed sorts are mapped to their designated target sorts. -/
  sorts : shared.FixesSorts f.onSort
  /-- Two chosen derivations compare each fixed operation graph. -/
  operation (op : Operation shared.signature) : FixedFormulaPair Q
    (f.translation.operation (shared.left.operation op)).graph
    (SharedSignature.primitiveTerm (shared.right.operation op)).graph
  /-- Two chosen derivations compare each fixed relation. -/
  relation (r : shared.signature.Rel) : FixedFormulaPair Q
    (f.translation.relation (shared.left.onRel r)) (namedRelation (shared.right.onRel r))
  /-- Two chosen derivations compare each designated partial domain. -/
  domain (p : shared.signature.Partial) : FixedFormulaPair Q
    (f.translation.partialDomain (shared.left.onPartial p)) (namedDomain (shared.right.onPartial p))

/-- Retyping equal formulas at their aligned free contexts yields the same formula. -/
private theorem cast_formula_of_heq {S : Signature.{u}} {Γ Δ : List S.SortType}
    {p : Formula S Γ} {q : Formula S Δ} (e : Γ = Δ) (same : HEq p q) : p.castContext e = q := by
  subst Δ
  exact eq_of_heq same

/-- A literal named translation supplies reflexivity at each shared primitive. -/
def FixedPrimitiveTranslation.toWitness {P Q : PrimitivePresentation.{u}}
    {shared : SharedSignature P.signature Q.signature} {f : Interpretation P.theory Q.theory}
    (a : FixedPrimitiveTranslation shared f) : FixedTranslationWitness (P := P) (Q := Q) shared f where
  sorts := a.sorts
  operation op := by
    let e := TheoryPresentationData.fixed_graph_context shared f a.sorts op
    exact FixedFormulaPair.ofEq e (cast_formula_of_heq e
      (FixedPrimitiveTranslation.graph_heq (List.cons.inj e).2 (List.cons.inj e).1 (a.operation op)))
  relation r := by
    let e := FixedPrimitiveTranslation.fixed_inputs _ _ _ (funext a.sorts) (shared.left.relInputs r) (shared.right.relInputs r)
    exact FixedFormulaPair.ofEq e (cast_formula_of_heq e (a.relation r))
  domain p := by
    let e := FixedPrimitiveTranslation.fixed_inputs _ _ _ (funext a.sorts)
      (congrArg Arity.inputs (shared.left.partialArity p)) (congrArg Arity.inputs (shared.right.partialArity p))
    exact FixedFormulaPair.ofEq e (cast_formula_of_heq e (a.domain p))

/-- Soundness of both chosen derivations compares the two written formulas on matching assignments. -/
private theorem pair_agrees {P : PrimitivePresentation.{u}} {Γ Δ : List P.signature.SortType}
    {p : Formula P.signature Γ} {q : Formula P.signature Δ} (w : FixedFormulaPair P p q) (B : Model P.theory) :
    FixedPrimitiveTranslation.Agrees B.obj p q := by
  intro e x y same
  subst Δ
  cases eq_of_heq same
  exact ⟨w.trees.forward.sound B.obj B.property x, w.trees.backward.sound B.obj B.property x⟩

/-- Soundness of the chosen two-way graph, relation and domain derivations. -/
theorem FixedTranslationWitness.pullback_reduct {P Q : PrimitivePresentation.{u}}
    {shared : SharedSignature P.signature Q.signature} {f : Interpretation P.theory Q.theory}
    (w : FixedTranslationWitness (P := P) (Q := Q) shared f) (B : Model Q.theory) :
    shared.left.restrict (f.pullbackModel B).obj = shared.right.restrict B.obj :=
  FixedPrimitiveTranslation.reduct_of_agreement B w.sorts (fun op => pair_agrees (w.operation op) B)
    (fun r => pair_agrees (w.relation r) B) (fun p => pair_agrees (w.domain p) B)

/-- All fixed structures are preserved by the same representative. -/
theorem FixedTranslationWitness.preservesFixedData {P Q : PrimitivePresentation.{u}}
    {shared : SharedSignature P.signature Q.signature} {f : Interpretation P.theory Q.theory}
    (w : FixedTranslationWitness (P := P) (Q := Q) shared f) {closed : shared.IsSubsignature}
    (M : Structure shared.signature) : PreservesFixedData (closed := closed) (data := M) shared f :=
  fun B => (w.pullback_reduct B.model).trans B.fixed

namespace TheoryPresentationData

variable {J : Type j} [Category.{v} J] (D : TheoryPresentationData J)

/-- The original representatives equipped with chosen fixed comparison trees. -/
abbrev DerivedFixedRepresentatives := ∀ {i k : J} (f : i ⟶ k),
  FixedTranslationWitness (P := D.presentation i) (Q := D.presentation k) (D.sharedNames i k) (D.representative f)

variable (W : D.DerivedFixedRepresentatives)

/-- Supports for the two fixed comparison trees at each primitive; a partial
operation has both its value graph and its specified domain. -/
def fixedWitnessSupport {i k : J} (f : i ⟶ k) :
    Declaration D.fixedPresentation → Set (Declaration (D.presentation k))
  | .sort s => {D.fixedDeclarationName k (.sort s)}
  | .total n => ((W f).operation (.total n)).trees.support
  | .relation r => ((W f).relation r).trees.support
  | .partialOp p => ((W f).operation (.partialOp p)).trees.support ∪ ((W f).domain p).trees.support
  | .quantity q => ((W f).operation (.quantity q)).trees.support
  | .law n => nomatch n

/-- Contexts retain comparisons for the fixed declarations they keep, as
well as the chosen representatives and their unit and composition witnesses. -/
abbrev SupportedFixedCtx := {U : D.Ctx // ∀ {i k : J} (f : i ⟶ k)
  (d : Declaration D.fixedPresentation), D.fixedDeclarationName i d ∈ (U.val i).declarations →
    D.fixedWitnessSupport W f d ⊆ (U.val k).declarations}

/-- The full context retains every chosen tree. -/
def fullSupportedFixed : D.SupportedFixedCtx W := ⟨D.full, by
    intro i k f d kept x used
    exact Set.mem_univ x⟩

/-- Both reflexivity derivations introduced by literal equality have only their root's support. -/
private theorem reflexive_support {P : PrimitivePresentation.{u}} {V : DeclarationContext P}
    {Γ Δ : List P.signature.SortType} {p : Formula P.signature Γ} {q : Formula P.signature Δ}
    (e : Γ = Δ) (eqn : p.castContext e = q) (kept : Declaration.formulaSupport p ⊆ V.declarations) :
    (FixedFormulaPair.ofEq (P := P) e eqn).trees.support ⊆ V.declarations := by
  cases e
  subst q
  have one : Declaration.derivation (Derivation.refl (T := P.theory) p) ⊆ V.declarations := by
    change (Declaration.formulaSupport p ∪ Declaration.formula p) ∪ ∅ ⊆ V.declarations
    exact Set.union_subset (Set.union_subset kept (Set.subset_union_right.trans kept)) (Set.empty_subset _)
  exact Set.union_subset one one

/-- Every literal fixed representative yields a tree-supported context on all
of its original admissible declaration families. -/
def strictSupportedFixed (a : D.FixedRepresentatives) (U : D.Ctx) :
    D.SupportedFixedCtx (fun {i k} f => (a f).toWitness (P := D.presentation i) (Q := D.presentation k)) := ⟨U, by
    intro i k f d kept
    let n := D.sharedNames i k
    let u := D.representative f
    have h := U.property.1 f
    have op (x : Operation D.fixedSignature)
        (kx : D.fixedDeclarationName i (Declaration.ofOperation x) ∈ (U.val i).declarations) :
        (((a f).toWitness (P := D.presentation i) (Q := D.presentation k)).operation x).trees.support ⊆
          (U.val k).declarations := by
      rw [D.map_fixed_operation] at kx
      exact reflexive_support _ _ (replacement_graph_kept h _ kx)
    cases d with
    | sort s =>
      apply Set.singleton_subset_iff.mpr
      exact D.retained_fixedName a U f (.sort s) kept
    | total x => exact op (.total x) kept
    | quantity x => exact op (.quantity x) kept
    | relation r => exact reflexive_support _ _ (SelectedInterpretation.relation_root u _ _ h ⟨n.left.onRel r, kept⟩)
    | partialOp p =>
      apply Set.union_subset (op (.partialOp p) kept)
      exact reflexive_support _ _ (SelectedInterpretation.domain_root u _ _ h ⟨n.left.onPartial p, kept⟩)
    | law x => exact nomatch x⟩

variable (U : D.SupportedFixedCtx W)

/-- The target name occurs in the end sequent of the comparison (or is
the image of the source fixed sort). -/
theorem retained_derivedFixedName {i k : J} (f : i ⟶ k) (d : Declaration D.fixedPresentation)
    (h : D.fixedDeclarationName i d ∈ (U.val.val i).declarations) :
    D.fixedDeclarationName k d ∈ (U.val.val k).declarations := by
  let w := W f
  let n := D.sharedNames i k
  have op (x : Operation D.fixedSignature)
      (kx : D.fixedDeclarationName i (Declaration.ofOperation x) ∈ (U.val.val i).declarations) :
      D.fixedDeclarationName k (Declaration.ofOperation x) ∈ (U.val.val k).declarations := by
    have hx := U.property f (Declaration.ofOperation x) kx
    have held : (w.operation x).trees.support ⊆ (U.val.val k).declarations := by
      cases x with
      | total _ => exact hx
      | quantity _ => exact hx
      | partialOp _ => exact Set.subset_union_left.trans hx
    rw [D.map_fixed_operation]
    exact derivation_result (w.operation x).trees.forward (Set.subset_union_left.trans held)
      (primitive_mem_graph (n.right.operation x))
  cases d with
  | sort s => exact U.property f (.sort s) h (Set.mem_singleton _)
  | total x => exact op (.total x) h
  | quantity x => exact op (.quantity x) h
  | partialOp x => exact op (.partialOp x) h
  | relation r =>
    exact derivation_result (w.relation r).trees.forward (Set.subset_union_left.trans (U.property f (.relation r) h))
      (Declaration.relation_mem_atomicSupport (n.right.onRel r) (fun i => i))
  | law n => exact nomatch n

/-- The selected actual graph comparison trees for every retained operation. -/
def selectedFixedOperationTrees {i k : J} (f : i ⟶ k) (op : Operation D.fixedSignature)
    (keep : D.fixedDeclarationName i (Declaration.ofOperation op) ∈ (U.val.val i).declarations) :=
  ((W f).operation op).trees.select (U.val.val k) (by
    have held := U.property f (Declaration.ofOperation op) keep
    cases op with
    | total _ => exact held
    | quantity _ => exact held
    | partialOp _ => exact Set.subset_union_left.trans held)

/-- The selected actual relation comparison trees. -/
def selectedFixedRelationTrees {i k : J} (f : i ⟶ k) (r : D.fixedSignature.Rel)
    (keep : D.fixedDeclarationName i (.relation r) ∈ (U.val.val i).declarations) :=
  ((W f).relation r).trees.select (U.val.val k) (U.property f (.relation r) keep)

/-- The selected comparison for the designated domain of a retained partial operation. -/
def selectedFixedDomainTrees {i k : J} (f : i ⟶ k) (p : D.fixedSignature.Partial)
    (keep : D.fixedDeclarationName i (.partialOp p) ∈ (U.val.val i).declarations) :=
  ((W f).domain p).trees.select (U.val.val k)
    (Set.subset_union_right.trans (U.property f (.partialOp p) keep))

/-- A selected context is determined by the ambient positions obtained by erasing its retention proofs. -/
private theorem root_context {P : PrimitivePresentation.{u}} {V : DeclarationContext P}
    {Γ : List P.signature.SortType} (keep : Declaration.sorts Γ ⊆ V.declarations)
    {Δ : List (signature V).SortType} (same : Δ.map (names V).onSort = Γ) : context Γ keep = Δ :=
  List.map_injective_iff.2 Subtype.val_injective ((map_context Γ keep).trans same.symm)

/-- Selection and root transport commute when a chosen sequent is given at a reindexed context. -/
private theorem select_moved {P : PrimitivePresentation.{u}} {V : DeclarationContext P}
    {Γ Δ : List P.signature.SortType} (p : Formula P.signature Γ) (e : Γ = Δ)
    (k : Declaration.formulaSupport (p.castContext e) ⊆ V.declarations)
    {Ω : List (signature V).SortType} {q : Formula (signature V) Ω}
    (read : ∀ keep : Declaration.formulaSupport p ⊆ V.declarations, HEq (selectFormula p keep) q) :
    HEq (selectFormula (p.castContext e) k) q := by
  cases e
  exact read k

/-- The original forward and backward trees, after selection, compare the two identified root formulas. -/
private theorem agrees_by_trees {S : Theory.{u}} (M : Model S) {Φ Γ Δ : List S.signature.SortType}
    {p q : Formula S.signature Φ} {p' : Formula S.signature Γ} {q' : Formula S.signature Δ}
    (forward : Derivation S p q) (backward : Derivation S q p) (root : Φ = Δ)
    (left : HEq p p') (right : HEq q q') : FixedPrimitiveTranslation.Agrees M.obj p' q' := by
  intro contextEq x y xy
  subst Φ
  cases contextEq
  cases eq_of_heq left
  cases eq_of_heq right
  cases eq_of_heq xy
  exact ⟨forward.sound M.obj M.property x, backward.sound M.obj M.property x⟩

/-- Reading a replacement graph at its ambient name recovers its selected interpretation. -/
private theorem reads_ambient_replacement_graph {P Q : PrimitivePresentation.{u}} (u : Interpretation P.theory Q.theory)
    (U : DeclarationContext P) (V : DeclarationContext Q) (h : IsTranslationContextPair u U V)
    (x : Operation (signature U)) (s : Operation P.signature) (name : (names U).operation x = s)
    (kept : Declaration.formulaSupport (u.translation.operation s).graph ⊆ V.declarations) :
    HEq (selectFormula _ kept) ((restrictedInterpretation u U V h).translation.operation x).graph := by
  subst s
  exact reads_replacement_graph u U V h x kept

/-- Reading a fixed target graph at its ambient name recovers the primitive on the selected variables. -/
private theorem reads_ambient_primitive_graph {P : PrimitivePresentation.{u}} (V : DeclarationContext P)
    (y : Operation (signature V)) (t : Operation P.signature) (name : (names V).operation y = t)
    (kept : Declaration.formulaSupport (SharedSignature.primitiveTerm t).graph ⊆ V.declarations) :
    HEq (selectFormula _ kept) (SharedSignature.primitiveTerm y).graph := by
  subst t
  exact selected_primitive_graph V y kept

/-- Erasing the variables in a selected value graph gives the context of the named ambient primitive. -/
private theorem selected_graph_profile {P : PrimitivePresentation.{u}} (V : DeclarationContext P)
    (y : Operation (signature V)) (t : Operation P.signature) (name : (names V).operation y = t) :
    (y.arity.output :: y.arity.inputs).map (names V).onSort = t.arity.output :: t.arity.inputs := by
  subst t
  exact congrArg (fun a : Arity _ => a.output :: a.inputs) ((names V).operationArity y)

/-- Soundness in the selected presentation compares the original restricted
representative with the prescribed structure on the surviving shared names. -/
theorem derivedRepresentative_fixed (M : Structure D.fixedSignature)
    {i k : J} (f : i ⟶ k) (B : D.SelectedFixedModels U.val k M) :
    (D.selectedFixedNames U.val i).restrict ((D.selectedRepresentative U.val f).pullbackModel B.model).obj =
      D.selectedFixedData U.val i M := by
  let keep : D.selectedFixedContext U.val i ≤ D.selectedFixedContext U.val k :=
    fun d kd => D.retained_derivedFixedName W U f d kd
  let c := D.restrictedShared U.val keep
  let n := D.sharedNames i k
  let u := D.representative f
  let v := D.selectedRepresentative U.val f
  let w := W f
  have h := U.val.property.1 f
  apply Eq.trans (b := c.right.restrict B.model.obj) _ (D.restricted_shared_target U.val keep M B)
  apply FixedPrimitiveTranslation.reduct_of_agreement (shared := c) (f := v) B.model (D.restricted_shared_sorts U.val f keep)
  · intro op
    let orig := (names (D.selectedFixedContext U.val i)).operation op
    have retained : D.fixedDeclarationName i (Declaration.ofOperation orig) ∈ (U.val.val i).declarations := by
      cases op with
      | total n => exact n.property
      | quantity n => exact n.property
      | partialOp n => exact n.property
    let trees := D.selectedFixedOperationTrees W U f orig retained
    apply agrees_by_trees B.model trees.1 trees.2
    · exact root_context _ (selected_graph_profile (U.val.val k) (c.right.operation op)
        (n.right.operation orig) (D.restricted_shared_right_op U.val keep op))
    · apply select_moved (u.translation.operation (n.left.operation orig)).graph (w.operation orig).contextEq
      exact reads_ambient_replacement_graph u (U.val.val i) (U.val.val k) h (c.left.operation op)
        (n.left.operation orig) (D.restricted_shared_left_op U.val keep op)
    · exact reads_ambient_primitive_graph (U.val.val k) (c.right.operation op)
        (n.right.operation orig) (D.restricted_shared_right_op U.val keep op) _
  · intro r
    let l := c.left.onRel r
    let t := c.right.onRel r
    let trees := D.selectedFixedRelationTrees W U f r.val r.property
    apply agrees_by_trees B.model trees.1 trees.2
    · exact root_context _ ((names (U.val.val k)).relInputs t)
    · apply select_moved _ (w.relation r.val).contextEq
      intro kp
      exact (formula_move_heq (SelectedInterpretation.mapped_context u (U.val.val i) (U.val.val k) h _
        (DeclarationContext.relationInputs l.val l.property)) _).symm
    · exact reads_named_relation (U.val.val k) t _
  · intro p
    let l := c.left.onPartial p
    let t := c.right.onPartial p
    let trees := D.selectedFixedDomainTrees W U f p.val p.property
    apply agrees_by_trees B.model trees.1 trees.2
    · exact root_context _ (congrArg Arity.inputs ((names (U.val.val k)).partialArity t))
    · apply select_moved _ (w.domain p.val).contextEq
      intro kp
      exact (formula_move_heq (SelectedInterpretation.operation_context u (U.val.val i) (U.val.val k) h (.partialOp l)) _).symm
    · exact reads_named_domain (U.val.val k) t _

/-- The actual pullback for a tree-supported fixed structure. -/
def derivedFixedPullback (M : Structure D.fixedSignature) {i k : J} (f : i ⟶ k) :
    D.SelectedFixedModels U.val k M ⥤ D.SelectedFixedModels U.val i M where
  obj B := ⟨(D.selectedRepresentative U.val f).pullbackModel B.model, D.derivedRepresentative_fixed W U M f B⟩
  map h := FixedModel.Hom.mk
    ((D.selectedRepresentative U.val f).pullback.map (FixedModel.Hom.modelHom h)) (by
      intro s x
      let keep : D.selectedFixedContext U.val i ≤ D.selectedFixedContext U.val k :=
        fun d kd => D.retained_derivedFixedName W U f d kd
      obtain ⟨_, fixes⟩ := fixes_at_sort h ((namesOfLE keep).onSort s) _ (D.restricted_shared_sorts U.val f keep s)
      exact fixes x)
  map_id _ := FixedModel.Hom.ext (Model.hom_ext fun _ _ => rfl)
  map_comp _ _ := FixedModel.Hom.ext (Model.hom_ext fun _ _ => rfl)

/-- The underlying functor still uses the selected original representative. -/
theorem derivedFixedPullback_forget (M : Structure D.fixedSignature) {i k : J} (f : i ⟶ k) :
    D.derivedFixedPullback W U M f ⋙ FixedModel.forget =
      FixedModel.forget ⋙ (D.selectedRepresentative U.val f).pullback := rfl

/-- The original indices act on fixed models by their chosen representatives. -/
def derivedFixedTheoryFunctor (M : Structure D.fixedSignature) : Jᵒᵖ ⥤ Cat where
  obj i := Cat.of (D.SelectedFixedModels U.val i.unop M)
  map f := (D.derivedFixedPullback W U M f.unop).toCatHom
  map_id i := by
    apply congrArg Functor.toCatHom
    apply fixed_functor_ext
    exact congrArg (fun F => FixedModel.forget ⋙ F) (D.selected_pullback_id U.val i.unop)
  map_comp f g := by
    apply congrArg Functor.toCatHom
    apply fixed_functor_ext
    exact congrArg (fun F => FixedModel.forget ⋙ F) (D.selected_pullback_comp U.val g.unop f.unop)

/-- Set semantics with fixed commutation up to chosen derivation. -/
def derivedFixedSemantics (M : Structure D.fixedSignature) : TheorySemantics J :=
  (D.derivedFixedTheoryFunctor W U M).toPseudoFunctor'

/-- The inverse composition comparison on a model with derivably fixed data transports along the composition
law of the underlying contravariant functor. -/
theorem derivedFixedSemantics_mapComp_inv_app (M : Structure D.fixedSignature)
    {i k l : J} (f : i ⟶ k) (g : k ⟶ l) (A : D.SelectedFixedModels U.val l M) :
    ((D.derivedFixedSemantics W U M).mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app A =
      eqToHom (congrArg (fun F : Cat.of (D.SelectedFixedModels U.val l M) ⟶
        Cat.of (D.SelectedFixedModels U.val i M) => F.toFunctor.obj A)
        ((D.derivedFixedTheoryFunctor W U M).map_comp g.op f.op).symm) := by
  simp only [derivedFixedSemantics, Functor.toPseudoFunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app]

/-- Restriction reads precisely the surviving declarations on both sides of pullback. -/
theorem derivedRestriction_pullback_eq {U V : D.SupportedFixedCtx W} (h : U ≤ V)
    (M : Structure D.fixedSignature) {i k : J} (f : i ⟶ k) :
    D.derivedFixedPullback W V M f ⋙ D.fixedRestriction (U := U.val) (V := V.val) h i M =
      D.fixedRestriction (U := U.val) (V := V.val) h k M ⋙ D.derivedFixedPullback W U M f := by
  apply fixed_functor_ext
  exact congrArg (fun F => FixedModel.forget ⋙ F) (D.restriction_pullback_eq (U := U.val) (V := V.val) h f)

/-- The actual fixed-model restriction with its derived pullback squares. -/
def derivedFixedContextRestriction {U V : D.SupportedFixedCtx W} (h : U ≤ V)
    (M : Structure D.fixedSignature) : D.derivedFixedSemantics W V M ⟶ D.derivedFixedSemantics W U M where
  app i := (D.fixedRestriction (U := U.val) (V := V.val) h i.as.unop M).toCatHom
  naturality f := Cat.Hom.isoMk (eqToIso (D.derivedRestriction_pullback_eq W h M f.as.unop))
  naturality_naturality := by
    intro a b f g θ
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    have e : θ = 𝟙 _ := Subsingleton.elim _ _
    rw [e]
    simp
  naturality_id := by
    intro X
    simp only [derivedFixedSemantics, fixed_iso_of_eq, Functor.toPseudoFunctor'_mapId,
      Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight, eqToHom_trans]
  naturality_comp := by
    intro X Y Z f g
    simp only [derivedFixedSemantics, fixed_iso_of_eq, Functor.toPseudoFunctor'_mapComp,
      Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, Bicategory.whiskerLeft_eqToHom,
      Bicategory.eqToHom_whiskerRight, eqToHom_trans]

end TheoryPresentationData
end SHIGURE.SemanticChanges
end
