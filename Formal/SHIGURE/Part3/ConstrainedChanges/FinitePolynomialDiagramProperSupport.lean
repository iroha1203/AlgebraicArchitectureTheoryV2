import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationContextExamples
import Formal.SHIGURE.Part3.SemanticChanges.SetChosenInterpretations
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveBasicExamples

/-! # Original tree support for a proper finite polynomial diagram

Explicit original derivation pairs supply the unit, composition and named
comparison data of a finite diagram before context selection. The rich
input retains mix, zero, nested quantity and its required Law. Its original
vertex models and authored trees satisfy `proper_closed` at `properU`.

## Implementation notes

The proof pairs retain the supplied inference trees used by declaration
support. Their Boolean reader reflects membership of the omitted observation
in the original support set. Structural readouts preserve each original
node under endpoint transport and canonical required-Law reindexing.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichFixtureCanonical

open CategoryTheory DeclarationContext SemanticChanges.SetTheory Translation

universe u v

/-- Concrete forward/backward trees; this is only the existing product type. -/
private abbrev Trees (T : Theory.{u}) {Γ : List T.signature.SortType}
    (p q : Formula T.signature Γ) := Derivation T p q × Derivation T q p

/-- Reflexivity chooses exactly the two literal reflexivity nodes. -/
private def treesRefl {T : Theory.{u}} {Γ : List T.signature.SortType}
    (p : Formula T.signature Γ) : Trees T p p := ⟨.refl p, .refl p⟩

/-- Reverse the same stored trees; do not choose new derivations. -/
private def treesSymm {T : Theory.{u}} {Γ : List T.signature.SortType}
    {p q : Formula T.signature Γ} (a : Trees T p q) : Trees T q p := ⟨a.2,a.1⟩

/-- Compose the original trees using exactly two cut nodes. -/
private def treesTrans {T : Theory.{u}} {Γ : List T.signature.SortType}
    {p q r : Formula T.signature Γ} (a : Trees T p q) (b : Trees T q r) : Trees T p r :=
  ⟨.cut a.1 b.1, .cut b.2 a.2⟩

/-- Rename both stored trees by the same original positional map. -/
private def treesRename {T : Theory.{u}} {Γ Δ : List T.signature.SortType}
    {p q : Formula T.signature Γ} (a : Trees T p q) (ρ : Renaming Γ Δ) :
    Trees T (p.rename ρ) (q.rename ρ) := ⟨.rename ρ a.1, .rename ρ a.2⟩

/-- Retype contexts without changing the stored inference-tree choices. -/
private def treesCast {T : Theory.{u}} {Γ Δ : List T.signature.SortType}
    {p q : Formula T.signature Γ} (a : Trees T p q) (same : Γ = Δ) :
    Trees T (p.castContext same) (q.castContext same) :=
  ⟨a.1.castContext same, a.2.castContext same⟩

/-- Conjunction uses the existing concrete andMono constructors. -/
private def treesConj {T : Theory.{u}} {Γ : List T.signature.SortType}
    {p q r z : Formula T.signature Γ} (a : Trees T p q) (b : Trees T r z) :
    Trees T (p.conj r) (q.conj z) := ⟨a.1.andMono b.1, a.2.andMono b.2⟩

/-- Disjunction uses the existing concrete orMono constructors. -/
private def treesDisj {T : Theory.{u}} {Γ : List T.signature.SortType}
    {p q r z : Formula T.signature Γ} (a : Trees T p q) (b : Trees T r z) :
    Trees T (p.disj r) (q.disj z) := ⟨a.1.orMono b.1, a.2.orMono b.2⟩

/-- Bind one original variable using the actual existsMono proof trees. -/
private def treesEx {T : Theory.{u}} {Γ : List T.signature.SortType} {s : T.signature.SortType}
    {p q : Formula T.signature (s :: Γ)} (a : Trees T p q) : Trees T p.ex q.ex :=
  ⟨a.1.existsMono, a.2.existsMono⟩

/-- Bind the original finite witness block without any Nonempty elimination. -/
private def treesExistsMany {T : Theory.{u}} {Γ Λ : List T.signature.SortType}
    {p q : Formula T.signature (Λ ++ Γ)} (a : Trees T p q) :
    Trees T (Formula.existsMany Λ p) (Formula.existsMany Λ q) :=
  ⟨a.1.existsManyMono, a.2.existsManyMono⟩

/-- Conjoin the supplied positional pairs, retaining the empty conjunction case. -/
private def treesConjoin {T : Theory.{u}} {Γ : List T.signature.SortType}
    {Λ : List T.signature.SortType} {p q : ∀ {s}, Var Λ s → Formula T.signature Γ}
    (h : ∀ {s} (i : Var Λ s), Trees T (p i) (q i)) :
    Trees T (Formula.conjoin Λ p) (Formula.conjoin Λ q) := by
  induction Λ with
  | nil => exact treesRefl _
  | cons s Λ ih => exact treesConj (h Var.here) (ih (fun i => h (.there i)))

/-- Data-valued version of Var.forall_mapSorts; the existing theorem is Prop-only.
No inverse sort function or sort injectivity is used. -/
private def dataMapSorts {S T : Type u} {Γ : List S} (f : S → T)
    {C : ∀ {s}, Var (Γ.map f) s → Type v}
    (h : ∀ {s} (i : Var Γ s), C (i.mapSorts f)) : ∀ {t} (i : Var (Γ.map f) t), C i := by
  induction Γ with
  | nil => intro t i; exact nomatch i
  | cons s Γ ih =>
    intro t i
    cases i with
    | here => exact h .here
    | there i => exact ih (C := fun j => C (.there j)) (fun j => h (.there j)) i

/-- Keep the actual two trees built by StrictArguments:225–244, before its
final packaging into Nonempty. This constructor has no context-U argument. -/
private def sequentialWitnessTrees {T : Theory.{u}} {Γ : List T.signature.SortType}
    (Λ : List T.signature.SortType)
    (condition : ∀ {s}, Var Λ s → Formula T.signature (s :: Γ))
    (body : Formula T.signature (Λ ++ Γ)) :
    Trees T (Formula.sequentialWitnesses Λ condition body)
      (Formula.existsMany Λ ((Formula.witnessConjunction Λ condition).conj body)) := by
  let premises := (Formula.witnessConjunction Λ condition).conj body
  let seq := Formula.sequentialWitnesses Λ condition body
  let values : Renaming Λ (Λ ++ Γ) := Var.inLeft Γ
  let lift : Renaming Γ (Λ ++ Γ) := Var.shift Λ
  have useWitnesses : Derivation T premises ((Formula.existsMany Λ premises).rename lift) := by
    simpa only [values, lift, Renaming.append_blocks, Formula.rename_id] using
      (Derivation.existsManyIntroAlong (T := T) values lift premises)
  have forward : Derivation T seq (Formula.existsMany Λ premises) :=
    .cut (.andIntro (.truth _) (.refl _))
      (Derivation.sequentialElimWith Λ condition (.cut (.andRight _ _) useWitnesses))
  have reintroduce : Derivation T premises (seq.rename lift) := by
    simpa only [values, lift, Renaming.append_blocks, Formula.rename_id] using
      (Derivation.sequentialIntro (T := T) Λ condition body values lift)
  exact ⟨forward, Derivation.existsManyElim reintroduce⟩

/-- The original strict-witness comparison as concrete trees, not an arbitrary
pair extracted from strictGraph_equivalent. -/
private def strictGraphTrees {T : Theory.{u}} {Γ E Λ : List T.signature.SortType}
    {s : T.signature.SortType} (replacement : Term T.signature Λ s)
    (args : ∀ {t}, Var Λ t → Term T.signature Γ t)
    (ambient : Renaming Γ E) (y : Var E s) :
    Trees T ((replacement.applyStrict args).graphAt ambient y)
      (Formula.existsMany Λ
        ((Formula.conjoin Λ fun i => (args i).graphAt
          (Renaming.comp (Var.shift Λ) ambient) (i.inLeft E)).conj
          (replacement.graphAt (Var.inLeft E) (y.shift Λ)))) := by
  rw [Term.applyStrict_eq_letArguments, Term.letArguments_graphAt]
  have compare := sequentialWitnessTrees (T := T) Λ
    (fun i => (args i).graphAt (fun j => .there (ambient j)) .here)
    ((replacement.rename (Var.inLeft Γ)).graphAt (Renaming.liftMany ambient Λ) (y.shift Λ))
  have sameBody :
      @Renaming.comp T.signature.SortType Λ (Λ ++ Γ) (Λ ++ E)
        (Renaming.liftMany ambient Λ) (Var.inLeft Γ) = (fun {_} i => i.inLeft E) := by
    funext t i
    exact Renaming.liftMany_inLeft ambient i
  simpa only [Formula.witnessConjunction_eq_conjoin, Term.graphAt_rename,
    Term.graphAt_renameTerm, sameBody] using compare

/-- Every translated value graph carries the explicit recursively constructed
pair; strict arguments, binders and repeated positions are retained. -/
private def graphAtTrees {S T : Theory.{u}} {f : S.signature.SortType → T.signature.SortType}
    (tr : Translation S.signature T.signature f)
    {Γ : List S.signature.SortType} {s : S.signature.SortType} (t : Term S.signature Γ s) :
    ∀ {E : List S.signature.SortType} (ambient : Renaming Γ E) (out : Var E s),
      Trees T ((tr.term t).graphAt (ambient.mapSorts f) (out.mapSorts f))
        (tr.formula (t.graphAt ambient out)) := by
  induction t with
  | var i =>
    intro E ambient out
    simp only [term_var, Term.graphAt_var, formula_atom, atomic_eq, Renaming.mapSorts_apply]
    exact treesRefl _
  | @app Γ op args ih =>
    intro E ambient out
    let Λ := op.arity.inputs
    let images : ∀ {s}, Var (Λ.map f) s → Term T.signature (Γ.map f) s :=
      Var.reindex f (fun i => tr.term (args i))
    have strict := strictGraphTrees (T := T) (tr.operation op) images
      (ambient.mapSorts f) (out.mapSorts f)
    rw [term_app]
    refine treesTrans strict ?_
    simp only [Term.graphAt_app, formula_existsMany, formula_conj, Formula.rename_conj]
    apply treesExistsMany
    apply treesConj
    · rw [formula_conjoin, Formula.rename_conjoin]
      apply treesConjoin
      refine @dataMapSorts _ _ Λ f (fun {_} i =>
        Trees T
          ((images i).graphAt (Renaming.comp (Var.shift (Λ.map f)) (ambient.mapSorts f))
            (i.inLeft (E.map f)))
          ((Var.reindex f (C := fun _ => Formula T.signature ((Λ ++ E).map f))
            (fun j => tr.formula ((args j).graphAt (Renaming.comp (Var.shift Λ) ambient)
              (j.inLeft E))) i).rename (Renaming.mapAppend f Λ))) ?_
      intro s i
      simp only [images, Var.reindex_mapSorts]
      have same := ih i (Renaming.comp (Var.shift Λ) ambient) (i.inLeft E)
      simpa only [Term.graphAt_rename, Renaming.mapAppend_comp_mapSorts_shift,
        Renaming.mapAppend_inLeft] using treesRename same (Renaming.mapAppend f Λ)
    · simp only [formula_atom, atomic_graphAt, Term.graphAt_rename,
        Renaming.mapAppend_comp_mapSorts_inLeft, Renaming.mapAppend_shift]
      exact treesRefl _
  | @letBind Γ b s init body hi hb =>
    intro E ambient out
    have shifted :
        @Renaming.mapSorts S.signature.SortType T.signature.SortType Γ (b :: E) f
          (fun i => Var.there (ambient i)) =
          (fun {_} i => Var.there (t := f b) ((ambient.mapSorts f) i)) := by
      apply Renaming.ext_mapSorts f
      intro t i
      simp only [Renaming.mapSorts_apply]
      rfl
    simp only [term_letBind, Term.graphAt_letBind, formula_ex, formula_conj]
    apply treesEx
    apply treesConj
    · simpa only [shifted, Var.mapSorts_here] using hi (fun i => .there (ambient i)) .here
    · simpa only [Renaming.mapSorts_lift, Var.mapSorts_there] using hb (Renaming.lift ambient) (.there out)

/-- Canonical graph specialization uses the same positional body. -/
private def graphTrees {S T : Theory.{u}} {f : S.signature.SortType → T.signature.SortType}
    (tr : Translation S.signature T.signature f)
    {Γ : List S.signature.SortType} {s : S.signature.SortType} (t : Term S.signature Γ s) :
    Trees T (tr.term t).graph (tr.formula t.graph) := by
  simpa only [Term.graph_eq_graphAt, Renaming.mapSorts_there, Var.mapSorts_here] using
    graphAtTrees tr t (fun i => .there i) .here

/-- Composite atomic translation uses graphTrees, with no erased-equivalence choice. -/
private def compAtomicTrees {S T U : Theory.{u}}
    {f : S.signature.SortType → T.signature.SortType} {g : T.signature.SortType → U.signature.SortType}
    (v : Translation T.signature U.signature g) (a : Translation S.signature T.signature f)
    {Γ : List S.signature.SortType} (p : Atomic S.signature Γ) :
    Trees U ((v.comp a).atomic p)
      ((v.formula (a.atomic p)).castContext List.map_map) := by
  cases p with
  | eq x y =>
    simp only [atomic_eq, formula_atom, Formula.castContext_eq_rename, Formula.rename_atom,
      Atomic.rename_eq, Renaming.castContext_mapSorts_twice]
    exact treesRefl _
  | rel r inputs =>
    simp only [atomic_rel, comp_relation, formula_rename]
    rw [Formula.rename_castContext_comm _ _ _ _ _ (Renaming.castContext_comp_mapSorts_twice f g inputs)]
    exact treesRefl _
  | domain p inputs =>
    simp only [atomic_domain, comp_partialDomain, formula_rename]
    rw [Formula.rename_castContext_comm _ _ _ _ _ (Renaming.castContext_comp_mapSorts_twice f g inputs)]
    exact treesRefl _
  | graph op inputs y =>
    simp only [atomic_graph, comp_operation, Term.castContext_graph, formula_rename]
    have natural := Renaming.castContext_comp_mapSorts_twice f g (Renaming.cons y inputs)
    simp only [Renaming.mapSorts_cons] at natural
    simp only [Renaming.mapSorts_cons]
    rw [← Formula.rename_castContext_comm _ _ _ _ _ natural]
    exact treesCast (treesRename (graphTrees v (a.operation op)) _) _

/-- Formula recursion retains explicit trees under every positive constructor. -/
private def compFormulaTrees {S T U : Theory.{u}}
    {f : S.signature.SortType → T.signature.SortType} {g : T.signature.SortType → U.signature.SortType}
    (v : Translation T.signature U.signature g) (a : Translation S.signature T.signature f)
    {Γ : List S.signature.SortType} (p : Formula S.signature Γ) :
    Trees U ((v.comp a).formula p)
      ((v.formula (a.formula p)).castContext List.map_map) := by
  induction p with
  | atom p => exact compAtomicTrees v a p
  | truth => simp only [formula_truth, Formula.castContext_truth]; exact treesRefl _
  | falsehood => simp only [formula_falsehood, Formula.castContext_falsehood]; exact treesRefl _
  | conj p q hp hq => simpa only [formula_conj, Formula.castContext_conj] using treesConj hp hq
  | disj p q hp hq => simpa only [formula_disj, Formula.castContext_disj] using treesDisj hp hq
  | ex p ih => simpa only [formula_ex, Formula.castContext_ex] using treesEx ih

/-- Identity's existing Type-valued formula trees are retyped canonically. -/
private def identityFormulaCastTrees {T : Theory.{u}} {Γ : List T.signature.SortType}
    (p : Formula T.signature Γ) :
    Trees T ((Translation.identity T.signature).formula p)
      (p.castContext (List.map_id Γ).symm) := by
  have d := Translation.identityFormula T p
  change Trees T ((Translation.identity T.signature).formula p)
    (p.rename (fun i => i.mapSorts id)) at d
  simpa only [Renaming.mapSorts_id_eq_castContext, ← Formula.castContext_eq_rename] using d

/-- Translate the exact two supplied trees using the existing Type-valued translator. -/
private def translateTrees {S T : Theory.{u}} (I : Interpretation S T)
    {Γ : List S.signature.SortType} {p q : Formula S.signature Γ} (d : Trees S p q) :
    Trees T (I.translation.formula p) (I.translation.formula q) :=
  ⟨I.translateDerivation d.1, I.translateDerivation d.2⟩

/-- Right unitor formula trees; exact counterpart of PositiveLogic:178–184. -/
private def rightUnitFormulaTrees {S T : Theory.{u}} (I : Interpretation S T)
    {Γ : List S.signature.SortType} (p : Formula S.signature Γ) :
    Trees T ((I.comp (Interpretation.identity S)).translation.formula p)
      (I.translation.formula p) := by
  refine treesTrans (compFormulaTrees I.translation (Interpretation.identity S).translation p) ?_
  have d := translateTrees I (identityFormulaCastTrees p)
  simpa only [Translation.formula_castContext, Formula.castContext_trans, Formula.castContext_self] using
    treesCast d (List.map_map (l := Γ) (g := I.onSort) (f := id))

/-- Left unitor formula trees; exact counterpart of PositiveLogic:187–193. -/
private def leftUnitFormulaTrees {S T : Theory.{u}} (I : Interpretation S T)
    {Γ : List S.signature.SortType} (p : Formula S.signature Γ) :
    Trees T (((Interpretation.identity T).comp I).translation.formula p)
      (I.translation.formula p) := by
  refine treesTrans (compFormulaTrees (Interpretation.identity T).translation I.translation p) ?_
  have d := identityFormulaCastTrees (I.translation.formula p)
  simpa only [Formula.castContext_trans, Formula.castContext_self] using
    treesCast d (List.map_map (l := Γ) (g := id) (f := I.onSort))

/-- Retype only the written endpoints of the same two authored trees. -/
private def treesEndpoints {T : Theory.{u}} {Γ : List T.signature.SortType}
    {p q p' q' : Formula T.signature Γ} (hp : p = p') (hq : q = q')
    (d : Trees T p q) : Trees T p' q' := by
  cases hp
  cases hq
  exact d

/-- Lift explicit all-formula trees to the existing ComparisonWitness fields. -/
private def witnessFromFormulaTrees {P Q : PrimitivePresentation.{u}}
    {I K : Interpretation P.theory Q.theory} (sorts : I.onSort = K.onSort)
    (all : ∀ {Γ : List P.signature.SortType} (p : Formula P.signature Γ),
      Trees Q.theory ((sorts ▸ I.translation).formula p) (K.translation.formula p)) :
    ComparisonWitness I K where
  sorts := sorts
  operation op := by
    let p : Formula P.signature (op.arity.output :: op.arity.inputs) :=
      .atom (.graph op (fun i => .there i) .here)
    have endpoint (tr : Translation P.signature Q.signature K.onSort) :
        tr.formula p = (tr.operation op).graph := by
      simp only [p, Translation.formula_atom, Translation.atomic_graphAt,
        Renaming.mapSorts_there, Var.mapSorts_here, Term.graph_eq_graphAt]
    exact treesEndpoints (endpoint (sorts ▸ I.translation)) (endpoint K.translation) (all p)
  relation r := by
    let p : Formula P.signature (P.signature.relInputs r) := .atom (.rel r (fun i => i))
    have endpoint (tr : Translation P.signature Q.signature K.onSort) :
        tr.formula p = tr.relation r := by
      simp only [p, Translation.formula_atom, Translation.atomic_rel,
        Renaming.mapSorts_id, Formula.rename_id]
    exact treesEndpoints (endpoint (sorts ▸ I.translation)) (endpoint K.translation) (all p)
  partialDomain q := by
    let p : Formula P.signature (P.signature.partialArity q).inputs := .atom (.domain q (fun i => i))
    have endpoint (tr : Translation P.signature Q.signature K.onSort) :
        tr.formula p = tr.partialDomain q := by
      simp only [p, Translation.formula_atom, Translation.atomic_domain,
        Renaming.mapSorts_id, Formula.rename_id]
    exact treesEndpoints (endpoint (sorts ▸ I.translation)) (endpoint K.translation) (all p)

/-- The stored-path concatenation comparison needs the reverse right unitor. -/
private def rightUnitWitness {P Q : PrimitivePresentation.{u}}
    (I : Interpretation P.theory Q.theory) :
    ComparisonWitness I (I.comp (Interpretation.identity P.theory)) :=
  witnessFromFormulaTrees rfl (fun p => treesSymm (rightUnitFormulaTrees I p))

/-- The stored-path concatenation comparison needs the reverse left unitor. -/
private def leftUnitWitness {P Q : PrimitivePresentation.{u}}
    (I : Interpretation P.theory Q.theory) :
    ComparisonWitness I ((Interpretation.identity Q.theory).comp I) :=
  witnessFromFormulaTrees rfl (fun p => treesSymm (leftUnitFormulaTrees I p))

/-- Authored reflexive named comparisons contain exactly these two refl nodes. -/
private def namedReflexiveWitness {P Q : PrimitivePresentation.{u}}
    (I : Interpretation P.theory Q.theory) : ComparisonWitness I I where
  sorts := rfl
  operation _ := ⟨.refl _, .refl _⟩
  relation _ := ⟨.refl _, .refl _⟩
  partialDomain _ := ⟨.refl _, .refl _⟩

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichFixtureCanonical

-- All checks below reflect the ORIGINAL declaration-support predicate exactly.
namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory DeclarationContext SemanticChanges.SetTheory
  PolynomialRealizations RichFixtureCanonical

/-- The original rich presentation supplies the exact primitive and required-Law names. -/
private abbrev RP : PrimitivePresentation :=
  SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.presentation
/-- The original proper context retains every sort and Law while omitting observation. -/
private abbrev proper : DeclarationContext RP :=
  SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.properContext

/-- Only the omitted observation primitive is tested; every sort and Law remains retained. -/
private def formulaObserves : {Γ : List RP.signature.SortType} → Formula RP.signature Γ → Bool
  | _, .atom (.eq _ _) => false
  | _, .atom (.rel r _) => nomatch r
  | _, .atom (.domain p _) => nomatch p
  | _, .atom (.graph (.total f) _ _) => match f with
      | .mix => false | .zero => false | .observe => true
  | _, .atom (.graph (.quantity _) _ _) => false
  | _, .atom (.graph (.partialOp p) _ _) => nomatch p
  | _, .truth => false
  | _, .falsehood => false
  | _, .conj p q => formulaObserves p || formulaObserves q
  | _, .disj p q => formulaObserves p || formulaObserves q
  | _, .ex p => formulaObserves p

/-- An observation-total declaration cannot be a free carrier-sort declaration. -/
private theorem observe_not_sorts (Γ : List RP.signature.SortType) :
    Declaration.total ActualModelExamples.Total.observe ∉ Declaration.sorts (P := RP) Γ := by
  rintro ⟨s, _, bad⟩
  cases bad

/-- The Boolean is exactly membership of the omitted declaration, not an approximation. -/
private theorem formulaObserves_iff {Γ : List RP.signature.SortType} (p : Formula RP.signature Γ) :
    formulaObserves p = true ↔
      Declaration.total ActualModelExamples.Total.observe ∈ Declaration.formula (P := RP) p := by
  induction p with
  | atom a =>
    cases a with
    | eq x y => simp [formulaObserves, Declaration.formula, Declaration.atomic]
    | rel r xs => nomatch r
    | domain p xs => nomatch p
    | graph op xs y =>
      cases op with
      | total f => cases f <;> simp [formulaObserves, Declaration.formula, Declaration.atomic, Declaration.ofOperation]
      | quantity q => simp [formulaObserves, Declaration.formula, Declaration.atomic, Declaration.ofOperation]
      | partialOp p => nomatch p
  | truth => simp [formulaObserves, Declaration.formula]
  | falsehood => simp [formulaObserves, Declaration.formula]
  | conj p q hp hq => simp [formulaObserves, Declaration.formula, hp, hq]
  | disj p q hp hq => simp [formulaObserves, Declaration.formula, hp, hq]
  | ex p ih => simp [formulaObserves, Declaration.formula, ih]

/-- Read every actual inference node and its written endpoint formulas. Required
Law nodes add Law declarations, never the omitted total declaration. -/
private def treeObserves : {Γ : List RP.signature.SortType} → {p q : Formula RP.signature Γ} →
    Derivation RP.theory p q → Bool
  | _, p, q, d => (formulaObserves p || formulaObserves q) || match d with
    | .cut a b | .andIntro a b | .orElim a b => treeObserves a || treeObserves b
    | .rename _ a | .existsElim a => treeObserves a
    | .required _ | .graph _ | .refl _ | .truth _ | .falsehood _ |
      .andLeft _ _ | .andRight _ _ | .orLeft _ _ | .orRight _ _ |
      .existsIntro _ _ | .eqRefl _ | .eqSubst _ _ _ => false

/-- Retyping only the endpoints preserves the first exact stored tree reader. -/
private theorem treeObserves_treesEndpoints_fst {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (d : Trees RP.theory p q) :
    treeObserves ((treesEndpoints hp hq d).1) = treeObserves d.1 := by
  cases hp
  cases hq
  rfl

/-- Retyping only the endpoints preserves the second exact stored tree reader. -/
private theorem treeObserves_treesEndpoints_snd {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (d : Trees RP.theory p q) :
    treeObserves ((treesEndpoints hp hq d).2) = treeObserves d.2 := by
  cases hp
  cases hq
  rfl

/-- An arbitrary equality proof between the two indexed derivation types
cannot affect the reader once its actual endpoint equalities are discharged. -/
private theorem treeObserves_cast_raw {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Derivation RP.theory p q = Derivation RP.theory p' q')
    (d : Derivation RP.theory p q) : treeObserves (cast same d) = treeObserves d := by
  cases hp
  cases hq
  rfl

/-- Reader normalization for a raw cast of the first member of the actual pair.
The premises are only equality transports, never completed support assumptions. -/
private theorem treeObserves_pair_cast_raw_fst {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p q) :
    treeObserves ((cast same d).1) = treeObserves d.1 := by
  cases hp
  cases hq
  rfl

/-- Reader normalization for the second member uses the same original pair. -/
private theorem treeObserves_pair_cast_raw_snd {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p q) :
    treeObserves ((cast same d).2) = treeObserves d.2 := by
  cases hp
  cases hq
  rfl

/-- Context equality retypes the reader without adding any original nodes. -/
private theorem treeObserves_treesCast_fst {Γ Δ : List RP.signature.SortType}
    {p q : Formula RP.signature Γ} (d : Trees RP.theory p q) (same : Γ = Δ) :
    treeObserves ((treesCast d same).1) = treeObserves d.1 := by
  cases same
  rfl

/-- Context equality preserves the second original stored tree as well. -/
private theorem treeObserves_treesCast_snd {Γ Δ : List RP.signature.SortType}
    {p q : Formula RP.signature Γ} (d : Trees RP.theory p q) (same : Γ = Δ) :
    treeObserves ((treesCast d same).2) = treeObserves d.2 := by
  cases same
  rfl

/-- Exact reflection against the original support of the whole stored tree.
This is structural induction, independent of any chosen context or fixture root. -/
private theorem treeObserves_iff :
    {Γ : List RP.signature.SortType} → {p q : Formula RP.signature Γ} →
    (d : Derivation RP.theory p q) →
      (treeObserves d = true ↔
        Declaration.total ActualModelExamples.Total.observe ∈ Declaration.derivation (P := RP) d)
  | _, _, _, .cut a b => by
    rw [treeObserves]
    unfold Declaration.derivation
    rw [Declaration.derivationOf_support_eq (P := RP)]
    simp [Declaration.lawBody, formulaObserves_iff, observe_not_sorts, treeObserves_iff a, treeObserves_iff b]
  | _, _, _, .andIntro a b => by
    rw [treeObserves]
    unfold Declaration.derivation
    rw [Declaration.derivationOf_support_eq (P := RP)]
    simp [Declaration.lawBody, formulaObserves_iff, observe_not_sorts, treeObserves_iff a, treeObserves_iff b]
  | _, _, _, .orElim a b => by
    rw [treeObserves]
    unfold Declaration.derivation
    rw [Declaration.derivationOf_support_eq (P := RP)]
    simp [Declaration.lawBody, formulaObserves_iff, observe_not_sorts, treeObserves_iff a, treeObserves_iff b]
  | _, _, _, .rename _ a => by
    rw [treeObserves]
    unfold Declaration.derivation
    rw [Declaration.derivationOf_support_eq (P := RP)]
    simp [Declaration.lawBody, formulaObserves_iff, observe_not_sorts, treeObserves_iff a]
  | _, _, _, .existsElim a => by
    rw [treeObserves]
    unfold Declaration.derivation
    rw [Declaration.derivationOf_support_eq (P := RP)]
    simp [Declaration.lawBody, formulaObserves_iff, observe_not_sorts, treeObserves_iff a]
  | _, _, _, .required _ | _, _, _, .graph _ | _, _, _, .refl _ |
    _, _, _, .truth _ | _, _, _, .falsehood _ | _, _, _, .andLeft _ _ |
    _, _, _, .andRight _ _ | _, _, _, .orLeft _ _ | _, _, _, .orRight _ _ |
    _, _, _, .existsIntro _ _ | _, _, _, .eqRefl _ | _, _, _, .eqSubst _ _ _ => by
    rw [treeObserves]
    unfold Declaration.derivation
    rw [Declaration.derivationOf_support_eq (P := RP)]
    simp [Declaration.lawBody, formulaObserves_iff, observe_not_sorts]

/-- A checked actual formula has precisely the original proper-context support. -/
private theorem formulaSupported_of_check {Γ : List RP.signature.SortType}
    (p : Formula RP.signature Γ) (checked : formulaObserves p = false) :
    Declaration.formulaSupport (P := RP) p ⊆ proper.declarations := by
  intro d used
  change d ≠ Declaration.total ActualModelExamples.Total.observe
  intro same
  subst d
  rcases used with sort | primitive
  · exact observe_not_sorts Γ sort
  · have yes := (formulaObserves_iff p).2 primitive
    have impossible : false = true := checked.symm.trans yes
    cases impossible

/-- A finite check discharges support of this exact stored derivation; no new tree is selected. -/
private theorem treeSupported_of_check {Γ : List RP.signature.SortType}
    {p q : Formula RP.signature Γ} (d : Derivation RP.theory p q)
    (checked : treeObserves d = false) : Declaration.derivation (P := RP) d ⊆ proper.declarations := by
  intro a used
  change a ≠ Declaration.total ActualModelExamples.Total.observe
  intro same
  subst a
  have yes := (treeObserves_iff d).2 used
  have impossible : false = true := checked.symm.trans yes
  cases impossible

/-- All retained original primitive and required-Law tree checks, computed rather
than passed to the fixture as completed support input. -/
private def representativeChecks (I : Interpretation RP.theory RP.theory) : Prop :=
    formulaObserves ((I.translation.operation (.total .mix)).graph) = false ∧
    formulaObserves ((I.translation.operation (.total .zero)).graph) = false ∧
    formulaObserves ((I.translation.operation (.quantity ())).graph) = false ∧
    treeObserves (I.total .mix) = false ∧
    treeObserves (I.total .zero) = false ∧
    treeObserves (I.quantity ()) = false ∧
    treeObserves (I.preserves ⟨(),rfl⟩) = false

/-- Reflect all original RepresentativeSupported fields, including the retained Law. -/
private theorem representativeSupported_of_checks (I : Interpretation RP.theory RP.theory)
    (h : representativeChecks I) : RepresentativeSupported I proper proper := by
  rcases h with ⟨hm,hz,hq,htm,htz,htq,hl⟩
  refine {
    sorts := fun s _ => SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.sort_mem_properContext (I.onSort s)
    operations := ?_
    relations := fun r => nomatch r
    domains := fun p => nomatch p
    total := ?_
    quantity := ?_
    partialDefined := fun p => nomatch p
    definedPartial := fun p => nomatch p
    preserves := ?_ }
  · intro op kept
    cases op with
    | total f =>
      cases f with
      | mix => exact formulaSupported_of_check _ hm
      | zero => exact formulaSupported_of_check _ hz
      | observe => exact False.elim (kept rfl)
    | quantity q => cases q; exact formulaSupported_of_check _ hq
    | partialOp p => nomatch p
  · intro f kept
    cases f with
    | mix => exact treeSupported_of_check _ htm
    | zero => exact treeSupported_of_check _ htz
    | observe => exact False.elim (kept rfl)
  · intro q _; cases q; exact treeSupported_of_check _ htq
  · rintro ⟨l,hlaw⟩ _
    cases l
    exact treeSupported_of_check _ hl

/-- Both exact trees at every retained primitive are checked separately. -/
private def comparisonChecks {I K : Interpretation RP.theory RP.theory}
    (w : ComparisonWitness I K) : Prop :=
    treeObserves ((w.operation (.total .mix)).1) = false ∧
    treeObserves ((w.operation (.total .mix)).2) = false ∧
    treeObserves ((w.operation (.total .zero)).1) = false ∧
    treeObserves ((w.operation (.total .zero)).2) = false ∧
    treeObserves ((w.operation (.quantity ())).1) = false ∧
    treeObserves ((w.operation (.quantity ())).2) = false

/-- Reflection proves the original ComparisonSupported predicate, not an alternative marker. -/
private theorem comparisonSupported_of_checks {I K : Interpretation RP.theory RP.theory}
    (w : ComparisonWitness I K) (h : comparisonChecks w) : ComparisonSupported w proper proper := by
  rcases h with ⟨hm1,hm2,hz1,hz2,hq1,hq2⟩
  refine {
    operation := ?_
    relation := fun r => nomatch r
    partialDomain := fun p => nomatch p
  }
  intro op kept
  cases op with
  | total f =>
    cases f with
    | mix => exact ⟨treeSupported_of_check _ hm1,treeSupported_of_check _ hm2⟩
    | zero => exact ⟨treeSupported_of_check _ hz1,treeSupported_of_check _ hz2⟩
    | observe => exact False.elim (kept rfl)
  | quantity q => cases q; exact ⟨treeSupported_of_check _ hq1,treeSupported_of_check _ hq2⟩
  | partialOp p => nomatch p


/-- Push a source endpoint cast through the existing native translator, only
at the Boolean reader. No source derivation or selected node is replaced. -/
private theorem treeObserves_translate_cast_raw
    (I : Interpretation RP.theory RP.theory) {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Derivation RP.theory p q = Derivation RP.theory p' q')
    (d : Derivation RP.theory p q) :
    treeObserves (I.translateDerivation (cast same d)) =
      treeObserves (I.translateDerivation d) := by
  cases hp
  cases hq
  rfl

/-- A source pair cast is normalized before Derivation.rec can inspect it. -/
private theorem treeObserves_translate_pair_cast_raw_fst
    (I : Interpretation RP.theory RP.theory) {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p q) :
    treeObserves (I.translateDerivation ((cast same d).1)) =
      treeObserves (I.translateDerivation d.1) := by
  cases hp
  cases hq
  rfl

/-- The second source member is treated before translating its original nodes. -/
private theorem treeObserves_translate_pair_cast_raw_snd
    (I : Interpretation RP.theory RP.theory) {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p q) :
    treeObserves (I.translateDerivation ((cast same d).2)) =
      treeObserves (I.translateDerivation d.2) := by
  cases hp
  cases hq
  rfl

/-- The actual Eq.mp wrapper in identityAtomic is removed before native
translation. Endpoint goals are exposed explicitly rather than delegated to simp matching. -/
private theorem treeObserves_translate_mp_raw
    (I : Interpretation RP.theory RP.theory) {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Derivation RP.theory p q = Derivation RP.theory p' q')
    (d : Derivation RP.theory p q) :
    treeObserves (I.translateDerivation (Eq.mp same d)) =
      treeObserves (I.translateDerivation d) := by
  cases hp
  cases hq
  rfl

-- Owning IdentityInterpretation:21 defines the private retype literally as
-- fun i => i.mapSorts id. The final rfl unfolds that owning definition without
-- naming or exporting any private/mangled constant; no new equality premise.

/-- The original identityAtomic endpoint transport has the same reader as
the same renamed identityGraph under the original native translation. -/
private theorem translate_identityAtomic_graph_reader_fst
    (I : Interpretation RP.theory RP.theory) (op : Operation RP.signature) :
    let inputs : Renaming op.arity.inputs (op.arity.output :: op.arity.inputs) := fun i => .there i
    let y : Var (op.arity.output :: op.arity.inputs) op.arity.output := .here
    let rho : Renaming (op.arity.output :: op.arity.inputs.map id)
        ((op.arity.output :: op.arity.inputs).map id) :=
      Renaming.cons (y.mapSorts id) (inputs.mapSorts id)
    treeObserves (I.translateDerivation
      (Translation.identityAtomic RP.theory (.graph op inputs y)).1) =
      treeObserves (I.translateDerivation
        (Derivation.rename rho (Translation.identityGraph RP.theory op).1)) := by
  dsimp only
  simp only [Translation.identityAtomic, id_eq]
  apply treeObserves_translate_mp_raw I
  all_goals
    simp only [Translation.atomic_graph, Formula.rename_atom, Atomic.rename_graph,
      Renaming.cons_here, Renaming.cons_there, Renaming.mapSorts_apply] <;> rfl


/-- The original identityAtomic endpoint transport has the same reader as
the same renamed identityGraph under the original native translation. -/
private theorem translate_identityAtomic_graph_reader_snd
    (I : Interpretation RP.theory RP.theory) (op : Operation RP.signature) :
    let inputs : Renaming op.arity.inputs (op.arity.output :: op.arity.inputs) := fun i => .there i
    let y : Var (op.arity.output :: op.arity.inputs) op.arity.output := .here
    let rho : Renaming (op.arity.output :: op.arity.inputs.map id)
        ((op.arity.output :: op.arity.inputs).map id) :=
      Renaming.cons (y.mapSorts id) (inputs.mapSorts id)
    treeObserves (I.translateDerivation
      (Translation.identityAtomic RP.theory (.graph op inputs y)).2) =
      treeObserves (I.translateDerivation
        (Derivation.rename rho (Translation.identityGraph RP.theory op).2)) := by
  dsimp only
  simp only [Translation.identityAtomic, id_eq]
  apply treeObserves_translate_mp_raw I
  all_goals
    simp only [Translation.atomic_graph, Formula.rename_atom, Atomic.rename_graph,
      Renaming.cons_here, Renaming.cons_there, Renaming.mapSorts_apply] <;> rfl


/-- Normalize the actual Eq.mp spelling without changing its original nodes. -/
private theorem treeObserves_mp_raw {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Derivation RP.theory p q = Derivation RP.theory p' q') (d : Derivation RP.theory p q) :
    treeObserves (Eq.mp same d) = treeObserves d := by
  cases hp
  cases hq
  rfl

/-- Normalize the actual Eq.mp spelling without changing its original nodes. -/
private theorem treeObserves_pair_mp_raw_fst {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p q) :
    treeObserves ((Eq.mp same d).1) = treeObserves d.1 := by
  cases hp
  cases hq
  rfl

/-- Normalize the actual Eq.mp spelling without changing its original nodes. -/
private theorem treeObserves_pair_mp_raw_snd {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p q) :
    treeObserves ((Eq.mp same d).2) = treeObserves d.2 := by
  cases hp
  cases hq
  rfl

/-- The actual pair Eq.mp can occur at the native translator input. -/
private theorem treeObserves_translate_pair_mp_raw_fst
    (I : Interpretation RP.theory RP.theory) {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p q) :
    treeObserves (I.translateDerivation ((Eq.mp same d).1)) =
      treeObserves (I.translateDerivation d.1) := by
  cases hp
  cases hq
  rfl

/-- The actual pair Eq.mp can occur at the native translator input. -/
private theorem treeObserves_translate_pair_mp_raw_snd
    (I : Interpretation RP.theory RP.theory) {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p q) :
    treeObserves (I.translateDerivation ((Eq.mp same d).2)) =
      treeObserves (I.translateDerivation d.2) := by
  cases hp
  cases hq
  rfl

/-- Source transport is removed at the reader before native translation. -/
private theorem treeObserves_translate_treesEndpoints_fst
    (I : Interpretation RP.theory RP.theory) {Γ : List RP.signature.SortType} {p q p' q' : Formula RP.signature Γ}
    (hp : p = p') (hq : q = q') (d : Trees RP.theory p q) :
    treeObserves (I.translateDerivation ((treesEndpoints hp hq d).1)) =
      treeObserves (I.translateDerivation d.1) := by
  cases hp
  cases hq
  rfl

/-- Source transport is removed at the reader before native translation. -/
private theorem treeObserves_translate_treesEndpoints_snd
    (I : Interpretation RP.theory RP.theory) {Γ : List RP.signature.SortType} {p q p' q' : Formula RP.signature Γ}
    (hp : p = p') (hq : q = q') (d : Trees RP.theory p q) :
    treeObserves (I.translateDerivation ((treesEndpoints hp hq d).2)) =
      treeObserves (I.translateDerivation d.2) := by
  cases hp
  cases hq
  rfl

/-- Source transport is removed at the reader before native translation. -/
private theorem treeObserves_translate_treesCast_fst
    (I : Interpretation RP.theory RP.theory) {Γ Δ : List RP.signature.SortType} {p q : Formula RP.signature Γ}
    (same : Γ = Δ) (d : Trees RP.theory p q) :
    treeObserves (I.translateDerivation ((treesCast d same).1)) =
      treeObserves (I.translateDerivation d.1) := by
  cases same
  rfl

/-- Source transport is removed at the reader before native translation. -/
private theorem treeObserves_translate_treesCast_snd
    (I : Interpretation RP.theory RP.theory) {Γ Δ : List RP.signature.SortType} {p q : Formula RP.signature Γ}
    (same : Γ = Δ) (d : Trees RP.theory p q) :
    treeObserves (I.translateDerivation ((treesCast d same).2)) =
      treeObserves (I.translateDerivation d.2) := by
  cases same
  rfl

/-- Expose the original cut's two readers before trying any endpoint cast.
This is precisely the existing Boolean reader equation, not a new translator. -/
private theorem treeObserves_cut {Γ : List RP.signature.SortType}
    {p q r : Formula RP.signature Γ} (a : Derivation RP.theory p q)
    (b : Derivation RP.theory q r) :
    treeObserves (a.cut b) =
      ((formulaObserves p || formulaObserves r) || (treeObserves a || treeObserves b)) := rfl

/-- Original conjunction introduction exposes its same two stored children. -/
private theorem treeObserves_andIntro {Γ : List RP.signature.SortType}
    {p q r : Formula RP.signature Γ} (a : Derivation RP.theory r p)
    (b : Derivation RP.theory r q) :
    treeObserves (a.andIntro b) =
      ((formulaObserves r || formulaObserves (p.conj q)) || (treeObserves a || treeObserves b)) := rfl

/-- Original disjunction elimination reads both actual branches. -/
private theorem treeObserves_orElim {Γ : List RP.signature.SortType}
    {p q r c : Formula RP.signature Γ} (a : Derivation RP.theory (c.conj p) r)
    (b : Derivation RP.theory (c.conj q) r) :
    treeObserves (a.orElim b) =
      ((formulaObserves (c.conj (p.disj q)) || formulaObserves r) ||
        (treeObserves a || treeObserves b)) := rfl

/-- Original rename reads its same child rather than asking decide to cross it. -/
private theorem treeObserves_rename {Γ Δ : List RP.signature.SortType}
    {p q : Formula RP.signature Γ} (rho : Renaming Γ Δ) (a : Derivation RP.theory p q) :
    treeObserves (Derivation.rename rho a) =
      ((formulaObserves (p.rename rho) || formulaObserves (q.rename rho)) || treeObserves a) := rfl

/-- Original existential elimination exposes its one actual premise tree. -/
private theorem treeObserves_existsElim {Γ : List RP.signature.SortType}
    {b : RP.signature.SortType} {p : Formula RP.signature (b :: Γ)}
    {c q : Formula RP.signature Γ}
    (a : Derivation RP.theory ((c.rename (fun i => .there i)).conj p)
      (q.rename (fun i => .there i))) :
    treeObserves (Derivation.existsElim a) =
      ((formulaObserves (c.conj p.ex) || formulaObserves q) || treeObserves a) := rfl

/-- Context transport changes no reference in the actual endpoint formula. -/
private theorem formulaObserves_castContext {Γ Δ : List RP.signature.SortType}
    (p : Formula RP.signature Γ) (same : Γ = Δ) :
    formulaObserves (p.castContext same) = formulaObserves p := by
  cases same
  rfl

/-- Actual Eq.mpr normalization uses the same typed endpoint-elimination bridge. -/
private theorem treeObserves_mpr_raw {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Derivation RP.theory p q = Derivation RP.theory p' q') (d : Derivation RP.theory p' q') :
    treeObserves (Eq.mpr same d) = treeObserves (d) := by
  cases hp
  cases hq
  rfl

/-- Actual Eq.mpr normalization uses the same typed endpoint-elimination bridge. -/
private theorem treeObserves_pair_mpr_raw_fst {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p' q') :
    treeObserves ((Eq.mpr same d).1) = treeObserves (d.1) := by
  cases hp
  cases hq
  rfl

/-- Actual Eq.mpr normalization uses the same typed endpoint-elimination bridge. -/
private theorem treeObserves_pair_mpr_raw_snd {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p' q') :
    treeObserves ((Eq.mpr same d).2) = treeObserves (d.2) := by
  cases hp
  cases hq
  rfl

/-- Actual Eq.mpr normalization uses the same typed endpoint-elimination bridge. -/
private theorem treeObserves_translate_mpr_raw (I : Interpretation RP.theory RP.theory) {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Derivation RP.theory p q = Derivation RP.theory p' q') (d : Derivation RP.theory p' q') :
    treeObserves (I.translateDerivation (Eq.mpr same d)) = treeObserves (I.translateDerivation (d)) := by
  cases hp
  cases hq
  rfl

/-- Actual Eq.mpr normalization uses the same typed endpoint-elimination bridge. -/
private theorem treeObserves_translate_pair_mpr_raw_fst (I : Interpretation RP.theory RP.theory) {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p' q') :
    treeObserves (I.translateDerivation ((Eq.mpr same d).1)) = treeObserves (I.translateDerivation (d.1)) := by
  cases hp
  cases hq
  rfl

/-- Actual Eq.mpr normalization uses the same typed endpoint-elimination bridge. -/
private theorem treeObserves_translate_pair_mpr_raw_snd (I : Interpretation RP.theory RP.theory) {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p' q') :
    treeObserves (I.translateDerivation ((Eq.mpr same d).2)) = treeObserves (I.translateDerivation (d.2)) := by
  cases hp
  cases hq
  rfl

/-- The owning public pointwise identity-onSort theorem also identifies
its whole function, so contexts mapped by this field normalize to map id. -/
private theorem identity_onSort_function (T : Theory) :
    (Interpretation.identity T).onSort = id := by
  funext sort
  exact Interpretation.identity_onSort T sort

/-! The next seven theorems are readouts of the ORIGINAL stored writers.
They state actual Bool equalities, not false-reader markers or support premises.
Their proofs do not expand translateDerivation or Term.letArguments. -/

/-- Fundamental 1: canonical operation-field endpoint retyping leaves both
original supplied all-formula trees unchanged to the reader. -/
private theorem fundamental_operation_reader
    {I K : Interpretation RP.theory RP.theory} (sorts : I.onSort = K.onSort)
    (all : ∀ {Γ : List RP.signature.SortType} (p : Formula RP.signature Γ),
      Trees RP.theory ((sorts ▸ I.translation).formula p) (K.translation.formula p))
    (op : Operation RP.signature) :
    treeObserves ((witnessFromFormulaTrees sorts all).operation op).1 =
      treeObserves (all (.atom (.graph op (fun i => .there i) .here))).1 ∧
    treeObserves ((witnessFromFormulaTrees sorts all).operation op).2 =
      treeObserves (all (.atom (.graph op (fun i => .there i) .here))).2 := by
  simp only [witnessFromFormulaTrees, treeObserves_treesEndpoints_fst,
    treeObserves_treesEndpoints_snd]
  exact ⟨trivial, trivial⟩

/-- Fundamental 2: the exact original identityFormula map-id endpoint cast
preserves its two trees, both directly and under the existing native translator. -/
private theorem fundamental_identity_context_reader
    (I : Interpretation RP.theory RP.theory) {Γ : List RP.signature.SortType}
    (p : Formula RP.signature Γ) :
    (treeObserves (identityFormulaCastTrees (T := RP.theory) p).1 =
      treeObserves (Translation.identityFormula RP.theory p).1 ∧
     treeObserves (identityFormulaCastTrees (T := RP.theory) p).2 =
      treeObserves (Translation.identityFormula RP.theory p).2) ∧
    (treeObserves (I.translateDerivation (identityFormulaCastTrees (T := RP.theory) p).1) =
      treeObserves (I.translateDerivation (Translation.identityFormula RP.theory p).1) ∧
     treeObserves (I.translateDerivation (identityFormulaCastTrees (T := RP.theory) p).2) =
      treeObserves (I.translateDerivation (Translation.identityFormula RP.theory p).2)) := by
  have text : p.rename (fun i => i.mapSorts id) = p.castContext (List.map_id Γ).symm := by
    rw [Renaming.mapSorts_id_eq_castContext, ← Formula.castContext_eq_rename]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [identityFormulaCastTrees, id_eq]
    apply treeObserves_pair_mp_raw_fst
    · rfl
    · change p.rename (fun i => i.mapSorts id) = p.castContext (List.map_id Γ).symm
      exact text
  · simp only [identityFormulaCastTrees, id_eq]
    apply treeObserves_pair_mp_raw_snd
    · rfl
    · change p.rename (fun i => i.mapSorts id) = p.castContext (List.map_id Γ).symm
      exact text
  · simp only [identityFormulaCastTrees, id_eq]
    apply treeObserves_translate_pair_mp_raw_fst I
    · rfl
    · change p.rename (fun i => i.mapSorts id) = p.castContext (List.map_id Γ).symm
      exact text
  · simp only [identityFormulaCastTrees, id_eq]
    apply treeObserves_translate_pair_mp_raw_snd I
    · rfl
    · change p.rename (fun i => i.mapSorts id) = p.castContext (List.map_id Γ).symm
      exact text

/-- Fundamental 3: the canonical primitive formula selects the original
compAtomicTrees member without expanding any replacement term or witness block. -/
private theorem fundamental_composite_primitive_reader
    {f g : RP.signature.SortType → RP.signature.SortType}
    (v : Translation RP.signature RP.signature g)
    (u : Translation RP.signature RP.signature f) (op : Operation RP.signature) :
    treeObserves (compFormulaTrees (S := RP.theory) (T := RP.theory) (U := RP.theory)
      v u (.atom (.graph op (fun i => .there i) .here))).1 =
      treeObserves (compAtomicTrees (S := RP.theory) (T := RP.theory) (U := RP.theory)
        v u (.graph op (fun i => .there i) .here)).1 ∧
    treeObserves (compFormulaTrees (S := RP.theory) (T := RP.theory) (U := RP.theory)
      v u (.atom (.graph op (fun i => .there i) .here))).2 =
      treeObserves (compAtomicTrees (S := RP.theory) (T := RP.theory) (U := RP.theory)
        v u (.graph op (fun i => .there i) .here)).2 := by
  constructor <;> rfl

/-- Fundamental 4: native translation reads the same original tree after a
specified source context equality, with no source endpoint reconstruction. -/
private theorem fundamental_native_context_reader
    (I : Interpretation RP.theory RP.theory) {Γ Δ : List RP.signature.SortType}
    {p q : Formula RP.signature Γ} (d : Trees RP.theory p q) (same : Γ = Δ) :
    treeObserves (I.translateDerivation (treesCast d same).1) =
      treeObserves (I.translateDerivation d.1) ∧
    treeObserves (I.translateDerivation (treesCast d same).2) =
      treeObserves (I.translateDerivation d.2) := by
  cases same
  constructor <;> rfl

/-- Fundamental 5: the actual double-map context cast of a composite proof
pair preserves both stored trees; List.map_map is consumed at the reader. -/
private theorem fundamental_double_map_reader
    {f g : RP.signature.SortType → RP.signature.SortType}
    {Γ : List RP.signature.SortType}
    {p q : Formula RP.signature ((Γ.map f).map g)} (d : Trees RP.theory p q) :
    treeObserves (treesCast d (List.map_map (l := Γ) (f := f) (g := g))).1 = treeObserves d.1 ∧
    treeObserves (treesCast d (List.map_map (l := Γ) (f := f) (g := g))).2 = treeObserves d.2 := by
  exact ⟨treeObserves_treesCast_fst d _, treeObserves_treesCast_snd d _⟩

/-- Fundamental 6: the original right-unitor tail uses only the owning
formula/context endpoint equalities, before the same original cut is read. -/
private theorem fundamental_right_unitor_reader
    (I : Interpretation RP.theory RP.theory) {Γ : List RP.signature.SortType}
    (p : Formula RP.signature Γ) :
    let a := compFormulaTrees I.translation (Interpretation.identity RP.theory).translation p
    let b := translateTrees I (identityFormulaCastTrees p)
    treeObserves (rightUnitFormulaTrees I p).1 =
      ((formulaObserves ((I.comp (Interpretation.identity RP.theory)).translation.formula p) ||
        formulaObserves (I.translation.formula p)) || (treeObserves a.1 || treeObserves b.1)) ∧
    treeObserves (rightUnitFormulaTrees I p).2 =
      ((formulaObserves (I.translation.formula p) ||
        formulaObserves ((I.comp (Interpretation.identity RP.theory)).translation.formula p)) ||
        (treeObserves b.2 || treeObserves a.2)) := by
  dsimp only
  let a := compFormulaTrees I.translation (Interpretation.identity RP.theory).translation p
  let b := translateTrees I (identityFormulaCastTrees p)
  let same := List.map_map (l := Γ) (g := I.onSort) (f := id)
  let tail : Trees RP.theory
      ((I.translation.formula ((Interpretation.identity RP.theory).translation.formula p)).castContext List.map_map)
      (I.translation.formula p) := by
    simpa only [Translation.formula_castContext, Formula.castContext_trans, Formula.castContext_self] using
      treesCast b same
  have readTail : treeObserves tail.1 = treeObserves b.1 ∧ treeObserves tail.2 = treeObserves b.2 := by
    constructor
    · trans treeObserves (treesCast b same).1
      · simp only [tail]
        apply treeObserves_pair_mp_raw_fst
        rfl
        simp only [Translation.formula_castContext, Formula.castContext_trans, Formula.castContext_self]
      · exact treeObserves_treesCast_fst b same
    · trans treeObserves (treesCast b same).2
      · simp only [tail]
        apply treeObserves_pair_mp_raw_snd
        rfl
        simp only [Translation.formula_castContext, Formula.castContext_trans, Formula.castContext_self]
      · exact treeObserves_treesCast_snd b same
  have original : rightUnitFormulaTrees I p = treesTrans a tail := by rfl
  simp only [original, treesTrans, treeObserves_cut, readTail.1, readTail.2]
  constructor <;> rfl

/-- Fundamental 7: the original left-unitor tail is read via the two actual
Formula.castContext endpoints, never by unfolding the identity formula tree. -/
private theorem fundamental_left_unitor_reader
    (I : Interpretation RP.theory RP.theory) {Γ : List RP.signature.SortType}
    (p : Formula RP.signature Γ) :
    let a := compFormulaTrees (Interpretation.identity RP.theory).translation I.translation p
    let b := identityFormulaCastTrees (I.translation.formula p)
    treeObserves (leftUnitFormulaTrees I p).1 =
      ((formulaObserves (((Interpretation.identity RP.theory).comp I).translation.formula p) ||
        formulaObserves (I.translation.formula p)) || (treeObserves a.1 || treeObserves b.1)) ∧
    treeObserves (leftUnitFormulaTrees I p).2 =
      ((formulaObserves (I.translation.formula p) ||
        formulaObserves (((Interpretation.identity RP.theory).comp I).translation.formula p)) ||
        (treeObserves b.2 || treeObserves a.2)) := by
  dsimp only
  let a := compFormulaTrees (Interpretation.identity RP.theory).translation I.translation p
  let b := identityFormulaCastTrees (I.translation.formula p)
  let same := List.map_map (l := Γ) (g := id) (f := I.onSort)
  let tail : Trees RP.theory
      (((Interpretation.identity RP.theory).translation.formula (I.translation.formula p)).castContext List.map_map)
      (I.translation.formula p) := by
    simpa only [Formula.castContext_trans, Formula.castContext_self] using treesCast b same
  have readTail : treeObserves tail.1 = treeObserves b.1 ∧ treeObserves tail.2 = treeObserves b.2 := by
    constructor
    · trans treeObserves (treesCast b same).1
      · simp only [tail]
        apply treeObserves_pair_mp_raw_fst
        rfl
        simp only [Formula.castContext_trans, Formula.castContext_self]
      · exact treeObserves_treesCast_fst b same
    · trans treeObserves (treesCast b same).2
      · simp only [tail]
        apply treeObserves_pair_mp_raw_snd
        rfl
        simp only [Formula.castContext_trans, Formula.castContext_self]
      · exact treeObserves_treesCast_snd b same
  have original : leftUnitFormulaTrees I p = treesTrans a tail := by rfl
  simp only [original, treesTrans, treeObserves_cut, readTail.1, readTail.2]
  constructor <;> rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

-- These are actual Declaration.formulaSupport inclusions, not target-tree certificates.
namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
open CategoryTheory DeclarationContext PolynomialRealizations

/-- Every original rich carrier sort is retained independently of the omitted observation. -/
private theorem a_allSorts (Γ : List RP.signature.SortType) :
    Declaration.sorts (P := RP) Γ ⊆ proper.declarations := by
  rintro _ ⟨sort, _, rfl⟩
  exact NaturalInterpretationContextExamples.sort_mem_properContext sort

/-- Read the actual primitive references from a supported original formula. -/
private theorem a_formula_symbols {Γ : List RP.signature.SortType}
    (p : Formula RP.signature Γ) (hp : Declaration.formulaSupport p ⊆ proper.declarations) :
    Declaration.formula p ⊆ proper.declarations :=
  Set.subset_union_right.trans hp

/-- Retained primitive references and the independently retained sorts give full support. -/
private theorem a_formulaSupport_of_symbols {Γ : List RP.signature.SortType}
    (p : Formula RP.signature Γ) (hp : Declaration.formula p ⊆ proper.declarations) :
    Declaration.formulaSupport p ⊆ proper.declarations :=
  Set.union_subset (a_allSorts Γ) hp

/-- An actual variable renaming preserves all original primitive references. -/
private theorem a_formula_rename {Γ Δ : List RP.signature.SortType}
    (p : Formula RP.signature Γ) (rho : Renaming Γ Δ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) :
    Declaration.formulaSupport (p.rename rho) ⊆ proper.declarations := by
  apply a_formulaSupport_of_symbols
  rw [Declaration.formula_rename]
  exact a_formula_symbols p hp

/-- The actual conjunction retains precisely its two input primitive supports. -/
private theorem a_formula_conj {Γ : List RP.signature.SortType}
    (p q : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations)
    (hq : Declaration.formulaSupport q ⊆ proper.declarations) :
    Declaration.formulaSupport (p.conj q) ⊆ proper.declarations := by
  apply a_formulaSupport_of_symbols
  rw [Declaration.formula_conj]
  exact Set.union_subset (a_formula_symbols p hp) (a_formula_symbols q hq)

/-- Binding an original sort retains its actual body references and that retained sort. -/
private theorem a_formula_ex {Γ : List RP.signature.SortType} {sort : RP.signature.SortType}
    (p : Formula RP.signature (sort :: Γ))
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) :
    Declaration.formulaSupport p.ex ⊆ proper.declarations := by
  apply a_formulaSupport_of_symbols
  rw [Declaration.formula_ex]
  exact Set.union_subset
    (Set.singleton_subset_iff.mpr (NaturalInterpretationContextExamples.sort_mem_properContext sort))
    (a_formula_symbols p hp)

/-- Truth has no original primitive reference and keeps only its free sorts. -/
private theorem a_formula_truth (Γ : List RP.signature.SortType) :
    Declaration.formulaSupport (P := RP) (Formula.truth (Γ := Γ)) ⊆ proper.declarations := by
  apply a_formulaSupport_of_symbols
  rw [Declaration.formula_truth]
  exact Set.empty_subset _

/-- Finite conjunction uses the actual supplied formulas at all original positions. -/
private theorem a_formula_conjoin {Γ : List RP.signature.SortType} :
    (Λ : List RP.signature.SortType) →
    (ps : ∀ {sort}, Var Λ sort → Formula RP.signature Γ) →
    (∀ {sort} (i : Var Λ sort), Declaration.formulaSupport (ps i) ⊆ proper.declarations) →
    Declaration.formulaSupport (Formula.conjoin Λ ps) ⊆ proper.declarations
  | [], _, _ => a_formula_truth Γ
  | _ :: Λ, ps, h =>
    a_formula_conj _ _ (h Var.here)
      (a_formula_conjoin Λ (fun i => ps (.there i)) (fun i => h (.there i)))

/-- An original existential block retains the supplied body's actual references. -/
private theorem a_formula_existsMany {Γ : List RP.signature.SortType} :
    (Λ : List RP.signature.SortType) → (p : Formula RP.signature (Λ ++ Γ)) →
    Declaration.formulaSupport p ⊆ proper.declarations →
    Declaration.formulaSupport (Formula.existsMany Λ p) ⊆ proper.declarations
  | [], _, h => h
  | _ :: Λ, p, h => a_formula_existsMany Λ p.ex (a_formula_ex p h)

/-- The stored witness conjunction renames each actual input condition into the same block. -/
private theorem a_formula_witnessConjunction {Γ : List RP.signature.SortType}
    (Λ : List RP.signature.SortType)
    (condition : ∀ {sort}, Var Λ sort → Formula RP.signature (sort :: Γ))
    (h : ∀ {sort} (i : Var Λ sort), Declaration.formulaSupport (condition i) ⊆ proper.declarations) :
    Declaration.formulaSupport (Formula.witnessConjunction Λ condition) ⊆ proper.declarations := by
  rw [Formula.witnessConjunction_eq_conjoin]
  exact a_formula_conjoin Λ _ (fun i => a_formula_rename (condition i) _ (h i))

/-- The original sequential witness formula introduces only the supplied
conditions, actual body and already retained bound sorts. -/
private theorem a_formula_sequentialWitnesses :
    {Γ : List RP.signature.SortType} → (Λ : List RP.signature.SortType) →
    (condition : ∀ {sort}, Var Λ sort → Formula RP.signature (sort :: Γ)) →
    (body : Formula RP.signature (Λ ++ Γ)) →
    (∀ {sort} (i : Var Λ sort), Declaration.formulaSupport (condition i) ⊆ proper.declarations) →
    Declaration.formulaSupport body ⊆ proper.declarations →
    Declaration.formulaSupport (Formula.sequentialWitnesses Λ condition body) ⊆ proper.declarations
  | _, [], _, body, _, hb => hb
  | _, _ :: Λ, condition, body, hc, hb => by
    rw [Formula.sequentialWitnesses_cons]
    apply a_formula_ex
    apply a_formula_conj
    · exact hc Var.here
    · exact a_formula_sequentialWitnesses Λ _ _
        (fun i => a_formula_rename (condition (.there i)) _ (hc (.there i)))
        (a_formula_rename body _ hb)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
open CategoryTheory DeclarationContext PolynomialRealizations RichFixtureCanonical

/-- Read the original antecedent directly from its written derivation. -/
private theorem a_input_supported {Γ : List RP.signature.SortType} {p q : Formula RP.signature Γ}
    (d : Derivation RP.theory p q) (hd : Declaration.derivation d ⊆ proper.declarations) :
    Declaration.formulaSupport p ⊆ proper.declarations :=
  (Declaration.formulaSupport_input_subset_lawBody (⟨Γ,p,q⟩ : Law RP.signature)).trans
    ((Declaration.lawBody_subset_derivationOf Subtype.val d).trans hd)

/-- Read the original conclusion directly from its written derivation. -/
private theorem a_output_supported {Γ : List RP.signature.SortType} {p q : Formula RP.signature Γ}
    (d : Derivation RP.theory p q) (hd : Declaration.derivation d ⊆ proper.declarations) :
    Declaration.formulaSupport q ⊆ proper.declarations :=
  (Declaration.formulaSupport_conclusion_subset_derivation d).trans hd

/-- Literal reflexivity retains the supplied written formula. -/
private theorem a_refl_supported {Γ : List RP.signature.SortType} (p : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) :
    Declaration.derivation (Derivation.refl (T := RP.theory) p) ⊆ proper.declarations := by
  change ((Declaration.sorts Γ ∪ Declaration.formula p) ∪ Declaration.formula p) ∪ ∅ ⊆ _
  exact Set.union_subset (Set.union_subset hp (a_formula_symbols p hp)) (Set.empty_subset _)

/-- Literal truth preserves its actual antecedent references. -/
private theorem a_truth_supported {Γ : List RP.signature.SortType} (p : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) :
    Declaration.derivation (Derivation.truth (T := RP.theory) p) ⊆ proper.declarations := by
  change ((Declaration.sorts Γ ∪ Declaration.formula p) ∪ ∅) ∪ ∅ ⊆ _
  simpa only [Set.union_empty] using hp

/-- The original left projection uses only its two written formulas. -/
private theorem a_andLeft_supported {Γ : List RP.signature.SortType} (p q : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations)
    (hq : Declaration.formulaSupport q ⊆ proper.declarations) :
    Declaration.derivation (Derivation.andLeft (T := RP.theory) p q) ⊆ proper.declarations := by
  change ((Declaration.sorts Γ ∪ (Declaration.formula p ∪ Declaration.formula q)) ∪ Declaration.formula p) ∪ ∅ ⊆ _
  exact Set.union_subset (Set.union_subset (a_formula_conj p q hp hq)
    (a_formula_symbols p hp)) (Set.empty_subset _)

/-- The original right projection uses only its two written formulas. -/
private theorem a_andRight_supported {Γ : List RP.signature.SortType} (p q : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations)
    (hq : Declaration.formulaSupport q ⊆ proper.declarations) :
    Declaration.derivation (Derivation.andRight (T := RP.theory) p q) ⊆ proper.declarations := by
  change ((Declaration.sorts Γ ∪ (Declaration.formula p ∪ Declaration.formula q)) ∪ Declaration.formula q) ∪ ∅ ⊆ _
  exact Set.union_subset (Set.union_subset (a_formula_conj p q hp hq)
    (a_formula_symbols q hq)) (Set.empty_subset _)

/-- The existing cut subset theorem consumes exactly the original two trees. -/
private theorem a_cut_supported {Γ : List RP.signature.SortType} {p q r : Formula RP.signature Γ}
    (d : Derivation RP.theory p q) (e : Derivation RP.theory q r)
    (hd : Declaration.derivation d ⊆ proper.declarations)
    (he : Declaration.derivation e ⊆ proper.declarations) :
    Declaration.derivation (Derivation.cut d e) ⊆ proper.declarations :=
  (Declaration.derivation_cut_subset d e).trans (Set.union_subset hd he)

/-- Original conjunction introduction adds no extra primitive references. -/
private theorem a_andIntro_supported {Γ : List RP.signature.SortType} {p q r : Formula RP.signature Γ}
    (d : Derivation RP.theory r p) (e : Derivation RP.theory r q)
    (hd : Declaration.derivation d ⊆ proper.declarations)
    (he : Declaration.derivation e ⊆ proper.declarations) :
    Declaration.derivation (Derivation.andIntro d e) ⊆ proper.declarations :=
  (Declaration.derivation_andIntro_subset d e).trans (Set.union_subset hd he)

/-- Original renaming adds only the independently retained free sorts. -/
private theorem a_rename_supported {Γ Δ : List RP.signature.SortType} {p q : Formula RP.signature Γ}
    (rho : Renaming Γ Δ) (d : Derivation RP.theory p q)
    (hd : Declaration.derivation d ⊆ proper.declarations) :
    Declaration.derivation (Derivation.rename rho d) ⊆ proper.declarations :=
  (Declaration.derivation_rename_subset rho d).trans (Set.union_subset (a_allSorts Δ) hd)

/-- Original existential elimination adds no primitive references. -/
private theorem a_existsElim_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    {body : Formula RP.signature (s :: Γ)} {guard goal : Formula RP.signature Γ}
    (d : Derivation RP.theory ((guard.rename (fun i => .there i)).conj body)
      (goal.rename (fun i => .there i)))
    (hd : Declaration.derivation d ⊆ proper.declarations) :
    Declaration.derivation (Derivation.existsElim d) ⊆ proper.declarations :=
  (Declaration.derivation_existsElim_subset d).trans hd

/-- Original plain existential elimination uses its same stored body tree. -/
private theorem a_existsElimPlain_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    {body : Formula RP.signature (s :: Γ)} {goal : Formula RP.signature Γ}
    (d : Derivation RP.theory body (goal.rename (fun i => .there i)))
    (hd : Declaration.derivation d ⊆ proper.declarations) :
    Declaration.derivation (Derivation.existsElimPlain d) ⊆ proper.declarations :=
  (Declaration.derivation_existsElimPlain_subset d).trans hd

/-- Primitive introduction keeps the original instantiated body and retained bound sort. -/
private theorem a_existsIntro_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    (body : Formula RP.signature (s :: Γ)) (x : Var Γ s)
    (hb : Declaration.formulaSupport body ⊆ proper.declarations) :
    Declaration.derivation (Derivation.existsIntro (T := RP.theory) body x) ⊆ proper.declarations := by
  change ((Declaration.sorts Γ ∪ Declaration.formula (body.rename (Renaming.openHead x))) ∪
    Declaration.formula body.ex) ∪ ∅ ⊆ _
  exact Set.union_subset
    (Set.union_subset (a_formula_rename body _ hb) (a_formula_symbols body.ex (a_formula_ex body hb)))
    (Set.empty_subset _)

/-- A typed endpoint transport preserves the same derivation support. -/
private theorem a_derivation_mp {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Derivation RP.theory p q = Derivation RP.theory p' q')
    (d : Derivation RP.theory p q) :
    Declaration.derivation (Eq.mp same d) = Declaration.derivation d := by
  cases hp
  cases hq
  have hs : same = rfl := Subsingleton.elim _ _
  cases hs
  rfl

/-- Reverse endpoint transport is the same original tree in the opposite typing direction. -/
private theorem a_derivation_mpr {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Derivation RP.theory p q = Derivation RP.theory p' q')
    (d : Derivation RP.theory p' q') :
    Declaration.derivation (Eq.mpr same d) = Declaration.derivation d := by
  exact a_derivation_mp hp.symm hq.symm same.symm d

/-- Original andMono retains its two supplied proof trees and their actual endpoints. -/
private theorem a_andMono_supported {Γ : List RP.signature.SortType}
    {p q r z : Formula RP.signature Γ}
    (d : Derivation RP.theory p q) (e : Derivation RP.theory r z)
    (hd : Declaration.derivation d ⊆ proper.declarations)
    (he : Declaration.derivation e ⊆ proper.declarations) :
    Declaration.derivation (Derivation.andMono d e) ⊆ proper.declarations := by
  unfold Derivation.andMono
  exact a_andIntro_supported _ _
    (a_cut_supported _ _ (a_andLeft_supported p r (a_input_supported d hd) (a_input_supported e he)) hd)
    (a_cut_supported _ _ (a_andRight_supported p r (a_input_supported d hd) (a_input_supported e he)) he)

/-- Original existsMono uses its original intro node, with only typed formula transport erased. -/
private theorem a_existsMono_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    {p q : Formula RP.signature (s :: Γ)} (d : Derivation RP.theory p q)
    (hd : Declaration.derivation d ⊆ proper.declarations) :
    Declaration.derivation (Derivation.existsMono d) ⊆ proper.declarations := by
  let introRule := Derivation.existsIntro (T := RP.theory)
    (q.rename (Renaming.lift (fun i => Var.there (t := s) i))) Var.here
  have hi : Declaration.derivation introRule ⊆ proper.declarations :=
    a_existsIntro_supported _ _ (a_formula_rename q _ (a_output_supported d hd))
  have hp : (q.rename (Renaming.lift (fun i => Var.there (t := s) i))).rename
      (Renaming.openHead Var.here) = q := by
    rw [Formula.rename_comp, Renaming.openHead_lift_shift, Formula.rename_id]
  have hq : (q.rename (Renaming.lift (fun i => Var.there (t := s) i))).ex =
      q.ex.rename (fun i => Var.there (t := s) i) := (Formula.rename_ex ..).symm
  unfold Derivation.existsMono
  apply a_existsElimPlain_supported
  apply a_cut_supported _ _ hd
  simpa only [id_eq, introRule, a_derivation_mp hp hq, a_derivation_mpr hp.symm hq.symm] using hi

/-- Original existsManyMono binds the same sequence of existsMono trees. -/
private theorem a_existsManyMono_supported :
    {Γ Λ : List RP.signature.SortType} → {p q : Formula RP.signature (Λ ++ Γ)} →
    (d : Derivation RP.theory p q) → Declaration.derivation d ⊆ proper.declarations →
    Declaration.derivation (Derivation.existsManyMono d) ⊆ proper.declarations
  | _, [], _, _, _, hd => hd
  | _, _ :: Λ, _, _, d, hd =>
    a_existsManyMono_supported (Λ := Λ) (Derivation.existsMono d) (a_existsMono_supported d hd)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
open CategoryTheory DeclarationContext PolynomialRealizations RichFixtureCanonical
  SemanticChanges.SetTheory

/-- Variable equality has no primitive reference in any retained free context. -/
private theorem b_left_formula_eq {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    (x y : Var Γ s) :
    Declaration.formulaSupport (P := RP) (Formula.atom (.eq x y)) ⊆ proper.declarations :=
  a_formulaSupport_of_symbols _ (Set.empty_subset _)

/-- A retained original graph atom uses exactly its original operation tag. -/
private theorem b_left_formula_graph {Γ : List RP.signature.SortType}
    (op : Operation RP.signature) (xs : Renaming op.arity.inputs Γ)
    (y : Var Γ op.arity.output) (kept : Declaration.ofOperation op ∈ proper.declarations) :
    Declaration.formulaSupport (P := RP) (Formula.atom (.graph op xs y)) ⊆ proper.declarations :=
  a_formulaSupport_of_symbols _ (Set.singleton_subset_iff.mpr kept)

/-- The original equality tuple is its actual finite conjunction of equality atoms. -/
private theorem b_left_formula_equalArguments {Γ : List RP.signature.SortType}
    (Λ : List RP.signature.SortType) (left right : Renaming Λ Γ) :
    Declaration.formulaSupport (P := RP) (Formula.equalArguments Λ left right) ⊆ proper.declarations :=
  a_formula_conjoin Λ _ (fun i => b_left_formula_eq (left i) (right i))

/-- A paired endpoint-only transport keeps the same first and second trees. -/
private theorem b_left_pair_mpr_supported {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : (Derivation RP.theory p q × Derivation RP.theory q p) =
      (Derivation RP.theory p' q' × Derivation RP.theory q' p'))
    (d : Derivation RP.theory p' q' × Derivation RP.theory q' p')
    (hd : Declaration.derivation (P := RP) d.1 ⊆ proper.declarations ∧
      Declaration.derivation (P := RP) d.2 ⊆ proper.declarations) :
    Declaration.derivation (P := RP) (Eq.mpr same d).1 ⊆ proper.declarations ∧
      Declaration.derivation (P := RP) (Eq.mpr same d).2 ⊆ proper.declarations := by
  cases hp
  cases hq
  exact hd

/-- The original input-only equality substitution keeps every stored node. -/
private theorem b_left_derivation_input_subst {Γ : List RP.signature.SortType}
    {p p' q : Formula RP.signature Γ} (same : p = p') (d : Derivation RP.theory p q) :
    Declaration.derivation (P := RP)
      (Eq.ndrec (motive := fun input : Formula RP.signature Γ => Derivation RP.theory input q) d same) =
      Declaration.derivation (P := RP) d := by
  cases same
  rfl

/-- The literal original equality-reflexivity node mentions only retained sorts. -/
private theorem b_left_eqRefl_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    (x : Var Γ s) :
    Declaration.derivation (P := RP) (Derivation.eqRefl (T := RP.theory) x) ⊆ proper.declarations := by
  change ((Declaration.sorts Γ ∪ ∅) ∪ ∅) ∪ ∅ ⊆ _
  simpa only [Set.union_empty] using a_allSorts Γ

/-- The original eqSubst node keeps the supplied body's actual references. -/
private theorem b_left_eqSubst_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    (body : Formula RP.signature (s :: Γ)) (x y : Var Γ s)
    (hb : Declaration.formulaSupport body ⊆ proper.declarations) :
    Declaration.derivation (P := RP) (Derivation.eqSubst (T := RP.theory) body x y) ⊆ proper.declarations := by
  change ((Declaration.sorts Γ ∪ (∅ ∪ Declaration.formula (body.rename (Renaming.openHead x)))) ∪
    Declaration.formula (body.rename (Renaming.openHead y))) ∪ ∅ ⊆ _
  simpa only [Set.empty_union, Set.union_empty] using
    Set.union_subset (a_formula_rename body _ hb)
      (a_formula_symbols _ (a_formula_rename body _ hb))

/-- The old existsManyIntro writer retains its original witness choices.
Its premise is support of its input formula, before any witness substitution. -/
private theorem b_left_existsManyIntro_supported :
    {Γ : List RP.signature.SortType} → (Λ : List RP.signature.SortType) →
    (witness : Renaming Λ Γ) → (body : Formula RP.signature (Λ ++ Γ)) →
    Declaration.formulaSupport body ⊆ proper.declarations →
    Declaration.derivation (P := RP)
      (Derivation.existsManyIntro (T := RP.theory) witness body) ⊆ proper.declarations
  | Γ, [], _, body, hb => by
    change Declaration.derivation (P := RP)
      (Eq.ndrec (motive := fun input : Formula RP.signature Γ => Derivation RP.theory input body)
        (Derivation.refl (T := RP.theory) body) (Formula.rename_id body).symm) ⊆ proper.declarations
    rw [b_left_derivation_input_subst]
    exact a_refl_supported body hb
  | Γ, s :: Λ, witness, body, hb => by
    let tail : Renaming Λ Γ := fun i => witness (.there i)
    let head : Var (Λ ++ Γ) s := (witness .here).shift Λ
    let filled := body.rename (Renaming.openHead head)
    have same : filled.rename (Renaming.append tail (fun i => i)) =
        body.rename (Renaming.append witness (fun i => i)) := by
      simp only [filled, Formula.rename_comp]
      congr 1
      funext t i
      cases i with
      | here => exact Renaming.append_shift tail (fun j => j) (witness .here)
      | there i => rw [Renaming.comp_apply, Renaming.openHead_there, Renaming.append_there]
    have child := b_left_existsManyIntro_supported Λ tail filled (a_formula_rename body _ hb)
    have packed := a_existsManyMono_supported (Γ := Γ) (Λ := Λ)
      (Derivation.existsIntro (T := RP.theory) body head)
      (a_existsIntro_supported body head hb)
    have kept := a_cut_supported _ _ child packed
    simpa only [Derivation.existsManyIntro, a_derivation_mpr same.symm rfl,
      a_derivation_mp same rfl, Declaration.derivation_cast_input] using kept

/-- The old existsManyElim writer keeps the actual supplied body tree.
No newly chosen witness tree or replacement block writer is used. -/
private theorem b_left_existsManyElim_supported :
    {Γ : List RP.signature.SortType} → (Λ : List RP.signature.SortType) →
    {body : Formula RP.signature (Λ ++ Γ)} → {q : Formula RP.signature Γ} →
    (d : Derivation RP.theory body (q.rename (Var.shift Λ))) →
    Declaration.derivation (P := RP) d ⊆ proper.declarations →
    Declaration.derivation (P := RP) (Derivation.existsManyElim d) ⊆ proper.declarations
  | _, [], _, q, d, hd => by
    have same : q.rename (Var.shift ([] : List RP.signature.SortType)) = q := by
      rw [Var.shift_nil, Formula.rename_id]
    simpa only [id_eq, Derivation.existsManyElim, a_derivation_mp rfl same,
      a_derivation_mpr rfl same.symm] using hd
  | Γ, s :: Λ, body, q, d, hd => by
    have same : (q.rename (Var.shift Λ)).rename (fun i => Var.there (t := s) i) =
        q.rename (Var.shift (s :: Λ)) := by
      rw [Formula.rename_comp, ← Renaming.shift_cons_comp]
    let child : Derivation RP.theory body
        ((q.rename (Var.shift Λ)).rename (fun i => Var.there (t := s) i)) :=
      Eq.mpr (congrArg (Derivation RP.theory body) same) d
    have hc : Declaration.derivation (P := RP) child ⊆ proper.declarations := by
      simpa only [child, a_derivation_mpr rfl same] using hd
    have plain := a_existsElimPlain_supported child hc
    have result := b_left_existsManyElim_supported Λ (Derivation.existsElimPlain child) plain
    simpa only [Derivation.existsManyElim, child] using result

/-- Original conjunction projection at one finite position keeps only the supplied formulas. -/
private theorem b_left_conjoinAt_supported {Γ : List RP.signature.SortType} :
    {Λ : List RP.signature.SortType} →
    (ps : ∀ {s}, Var Λ s → Formula RP.signature Γ) →
    (∀ {s} (i : Var Λ s), Declaration.formulaSupport (ps i) ⊆ proper.declarations) →
    {s : RP.signature.SortType} → (i : Var Λ s) →
    Declaration.derivation (P := RP) (Derivation.conjoinAt (T := RP.theory) ps i) ⊆ proper.declarations
  | _, _ps, h, _, .here =>
    a_andLeft_supported _ _ (h .here)
      (a_formula_conjoin _ _ (fun i => h (.there i)))
  | _, ps, h, _, .there i =>
    a_cut_supported _ _
      (a_andRight_supported _ _ (h .here)
        (a_formula_conjoin _ _ (fun j => h (.there j))))
      (b_left_conjoinAt_supported (fun j => ps (.there j)) (fun j => h (.there j)) i)

/-- The exact eqSymm tree is the original cut/andIntro/eqSubst tree. -/
private theorem b_left_eqSymm_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    (x y : Var Γ s) :
    Declaration.derivation (P := RP) (Derivation.eqSymm (T := RP.theory) x y) ⊆ proper.declarations := by
  unfold Derivation.eqSymm
  exact a_cut_supported _ _
    (a_andIntro_supported _ _ (a_refl_supported _ (b_left_formula_eq x y))
      (a_cut_supported _ _ (a_truth_supported _ (b_left_formula_eq x y))
        (b_left_eqRefl_supported x)))
    (b_left_eqSubst_supported _ x y (b_left_formula_eq _ _))

/-- Equality-tuple symmetry uses the original conjoinIntro, conjoinAt and eqSymm trees. -/
private theorem b_left_equalArgumentsSymm_supported {Γ Λ : List RP.signature.SortType}
    (left right : Renaming Λ Γ) :
    Declaration.derivation (P := RP)
      (Derivation.equalArgumentsSymm (T := RP.theory) left right) ⊆ proper.declarations := by
  unfold Derivation.equalArgumentsSymm
  exact Declaration.derivation_conjoinIntro_subset
    (b_left_formula_equalArguments Λ left right) Λ _ _
    (fun i => a_cut_supported _ _
      (b_left_conjoinAt_supported _ (fun j => b_left_formula_eq (left j) (right j)) i)
      (b_left_eqSymm_supported (left i) (right i)))

/-- The original renameAlongEqual writer retains the supplied original body.
Only its owning endpoint equalities are consumed; its recursive tree is unchanged. -/
private theorem b_left_renameAlongEqual_supported :
    {Γ : List RP.signature.SortType} → {Λ Δ : List RP.signature.SortType} →
    (body : Formula RP.signature (Λ ++ Δ)) →
    (left right : Renaming Λ Γ) → (ambient : Renaming Δ Γ) →
    Declaration.formulaSupport body ⊆ proper.declarations →
    Declaration.derivation (P := RP)
      (Derivation.renameAlongEqual (T := RP.theory) body left right ambient) ⊆ proper.declarations
  | _, [], _, body, _, _, ambient, hb =>
    a_andRight_supported _ _ (a_formula_truth _) (a_formula_rename body ambient hb)
  | Γ, s :: Λ, Δ, body, left, right, ambient, hb => by
    let leftTail : Renaming Λ Γ := fun i => left (.there i)
    let rightTail : Renaming Λ Γ := fun i => right (.there i)
    let openBody := body.rename (Renaming.lift (Renaming.append leftTail ambient))
    let middle := body.rename (Renaming.cons (right .here) (Renaming.append leftTail ambient))
    have headInput :
        (Formula.atom (.eq (left .here) (right .here))).conj
          (openBody.rename (Renaming.openHead (left .here))) =
        (Formula.atom (.eq (left .here) (right .here))).conj
          (body.rename (Renaming.append left ambient)) := by
      simp only [openBody, Formula.rename_comp, Renaming.openHead_comp_lift, Renaming.append]
      rfl
    have headOutput : openBody.rename (Renaming.openHead (right .here)) = middle := by
      simp only [openBody, middle, Formula.rename_comp, Renaming.openHead_comp_lift]
    have headSupport := b_left_eqSubst_supported openBody (left .here) (right .here)
      (a_formula_rename body _ hb)
    have tailSupport := b_left_renameAlongEqual_supported
      (body.rename (Renaming.moveHead (Γ := Δ) Λ))
      leftTail rightTail (Renaming.cons (right .here) ambient)
      (a_formula_rename body _ hb)
    have tailInput :
        (Formula.equalArguments Λ leftTail rightTail).conj
          ((body.rename (Renaming.moveHead (Γ := Δ) Λ)).rename
            (Renaming.append leftTail (Renaming.cons (right .here) ambient))) =
        (Formula.equalArguments Λ leftTail rightTail).conj middle := by
      simp only [middle, Formula.rename_comp, Renaming.append_moveHead]
    have tailOutput :
        (body.rename (Renaming.moveHead (Γ := Δ) Λ)).rename
          (Renaming.append rightTail (Renaming.cons (right .here) ambient)) =
        body.rename (Renaming.append right ambient) := by
      simp only [Formula.rename_comp, Renaming.append_moveHead, Renaming.append, rightTail]
    unfold Derivation.renameAlongEqual
    apply a_cut_supported
    · apply a_andIntro_supported
      · exact a_cut_supported _ _
          (a_andLeft_supported _ _
            (b_left_formula_equalArguments (s :: Λ) left right)
            (a_formula_rename body _ hb))
          (a_andRight_supported _ _
            (b_left_formula_eq (left .here) (right .here))
            (b_left_formula_equalArguments Λ leftTail rightTail))
      · apply a_cut_supported
        · apply a_andIntro_supported
          · exact a_cut_supported _ _
              (a_andLeft_supported _ _
                (b_left_formula_equalArguments (s :: Λ) left right)
                (a_formula_rename body _ hb))
              (a_andLeft_supported _ _
                (b_left_formula_eq (left .here) (right .here))
                (b_left_formula_equalArguments Λ leftTail rightTail))
          · exact a_andRight_supported _ _
              (b_left_formula_equalArguments (s :: Λ) left right)
              (a_formula_rename body _ hb)
        · simpa only [id_eq, a_derivation_mp headInput headOutput,
            a_derivation_mpr headInput.symm headOutput.symm] using headSupport
    · simpa only [id_eq, a_derivation_mp tailInput tailOutput,
        a_derivation_mpr tailInput.symm tailOutput.symm] using tailSupport

/-- Each projection of the exact original primitiveGraph writer retains its
one original operation and the independently retained sorts. -/
private theorem b_left_primitiveGraph_supported {Γ : List RP.signature.SortType}
    (op : Operation RP.signature) (inputs : Renaming op.arity.inputs Γ)
    (y : Var Γ op.arity.output) (kept : Declaration.ofOperation op ∈ proper.declarations) :
    Declaration.derivation (P := RP) (Derivation.primitiveGraph (T := RP.theory) op inputs y).1 ⊆ proper.declarations ∧
    Declaration.derivation (P := RP) (Derivation.primitiveGraph (T := RP.theory) op inputs y).2 ⊆ proper.declarations := by
  let Λ := op.arity.inputs
  let left : Renaming Λ (Λ ++ Γ) := Var.inLeft Γ
  let right : Renaming Λ (Λ ++ Γ) := fun i => (inputs i).shift Λ
  let lift : Renaming Γ (Λ ++ Γ) := Var.shift Λ
  let graphAtom : Formula RP.signature Γ := .atom (.graph op inputs y)
  let atomOnWitnesses : Formula RP.signature (Λ ++ Γ) := .atom (.graph op left (lift y))
  let body := (Formula.equalArguments Λ right left).conj atomOnWitnesses
  have hg : Declaration.formulaSupport (P := RP) graphAtom ⊆ proper.declarations :=
    b_left_formula_graph op inputs y kept
  have ha : Declaration.formulaSupport (P := RP) atomOnWitnesses ⊆ proper.declarations :=
    b_left_formula_graph op left (lift y) kept
  have hb : Declaration.formulaSupport (P := RP) body ⊆ proper.declarations :=
    a_formula_conj _ _ (b_left_formula_equalArguments Λ right left) ha
  have atomAfterChange : atomOnWitnesses.rename (Renaming.append right lift) =
      graphAtom.rename lift := by
    simp only [atomOnWitnesses, graphAtom, Formula.rename_atom, Atomic.rename_graph, left, right,
      Renaming.append_inLeft, lift, Renaming.append_shift]
  have changedInput :
      (Formula.equalArguments Λ left right).conj
        (atomOnWitnesses.rename (Renaming.append left lift)) =
      (Formula.equalArguments Λ left right).conj atomOnWitnesses := by
    simp only [left, lift, Renaming.append_blocks, Formula.rename_id]
  have changedSupport := b_left_renameAlongEqual_supported atomOnWitnesses left right lift ha
  -- These local names read the original literal trees, including both original
  -- endpoint transports; the final `original` equality fixes their provenance.
  let rawChange := Derivation.renameAlongEqual (T := RP.theory) (Γ := Λ ++ Γ)
    atomOnWitnesses left right lift
  let d : Derivation RP.theory
      ((Formula.equalArguments Λ left right).conj
        (atomOnWitnesses.rename (Renaming.append left lift))) (graphAtom.rename lift) :=
    Eq.mp (congrArg
      (Derivation RP.theory ((Formula.equalArguments Λ left right).conj
        (atomOnWitnesses.rename (Renaming.append left lift)))) atomAfterChange) rawChange
  have dSupport : Declaration.derivation (P := RP) d ⊆ proper.declarations := by
    simpa only [id_eq, d, rawChange, a_derivation_mp rfl atomAfterChange] using changedSupport
  let d' : Derivation RP.theory ((Formula.equalArguments Λ left right).conj atomOnWitnesses)
      (graphAtom.rename lift) := by
    simpa only [left, lift, Renaming.append_blocks, Formula.rename_id] using d
  have d'Support : Declaration.derivation (P := RP) d' ⊆ proper.declarations := by
    simpa only [id_eq, d', a_derivation_mp changedInput rfl,
      a_derivation_mpr changedInput.symm rfl] using dSupport
  let toAtom : Derivation RP.theory body (graphAtom.rename lift) :=
    .cut (Derivation.andMono (T := RP.theory)
      (Derivation.equalArgumentsSymm (T := RP.theory) (Γ := Λ ++ Γ) (Λ := Λ) right left)
      (Derivation.refl (T := RP.theory) atomOnWitnesses)) d'
  have toAtomSupport : Declaration.derivation (P := RP) toAtom ⊆ proper.declarations :=
    a_cut_supported _ _ (a_andMono_supported _ _
      (b_left_equalArgumentsSymm_supported right left) (a_refl_supported _ ha)) d'Support
  have filledOld {t : RP.signature.SortType} (i : Var Γ t) :
      Renaming.append inputs (fun j => j) (i.shift Λ) = i :=
    Renaming.append_id_shift inputs i
  have filled : body.rename (Renaming.append inputs (fun i => i)) =
      (Formula.equalArguments Λ inputs inputs).conj graphAtom := by
    simp only [body, Formula.rename_conj, Formula.rename_atom, Formula.equalArguments,
      Formula.rename_conjoin, Atomic.rename_eq, Atomic.rename_graph, atomOnWitnesses, graphAtom, right, left, lift,
      filledOld, Renaming.append_inLeft]
  have introSupport := b_left_existsManyIntro_supported Λ inputs body hb
  let rawIntro := Derivation.existsManyIntro (T := RP.theory) inputs body
  let introBlock : Derivation RP.theory
      ((Formula.equalArguments Λ inputs inputs).conj graphAtom) (Formula.existsMany Λ body) :=
    Eq.mp (congrArg (fun input : Formula RP.signature Γ =>
      Derivation RP.theory input (Formula.existsMany Λ body)) filled) rawIntro
  have introBlockSupport : Declaration.derivation (P := RP) introBlock ⊆ proper.declarations := by
    simpa only [id_eq, introBlock, rawIntro, a_derivation_mp filled rfl] using introSupport
  let reflexiveTuple : Derivation RP.theory graphAtom (Formula.equalArguments Λ inputs inputs) :=
    Derivation.conjoinIntro (T := RP.theory)
      (fun i => Formula.atom (.eq (inputs i) (inputs i)))
      (fun i => Derivation.cut (T := RP.theory) (Derivation.truth (T := RP.theory) graphAtom)
        (Derivation.eqRefl (T := RP.theory) (inputs i)))
  have reflexiveSupport : Declaration.derivation (P := RP) reflexiveTuple ⊆ proper.declarations :=
    Declaration.derivation_conjoinIntro_subset hg Λ _ _
      (fun i => a_cut_supported _ _ (a_truth_supported graphAtom hg) (b_left_eqRefl_supported (inputs i)))
  have forwardSupport := b_left_existsManyElim_supported Λ toAtom toAtomSupport
  have backwardSupport := a_cut_supported _ introBlock
    (a_andIntro_supported _ _ reflexiveSupport (a_refl_supported graphAtom hg))
    introBlockSupport
  have graphSame :
      (Term.app op (fun i => Term.var (inputs i))).graphAt (fun i => i) y =
      Formula.existsMany Λ body := Term.graphAt_app_vars op inputs y
  have original : Derivation.primitiveGraph (T := RP.theory) op inputs y =
      Eq.mpr (congrArg
        (fun p => Derivation RP.theory p graphAtom × Derivation RP.theory graphAtom p) graphSame)
        ⟨Derivation.existsManyElim toAtom, .cut (.andIntro reflexiveTuple (.refl _)) introBlock⟩ := by
    rfl
  rw [original]
  exact b_left_pair_mpr_supported graphSame rfl _ _ ⟨forwardSupport, backwardSupport⟩

/-- The exact identityGraph is the original primitiveGraph at its original positions. -/
private theorem b_left_identityGraph_supported (op : Operation RP.signature)
    (kept : Declaration.ofOperation op ∈ proper.declarations) :
    Declaration.derivation (P := RP) (Translation.identityGraph RP.theory op).1 ⊆ proper.declarations ∧
    Declaration.derivation (P := RP) (Translation.identityGraph RP.theory op).2 ⊆ proper.declarations :=
  b_left_primitiveGraph_supported op (fun i => .there (i.mapSorts id)) .here kept

/-- The original atomic identity comparison uses the same renamed identityGraph trees. -/
private theorem b_left_identityAtomic_supported {Γ : List RP.signature.SortType}
    (a : Atomic RP.signature Γ)
    (ha : Declaration.formulaSupport (P := RP) (Formula.atom a) ⊆ proper.declarations) :
    Declaration.derivation (P := RP) (Translation.identityAtomic RP.theory a).1 ⊆ proper.declarations ∧
    Declaration.derivation (P := RP) (Translation.identityAtomic RP.theory a).2 ⊆ proper.declarations := by
  cases a with
  | eq x y =>
    exact ⟨a_refl_supported _ (b_left_formula_eq _ _), a_refl_supported _ (b_left_formula_eq _ _)⟩
  | rel r xs => nomatch r
  | domain p xs => nomatch p
  | graph op inputs y =>
    have kept : Declaration.ofOperation op ∈ proper.declarations :=
      (a_formula_symbols _ ha) (Set.mem_singleton _)
    let rho : Renaming (op.arity.output :: op.arity.inputs.map id) (Γ.map id) :=
      Renaming.cons (y.mapSorts id) (inputs.mapSorts id)
    have hs := b_left_identityGraph_supported op kept
    have forward := a_rename_supported rho (Translation.identityGraph RP.theory op).1 hs.1
    have backward := a_rename_supported rho (Translation.identityGraph RP.theory op).2 hs.2
    have inputSame : ((Translation.identity RP.signature).operation op).graph.rename rho =
        (Translation.identity RP.signature).atomic (.graph op inputs y) := rfl
    have outputSame :
        (Formula.atom (.graph op (fun i => .there (i.mapSorts id)) .here)).rename rho =
        (Formula.atom (.graph op inputs y)).rename (fun i => i.mapSorts id) := by
      simp only [rho, Formula.rename_atom, Atomic.rename_graph, Renaming.cons_here,
        Renaming.cons_there, Renaming.mapSorts_apply]
    constructor
    · simpa only [id_eq, Translation.identityAtomic, a_derivation_mp inputSame outputSame,
        a_derivation_mpr inputSame.symm outputSame.symm] using forward
    · simpa only [id_eq, Translation.identityAtomic, a_derivation_mp outputSame inputSame,
        a_derivation_mpr outputSame.symm inputSame.symm] using backward

/-- An original disjunction injection keeps precisely its two written formulas. -/
private theorem b_left_orLeft_supported {Γ : List RP.signature.SortType}
    (p q : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations)
    (hq : Declaration.formulaSupport q ⊆ proper.declarations) :
    Declaration.derivation (P := RP) (Derivation.orLeft (T := RP.theory) p q) ⊆ proper.declarations := by
  change ((Declaration.sorts Γ ∪ Declaration.formula p) ∪
    (Declaration.formula p ∪ Declaration.formula q)) ∪ ∅ ⊆ _
  exact Set.union_subset (Set.union_subset hp
    (Set.union_subset (a_formula_symbols p hp) (a_formula_symbols q hq))) (Set.empty_subset _)

/-- The other original disjunction injection keeps its same written formulas. -/
private theorem b_left_orRight_supported {Γ : List RP.signature.SortType}
    (p q : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations)
    (hq : Declaration.formulaSupport q ⊆ proper.declarations) :
    Declaration.derivation (P := RP) (Derivation.orRight (T := RP.theory) p q) ⊆ proper.declarations := by
  change ((Declaration.sorts Γ ∪ Declaration.formula q) ∪
    (Declaration.formula p ∪ Declaration.formula q)) ∪ ∅ ⊆ _
  exact Set.union_subset (Set.union_subset hq
    (Set.union_subset (a_formula_symbols p hp) (a_formula_symbols q hq))) (Set.empty_subset _)

/-- The original disjunction elimination uses both stored branch trees. -/
private theorem b_left_orElim_supported {Γ : List RP.signature.SortType}
    {c p q r : Formula RP.signature Γ}
    (d : Derivation RP.theory (c.conj p) r) (e : Derivation RP.theory (c.conj q) r)
    (hd : Declaration.derivation (P := RP) d ⊆ proper.declarations)
    (he : Declaration.derivation (P := RP) e ⊆ proper.declarations) :
    Declaration.derivation (P := RP) (Derivation.orElim d e) ⊆ proper.declarations := by
  have dIn := a_formula_symbols _ (a_input_supported d hd)
  have eIn := a_formula_symbols _ (a_input_supported e he)
  change (((Declaration.sorts Γ ∪
      (Declaration.formula c ∪ (Declaration.formula p ∪ Declaration.formula q))) ∪ Declaration.formula r) ∪
      (Declaration.derivation d ∪ Declaration.derivation e)) ⊆ _
  exact Set.union_subset
    (Set.union_subset
      (Set.union_subset (a_allSorts Γ)
        (Set.union_subset (Set.subset_union_left.trans dIn)
          (Set.union_subset (Set.subset_union_right.trans dIn) (Set.subset_union_right.trans eIn))))
      (a_formula_symbols _ (a_output_supported d hd)))
    (Set.union_subset hd he)

/-- Original orMono retains the two supplied proof trees through its original cut tree. -/
private theorem b_left_orMono_supported {Γ : List RP.signature.SortType}
    {p q r z : Formula RP.signature Γ}
    (d : Derivation RP.theory p q) (e : Derivation RP.theory r z)
    (hd : Declaration.derivation (P := RP) d ⊆ proper.declarations)
    (he : Declaration.derivation (P := RP) e ⊆ proper.declarations) :
    Declaration.derivation (P := RP) (Derivation.orMono d e) ⊆ proper.declarations := by
  have hp := a_input_supported d hd
  have hr := a_input_supported e he
  have hq := a_output_supported d hd
  have hz := a_output_supported e he
  have hpr : Declaration.formulaSupport (P := RP) (p.disj r) ⊆ proper.declarations :=
    a_formulaSupport_of_symbols _ (Set.union_subset (a_formula_symbols _ hp) (a_formula_symbols _ hr))
  unfold Derivation.orMono
  exact a_cut_supported _ _
    (a_andIntro_supported _ _ (a_truth_supported _ hpr) (a_refl_supported _ hpr))
    (b_left_orElim_supported _ _
      (a_cut_supported _ _ (a_andRight_supported _ _ (a_formula_truth _) hp)
        (a_cut_supported _ _ hd (b_left_orLeft_supported q z hq hz)))
      (a_cut_supported _ _ (a_andRight_supported _ _ (a_formula_truth _) hr)
        (a_cut_supported _ _ he (b_left_orRight_supported q z hq hz))))

/-- Original identityFormula support follows the actual original formula by
structural recursion; no finished proof-support or Boolean-closure premise is supplied. -/
private theorem b_left_identityFormula_supported :
    {Γ : List RP.signature.SortType} → (p : Formula RP.signature Γ) →
    Declaration.formulaSupport p ⊆ proper.declarations →
    Declaration.derivation (P := RP) (Translation.identityFormula RP.theory p).1 ⊆ proper.declarations ∧
    Declaration.derivation (P := RP) (Translation.identityFormula RP.theory p).2 ⊆ proper.declarations
  | _, .atom a, hp => b_left_identityAtomic_supported a hp
  | _, .truth, hp => ⟨a_refl_supported _ (a_formula_truth _), a_refl_supported _ (a_formula_truth _)⟩
  | Γ, .falsehood, _hp => by
    have h : Declaration.formulaSupport (P := RP) (Formula.falsehood : Formula RP.signature (Γ.map id)) ⊆ proper.declarations := by
      apply a_formulaSupport_of_symbols
      rw [Declaration.formula_falsehood]
      exact Set.empty_subset _
    exact ⟨a_refl_supported _ h, a_refl_supported _ h⟩
  | _, .conj p q, hpq => by
    have hp := a_formulaSupport_of_symbols p (Set.subset_union_left.trans (a_formula_symbols _ hpq))
    have hq := a_formulaSupport_of_symbols q (Set.subset_union_right.trans (a_formula_symbols _ hpq))
    have ip := b_left_identityFormula_supported p hp
    have iq := b_left_identityFormula_supported q hq
    exact ⟨a_andMono_supported _ _ ip.1 iq.1, a_andMono_supported _ _ ip.2 iq.2⟩
  | _, .disj p q, hpq => by
    have hp := a_formulaSupport_of_symbols p (Set.subset_union_left.trans (a_formula_symbols _ hpq))
    have hq := a_formulaSupport_of_symbols q (Set.subset_union_right.trans (a_formula_symbols _ hpq))
    have ip := b_left_identityFormula_supported p hp
    have iq := b_left_identityFormula_supported q hq
    exact ⟨b_left_orMono_supported _ _ ip.1 iq.1, b_left_orMono_supported _ _ ip.2 iq.2⟩
  | Γ, @Formula.ex _ _ s p, hp => by
    have hb := a_formulaSupport_of_symbols p (Set.subset_union_right.trans (a_formula_symbols _ hp))
    have ih := b_left_identityFormula_supported p hb
    have same : (p.rename (fun i => i.mapSorts id)).ex =
        p.ex.rename (fun i => i.mapSorts id) := by
      rw [Formula.rename_ex]
      congr 1
      congr 1
      funext t i
      cases i <;> rfl
    constructor
    · simpa only [id_eq, Translation.identityFormula, a_derivation_mp rfl same,
        a_derivation_mpr rfl same.symm] using
        a_existsMono_supported (Translation.identityFormula RP.theory p).1 ih.1
    · simpa only [id_eq, Translation.identityFormula, a_derivation_mp same rfl,
        a_derivation_mpr same.symm rfl] using
        a_existsMono_supported (Translation.identityFormula RP.theory p).2 ih.2

/-- The retained translated canonical-operation input closes the first exact
left-unitor identityFormula check; hp is only its original input-formula support. -/
private theorem b_left_identity_canonical_checkFalse_fst
    (I : Interpretation RP.theory RP.theory) (op : Operation RP.signature)
    (hp : Declaration.formulaSupport (P := RP)
      (I.translation.formula (.atom (.graph op (fun i => .there i) .here))) ⊆ proper.declarations) :
    treeObserves (Translation.identityFormula RP.theory
      (I.translation.formula (.atom (.graph op (fun i => .there i) .here)))).1 = false := by
  have hs := (b_left_identityFormula_supported _ hp).1
  cases h : treeObserves (Translation.identityFormula RP.theory
      (I.translation.formula (.atom (.graph op (fun i => .there i) .here)))).1 with
  | false => rfl
  | true => exact False.elim ((hs ((treeObserves_iff _).1 h)) rfl)

/-- The second exact original identityFormula tree is checked independently. -/
private theorem b_left_identity_canonical_checkFalse_snd
    (I : Interpretation RP.theory RP.theory) (op : Operation RP.signature)
    (hp : Declaration.formulaSupport (P := RP)
      (I.translation.formula (.atom (.graph op (fun i => .there i) .here))) ⊆ proper.declarations) :
    treeObserves (Translation.identityFormula RP.theory
      (I.translation.formula (.atom (.graph op (fun i => .there i) .here)))).2 = false := by
  have hs := (b_left_identityFormula_supported _ hp).2
  cases h : treeObserves (Translation.identityFormula RP.theory
      (I.translation.formula (.atom (.graph op (fun i => .there i) .here)))).2 with
  | false => rfl
  | true => exact False.elim ((hs ((treeObserves_iff _).1 h)) rfl)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
-- The original native translator and the original writer data remain unchanged.
namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges.SetTheory
  RichFixtureCanonical

/-- Actual support of the original proof excludes its omitted observation reader. -/
private theorem b_check_of_supported {Γ : List RP.signature.SortType}
    {p q : Formula RP.signature Γ} (d : Derivation RP.theory p q)
    (kept : Declaration.derivation d ⊆ proper.declarations) : treeObserves d = false := by
  cases h : treeObserves d with
  | false => rfl
  | true => exact False.elim ((kept ((treeObserves_iff d).1 h)) rfl)

/-- The original representative's actual operation graph support transports
an input formula. No translated proof-support conclusion is an assumption. -/
private theorem b_native_formula_supported
    (I : Interpretation RP.theory RP.theory)
    (original : RepresentativeSupported I proper proper) :
    {Γ : List RP.signature.SortType} → (p : Formula RP.signature Γ) →
    Declaration.formulaSupport p ⊆ proper.declarations →
    Declaration.formulaSupport (I.translation.formula p) ⊆ proper.declarations
  | _, .atom atom, hp => by
    cases atom with
    | eq x y =>
      apply a_formulaSupport_of_symbols
      exact Set.empty_subset _
    | rel r xs => nomatch r
    | domain p xs => nomatch p
    | graph op xs y =>
      have kept : Declaration.ofOperation op ∈ proper.declarations :=
        (a_formula_symbols _ hp) (Set.mem_singleton _)
      change Declaration.formulaSupport ((I.translation.operation op).graph.rename
        (Renaming.cons (y.mapSorts I.onSort) (xs.mapSorts I.onSort))) ⊆ proper.declarations
      exact a_formula_rename _ _ (original.operations op kept)
  | Γ, .truth, _ => a_formula_truth (Γ.map I.onSort)
  | _, .falsehood, _ => by
    apply a_formulaSupport_of_symbols
    exact Set.empty_subset _
  | _, .conj p q, hpq => by
    have hp : Declaration.formulaSupport p ⊆ proper.declarations :=
      a_formulaSupport_of_symbols p
        (Set.subset_union_left.trans (a_formula_symbols _ hpq))
    have hq : Declaration.formulaSupport q ⊆ proper.declarations :=
      a_formulaSupport_of_symbols q
        (Set.subset_union_right.trans (a_formula_symbols _ hpq))
    exact a_formula_conj _ _ (b_native_formula_supported I original p hp)
      (b_native_formula_supported I original q hq)
  | _, .disj p q, hpq => by
    apply a_formulaSupport_of_symbols
    rw [Translation.formula_disj, Declaration.formula_disj]
    exact Set.union_subset
      (a_formula_symbols _ (b_native_formula_supported I original p
        (a_formulaSupport_of_symbols p
          (Set.subset_union_left.trans (a_formula_symbols _ hpq)))))
      (a_formula_symbols _ (b_native_formula_supported I original q
        (a_formulaSupport_of_symbols q
          (Set.subset_union_right.trans (a_formula_symbols _ hpq)))))
  | _, .ex p, hp => by
    have body : Declaration.formulaSupport p ⊆ proper.declarations :=
      a_formulaSupport_of_symbols p
        (Set.subset_union_right.trans (a_formula_symbols _ hp))
    exact a_formula_ex _ (b_native_formula_supported I original p body)

/-- Both actual written endpoints give the root support of the same sequent. -/
private theorem b_lawBody_supported {Γ : List RP.signature.SortType}
    (p q : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations)
    (hq : Declaration.formulaSupport q ⊆ proper.declarations) :
    Declaration.lawBody (P := RP) (⟨Γ, p, q⟩ : Law RP.signature) ⊆ proper.declarations :=
  Set.union_subset hp (a_formula_symbols q hq)

/-- An endpoint-only Eq.mpr retains the original proof's declaration support. -/
private theorem b_mpr_supported {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Derivation RP.theory p q = Derivation RP.theory p' q')
    (d : Derivation RP.theory p' q')
    (kept : Declaration.derivation d ⊆ proper.declarations) :
    Declaration.derivation (Eq.mpr same d) ⊆ proper.declarations := by
  cases hp
  cases hq
  exact kept

/-- Native cut reads exactly the two original translated children. -/
private theorem b_native_cut_supported (I : Interpretation RP.theory RP.theory)
    {Γ : List RP.signature.SortType} {p q r : Formula RP.signature Γ}
    (d : Derivation RP.theory p q) (e : Derivation RP.theory q r)
    (hd : Declaration.derivation (I.translateDerivation d) ⊆ proper.declarations)
    (he : Declaration.derivation (I.translateDerivation e) ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (.cut d e)) ⊆ proper.declarations := by
  change Declaration.derivation (.cut (I.translateDerivation d) (I.translateDerivation e)) ⊆ _
  exact (Declaration.derivation_cut_subset _ _).trans (Set.union_subset hd he)

/-- Native conjunction introduction reads the same supplied child trees. -/
private theorem b_native_andIntro_supported (I : Interpretation RP.theory RP.theory)
    {Γ : List RP.signature.SortType} {p q r : Formula RP.signature Γ}
    (d : Derivation RP.theory r p) (e : Derivation RP.theory r q)
    (hd : Declaration.derivation (I.translateDerivation d) ⊆ proper.declarations)
    (he : Declaration.derivation (I.translateDerivation e) ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (.andIntro d e)) ⊆ proper.declarations := by
  change Declaration.derivation (.andIntro (I.translateDerivation d) (I.translateDerivation e)) ⊆ _
  exact (Declaration.derivation_andIntro_subset _ _).trans (Set.union_subset hd he)

/-- Native renaming retypes the same original child and adds only retained sorts. -/
private theorem b_native_rename_supported (I : Interpretation RP.theory RP.theory)
    {Γ Δ : List RP.signature.SortType} {p q : Formula RP.signature Γ}
    (rho : Renaming Γ Δ) (d : Derivation RP.theory p q)
    (hd : Declaration.derivation (I.translateDerivation d) ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (d.rename rho)) ⊆ proper.declarations := by
  have hp := I.translation.formula_rename p rho
  have hq := I.translation.formula_rename q rho
  apply b_mpr_supported hp rfl
    (congrArg (fun pp => Derivation RP.theory pp (I.translation.formula (q.rename rho))) hp)
  apply b_mpr_supported rfl hq
    (congrArg (Derivation RP.theory ((I.translation.formula p).rename (rho.mapSorts I.onSort))) hq)
  exact (Declaration.derivation_rename_subset _ _).trans
    (Set.union_subset (a_allSorts _) hd)

/-- Native reflexivity keeps the actual translated original formula. -/
private theorem b_native_refl_supported (I : Interpretation RP.theory RP.theory)
    (original : RepresentativeSupported I proper proper)
    {Γ : List RP.signature.SortType} (p : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (.refl p)) ⊆ proper.declarations := by
  change (Declaration.lawBody (P := RP)
    (⟨Γ.map I.onSort, I.translation.formula p, I.translation.formula p⟩ : Law RP.signature) ∪ ∅) ⊆ _
  simpa only [Set.union_empty] using b_lawBody_supported _ _
    (b_native_formula_supported I original p hp) (b_native_formula_supported I original p hp)

/-- Native truth uses its original input support and no primitive leaf. -/
private theorem b_native_truth_supported (I : Interpretation RP.theory RP.theory)
    (original : RepresentativeSupported I proper proper)
    {Γ : List RP.signature.SortType} (p : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (.truth p)) ⊆ proper.declarations := by
  change (Declaration.lawBody (P := RP)
    (⟨Γ.map I.onSort, I.translation.formula p, .truth⟩ : Law RP.signature) ∪ ∅) ⊆ _
  simpa only [Set.union_empty] using b_lawBody_supported _ _
    (b_native_formula_supported I original p hp) (a_formula_truth _)

/-- The original translated conjunction projection needs just its two inputs. -/
private theorem b_native_andLeft_supported (I : Interpretation RP.theory RP.theory)
    (original : RepresentativeSupported I proper proper)
    {Γ : List RP.signature.SortType} (p q : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations)
    (hq : Declaration.formulaSupport q ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (.andLeft p q)) ⊆ proper.declarations := by
  change (Declaration.lawBody (P := RP)
    (⟨Γ.map I.onSort, (I.translation.formula p).conj (I.translation.formula q), I.translation.formula p⟩ : Law RP.signature) ∪ ∅) ⊆ _
  have p' := b_native_formula_supported I original p hp
  have q' := b_native_formula_supported I original q hq
  simpa only [Set.union_empty] using b_lawBody_supported _ _ (a_formula_conj _ _ p' q') p'

/-- The original translated second projection keeps the same two formula supports. -/
private theorem b_native_andRight_supported (I : Interpretation RP.theory RP.theory)
    (original : RepresentativeSupported I proper proper)
    {Γ : List RP.signature.SortType} (p q : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations)
    (hq : Declaration.formulaSupport q ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (.andRight p q)) ⊆ proper.declarations := by
  change (Declaration.lawBody (P := RP)
    (⟨Γ.map I.onSort, (I.translation.formula p).conj (I.translation.formula q), I.translation.formula q⟩ : Law RP.signature) ∪ ∅) ⊆ _
  have p' := b_native_formula_supported I original p hp
  have q' := b_native_formula_supported I original q hq
  simpa only [Set.union_empty] using b_lawBody_supported _ _ (a_formula_conj _ _ p' q') q'

/-- Native translation of an original endpoint-only Eq.mp reads the same
stored child, through the source endpoint reader bridge. -/
private theorem b_native_mp_supported (I : Interpretation RP.theory RP.theory)
    {Γ : List RP.signature.SortType} {p q p' q' : Formula RP.signature Γ}
    (hp : p = p') (hq : q = q')
    (same : Derivation RP.theory p q = Derivation RP.theory p' q')
    (d : Derivation RP.theory p q)
    (hd : Declaration.derivation (I.translateDerivation d) ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (Eq.mp same d)) ⊆ proper.declarations := by
  apply treeSupported_of_check
  exact (treeObserves_translate_mp_raw I hp hq same d).trans (b_check_of_supported _ hd)

/-- The Eq.mpr spelling of the same source retyping preserves its actual native support. -/
private theorem b_native_mpr_supported (I : Interpretation RP.theory RP.theory)
    {Γ : List RP.signature.SortType} {p q p' q' : Formula RP.signature Γ}
    (hp : p = p') (hq : q = q')
    (same : Derivation RP.theory p q = Derivation RP.theory p' q')
    (d : Derivation RP.theory p' q')
    (hd : Declaration.derivation (I.translateDerivation d) ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (Eq.mpr same d)) ⊆ proper.declarations := by
  apply treeSupported_of_check
  exact (treeObserves_translate_mpr_raw I hp hq same d).trans (b_check_of_supported _ hd)

/-- Context transport changes neither the original translated node nor its declaration reader. -/
private theorem b_native_castContext_supported (I : Interpretation RP.theory RP.theory)
    {Γ Δ : List RP.signature.SortType} {p q : Formula RP.signature Γ}
    (d : Derivation RP.theory p q) (same : Γ = Δ)
    (hd : Declaration.derivation (I.translateDerivation d) ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (d.castContext same)) ⊆ proper.declarations := by
  cases same
  exact hd

/-- Native equality reflexivity uses no primitive declaration beyond retained sorts. -/
private theorem b_native_eqRefl_supported (I : Interpretation RP.theory RP.theory)
    {Γ : List RP.signature.SortType} {sort : RP.signature.SortType} (x : Var Γ sort) :
    Declaration.derivation (I.translateDerivation (.eqRefl x)) ⊆ proper.declarations := by
  change (Declaration.lawBody (P := RP)
    (⟨Γ.map I.onSort, .truth, .atom (.eq (x.mapSorts I.onSort) (x.mapSorts I.onSort))⟩ : Law RP.signature) ∪ ∅) ⊆ _
  have eqSupported : Declaration.formulaSupport (P := RP)
      (Formula.atom (.eq (x.mapSorts I.onSort) (x.mapSorts I.onSort))) ⊆ proper.declarations :=
    a_formulaSupport_of_symbols _ (Set.empty_subset _)
  simpa only [Set.union_empty] using b_lawBody_supported _ _ (a_formula_truth _) eqSupported

/-- The actual native exists-introduction node is only retyped by the
owning formula/renaming equations; its written target body is supported. -/
private theorem b_native_existsIntro_supported (I : Interpretation RP.theory RP.theory)
    (original : RepresentativeSupported I proper proper)
    {Γ : List RP.signature.SortType} {sort : RP.signature.SortType}
    (body : Formula RP.signature (sort :: Γ)) (x : Var Γ sort)
    (hb : Declaration.formulaSupport body ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (.existsIntro body x)) ⊆ proper.declarations := by
  have hp : I.translation.formula (body.rename (Renaming.openHead x)) =
      (I.translation.formula body).rename (Renaming.openHead (x.mapSorts I.onSort)) := by
    simpa only [Renaming.mapSorts_openHead] using
      I.translation.formula_rename body (Renaming.openHead x)
  have hq : I.translation.formula body.ex = (I.translation.formula body).ex := rfl
  apply b_mpr_supported hp hq
    (congrArg₂ (fun pp qq => Derivation RP.theory pp qq) hp hq)
  exact a_existsIntro_supported _ _ (b_native_formula_supported I original body hb)

/-- Native substitution keeps the same original equality node and the
actual translated body. Only the owning positive-translation casts are erased. -/
private theorem b_native_eqSubst_supported (I : Interpretation RP.theory RP.theory)
    (original : RepresentativeSupported I proper proper)
    {Γ : List RP.signature.SortType} {sort : RP.signature.SortType}
    (body : Formula RP.signature (sort :: Γ)) (x y : Var Γ sort)
    (hb : Declaration.formulaSupport body ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (.eqSubst body x y)) ⊆ proper.declarations := by
  have hx : I.translation.formula (body.rename (Renaming.openHead x)) =
      (I.translation.formula body).rename (Renaming.openHead (x.mapSorts I.onSort)) := by
    simpa only [Renaming.mapSorts_openHead] using
      I.translation.formula_rename body (Renaming.openHead x)
  have hy : I.translation.formula (body.rename (Renaming.openHead y)) =
      (I.translation.formula body).rename (Renaming.openHead (y.mapSorts I.onSort)) := by
    simpa only [Renaming.mapSorts_openHead] using
      I.translation.formula_rename body (Renaming.openHead y)
  have hp : I.translation.formula ((Formula.atom (.eq x y)).conj (body.rename (Renaming.openHead x))) =
      (Formula.atom (.eq (x.mapSorts I.onSort) (y.mapSorts I.onSort))).conj
        ((I.translation.formula body).rename (Renaming.openHead (x.mapSorts I.onSort))) :=
    congrArg (fun pp => (Formula.atom (.eq (x.mapSorts I.onSort) (y.mapSorts I.onSort))).conj pp) hx
  apply b_mpr_supported hp hy
    (congrArg₂ (fun pp qq => Derivation RP.theory pp qq) hp hy)
  let p := I.translation.formula body
  let xx := x.mapSorts I.onSort
  let yy := y.mapSorts I.onSort
  have hpBody := b_native_formula_supported I original body hb
  have heq : Declaration.formulaSupport (P := RP) (Formula.atom (.eq xx yy)) ⊆ proper.declarations :=
    a_formulaSupport_of_symbols _ (Set.empty_subset _)
  change (Declaration.lawBody (P := RP)
    (⟨Γ.map I.onSort, (Formula.atom (.eq xx yy)).conj (p.rename (Renaming.openHead xx)),
      p.rename (Renaming.openHead yy)⟩ : Law RP.signature) ∪ ∅) ⊆ _
  simpa only [Set.union_empty] using b_lawBody_supported _ _
    (a_formula_conj _ _ heq (a_formula_rename p _ hpBody)) (a_formula_rename p _ hpBody)

/-- Native exists-elimination retains its translated child. The existing
formula-conjunction/renaming equations only align its original sequent. -/
private theorem b_native_existsElim_supported (I : Interpretation RP.theory RP.theory)
    {Γ : List RP.signature.SortType} {sort : RP.signature.SortType}
    {body : Formula RP.signature (sort :: Γ)} {guard goal : Formula RP.signature Γ}
    (d : Derivation RP.theory ((guard.rename (fun i => .there i)).conj body)
      (goal.rename (fun i => .there i)))
    (hd : Declaration.derivation (I.translateDerivation d) ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (.existsElim d)) ⊆ proper.declarations := by
  have hg : I.translation.formula (guard.rename (fun i => Var.there (t := sort) i)) =
      (I.translation.formula guard).rename (fun i => Var.there (t := I.onSort sort) i) := by
    simpa only [Renaming.mapSorts_there] using
      I.translation.formula_rename guard (fun i => Var.there (t := sort) i)
  have hp : I.translation.formula ((guard.rename (fun i => Var.there (t := sort) i)).conj body) =
      ((I.translation.formula guard).rename (fun i => Var.there (t := I.onSort sort) i)).conj
        (I.translation.formula body) :=
    congrArg (fun pp => pp.conj (I.translation.formula body)) hg
  have hq : I.translation.formula (goal.rename (fun i => Var.there (t := sort) i)) =
      (I.translation.formula goal).rename (fun i => Var.there (t := I.onSort sort) i) := by
    simpa only [Renaming.mapSorts_there] using
      I.translation.formula_rename goal (fun i => Var.there (t := sort) i)
  change Declaration.derivation (Derivation.existsElim
    (p := I.translation.formula body) (c := I.translation.formula guard)
    (q := I.translation.formula goal) _) ⊆ _
  apply (Declaration.derivation_existsElim_subset _).trans
  apply b_mpr_supported hp.symm hq.symm
    (congrArg₂ (fun pp qq => Derivation RP.theory pp qq) hp.symm hq.symm)
  exact hd

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges.SetTheory
  RichFixtureCanonical

/-- An original source endpoint Eq.mp keeps the entire translated declaration set. -/
private theorem b_native_derivation_mp (I : Interpretation RP.theory RP.theory)
    {Γ : List RP.signature.SortType} {p q p' q' : Formula RP.signature Γ}
    (hp : p = p') (hq : q = q')
    (same : Derivation RP.theory p q = Derivation RP.theory p' q')
    (d : Derivation RP.theory p q) :
    Declaration.derivation (I.translateDerivation (Eq.mp same d)) =
      Declaration.derivation (I.translateDerivation d) := by
  cases hp
  cases hq
  rfl

/-- The same original endpoint equality in Eq.mpr form keeps every translated reference. -/
private theorem b_native_derivation_mpr (I : Interpretation RP.theory RP.theory)
    {Γ : List RP.signature.SortType} {p q p' q' : Formula RP.signature Γ}
    (hp : p = p') (hq : q = q')
    (same : Derivation RP.theory p q = Derivation RP.theory p' q')
    (d : Derivation RP.theory p' q') :
    Declaration.derivation (I.translateDerivation (Eq.mpr same d)) =
      Declaration.derivation (I.translateDerivation d) := by
  cases hp
  cases hq
  rfl

/-- Source-input substitution retains the same native derivation and every
original reference; the old empty-block writer uses this actual recursor. -/
private theorem b_native_derivation_input_subst (I : Interpretation RP.theory RP.theory)
    {Γ : List RP.signature.SortType} {p p' q : Formula RP.signature Γ}
    (same : p = p') (d : Derivation RP.theory p q) :
    Declaration.derivation (I.translateDerivation
      (Eq.ndrec (motive := fun input => Derivation RP.theory input q) d same)) =
      Declaration.derivation (I.translateDerivation d) := by
  cases same
  rfl

/-- Original andMono is the same cut/andIntro program after native translation. -/
private theorem b_native_andMono_supported (I : Interpretation RP.theory RP.theory)
    {Γ : List RP.signature.SortType} {p q r z : Formula RP.signature Γ}
    (d : Derivation RP.theory p q) (e : Derivation RP.theory r z)
    (hd : Declaration.derivation (I.translateDerivation d) ⊆ proper.declarations)
    (he : Declaration.derivation (I.translateDerivation e) ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (Derivation.andMono d e)) ⊆ proper.declarations := by
  change Declaration.derivation (Derivation.andMono (I.translateDerivation d) (I.translateDerivation e)) ⊆ _
  exact a_andMono_supported _ _ hd he

/-- The old conjunction writer is translated node for node, including the
empty block's actual truth node. Only original input formula support is used. -/
private theorem b_native_conjoinIntro_supported
    (I : Interpretation RP.theory RP.theory) (original : RepresentativeSupported I proper proper)
    {Γ : List RP.signature.SortType} {p : Formula RP.signature Γ}
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) :
    (Λ : List RP.signature.SortType) →
    (ps : ∀ {s}, Var Λ s → Formula RP.signature Γ) →
    (ds : ∀ {s} (i : Var Λ s), Derivation RP.theory p (ps i)) →
    (∀ {s} (i : Var Λ s), Declaration.derivation (I.translateDerivation (ds i)) ⊆ proper.declarations) →
    Declaration.derivation (I.translateDerivation (Derivation.conjoinIntro ps ds)) ⊆ proper.declarations
  | [], _, _, _ => b_native_truth_supported I original p hp
  | _ :: Λ, ps, ds, h => b_native_andIntro_supported I _ _ (h .here)
      (b_native_conjoinIntro_supported I original hp Λ
        (fun i => ps (.there i)) (fun i => ds (.there i)) (fun i => h (.there i)))

/-- The original finite conjunction projection uses its actual target formula
family and the same original source position under native translation. -/
private theorem b_native_conjoinAt_supported
    (I : Interpretation RP.theory RP.theory) (original : RepresentativeSupported I proper proper)
    {Γ : List RP.signature.SortType} :
    {Λ : List RP.signature.SortType} →
    (ps : ∀ {s}, Var Λ s → Formula RP.signature Γ) →
    (∀ {s} (i : Var Λ s), Declaration.formulaSupport (ps i) ⊆ proper.declarations) →
    {s : RP.signature.SortType} → (i : Var Λ s) →
    Declaration.derivation (I.translateDerivation (Derivation.conjoinAt ps i)) ⊆ proper.declarations
  | _, _ps, h, _, .here => b_native_andLeft_supported I original _ _
      (h .here) (a_formula_conjoin _ _ (fun i => h (.there i)))
  | _, _ps, h, _, .there i => b_native_cut_supported I _ _
      (b_native_andRight_supported I original _ _
        (h .here) (a_formula_conjoin _ _ (fun j => h (.there j))))
      (b_native_conjoinAt_supported I original _ (fun j => h (.there j)) i)

/-- Native translation reads the original existsElimPlain proof, whose extra
truth and reflexivity nodes use only the original supported body. -/
private theorem b_native_existsElimPlain_supported
    (I : Interpretation RP.theory RP.theory) (original : RepresentativeSupported I proper proper)
    {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    {body : Formula RP.signature (s :: Γ)} {goal : Formula RP.signature Γ}
    (d : Derivation RP.theory body (goal.rename (fun i => .there i)))
    (hb : Declaration.formulaSupport body ⊆ proper.declarations)
    (hd : Declaration.derivation (I.translateDerivation d) ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (Derivation.existsElimPlain d)) ⊆ proper.declarations := by
  unfold Derivation.existsElimPlain
  apply b_native_cut_supported I
  · exact b_native_andIntro_supported I _ _
      (b_native_truth_supported I original _ (a_formula_ex body hb))
      (b_native_refl_supported I original _ (a_formula_ex body hb))
  · apply b_native_existsElim_supported I
    exact b_native_cut_supported I _ _
      (b_native_andRight_supported I original _ _ (a_formula_truth _) hb) hd

/-- The original existsMono tail keeps its stored intro node and its owning
endpoint equations, before native translation is read. -/
private theorem b_native_existsMono_supported
    (I : Interpretation RP.theory RP.theory) (original : RepresentativeSupported I proper proper)
    {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    {p q : Formula RP.signature (s :: Γ)} (d : Derivation RP.theory p q)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations)
    (hq : Declaration.formulaSupport q ⊆ proper.declarations)
    (hd : Declaration.derivation (I.translateDerivation d) ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (Derivation.existsMono d)) ⊆ proper.declarations := by
  let introRule := Derivation.existsIntro (T := RP.theory)
    (q.rename (Renaming.lift (fun i => Var.there (t := s) i))) Var.here
  have hi : Declaration.derivation (I.translateDerivation introRule) ⊆ proper.declarations :=
    b_native_existsIntro_supported I original (Γ := s :: Γ) (sort := s)
      (q.rename (Renaming.lift (fun i => Var.there (t := s) i)))
      (Var.here : Var (s :: Γ) s)
      (a_formula_rename q (Renaming.lift (fun i => Var.there (t := s) i)) hq)
  have hp' : (q.rename (Renaming.lift (fun i => Var.there (t := s) i))).rename
      (Renaming.openHead Var.here) = q := by
    rw [Formula.rename_comp, Renaming.openHead_lift_shift, Formula.rename_id]
  have hq' : (q.rename (Renaming.lift (fun i => Var.there (t := s) i))).ex =
      q.ex.rename (fun i => Var.there (t := s) i) := (Formula.rename_ex ..).symm
  unfold Derivation.existsMono
  apply b_native_existsElimPlain_supported I original
  · exact hp
  apply b_native_cut_supported I _ _ hd
  simpa only [introRule, id_eq, b_native_derivation_mp I hp' hq',
    b_native_derivation_mpr I hp'.symm hq'.symm] using hi

/-- The same original existsManyMono recursion binds the same supported source formulas. -/
private theorem b_native_existsManyMono_supported
    (I : Interpretation RP.theory RP.theory) (original : RepresentativeSupported I proper proper) :
    {Γ Λ : List RP.signature.SortType} → {p q : Formula RP.signature (Λ ++ Γ)} →
    (d : Derivation RP.theory p q) →
    Declaration.formulaSupport p ⊆ proper.declarations →
    Declaration.formulaSupport q ⊆ proper.declarations →
    Declaration.derivation (I.translateDerivation d) ⊆ proper.declarations →
    Declaration.derivation (I.translateDerivation (Derivation.existsManyMono d)) ⊆ proper.declarations
  | _, [], _, _, _d, _, _, hd => hd
  | _, _ :: Λ, p, q, d, hp, hq, hd =>
    b_native_existsManyMono_supported I original (Λ := Λ) (Derivation.existsMono d)
      (a_formula_ex p hp) (a_formula_ex q hq)
      (b_native_existsMono_supported I original d hp hq hd)

/-- Native translation follows the old existential-introduction writer,
with the same source witnesses and the same endpoint equality. -/
private theorem b_native_existsManyIntro_supported
    (I : Interpretation RP.theory RP.theory) (original : RepresentativeSupported I proper proper) :
    {Γ : List RP.signature.SortType} → (Λ : List RP.signature.SortType) →
    (witness : Renaming Λ Γ) → (body : Formula RP.signature (Λ ++ Γ)) →
    Declaration.formulaSupport body ⊆ proper.declarations →
    Declaration.derivation (I.translateDerivation
      (Derivation.existsManyIntro (T := RP.theory) witness body)) ⊆ proper.declarations
  | Γ, [], _, body, hb => by
    change Declaration.derivation (I.translateDerivation
      (Eq.ndrec (motive := fun input : Formula RP.signature Γ => Derivation RP.theory input body)
        (Derivation.refl (T := RP.theory) body) (Formula.rename_id body).symm)) ⊆ proper.declarations
    rw [b_native_derivation_input_subst]
    exact b_native_refl_supported I original body hb
  | Γ, sort :: Λ, witness, body, hb => by
    let tail : Renaming Λ Γ := fun i => witness (.there i)
    let head : Var (Λ ++ Γ) sort := (witness .here).shift Λ
    let filled := body.rename (Renaming.openHead head)
    have same : filled.rename (Renaming.append tail (fun i => i)) =
        body.rename (Renaming.append witness (fun i => i)) := by
      simp only [filled, Formula.rename_comp]
      congr 1
      funext t i
      cases i with
      | here => exact Renaming.append_shift tail (fun j => j) (witness .here)
      | there i => rw [Renaming.comp_apply, Renaming.openHead_there, Renaming.append_there]
    have child := b_native_existsManyIntro_supported I original Λ tail filled
      (a_formula_rename body _ hb)
    have packed := b_native_existsManyMono_supported I original
      (Derivation.existsIntro (T := RP.theory) body head)
      (a_formula_rename body _ hb) (a_formula_ex body hb)
      (b_native_existsIntro_supported I original body head hb)
    have result := b_native_cut_supported I _ _ child packed
    simpa only [Derivation.existsManyIntro, id_eq,
      b_native_derivation_mpr I same.symm rfl, b_native_derivation_mp I same rfl] using result

/-- The old existential-elimination recursion is read natively with its
original body support, not a completed target-writer support hypothesis. -/
private theorem b_native_existsManyElim_supported
    (I : Interpretation RP.theory RP.theory) (original : RepresentativeSupported I proper proper) :
    {Γ : List RP.signature.SortType} → (Λ : List RP.signature.SortType) →
    {body : Formula RP.signature (Λ ++ Γ)} → {q : Formula RP.signature Γ} →
    (d : Derivation RP.theory body (q.rename (Var.shift Λ))) →
    Declaration.formulaSupport body ⊆ proper.declarations →
    Declaration.derivation (I.translateDerivation d) ⊆ proper.declarations →
    Declaration.derivation (I.translateDerivation (Derivation.existsManyElim d)) ⊆ proper.declarations
  | _, [], _, q, d, _, hd => by
    have same : q.rename (Var.shift ([] : List RP.signature.SortType)) = q := by
      rw [Var.shift_nil, Formula.rename_id]
    simpa only [Derivation.existsManyElim, id_eq,
      b_native_derivation_mp I rfl same,
      b_native_derivation_mpr I rfl same.symm] using hd
  | Γ, sort :: Λ, body, q, d, hb, hd => by
    have same : (q.rename (Var.shift Λ)).rename (fun i => Var.there (t := sort) i) =
        q.rename (Var.shift (sort :: Λ)) := by
      rw [Formula.rename_comp, ← Renaming.shift_cons_comp]
    let child : Derivation RP.theory body
        ((q.rename (Var.shift Λ)).rename (fun i => Var.there (t := sort) i)) :=
      Eq.mpr (congrArg (Derivation RP.theory body) same) d
    have childSupport : Declaration.derivation (I.translateDerivation child) ⊆ proper.declarations := by
      simpa only [child, id_eq, b_native_derivation_mpr I rfl same] using hd
    have plain := b_native_existsElimPlain_supported I original child hb childSupport
    have result := b_native_existsManyElim_supported I original Λ
      (Derivation.existsElimPlain child) (a_formula_ex body hb) plain
    simpa only [Derivation.existsManyElim, id_eq, child] using result

/-- The original variable-equality symmetry tree is translated constructor by constructor. -/
private theorem b_native_eqSymm_supported
    (I : Interpretation RP.theory RP.theory) (original : RepresentativeSupported I proper proper)
    {Γ : List RP.signature.SortType} {sort : RP.signature.SortType} (x y : Var Γ sort) :
    Declaration.derivation (I.translateDerivation (Derivation.eqSymm (T := RP.theory) x y)) ⊆ proper.declarations := by
  unfold Derivation.eqSymm
  exact b_native_cut_supported I _ _
    (b_native_andIntro_supported I _ _
      (b_native_refl_supported I original _ (b_left_formula_eq x y))
      (b_native_cut_supported I _ _
        (b_native_truth_supported I original _ (b_left_formula_eq x y))
        (b_native_eqRefl_supported I x)))
    (b_native_eqSubst_supported I original _ x y (b_left_formula_eq _ _))

/-- Native equality-tuple symmetry retains the original conjoinAt/eqSymm witnesses. -/
private theorem b_native_equalArgumentsSymm_supported
    (I : Interpretation RP.theory RP.theory) (original : RepresentativeSupported I proper proper)
    {Γ Λ : List RP.signature.SortType} (left right : Renaming Λ Γ) :
    Declaration.derivation (I.translateDerivation
      (Derivation.equalArgumentsSymm (T := RP.theory) left right)) ⊆ proper.declarations := by
  unfold Derivation.equalArgumentsSymm
  apply b_native_conjoinIntro_supported I original
    (b_left_formula_equalArguments Λ left right)
  intro sort i
  exact b_native_cut_supported I _ _
    (b_native_conjoinAt_supported I original _ (fun j => b_left_formula_eq (left j) (right j)) i)
    (b_native_eqSymm_supported I original (left i) (right i))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges.SetTheory
  RichFixtureCanonical

/-- Native translation reads the exact original renameAlongEqual tree.
The original body's support supplies each renamed body; the recursive child
and eqSubst node keep their original choices and owning endpoint equalities. -/
private theorem b_native_renameAlongEqual_supported
    (I : Interpretation RP.theory RP.theory)
    (original : RepresentativeSupported I proper proper) :
    {Γ : List RP.signature.SortType} → {Λ Δ : List RP.signature.SortType} →
    (body : Formula RP.signature (Λ ++ Δ)) →
    (left right : Renaming Λ Γ) → (ambient : Renaming Δ Γ) →
    Declaration.formulaSupport body ⊆ proper.declarations →
    Declaration.derivation (P := RP)
      (I.translateDerivation
        (Derivation.renameAlongEqual (T := RP.theory) body left right ambient)) ⊆ proper.declarations
  | _, [], _, body, _, _, ambient, hb =>
    b_native_andRight_supported I original _ _
      (a_formula_truth _) (a_formula_rename body ambient hb)
  | Γ, s :: Λ, Δ, body, left, right, ambient, hb => by
    -- These are the literal local data in DerivationLemmas.renameAlongEqual.
    let leftTail : Renaming Λ Γ := fun i => left (.there i)
    let rightTail : Renaming Λ Γ := fun i => right (.there i)
    let openBody := body.rename (Renaming.lift (Renaming.append leftTail ambient))
    let middle := body.rename (Renaming.cons (right .here) (Renaming.append leftTail ambient))
    have headInput :
        (Formula.atom (.eq (left .here) (right .here))).conj
          (openBody.rename (Renaming.openHead (left .here))) =
        (Formula.atom (.eq (left .here) (right .here))).conj
          (body.rename (Renaming.append left ambient)) := by
      simp only [openBody, Formula.rename_comp, Renaming.openHead_comp_lift, Renaming.append]
      rfl
    have headOutput : openBody.rename (Renaming.openHead (right .here)) = middle := by
      simp only [openBody, middle, Formula.rename_comp, Renaming.openHead_comp_lift]
    have headSupport := b_native_eqSubst_supported I original
      openBody (left .here) (right .here) (a_formula_rename body _ hb)
    have tailSupport := b_native_renameAlongEqual_supported I original
      (body.rename (Renaming.moveHead (Γ := Δ) Λ))
      leftTail rightTail (Renaming.cons (right .here) ambient)
      (a_formula_rename body _ hb)
    have tailInput :
        (Formula.equalArguments Λ leftTail rightTail).conj
          ((body.rename (Renaming.moveHead (Γ := Δ) Λ)).rename
            (Renaming.append leftTail (Renaming.cons (right .here) ambient))) =
        (Formula.equalArguments Λ leftTail rightTail).conj middle := by
      simp only [middle, Formula.rename_comp, Renaming.append_moveHead]
    have tailOutput :
        (body.rename (Renaming.moveHead (Γ := Δ) Λ)).rename
          (Renaming.append rightTail (Renaming.cons (right .here) ambient)) =
        body.rename (Renaming.append right ambient) := by
      simp only [Formula.rename_comp, Renaming.append_moveHead, Renaming.append, rightTail]
    -- Only the original source writer is exposed. Native translation stays
    -- behind its constructor-support APIs, including at both source casts.
    unfold Derivation.renameAlongEqual
    apply b_native_cut_supported I
    · apply b_native_andIntro_supported I
      · exact b_native_cut_supported I _ _
          (b_native_andLeft_supported I original _ _
            (b_left_formula_equalArguments (s :: Λ) left right)
            (a_formula_rename body _ hb))
          (b_native_andRight_supported I original _ _
            (b_left_formula_eq (left .here) (right .here))
            (b_left_formula_equalArguments Λ leftTail rightTail))
      · apply b_native_cut_supported I
        · apply b_native_andIntro_supported I
          · exact b_native_cut_supported I _ _
              (b_native_andLeft_supported I original _ _
                (b_left_formula_equalArguments (s :: Λ) left right)
                (a_formula_rename body _ hb))
              (b_native_andLeft_supported I original _ _
                (b_left_formula_eq (left .here) (right .here))
                (b_left_formula_equalArguments Λ leftTail rightTail))
          · exact b_native_andRight_supported I original _ _
              (b_left_formula_equalArguments (s :: Λ) left right)
              (a_formula_rename body _ hb)
        · simpa only [id_eq, b_native_derivation_mp I headInput headOutput,
            b_native_derivation_mpr I headInput.symm headOutput.symm] using headSupport
    · simpa only [id_eq, b_native_derivation_mp I tailInput tailOutput,
        b_native_derivation_mpr I tailInput.symm tailOutput.symm] using tailSupport

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges.SetTheory
  RichFixtureCanonical

/-- Original pair endpoint transport preserves the actual native support
of each stored proof; no replacement witness is selected. -/
private theorem b_native_pair_mpr_supported (I : Interpretation RP.theory RP.theory)
    {Γ : List RP.signature.SortType} {p q p' q' : Formula RP.signature Γ}
    (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q')
    (d : Trees RP.theory p' q')
    (hd : Declaration.derivation (I.translateDerivation d.1) ⊆ proper.declarations ∧
      Declaration.derivation (I.translateDerivation d.2) ⊆ proper.declarations) :
    Declaration.derivation (I.translateDerivation (Eq.mpr same d).1) ⊆ proper.declarations ∧
      Declaration.derivation (I.translateDerivation (Eq.mpr same d).2) ⊆ proper.declarations := by
  constructor
  · apply treeSupported_of_check
    exact (treeObserves_translate_pair_mpr_raw_fst I hp hq same d).trans
      (b_check_of_supported _ hd.1)
  · apply treeSupported_of_check
    exact (treeObserves_translate_pair_mpr_raw_snd I hp hq same d).trans
      (b_check_of_supported _ hd.2)

/-- Native translation reads the original exact old primitiveGraph pair.
Only the retained original operation and original representative support are
inputs; all recursive source casts and quantifier nodes are retained. -/
private theorem b_native_primitiveGraph_supported
    (I : Interpretation RP.theory RP.theory) (original : RepresentativeSupported I proper proper)
    {Γ : List RP.signature.SortType}
    (op : Operation RP.signature) (inputs : Renaming op.arity.inputs Γ)
    (y : Var Γ op.arity.output) (kept : Declaration.ofOperation op ∈ proper.declarations) :
    Declaration.derivation (I.translateDerivation
      (Derivation.primitiveGraph (T := RP.theory) op inputs y).1) ⊆ proper.declarations ∧
    Declaration.derivation (I.translateDerivation
      (Derivation.primitiveGraph (T := RP.theory) op inputs y).2) ⊆ proper.declarations := by
  let Λ := op.arity.inputs
  let left : Renaming Λ (Λ ++ Γ) := Var.inLeft Γ
  let right : Renaming Λ (Λ ++ Γ) := fun i => (inputs i).shift Λ
  let lift : Renaming Γ (Λ ++ Γ) := Var.shift Λ
  let graphAtom : Formula RP.signature Γ := .atom (.graph op inputs y)
  let atomOnWitnesses : Formula RP.signature (Λ ++ Γ) := .atom (.graph op left (lift y))
  let body := (Formula.equalArguments Λ right left).conj atomOnWitnesses
  have hg : Declaration.formulaSupport (P := RP) graphAtom ⊆ proper.declarations :=
    b_left_formula_graph op inputs y kept
  have ha : Declaration.formulaSupport (P := RP) atomOnWitnesses ⊆ proper.declarations :=
    b_left_formula_graph op left (lift y) kept
  have hb : Declaration.formulaSupport (P := RP) body ⊆ proper.declarations :=
    a_formula_conj _ _ (b_left_formula_equalArguments Λ right left) ha
  have atomAfterChange : atomOnWitnesses.rename (Renaming.append right lift) =
      graphAtom.rename lift := by
    simp only [atomOnWitnesses, graphAtom, Formula.rename_atom, Atomic.rename_graph, left, right,
      Renaming.append_inLeft, lift, Renaming.append_shift]
  have changedInput :
      (Formula.equalArguments Λ left right).conj
        (atomOnWitnesses.rename (Renaming.append left lift)) =
      (Formula.equalArguments Λ left right).conj atomOnWitnesses := by
    simp only [left, lift, Renaming.append_blocks, Formula.rename_id]
  have changedSupport := b_native_renameAlongEqual_supported I original
    atomOnWitnesses left right lift ha
  let raw := Derivation.renameAlongEqual (T := RP.theory) (Γ := Λ ++ Γ)
    atomOnWitnesses left right lift
  let d : Derivation RP.theory
      ((Formula.equalArguments Λ left right).conj
        (atomOnWitnesses.rename (Renaming.append left lift))) (graphAtom.rename lift) :=
    Eq.mp (congrArg (Derivation RP.theory
      ((Formula.equalArguments Λ left right).conj
        (atomOnWitnesses.rename (Renaming.append left lift)))) atomAfterChange) raw
  have dSupport : Declaration.derivation (I.translateDerivation d) ⊆ proper.declarations := by
    simpa only [d, raw, id_eq, b_native_derivation_mp I rfl atomAfterChange] using changedSupport
  let d' : Derivation RP.theory ((Formula.equalArguments Λ left right).conj atomOnWitnesses)
      (graphAtom.rename lift) := by
    simpa only [left, lift, Renaming.append_blocks, Formula.rename_id] using d
  have d'Support : Declaration.derivation (I.translateDerivation d') ⊆ proper.declarations := by
    simpa only [d', id_eq, b_native_derivation_mp I changedInput rfl,
      b_native_derivation_mpr I changedInput.symm rfl] using dSupport
  let toAtom : Derivation RP.theory body (graphAtom.rename lift) :=
    .cut (Derivation.andMono (T := RP.theory)
      (Derivation.equalArgumentsSymm (T := RP.theory) (Γ := Λ ++ Γ) (Λ := Λ) right left)
      (Derivation.refl (T := RP.theory) atomOnWitnesses)) d'
  have toAtomSupport : Declaration.derivation (I.translateDerivation toAtom) ⊆ proper.declarations :=
    b_native_cut_supported I _ _ (b_native_andMono_supported I _ _
      (b_native_equalArgumentsSymm_supported I original right left)
      (b_native_refl_supported I original _ ha)) d'Support
  have filledOld {t : RP.signature.SortType} (i : Var Γ t) :
      Renaming.append inputs (fun j => j) (i.shift Λ) = i :=
    Renaming.append_id_shift inputs i
  have filled : body.rename (Renaming.append inputs (fun i => i)) =
      (Formula.equalArguments Λ inputs inputs).conj graphAtom := by
    simp only [body, Formula.rename_conj, Formula.rename_atom, Formula.equalArguments,
      Formula.rename_conjoin, Atomic.rename_eq, Atomic.rename_graph, atomOnWitnesses, graphAtom, right, left, lift,
      filledOld, Renaming.append_inLeft]
  have introSupport := b_native_existsManyIntro_supported I original Λ inputs body hb
  let introBlock : Derivation RP.theory
      ((Formula.equalArguments Λ inputs inputs).conj graphAtom) (Formula.existsMany Λ body) :=
    Eq.mp (congrArg (fun input => Derivation RP.theory input (Formula.existsMany Λ body)) filled)
      (Derivation.existsManyIntro (T := RP.theory) inputs body)
  have introBlockSupport : Declaration.derivation (I.translateDerivation introBlock) ⊆ proper.declarations := by
    simpa only [introBlock, id_eq, b_native_derivation_mp I filled rfl] using introSupport
  let reflexiveTuple : Derivation RP.theory graphAtom (Formula.equalArguments Λ inputs inputs) :=
    Derivation.conjoinIntro (T := RP.theory)
      (fun i => Formula.atom (.eq (inputs i) (inputs i)))
      (fun i => Derivation.cut (T := RP.theory) (Derivation.truth (T := RP.theory) graphAtom)
        (Derivation.eqRefl (T := RP.theory) (inputs i)))
  have reflexiveSupport : Declaration.derivation (I.translateDerivation reflexiveTuple) ⊆ proper.declarations :=
    b_native_conjoinIntro_supported I original hg Λ _ _
      (fun i => b_native_cut_supported I _ _
        (b_native_truth_supported I original graphAtom hg) (b_native_eqRefl_supported I (inputs i)))
  have forwardSupport := b_native_existsManyElim_supported I original Λ toAtom hb toAtomSupport
  have backwardSupport := b_native_cut_supported I _ introBlock
    (b_native_andIntro_supported I _ _ reflexiveSupport (b_native_refl_supported I original graphAtom hg))
    introBlockSupport
  have graphSame :
      (Term.app op (fun i => Term.var (inputs i))).graphAt (fun i => i) y =
      Formula.existsMany Λ body := Term.graphAt_app_vars op inputs y
  have stored : Derivation.primitiveGraph (T := RP.theory) op inputs y =
      Eq.mpr (congrArg
        (fun p => Derivation RP.theory p graphAtom × Derivation RP.theory graphAtom p) graphSame)
        ⟨Derivation.existsManyElim toAtom, .cut (.andIntro reflexiveTuple (.refl _)) introBlock⟩ := by
    rfl
  rw [stored]
  exact b_native_pair_mpr_supported I graphSame rfl _ _ ⟨forwardSupport, backwardSupport⟩

/-- The exact original identityGraph is read natively at its stored positions. -/
private theorem b_native_identityGraph_supported
    (I : Interpretation RP.theory RP.theory) (original : RepresentativeSupported I proper proper)
    (op : Operation RP.signature) (kept : Declaration.ofOperation op ∈ proper.declarations) :
    Declaration.derivation (I.translateDerivation (Translation.identityGraph RP.theory op).1) ⊆ proper.declarations ∧
    Declaration.derivation (I.translateDerivation (Translation.identityGraph RP.theory op).2) ⊆ proper.declarations :=
  b_native_primitiveGraph_supported I original op (fun i => .there (i.mapSorts id)) .here kept

/-- The first original right-unitor identityFormula tree has no omitted
observation reference after the actual native translation. -/
private theorem b_native_identity_canonical_checkFalse_fst
    (I : Interpretation RP.theory RP.theory) (original : RepresentativeSupported I proper proper)
    (op : Operation RP.signature) (kept : Declaration.ofOperation op ∈ proper.declarations) :
    treeObserves (I.translateDerivation (Translation.identityFormula RP.theory
      (.atom (.graph op (fun i => .there i) .here))).1) = false := by
  let inputs : Renaming op.arity.inputs (op.arity.output :: op.arity.inputs) := fun i => .there i
  let y : Var (op.arity.output :: op.arity.inputs) op.arity.output := .here
  let rho : Renaming (op.arity.output :: op.arity.inputs.map id)
      ((op.arity.output :: op.arity.inputs).map id) :=
    Renaming.cons (y.mapSorts id) (inputs.mapSorts id)
  have hs := (b_native_identityGraph_supported I original op kept).1
  have hr := b_native_rename_supported I rho (Translation.identityGraph RP.theory op).1 hs
  exact (translate_identityAtomic_graph_reader_fst I op).trans (b_check_of_supported _ hr)

/-- The inverse original identityFormula projection is independently supported
through the same stored identityGraph and its original source retyping. -/
private theorem b_native_identity_canonical_checkFalse_snd
    (I : Interpretation RP.theory RP.theory) (original : RepresentativeSupported I proper proper)
    (op : Operation RP.signature) (kept : Declaration.ofOperation op ∈ proper.declarations) :
    treeObserves (I.translateDerivation (Translation.identityFormula RP.theory
      (.atom (.graph op (fun i => .there i) .here))).2) = false := by
  let inputs : Renaming op.arity.inputs (op.arity.output :: op.arity.inputs) := fun i => .there i
  let y : Var (op.arity.output :: op.arity.inputs) op.arity.output := .here
  let rho : Renaming (op.arity.output :: op.arity.inputs.map id)
      ((op.arity.output :: op.arity.inputs).map id) :=
    Renaming.cons (y.mapSorts id) (inputs.mapSorts id)
  have hs := (b_native_identityGraph_supported I original op kept).2
  have hr := b_native_rename_supported I rho (Translation.identityGraph RP.theory op).2 hs
  exact (translate_identityAtomic_graph_reader_snd I op).trans (b_check_of_supported _ hr)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
open CategoryTheory DeclarationContext PolynomialRealizations RichFixtureCanonical SemanticChanges.SetTheory
open DeclarationContext.Selected

/-- The original graph contains only retained actual term names and bound sorts. -/
private theorem a_term_graphAt_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    (t : Term RP.signature Γ s) (ht : termReferences t ⊆ proper.declarations) :
    ∀ {Δ : List RP.signature.SortType} (rho : Renaming Γ Δ) (out : Var Δ s),
      Declaration.formulaSupport (t.graphAt rho out) ⊆ proper.declarations := by
  induction t with
  | var i =>
    intro Δ rho out
    apply a_formulaSupport_of_symbols
    rw [Term.graphAt_var, Declaration.formula_atom, Declaration.atomic_eq]
    exact Set.empty_subset _
  | app op args ih =>
    intro Δ rho out
    rw [termReferences_app] at ht
    have hop := ht (Or.inl (Set.mem_singleton _))
    rw [Term.graphAt_app]
    apply a_formula_existsMany
    apply a_formula_conj
    · exact a_formula_conjoin _ _ (fun i => ih i (fun _ h => ht (Or.inr ⟨_,i,h⟩)) _ _)
    · apply a_formulaSupport_of_symbols
      rw [Declaration.formula_atom, Declaration.atomic_graph]
      exact Set.singleton_subset_iff.mpr hop
  | letBind init body hi hb =>
    intro Δ rho out
    rw [termReferences_letBind] at ht
    rw [Term.graphAt_letBind]
    apply a_formula_ex
    apply a_formula_conj
    · exact hi (fun _ h => ht (Or.inr (Or.inl h))) _ _
    · exact hb (fun _ h => ht (Or.inr (Or.inr h))) _ _

/-- A canonical original graph is the same graph at its original output position. -/
private theorem a_term_graph_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    (t : Term RP.signature Γ s) (ht : termReferences t ⊆ proper.declarations) :
    Declaration.formulaSupport t.graph ⊆ proper.declarations := by
  rw [Term.graph_eq_graphAt]
  exact a_term_graphAt_supported t ht _ _

/-- The strict binder list uses only the actual supplied terms and retained binding sorts. -/
private theorem a_letArguments_refs :
    {Γ : List RP.signature.SortType} → (Λ : List RP.signature.SortType) →
    {s : RP.signature.SortType} →
    (args : ∀ {t}, Var Λ t → Term RP.signature Γ t) →
    (body : Term RP.signature (Λ ++ Γ) s) →
    (∀ {t} (i : Var Λ t), termReferences (args i) ⊆ proper.declarations) →
    termReferences body ⊆ proper.declarations →
    termReferences (Term.letArguments args body) ⊆ proper.declarations
  | _, [], _, _, _, _, hb => hb
  | _, a :: Λ, _, args, body, ha, hb => by
    rw [Term.letArguments_cons, termReferences_letBind]
    refine Set.union_subset
      (Set.singleton_subset_iff.mpr (NaturalInterpretationContextExamples.sort_mem_properContext a)) ?_
    apply Set.union_subset (ha .here)
    exact a_letArguments_refs Λ _ _
      (fun i => by rw [termReferences_rename]; exact ha (.there i))
      (by rw [termReferences_rename]; exact hb)

/-- Original strict application retains only the original replacement and argument references. -/
private theorem a_applyStrict_refs {Γ Λ : List RP.signature.SortType} {s : RP.signature.SortType}
    (body : Term RP.signature Λ s) (args : ∀ {t}, Var Λ t → Term RP.signature Γ t)
    (hb : termReferences body ⊆ proper.declarations)
    (ha : ∀ {t} (i : Var Λ t), termReferences (args i) ⊆ proper.declarations) :
    termReferences (body.applyStrict args) ⊆ proper.declarations := by
  rw [Term.applyStrict_eq_letArguments]
  exact a_letArguments_refs Λ _ _ ha (by rw [termReferences_rename]; exact hb)

/-- The actual representative gives each retained replacement term's original references. -/
private theorem a_replacement_refs
    (I : Interpretation RP.theory RP.theory) (original : RepresentativeSupported I proper proper)
    (op : Operation RP.signature) (hop : Declaration.ofOperation op ∈ proper.declarations) :
    termReferences (I.translation.operation op) ⊆ proper.declarations :=
  (termReferences_subset_graph _).trans
    (Set.subset_union_right.trans (original.operations op hop))

/-- Translating the actual term preserves references whenever each retained original
operation has a retained actual replacement term. This is syntax input, not proof support. -/
private theorem a_translation_refs_of_operations
    {f : RP.signature.SortType → RP.signature.SortType}
    (tr : Translation RP.signature RP.signature f)
    (operations : ∀ op : Operation RP.signature, Declaration.ofOperation op ∈ proper.declarations →
      termReferences (tr.operation op) ⊆ proper.declarations)
    {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    (t : Term RP.signature Γ s) (ht : termReferences t ⊆ proper.declarations) :
    termReferences (tr.term t) ⊆ proper.declarations := by
  induction t with
  | var i => rw [Translation.term_var, termReferences_var]; exact Set.empty_subset _
  | app op args ih =>
    rw [termReferences_app] at ht
    rw [Translation.term_app]
    apply a_applyStrict_refs _ _ (operations op (ht (Or.inl (Set.mem_singleton _))))
    refine @Var.forall_mapSorts _ _ op.arity.inputs f
      (fun {_} i => termReferences (Var.reindex f (fun i => tr.term (args i)) i) ⊆ proper.declarations) ?_
    intro s i
    rw [Var.reindex_mapSorts]
    exact ih i (fun _ h => ht (Or.inr ⟨_,i,h⟩))
  | @letBind Γ b s init body hi hb =>
    rw [termReferences_letBind] at ht
    rw [Translation.term_letBind, termReferences_letBind]
    exact Set.union_subset
      (Set.singleton_subset_iff.mpr (NaturalInterpretationContextExamples.sort_mem_properContext (f b)))
      (Set.union_subset (hi (fun _ h => ht (Or.inr (Or.inl h))))
        (hb (fun _ h => ht (Or.inr (Or.inr h)))))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
open CategoryTheory DeclarationContext PolynomialRealizations RichFixtureCanonical SemanticChanges.SetTheory
open DeclarationContext.Selected

/-- Retyping only the written endpoints preserves support of each same stored tree. -/
private theorem a_pair_mpr_supported {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p' q')
    (hd : Declaration.derivation d.1 ⊆ proper.declarations ∧ Declaration.derivation d.2 ⊆ proper.declarations) :
    Declaration.derivation (Eq.mpr same d).1 ⊆ proper.declarations ∧
      Declaration.derivation (Eq.mpr same d).2 ⊆ proper.declarations := by
  cases hp
  cases hq
  exact hd

/-- Forward endpoint-only pair transport has the same original support. -/
private theorem a_pair_mp_supported {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p q)
    (hd : Declaration.derivation d.1 ⊆ proper.declarations ∧ Declaration.derivation d.2 ⊆ proper.declarations) :
    Declaration.derivation (Eq.mp same d).1 ⊆ proper.declarations ∧
      Declaration.derivation (Eq.mp same d).2 ⊆ proper.declarations := by
  cases hp
  cases hq
  exact hd

/-- An original reverse type transport is the forward transport along its same inverse. -/
private theorem a_type_mpr_as_mp {A B : Type} (same : A = B) (d : B) :
    Eq.mpr same d = Eq.mp same.symm d := rfl

/-- Composing only type transports leaves the original stored value unchanged. -/
private theorem a_type_mp_comp {A B C : Type} (first : A = B) (second : B = C) (d : A) :
    Eq.mp second (Eq.mp first d) = Eq.mp (first.trans second) d := by
  cases first
  cases second
  rfl

/-- The two actual refl nodes keep the supplied formula. -/
private theorem a_treesRefl_supported {Γ : List RP.signature.SortType} (p : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) :
    Declaration.derivation (treesRefl (T := RP.theory) p).1 ⊆ proper.declarations ∧
      Declaration.derivation (treesRefl (T := RP.theory) p).2 ⊆ proper.declarations :=
  ⟨a_refl_supported p hp, a_refl_supported p hp⟩

/-- The two original cuts retain precisely the supplied comparison trees. -/
private theorem a_treesTrans_supported {Γ : List RP.signature.SortType}
    {p q r : Formula RP.signature Γ} (d : Trees RP.theory p q) (e : Trees RP.theory q r)
    (hd : Declaration.derivation d.1 ⊆ proper.declarations ∧ Declaration.derivation d.2 ⊆ proper.declarations)
    (he : Declaration.derivation e.1 ⊆ proper.declarations ∧ Declaration.derivation e.2 ⊆ proper.declarations) :
    Declaration.derivation (treesTrans d e).1 ⊆ proper.declarations ∧
      Declaration.derivation (treesTrans d e).2 ⊆ proper.declarations :=
  ⟨a_cut_supported d.1 e.1 hd.1 he.1, a_cut_supported e.2 d.2 he.2 hd.2⟩

/-- Original paired renaming retains all original nodes. -/
private theorem a_treesRename_supported {Γ Δ : List RP.signature.SortType}
    {p q : Formula RP.signature Γ} (d : Trees RP.theory p q) (rho : Renaming Γ Δ)
    (hd : Declaration.derivation d.1 ⊆ proper.declarations ∧ Declaration.derivation d.2 ⊆ proper.declarations) :
    Declaration.derivation (treesRename d rho).1 ⊆ proper.declarations ∧
      Declaration.derivation (treesRename d rho).2 ⊆ proper.declarations :=
  ⟨a_rename_supported rho d.1 hd.1, a_rename_supported rho d.2 hd.2⟩

/-- The same context cast preserves support of each original pair component. -/
private theorem a_treesCast_supported {Γ Δ : List RP.signature.SortType}
    {p q : Formula RP.signature Γ} (d : Trees RP.theory p q) (same : Γ = Δ)
    (hd : Declaration.derivation d.1 ⊆ proper.declarations ∧ Declaration.derivation d.2 ⊆ proper.declarations) :
    Declaration.derivation (treesCast d same).1 ⊆ proper.declarations ∧
      Declaration.derivation (treesCast d same).2 ⊆ proper.declarations := by
  cases same
  exact hd

/-- The original andMono nodes retain the actual input trees. -/
private theorem a_treesConj_supported {Γ : List RP.signature.SortType}
    {p q r z : Formula RP.signature Γ} (d : Trees RP.theory p q) (e : Trees RP.theory r z)
    (hd : Declaration.derivation d.1 ⊆ proper.declarations ∧ Declaration.derivation d.2 ⊆ proper.declarations)
    (he : Declaration.derivation e.1 ⊆ proper.declarations ∧ Declaration.derivation e.2 ⊆ proper.declarations) :
    Declaration.derivation (treesConj d e).1 ⊆ proper.declarations ∧
      Declaration.derivation (treesConj d e).2 ⊆ proper.declarations :=
  ⟨a_andMono_supported d.1 e.1 hd.1 he.1, a_andMono_supported d.2 e.2 hd.2 he.2⟩

/-- The same existsMono data bind the original witness. -/
private theorem a_treesEx_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    {p q : Formula RP.signature (s :: Γ)} (d : Trees RP.theory p q)
    (hd : Declaration.derivation d.1 ⊆ proper.declarations ∧ Declaration.derivation d.2 ⊆ proper.declarations) :
    Declaration.derivation (treesEx d).1 ⊆ proper.declarations ∧
      Declaration.derivation (treesEx d).2 ⊆ proper.declarations :=
  ⟨a_existsMono_supported d.1 hd.1, a_existsMono_supported d.2 hd.2⟩

/-- The original block mono writer binds every same component. -/
private theorem a_treesExistsMany_supported {Γ Λ : List RP.signature.SortType}
    {p q : Formula RP.signature (Λ ++ Γ)} (d : Trees RP.theory p q)
    (hd : Declaration.derivation d.1 ⊆ proper.declarations ∧ Declaration.derivation d.2 ⊆ proper.declarations) :
    Declaration.derivation (treesExistsMany d).1 ⊆ proper.declarations ∧
      Declaration.derivation (treesExistsMany d).2 ⊆ proper.declarations :=
  ⟨a_existsManyMono_supported d.1 hd.1, a_existsManyMono_supported d.2 hd.2⟩

/-- All positional components of the same original finite conjunction are retained. -/
private theorem a_treesConjoin_supported {Γ : List RP.signature.SortType} :
    (Λ : List RP.signature.SortType) →
    {p q : ∀ {s}, Var Λ s → Formula RP.signature Γ} →
    (d : ∀ {s} (i : Var Λ s), Trees RP.theory (p i) (q i)) →
    (∀ {s} (i : Var Λ s), Declaration.derivation (d i).1 ⊆ proper.declarations ∧
      Declaration.derivation (d i).2 ⊆ proper.declarations) →
    Declaration.derivation (treesConjoin d).1 ⊆ proper.declarations ∧
      Declaration.derivation (treesConjoin d).2 ⊆ proper.declarations
  | [], _, _, _, _ => a_treesRefl_supported _ (a_formula_truth Γ)
  | _ :: Λ, _, _, d, hd => a_treesConj_supported (d .here) _ (hd .here)
      (a_treesConjoin_supported Λ (fun i => d (.there i)) (fun i => hd (.there i)))

/-- The old original block writer is reindexed without changing its witness choices. -/
private theorem a_existsManyIntroAlong_supported {Γ Δ Λ : List RP.signature.SortType}
    (witness : Renaming Λ Δ) (ambient : Renaming Γ Δ) (p : Formula RP.signature (Λ ++ Γ))
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) :
    Declaration.derivation (Derivation.existsManyIntroAlong (T := RP.theory) witness ambient p) ⊆ proper.declarations := by
  have child := b_left_existsManyIntro_supported Λ witness (p.rename (Renaming.liftMany ambient Λ))
    (a_formula_rename p _ hp)
  have hi : (p.rename (Renaming.liftMany ambient Λ)).rename (Renaming.append witness (fun i => i)) =
      p.rename (Renaming.append witness ambient) := by
    rw [Formula.rename_comp, Renaming.fill_liftMany]
  have ho : Formula.existsMany Λ (p.rename (Renaming.liftMany ambient Λ)) =
      (Formula.existsMany Λ p).rename ambient := (Formula.rename_existsMany ..).symm
  unfold Derivation.existsManyIntroAlong
  rw [a_derivation_mpr rfl ho.symm, a_derivation_mp hi rfl]
  exact child

/-- Original local associativity nodes of sequentialIntro keep just their three formulas. -/
private theorem a_sequential_split_supported {Γ : List RP.signature.SortType}
    (p q r : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations)
    (hq : Declaration.formulaSupport q ⊆ proper.declarations)
    (hr : Declaration.formulaSupport r ⊆ proper.declarations) :
    Declaration.derivation (Derivation.andIntro (T := RP.theory)
      (Derivation.cut (T := RP.theory) (Derivation.andLeft (T := RP.theory) (p.conj q) r) (Derivation.andLeft (T := RP.theory) p q))
      (Derivation.andIntro (T := RP.theory)
        (Derivation.cut (T := RP.theory) (Derivation.andLeft (T := RP.theory) (p.conj q) r) (Derivation.andRight (T := RP.theory) p q))
        (Derivation.andRight (T := RP.theory) (p.conj q) r))) ⊆ proper.declarations := by
  have hpq := a_formula_conj p q hp hq
  exact a_andIntro_supported _ _
    (a_cut_supported _ _ (a_andLeft_supported _ _ hpq hr) (a_andLeft_supported _ _ hp hq))
    (a_andIntro_supported _ _
      (a_cut_supported _ _ (a_andLeft_supported _ _ hpq hr) (a_andRight_supported _ _ hp hq))
      (a_andRight_supported _ _ hpq hr))

/-- The old sequentialIntro writer keeps its exact conditions, body, witnesses,
and every original structural inference node. -/
private theorem a_sequentialIntro_supported :
    {Γ Δ : List RP.signature.SortType} → (Λ : List RP.signature.SortType) →
    (condition : ∀ {s}, Var Λ s → Formula RP.signature (s :: Γ)) →
    (body : Formula RP.signature (Λ ++ Γ)) → (witness : Renaming Λ Δ) → (ambient : Renaming Γ Δ) →
    (∀ {s} (i : Var Λ s), Declaration.formulaSupport (condition i) ⊆ proper.declarations) →
    Declaration.formulaSupport body ⊆ proper.declarations →
    Declaration.derivation (Derivation.sequentialIntro (T := RP.theory) Λ condition body witness ambient) ⊆ proper.declarations := by
  intro Γ Δ Λ
  induction Λ generalizing Γ with
  | nil =>
    intro condition body witness ambient hc hb
    exact a_andRight_supported _ _ (a_formula_truth Δ) (a_formula_rename body ambient hb)
  | cons s Λ ih =>
    intro condition body witness ambient hc hb
    let tail (t : RP.signature.SortType) (i : Var Λ t) : Formula RP.signature (t :: s :: Γ) :=
      (condition (.there i)).rename (Renaming.lift (fun j => .there j))
    let w : Renaming Λ Δ := fun i => witness (.there i)
    let chosen : Renaming (s :: Γ) Δ := Renaming.cons (witness .here) ambient
    let placed : Formula RP.signature (Λ ++ s :: Γ) := body.rename (Renaming.moveHead Λ)
    let rest := Formula.sequentialWitnesses Λ (fun i => tail _ i) placed
    let combine : Renaming (Λ ++ s :: Γ) Δ := Renaming.append w chosen
    let full := (Formula.witnessConjunction (s :: Λ) condition).conj body
    let head := (condition .here).rename chosen
    let middle := (Formula.witnessConjunction Λ (fun i => tail _ i)).rename combine
    let last := body.rename (Renaming.comp combine (Renaming.moveHead Λ))
    have headRead :
        @Renaming.comp RP.signature.SortType (s :: Γ) (Λ ++ s :: Γ) Δ
          combine (Var.shift Λ) = @chosen := by
      funext t i
      exact Renaming.append_shift w chosen i
    have expanded : full.rename (Renaming.comp combine (Renaming.moveHead Λ)) =
        (head.conj middle).conj last := by
      calc
        _ = (full.rename (Renaming.moveHead Λ)).rename combine :=
          (Formula.rename_comp full (Renaming.moveHead Λ) combine).symm
        _ = _ := by
          simp only [full, head, middle, last, Formula.rename_conj,
            Formula.witnessConjunction_moveHead, Formula.rename_comp, headRead, tail]
    have filled : full.rename (Renaming.comp combine (Renaming.moveHead Λ)) =
        full.rename (Renaming.append witness ambient) :=
      congrArg (fun rho : Renaming ((s :: Λ) ++ Γ) Δ => full.rename rho)
        (Renaming.fill_moveHead witness ambient)
    have splitInput : (head.conj middle).conj last =
        full.rename (Renaming.append witness ambient) := expanded.symm.trans filled
    have splitOutput : head.conj (middle.conj last) =
        ((condition .here).rename chosen).conj
          (((Formula.witnessConjunction Λ (fun i => tail _ i)).conj placed).rename combine) := by
      simp only [head, middle, last, placed, Formula.rename_conj, Formula.rename_comp]
    have htail : ∀ {t} (i : Var Λ t), Declaration.formulaSupport (tail t i) ⊆ proper.declarations :=
      fun i => a_formula_rename (condition (.there i)) _ (hc (.there i))
    have hplaced : Declaration.formulaSupport placed ⊆ proper.declarations := a_formula_rename body _ hb
    have hhead : Declaration.formulaSupport head ⊆ proper.declarations :=
      a_formula_rename (condition .here) chosen (hc .here)
    have hmiddle : Declaration.formulaSupport middle ⊆ proper.declarations :=
      a_formula_rename _ combine (a_formula_witnessConjunction Λ _ htail)
    have hlast : Declaration.formulaSupport last ⊆ proper.declarations := a_formula_rename body _ hb
    have hrest : Declaration.formulaSupport rest ⊆ proper.declarations :=
      a_formula_sequentialWitnesses Λ _ _ htail hplaced
    unfold Derivation.sequentialIntro
    apply a_cut_supported
    · simp only [a_type_mpr_as_mp, a_type_mp_comp]
      rw [a_derivation_mp splitInput splitOutput]
      exact a_sequential_split_supported head middle last hhead hmiddle hlast
    · apply a_cut_supported
      · apply a_andMono_supported
        · exact a_refl_supported _ hhead
        · exact ih (Γ := s :: Γ) (fun i => tail _ i) placed w chosen htail hplaced
      · rw [a_derivation_mp (Formula.rename_conj (condition .here) rest chosen) rfl]
        exact Declaration.derivation_existsIntroAlong_supported proper ambient (witness .here)
          ((condition .here).conj rest)
          (a_formula_rename _ chosen (a_formula_conj _ _ (hc .here) hrest))

/-- The original regroup nodes in sequentialElimWith retain exactly four input formulas. -/
private theorem a_sequential_regroup_supported {Γ : List RP.signature.SortType}
    (p q r z : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations)
    (hq : Declaration.formulaSupport q ⊆ proper.declarations)
    (hr : Declaration.formulaSupport r ⊆ proper.declarations)
    (hz : Declaration.formulaSupport z ⊆ proper.declarations) :
    Declaration.derivation (Derivation.andIntro (T := RP.theory)
      (Derivation.cut (T := RP.theory) (Derivation.andLeft (T := RP.theory) (p.conj q) (r.conj z)) (Derivation.andLeft (T := RP.theory) p q))
      (Derivation.andIntro (T := RP.theory)
        (Derivation.andIntro (T := RP.theory)
          (Derivation.cut (T := RP.theory) (Derivation.andLeft (T := RP.theory) (p.conj q) (r.conj z)) (Derivation.andRight (T := RP.theory) p q))
          (Derivation.cut (T := RP.theory) (Derivation.andRight (T := RP.theory) (p.conj q) (r.conj z)) (Derivation.andLeft (T := RP.theory) r z)))
        (Derivation.cut (T := RP.theory) (Derivation.andRight (T := RP.theory) (p.conj q) (r.conj z)) (Derivation.andRight (T := RP.theory) r z)))) ⊆ proper.declarations := by
  have hpq := a_formula_conj p q hp hq
  have hrz := a_formula_conj r z hr hz
  have hl := a_andLeft_supported (p.conj q) (r.conj z) hpq hrz
  have hr' := a_andRight_supported (p.conj q) (r.conj z) hpq hrz
  exact a_andIntro_supported _ _
    (a_cut_supported _ _ hl (a_andLeft_supported p q hp hq))
    (a_andIntro_supported _ _
      (a_andIntro_supported _ _ (a_cut_supported _ _ hl (a_andRight_supported p q hp hq))
        (a_cut_supported _ _ hr' (a_andLeft_supported r z hr hz)))
      (a_cut_supported _ _ hr' (a_andRight_supported r z hr hz)))

/-- The old sequential eliminator retains its supplied original child tree and actual conditions. -/
private theorem a_sequentialElimWith_supported :
    {Γ : List RP.signature.SortType} → (Λ : List RP.signature.SortType) →
    (condition : ∀ {s}, Var Λ s → Formula RP.signature (s :: Γ)) →
    {body : Formula RP.signature (Λ ++ Γ)} → {guards goal : Formula RP.signature Γ} →
    (d : Derivation RP.theory ((guards.rename (Var.shift Λ)).conj
      ((Formula.witnessConjunction Λ condition).conj body)) (goal.rename (Var.shift Λ))) →
    (∀ {s} (i : Var Λ s), Declaration.formulaSupport (condition i) ⊆ proper.declarations) →
    Declaration.formulaSupport body ⊆ proper.declarations →
    Declaration.formulaSupport guards ⊆ proper.declarations →
    Declaration.derivation d ⊆ proper.declarations →
    Declaration.derivation (Derivation.sequentialElimWith (T := RP.theory) Λ condition d) ⊆ proper.declarations := by
  intro Γ Λ
  induction Λ generalizing Γ with
  | nil =>
    intro condition body guards goal d hc hb hg hd
    have source : guards.rename (Var.shift []) = guards := by rw [Var.shift_nil, Formula.rename_id]
    have target : goal.rename (Var.shift []) = goal := by rw [Var.shift_nil, Formula.rename_id]
    have child : Declaration.derivation
        (Eq.mp (congrArg₂ (Derivation RP.theory)
          (congrArg (fun p => p.conj (Formula.truth.conj body)) source) target) d) ⊆ proper.declarations := by
      rw [a_derivation_mp (congrArg (fun p => p.conj (Formula.truth.conj body)) source) target]
      exact hd
    unfold Derivation.sequentialElimWith
    apply a_cut_supported
    · exact a_andIntro_supported _ _ (a_andLeft_supported _ _ hg hb)
        (a_andIntro_supported _ _ (a_truth_supported _ (a_formula_conj guards body hg hb))
          (a_andRight_supported _ _ hg hb))
    · simpa only [id_eq, a_derivation_mp, a_derivation_mpr] using child
  | cons s Λ ih =>
    intro condition body guards goal d hc hb hg hd
    let weaken : Renaming Γ (s :: Γ) := fun i => .there i
    let tail (t : RP.signature.SortType) (i : Var Λ t) : Formula RP.signature (t :: s :: Γ) :=
      (condition (.there i)).rename (Renaming.lift weaken)
    let onHead := condition (Var.here : Var (s :: Λ) s)
    let kept := (guards.rename weaken).conj onHead
    let placed : Formula RP.signature (Λ ++ s :: Γ) := body.rename (Renaming.moveHead Λ)
    let lift : Renaming (s :: Γ) (Λ ++ s :: Γ) := Var.shift Λ
    let witnesses := Formula.witnessConjunction Λ (fun i => tail _ i)
    have movedFormula (q : Formula RP.signature Γ) :
        (q.rename (Var.shift (s :: Λ))).rename (Renaming.moveHead Λ) =
          (q.rename weaken).rename lift := by
      calc
        _ = q.rename (Renaming.comp (Renaming.moveHead Λ) (Var.shift (s :: Λ))) :=
          Formula.rename_comp q (Var.shift (s :: Λ)) (Renaming.moveHead Λ)
        _ = q.rename (Renaming.comp lift weaken) :=
          congrArg (fun rho : Renaming Γ (Λ ++ s :: Γ) => q.rename rho)
            (Renaming.moveHead_comp_shift (Γ := Γ) (s := s) Λ)
        _ = _ := (Formula.rename_comp q weaken lift).symm
    have movedInput :
        (((guards.rename (Var.shift (s :: Λ))).conj
          ((Formula.witnessConjunction (s :: Λ) condition).conj body)).rename (Renaming.moveHead Λ)) =
        (((guards.rename weaken).rename lift).conj (((onHead.rename lift).conj witnesses).conj placed)) := by
      rw [Formula.rename_conj, Formula.rename_conj, movedFormula guards,
        Formula.witnessConjunction_moveHead]
    have htail : ∀ {t} (i : Var Λ t), Declaration.formulaSupport (tail t i) ⊆ proper.declarations :=
      fun i => a_formula_rename (condition (.there i)) _ (hc (.there i))
    have hplaced := a_formula_rename body (Renaming.moveHead Λ) hb
    have hwitnesses := a_formula_witnessConjunction Λ _ htail
    have hguards := a_formula_rename guards weaken hg
    have hhead := hc (Var.here : Var (s :: Λ) s)
    have hseq := a_formula_sequentialWitnesses Λ _ _ htail hplaced
    unfold Derivation.sequentialElimWith
    apply a_existsElim_supported
    apply a_cut_supported
    · exact a_andIntro_supported _ _
        (a_andIntro_supported _ _
          (a_andLeft_supported _ _ hguards (a_formula_conj _ _ hhead hseq))
          (a_cut_supported _ _
            (a_andRight_supported _ _ hguards (a_formula_conj _ _ hhead hseq))
            (a_andLeft_supported _ _ hhead hseq)))
        (a_cut_supported _ _
          (a_andRight_supported _ _ hguards (a_formula_conj _ _ hhead hseq))
          (a_andRight_supported _ _ hhead hseq))
    · apply ih (Γ := s :: Γ) (body := placed) (guards := kept) (goal := goal.rename weaken)
        (fun i => tail _ i) _ htail hplaced (a_formula_conj _ _ hguards hhead)
      apply a_cut_supported
      · simp only [id_eq]
        exact a_sequential_regroup_supported _ _ _ _
          (a_formula_rename _ lift hguards) (a_formula_rename _ lift hhead) hwitnesses hplaced
      · simp only [a_type_mpr_as_mp, a_type_mp_comp]
        rw [a_derivation_mp movedInput (movedFormula goal)]
        exact a_rename_supported (Renaming.moveHead Λ) d hd

/-- First-component support ignores only a specified endpoint-only pair transport. -/
private theorem a_pair_mp_fst_support_eq {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p q) :
    Declaration.derivation (Eq.mp same d).1 = Declaration.derivation d.1 := by
  cases hp; cases hq; rfl

/-- Second-component support ignores only that same endpoint-only pair transport. -/
private theorem a_pair_mp_snd_support_eq {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p q) :
    Declaration.derivation (Eq.mp same d).2 = Declaration.derivation d.2 := by
  cases hp; cases hq; rfl

/-- Reverse first-component transport retains its exact original support. -/
private theorem a_pair_mpr_fst_support_eq {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p' q') :
    Declaration.derivation (Eq.mpr same d).1 = Declaration.derivation d.1 := by
  cases hp; cases hq; rfl

/-- Reverse second-component transport retains its exact original support. -/
private theorem a_pair_mpr_snd_support_eq {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : Trees RP.theory p q = Trees RP.theory p' q') (d : Trees RP.theory p' q') :
    Declaration.derivation (Eq.mpr same d).2 = Declaration.derivation d.2 := by
  cases hp; cases hq; rfl

/-- The original parallel/sequential witness comparison keeps precisely the
actual supplied formulas and old block-introduction/elimination trees. -/
private theorem a_sequentialWitnessTrees_supported {Γ : List RP.signature.SortType}
    (Λ : List RP.signature.SortType)
    (condition : ∀ {s}, Var Λ s → Formula RP.signature (s :: Γ))
    (body : Formula RP.signature (Λ ++ Γ))
    (hc : ∀ {s} (i : Var Λ s), Declaration.formulaSupport (condition i) ⊆ proper.declarations)
    (hb : Declaration.formulaSupport body ⊆ proper.declarations) :
    Declaration.derivation (sequentialWitnessTrees (T := RP.theory) Λ condition body).1 ⊆ proper.declarations ∧
      Declaration.derivation (sequentialWitnessTrees (T := RP.theory) Λ condition body).2 ⊆ proper.declarations := by
  let premises := (Formula.witnessConjunction Λ condition).conj body
  let seq := Formula.sequentialWitnesses Λ condition body
  let values : Renaming Λ (Λ ++ Γ) := Var.inLeft Γ
  let lift : Renaming Γ (Λ ++ Γ) := Var.shift Λ
  let useWitnesses : Derivation RP.theory premises ((Formula.existsMany Λ premises).rename lift) := by
    simpa only [values, lift, Renaming.append_blocks, Formula.rename_id] using
      (Derivation.existsManyIntroAlong (T := RP.theory) values lift premises)
  let forward : Derivation RP.theory seq (Formula.existsMany Λ premises) :=
    .cut (.andIntro (.truth _) (.refl _))
      (Derivation.sequentialElimWith (T := RP.theory) (Γ := Γ) Λ condition
        (body := body) (guards := Formula.truth) (goal := Formula.existsMany Λ premises)
        (.cut (.andRight _ _) useWitnesses))
  let reintroduce : Derivation RP.theory premises (seq.rename lift) := by
    simpa only [values, lift, Renaming.append_blocks, Formula.rename_id] using
      (Derivation.sequentialIntro (T := RP.theory) Λ condition body values lift)
  have hpremises : Declaration.formulaSupport premises ⊆ proper.declarations :=
    a_formula_conj _ _ (a_formula_witnessConjunction Λ condition hc) hb
  have hseq : Declaration.formulaSupport seq ⊆ proper.declarations :=
    a_formula_sequentialWitnesses Λ condition body hc hb
  have huse : Declaration.derivation useWitnesses ⊆ proper.declarations := by
    have old := a_existsManyIntroAlong_supported values lift premises hpremises
    have same : premises.rename (Renaming.append values lift) = premises := by
      rw [Renaming.append_blocks, Formula.rename_id]
    simpa only [useWitnesses, id_eq, a_derivation_mp same rfl,
      a_derivation_mpr same.symm rfl] using old
  have hf : Declaration.derivation forward ⊆ proper.declarations := by
    apply a_cut_supported
    · exact a_andIntro_supported _ _ (a_truth_supported seq hseq) (a_refl_supported seq hseq)
    · apply a_sequentialElimWith_supported Λ condition _ hc hb (a_formula_truth Γ)
      exact a_cut_supported _ _
        (a_andRight_supported _ _ (a_formula_truth _) hpremises) huse
  have hr : Declaration.derivation reintroduce ⊆ proper.declarations := by
    have old := a_sequentialIntro_supported Λ condition body values lift hc hb
    have same : premises.rename (Renaming.append values lift) = premises := by
      rw [Renaming.append_blocks, Formula.rename_id]
    simpa only [reintroduce, id_eq, a_derivation_mp same rfl,
      a_derivation_mpr same.symm rfl] using old
  have original : sequentialWitnessTrees (T := RP.theory) Λ condition body =
      (forward, Derivation.existsManyElim (T := RP.theory) reintroduce) := rfl
  rw [original]
  exact ⟨hf, b_left_existsManyElim_supported Λ reintroduce hr⟩

/-- The original strict graph comparison keeps the actual replacement/argument
references, including every positional witness and binder. -/
private theorem a_strictGraphTrees_supported {Γ E Λ : List RP.signature.SortType} {s : RP.signature.SortType}
    (replacement : Term RP.signature Λ s)
    (args : ∀ {t}, Var Λ t → Term RP.signature Γ t)
    (ambient : Renaming Γ E) (y : Var E s)
    (hr : termReferences replacement ⊆ proper.declarations)
    (ha : ∀ {t} (i : Var Λ t), termReferences (args i) ⊆ proper.declarations) :
    Declaration.derivation (strictGraphTrees (T := RP.theory) replacement args ambient y).1 ⊆ proper.declarations ∧
      Declaration.derivation (strictGraphTrees (T := RP.theory) replacement args ambient y).2 ⊆ proper.declarations := by
  have compare := a_sequentialWitnessTrees_supported Λ
    (fun i => (args i).graphAt (fun j => .there (ambient j)) .here)
    ((replacement.rename (Var.inLeft Γ)).graphAt (Renaming.liftMany ambient Λ) (y.shift Λ))
    (fun i => a_term_graphAt_supported (args i) (ha i) _ _)
    (a_term_graphAt_supported _ (by rw [termReferences_rename]; exact hr) _ _)
  have sameBody :
      @Renaming.comp RP.signature.SortType Λ (Λ ++ Γ) (Λ ++ E)
        (Renaming.liftMany ambient Λ) (Var.inLeft Γ) = (fun {_} i => i.inLeft E) := by
    funext t i
    exact Renaming.liftMany_inLeft ambient i
  have bodyEq :
      (replacement.rename (Var.inLeft Γ)).graphAt (Renaming.liftMany ambient Λ) (y.shift Λ) =
        replacement.graphAt (Var.inLeft E) (y.shift Λ) :=
    (Term.graphAt_renameTerm replacement (Var.inLeft Γ) (Renaming.liftMany ambient Λ) (y.shift Λ)).trans
      (congrArg (fun rho : Renaming Λ (Λ ++ E) => replacement.graphAt rho (y.shift Λ)) sameBody)
  have argNames {t : RP.signature.SortType} (i : Var Λ t) :
      @Renaming.comp RP.signature.SortType Γ (t :: E) (Λ ++ E)
        (Renaming.cons (i.inLeft E) (Var.shift Λ)) (fun j => .there (ambient j)) =
      @Renaming.comp RP.signature.SortType Γ E (Λ ++ E) (Var.shift Λ) ambient := by
    funext sort j
    rfl
  have argGraph {t : RP.signature.SortType} (i : Var Λ t) :
      ((args i).graphAt (fun j => .there (ambient j)) .here).rename
          (Renaming.cons (i.inLeft E) (Var.shift Λ)) =
        (args i).graphAt (Renaming.comp (Var.shift Λ) ambient) (i.inLeft E) :=
    (Term.graphAt_rename (args i) (fun j => .there (ambient j)) Var.here
      (Renaming.cons (i.inLeft E) (Var.shift Λ))).trans
      (congrArg (fun rho : Renaming Γ (Λ ++ E) => (args i).graphAt rho (i.inLeft E)) (argNames i))
  have conditionEq :
      Formula.witnessConjunction Λ (fun i => (args i).graphAt (fun j => .there (ambient j)) .here) =
      Formula.conjoin Λ (fun i => (args i).graphAt (Renaming.comp (Var.shift Λ) ambient) (i.inLeft E)) := by
    rw [Formula.witnessConjunction_eq_conjoin]
    exact congrArg (Formula.conjoin Λ) (by funext t i; exact argGraph i)
  have leftEq := congrArg
    (Formula.sequentialWitnesses (Γ := E) Λ (fun i => (args i).graphAt (fun j => .there (ambient j)) .here)) bodyEq
  have rightEq := congrArg (Formula.existsMany (Γ := E) Λ) (congrArg₂ Formula.conj conditionEq bodyEq)
  unfold strictGraphTrees
  apply a_pair_mpr_supported
  · simp only [Term.applyStrict_eq_letArguments]
  · rfl
  · dsimp only
    apply a_pair_mpr_supported
    · simp only [Term.letArguments_graphAt]
    · rfl
    · apply a_pair_mpr_supported
      · exact leftEq
      · rfl
      · apply a_pair_mp_supported
        · exact leftEq
        · exact rightEq
        · exact compare

/-- Data-valued reindexing reads the exact originally supplied indexed pair. -/
private theorem a_dataMapSorts_mapSorts
    {Λ : List RP.signature.SortType} (f : RP.signature.SortType → RP.signature.SortType)
    {C : ∀ {s}, Var (Λ.map f) s → Type}
    (h : ∀ {s} (i : Var Λ s), C (i.mapSorts f)) {s : RP.signature.SortType} (i : Var Λ s) :
    dataMapSorts f h (i.mapSorts f) = h i := by
  induction Λ with
  | nil => exact nomatch i
  | cons t Λ ih =>
    cases i with
    | here => rfl
    | there i => exact ih (C := fun j => C (.there j)) (fun j => h (.there j)) i

/-- Support of the same stored indexed pair is checked at its original typed source position. -/
private theorem a_dataMapSorts_trees_supported
    {Γ Λ : List RP.signature.SortType} (f : RP.signature.SortType → RP.signature.SortType)
    {p q : ∀ {s}, Var (Λ.map f) s → Formula RP.signature Γ}
    (d : ∀ {s} (i : Var Λ s), Trees RP.theory (p (i.mapSorts f)) (q (i.mapSorts f)))
    (hd : ∀ {s} (i : Var Λ s), Declaration.derivation (d i).1 ⊆ proper.declarations ∧
      Declaration.derivation (d i).2 ⊆ proper.declarations) :
    ∀ {sort} (i : Var (Λ.map f) sort),
      Declaration.derivation
        (@dataMapSorts RP.signature.SortType RP.signature.SortType Λ f
          (fun {_} j => Trees RP.theory (p j) (q j)) (fun {_} j => d j) sort i).1 ⊆ proper.declarations ∧
      Declaration.derivation
        (@dataMapSorts RP.signature.SortType RP.signature.SortType Λ f
          (fun {_} j => Trees RP.theory (p j) (q j)) (fun {_} j => d j) sort i).2 ⊆ proper.declarations := by
  refine @Var.forall_mapSorts _ _ Λ f
    (fun {sort} i =>
      Declaration.derivation
        (@dataMapSorts RP.signature.SortType RP.signature.SortType Λ f
          (fun {_} j => Trees RP.theory (p j) (q j)) (fun {_} j => d j) sort i).1 ⊆ proper.declarations ∧
      Declaration.derivation
        (@dataMapSorts RP.signature.SortType RP.signature.SortType Λ f
          (fun {_} j => Trees RP.theory (p j) (q j)) (fun {_} j => d j) sort i).2 ⊆ proper.declarations) ?_
  intro sort i
  rw [a_dataMapSorts_mapSorts]
  exact hd i

/-- Every original translated graph comparison keeps the actual replacement
references. No support of the desired comparison is assumed. -/
private theorem a_graphAtTrees_supported
    {f : RP.signature.SortType → RP.signature.SortType}
    (tr : Translation RP.signature RP.signature f)
    (operations : ∀ op : Operation RP.signature, Declaration.ofOperation op ∈ proper.declarations →
      termReferences (tr.operation op) ⊆ proper.declarations)
    {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    (t : Term RP.signature Γ s) (ht : termReferences t ⊆ proper.declarations) :
    ∀ {E : List RP.signature.SortType} (ambient : Renaming Γ E) (out : Var E s),
      Declaration.derivation (graphAtTrees (S := RP.theory) (T := RP.theory) tr t ambient out).1 ⊆ proper.declarations ∧
      Declaration.derivation (graphAtTrees (S := RP.theory) (T := RP.theory) tr t ambient out).2 ⊆ proper.declarations := by
  induction t with
  | var i =>
    intro E ambient out
    simpa (disch := simp only [Translation.term_var, Term.graphAt_var, Translation.formula_atom,
      Translation.atomic_eq, Renaming.mapSorts_apply]) only [graphAtTrees, id_eq,
        a_pair_mp_fst_support_eq, a_pair_mp_snd_support_eq,
        a_pair_mpr_fst_support_eq, a_pair_mpr_snd_support_eq] using
      a_treesRefl_supported (.atom (.eq ((ambient i).mapSorts f) (out.mapSorts f)))
        (a_formulaSupport_of_symbols _ (Set.empty_subset _))
  | @app Γ op args ih =>
    intro E ambient out
    rw [termReferences_app] at ht
    let Λ := op.arity.inputs
    let images : ∀ {s}, Var (Λ.map f) s → Term RP.signature (Γ.map f) s :=
      Var.reindex f (fun i => tr.term (args i))
    have himages : ∀ {s} (i : Var (Λ.map f) s), termReferences (images i) ⊆ proper.declarations := by
      refine @Var.forall_mapSorts _ _ Λ f
        (fun {_} i => termReferences (images i) ⊆ proper.declarations) ?_
      intro s i
      simp only [images, Var.reindex_mapSorts]
      exact a_translation_refs_of_operations tr operations (args i)
        (fun _ h => ht (Or.inr ⟨_,i,h⟩))
    have hstrict := a_strictGraphTrees_supported (tr.operation op) images
      (ambient.mapSorts f) (out.mapSorts f) (operations op (ht (Or.inl (Set.mem_singleton _)))) himages
    unfold graphAtTrees
    simp only [id_eq]
    apply a_treesTrans_supported _ _ hstrict
    apply a_pair_mpr_supported
    · rfl
    · exact tr.formula_existsMany (Γ := E) op.arity.inputs
        ((Formula.conjoin op.arity.inputs (fun {t} (i : Var op.arity.inputs t) =>
          (args i).graphAt (fun {sort} (j : Var Γ sort) => (ambient j).shift op.arity.inputs) (i.inLeft E))).conj
          (.atom (.graph op (fun {t} (i : Var op.arity.inputs t) => i.inLeft E)
            (out.shift op.arity.inputs))))
    · apply a_treesExistsMany_supported (Γ := E.map f) (Λ := Λ.map f)
      apply a_treesConj_supported
      · apply a_pair_mpr_supported
        · rfl
        · rw [Translation.formula_conjoin]
        · apply a_pair_mpr_supported
          · rfl
          · rw [Formula.rename_conjoin]
          · apply a_treesConjoin_supported (Λ.map f)
            apply a_dataMapSorts_trees_supported f
            intro s i
            apply a_pair_mpr_supported
            · simp only [Var.reindex_mapSorts]
            · simp only [Var.reindex_mapSorts]
            · apply a_pair_mp_supported
              · simp only [Term.graphAt_rename, Renaming.mapAppend_comp_mapSorts_shift,
                  Renaming.mapAppend_inLeft]
              · rfl
              · exact a_treesRename_supported
                  (Γ := (Λ ++ E).map f) (Δ := Λ.map f ++ E.map f)
                  (p := (tr.term (args i)).graphAt
                    (Renaming.mapSorts f (Renaming.comp (Var.shift Λ) ambient))
                    (Var.mapSorts f (i.inLeft E)))
                  (q := tr.formula ((args i).graphAt (Renaming.comp (Var.shift Λ) ambient) (i.inLeft E)))
                  (graphAtTrees (S := RP.theory) (T := RP.theory) (f := f) tr
                    (Γ := Γ) (s := s) (args i) (E := Λ ++ E)
                    (Renaming.comp (Var.shift Λ) ambient) (i.inLeft E))
                  (Renaming.mapAppend f Λ)
                  (ih i (fun _ h => ht (Or.inr ⟨_,i,h⟩)) (E := Λ ++ E)
                    (Renaming.comp (Var.shift Λ) ambient) (i.inLeft E))
      · apply a_pair_mpr_supported
        · rfl
        · simp only [Translation.formula_atom, Translation.atomic_graphAt,
            Term.graphAt_rename, Renaming.mapAppend_comp_mapSorts_inLeft,
            Renaming.mapAppend_shift]
        · exact a_treesRefl_supported _
            (a_term_graphAt_supported (tr.operation op)
              (operations op (ht (Or.inl (Set.mem_singleton _)))) _ _)
  | @letBind Γ b s init body hi hb =>
    intro E ambient out
    rw [termReferences_letBind] at ht
    have shifted :
        @Renaming.mapSorts RP.signature.SortType RP.signature.SortType Γ (b :: E) f
          (fun i => Var.there (ambient i)) =
          (fun {_} i => Var.there (t := f b) ((ambient.mapSorts f) i)) := by
      apply Renaming.ext_mapSorts f
      intro t i
      simp only [Renaming.mapSorts_apply]
      rfl
    unfold graphAtTrees
    simp only [id_eq]
    apply a_treesEx_supported
    apply a_treesConj_supported
    · apply a_pair_mp_supported
      · exact congrArg (fun rho : Renaming (Γ.map f) (f b :: E.map f) =>
          (tr.term init).graphAt rho Var.here) shifted
      · rfl
      · exact hi (fun _ h => ht (Or.inr (Or.inl h))) (fun i => .there (ambient i)) .here
    · apply a_pair_mp_supported
      · simp only [Renaming.mapSorts_lift, Var.mapSorts_there]
      · rfl
      · exact hb (fun _ h => ht (Or.inr (Or.inr h))) (Renaming.lift ambient) (.there out)

/-- Canonical graph support is the same original positional graphAt comparison. -/
private theorem a_graphTrees_supported
    {f : RP.signature.SortType → RP.signature.SortType}
    (tr : Translation RP.signature RP.signature f)
    (operations : ∀ op : Operation RP.signature, Declaration.ofOperation op ∈ proper.declarations →
      termReferences (tr.operation op) ⊆ proper.declarations)
    {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    (t : Term RP.signature Γ s) (ht : termReferences t ⊆ proper.declarations) :
    Declaration.derivation (graphTrees (S := RP.theory) (T := RP.theory) tr t).1 ⊆ proper.declarations ∧
      Declaration.derivation (graphTrees (S := RP.theory) (T := RP.theory) tr t).2 ⊆ proper.declarations := by
  simpa (disch := simp only [Term.graph_eq_graphAt, Renaming.mapSorts_there, Var.mapSorts_here]) only
    [graphTrees, id_eq, a_pair_mp_fst_support_eq, a_pair_mp_snd_support_eq,
      a_pair_mpr_fst_support_eq, a_pair_mpr_snd_support_eq] using
    a_graphAtTrees_supported tr operations t ht (fun i => .there i) .here

/-- The actual primitive graph branch of the original composite comparison is
only its original graphTrees, positional rename and context cast. -/
private theorem a_compAtomic_graph_supported
    {f g : RP.signature.SortType → RP.signature.SortType}
    (v : Translation RP.signature RP.signature g) (a : Translation RP.signature RP.signature f)
    (operations : ∀ op : Operation RP.signature, Declaration.ofOperation op ∈ proper.declarations →
      termReferences (v.operation op) ⊆ proper.declarations)
    {Γ : List RP.signature.SortType} (op : Operation RP.signature)
    (inputs : Renaming op.arity.inputs Γ) (out : Var Γ op.arity.output)
    (ha : termReferences (a.operation op) ⊆ proper.declarations) :
    Declaration.derivation (compAtomicTrees (S := RP.theory) (T := RP.theory) (U := RP.theory)
      v a (.graph op inputs out)).1 ⊆ proper.declarations ∧
      Declaration.derivation (compAtomicTrees (S := RP.theory) (T := RP.theory) (U := RP.theory)
        v a (.graph op inputs out)).2 ⊆ proper.declarations := by
  have natural := Renaming.castContext_comp_mapSorts_twice f g (Renaming.cons out inputs)
  simp only [Renaming.mapSorts_cons] at natural
  unfold compAtomicTrees
  apply a_pair_mpr_supported
  · simp only [Translation.atomic_graph, Translation.comp_operation, Term.castContext_graph]
  · simp only [Translation.atomic_graph, Translation.formula_rename]
  · dsimp only
    apply a_pair_mpr_supported
    · rfl
    · simp only [Renaming.mapSorts_cons]
    · apply a_pair_mpr_supported
      · exact (Formula.rename_castContext_comm _ _ _ _ _ natural).symm
      · rfl
      · let d : Trees RP.theory (v.term (a.operation op)).graph
            (v.formula (a.operation op).graph) :=
          graphTrees (S := RP.theory) (T := RP.theory) (f := g) v
            (Γ := op.arity.inputs.map f) (s := f op.arity.output) (a.operation op)
        let rho : Renaming (g (f op.arity.output) :: (op.arity.inputs.map f).map g)
            ((Γ.map f).map g) :=
          Renaming.cons (Var.mapSorts g (Var.mapSorts f out))
            (Renaming.mapSorts g (Renaming.mapSorts f inputs))
        have supported : Declaration.derivation d.1 ⊆ proper.declarations ∧
            Declaration.derivation d.2 ⊆ proper.declarations :=
          a_graphTrees_supported (f := g) v operations
            (Γ := op.arity.inputs.map f) (s := f op.arity.output) (a.operation op) ha
        have renamed := a_treesRename_supported
          (Γ := g (f op.arity.output) :: (op.arity.inputs.map f).map g)
          (Δ := (Γ.map f).map g)
          (p := (v.term (a.operation op)).graph)
          (q := v.formula (a.operation op).graph) d rho supported
        exact a_treesCast_supported
          (Γ := (Γ.map f).map g) (Δ := Γ.map (g ∘ f))
          (p := ((v.term (a.operation op)).graph).rename rho)
          (q := (v.formula (a.operation op).graph).rename rho)
          (treesRename d rho) (List.map_map (l := Γ) (f := f) (g := g)) renamed

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
open CategoryTheory DeclarationContext PolynomialRealizations RichFixtureCanonical

/-- The original totality graph leaf uses only its retained total and actual sorts. -/
private theorem z_totality_supported (f : RP.signature.Total)
    (kept : Declaration.total f ∈ proper.declarations) :
    Declaration.derivation (Derivation.graph (T := RP.theory) (.totality f)) ⊆ proper.declarations := by
  change (Declaration.lawBody (P := RP) (GraphAxiom.totality f).toLaw ∪ ∅) ⊆ proper.declarations
  simpa only [Set.union_empty] using b_lawBody_supported _ _ (a_formula_truth _)
    (a_formula_ex _ (b_left_formula_graph (.total f) (fun i => .there i) .here kept))

/-- The actual marked-operation totality leaf retains that same original quantity. -/
private theorem z_quantityTotality_supported (q : RP.signature.Quantity)
    (kept : Declaration.quantity q ∈ proper.declarations) :
    Declaration.derivation (Derivation.graph (T := RP.theory) (.quantityTotality q)) ⊆ proper.declarations := by
  change (Declaration.lawBody (P := RP) (GraphAxiom.quantityTotality q).toLaw ∪ ∅) ⊆ proper.declarations
  simpa only [Set.union_empty] using b_lawBody_supported _ _ (a_formula_truth _)
    (a_formula_ex _ (b_left_formula_graph (.quantity q) (fun i => .there i) .here kept))

/-- Dependency closure supplies the written body of the same retained required Law. -/
private theorem z_required_body (name : RP.theory.LawName)
    (kept : Declaration.law name.val ∈ proper.declarations) :
    Declaration.lawBody (P := RP) (RP.theory.law name) ⊆ proper.declarations := by
  have deps := proper.closed kept
  rw [Declaration.nonderived_dependencies name.val (by rw [name.property]; intro h; cases h)] at deps
  exact Set.subset_union_left.trans deps

/-- The original required leaf retains its original name and its written body. -/
private theorem z_required_supported (name : RP.theory.LawName)
    (kept : Declaration.law name.val ∈ proper.declarations) :
    Declaration.derivation (Derivation.required (T := RP.theory) name) ⊆ proper.declarations := by
  change Declaration.lawBody (P := RP) (RP.theory.law name) ∪ {Declaration.law name.val} ⊆ _
  exact Set.union_subset (z_required_body name kept) (Set.singleton_subset_iff.mpr kept)

/-- The literal identity total field retains its original totality leaf,
renaming and the original identityDefined existential node. -/
private theorem z_identity_total_supported (f : RP.signature.Total)
    (kept : Declaration.total f ∈ proper.declarations) :
    Declaration.derivation ((Interpretation.identity RP.theory).total f) ⊆ proper.declarations := by
  change Declaration.derivation (Derivation.cut _ (Translation.identityDefined RP.theory (.total f)).2) ⊆ _
  apply a_cut_supported
  · apply a_rename_supported
    simpa only [id_eq, GraphAxiom.toLaw_totality, a_derivation_mp rfl rfl,
      a_derivation_mpr rfl rfl] using z_totality_supported f kept
  · exact a_existsMono_supported (Translation.identityGraph RP.theory (.total f)).2
      (b_left_identityGraph_supported (.total f) kept).2

/-- The same exact original identity quantity field uses its marked totality leaf. -/
private theorem z_identity_quantity_supported (q : RP.signature.Quantity)
    (kept : Declaration.quantity q ∈ proper.declarations) :
    Declaration.derivation ((Interpretation.identity RP.theory).quantity q) ⊆ proper.declarations := by
  change Declaration.derivation (Derivation.cut _ (Translation.identityDefined RP.theory (.quantity q)).2) ⊆ _
  apply a_cut_supported
  · apply a_rename_supported
    simpa only [id_eq, GraphAxiom.toLaw_quantityTotality, a_derivation_mp rfl rfl,
      a_derivation_mpr rfl rfl] using z_quantityTotality_supported q kept
  · exact a_existsMono_supported (Translation.identityGraph RP.theory (.quantity q)).2
      (b_left_identityGraph_supported (.quantity q) kept).2

/-- Law preservation reads both original identityFormula projections around
that same retained required leaf; no completed identity representative is assumed. -/
private theorem z_identity_preserves_supported (name : RP.theory.LawName)
    (kept : Declaration.law name.val ∈ proper.declarations) :
    Declaration.derivation ((Interpretation.identity RP.theory).preserves name) ⊆ proper.declarations := by
  have body := z_required_body name kept
  have hp := (Declaration.formulaSupport_input_subset_lawBody (RP.theory.law name)).trans body
  have hq := (Declaration.formulaSupport_conclusion_subset_lawBody (RP.theory.law name)).trans body
  apply a_cut_supported
  · exact (b_left_identityFormula_supported _ hp).1
  · apply a_cut_supported
    · exact a_rename_supported _ _ (z_required_supported name kept)
    · exact (b_left_identityFormula_supported _ hq).2

/-- The literal original identity representative is supported by its exact
operation graphs, original totality/quantity leaves and original required Law. -/
private theorem z_identity_supported :
    SHIGURE.SemanticChanges.SetTheory.RepresentativeSupported (Interpretation.identity RP.theory) proper proper where
  sorts s _ := NaturalInterpretationContextExamples.sort_mem_properContext s
  operations op kept := a_input_supported _ (b_left_identityGraph_supported op kept).1
  relations r := nomatch r
  domains p := nomatch p
  total := z_identity_total_supported
  quantity := z_identity_quantity_supported
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves := z_identity_preserves_supported

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
open CategoryTheory DeclarationContext PolynomialRealizations RichFixtureCanonical

/-- Formula support excludes the original omitted observation at the exact reader. -/
private theorem z_formula_quiet {Γ : List RP.signature.SortType} (p : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) : formulaObserves p = false := by
  cases read : formulaObserves p with
  | false => rfl
  | true => exact False.elim ((hp (Or.inr ((formulaObserves_iff p).1 read))) rfl)

/-- Each original right-unitor formula tree is supported at the retained
canonical primitive. Its two exact original children use the composite graph
comparison and the original native identity comparison. -/
private theorem z_rightUnit_formula_checks
    (I : Interpretation RP.theory RP.theory) (original : SHIGURE.SemanticChanges.SetTheory.RepresentativeSupported I proper proper)
    (op : Operation RP.signature) (kept : Declaration.ofOperation op ∈ proper.declarations) :
    treeObserves (rightUnitFormulaTrees I
      (.atom (.graph op (fun i => .there i) .here))).1 = false ∧
    treeObserves (rightUnitFormulaTrees I
      (.atom (.graph op (fun i => .there i) .here))).2 = false := by
  let p : Formula RP.signature (op.arity.output :: op.arity.inputs) :=
    .atom (.graph op (fun i => .there i) .here)
  let v := I.translation
  let a := (Interpretation.identity RP.theory).translation
  have raw := a_compAtomic_graph_supported v a
    (fun other h => a_replacement_refs I original other h)
    op (fun i => .there i) .here
    (a_replacement_refs (Interpretation.identity RP.theory) z_identity_supported op kept)
  have ca := fundamental_composite_primitive_reader v a op
  have ha₁ : treeObserves (compFormulaTrees v a p).1 = false :=
    ca.1.trans (b_check_of_supported _ raw.1)
  have ha₂ : treeObserves (compFormulaTrees v a p).2 = false :=
    ca.2.trans (b_check_of_supported _ raw.2)
  have cb := (fundamental_identity_context_reader I p).2
  have hb₁ : treeObserves (translateTrees I (identityFormulaCastTrees p)).1 = false :=
    cb.1.trans (b_native_identity_canonical_checkFalse_fst I original op kept)
  have hb₂ : treeObserves (translateTrees I (identityFormulaCastTrees p)).2 = false :=
    cb.2.trans (b_native_identity_canonical_checkFalse_snd I original op kept)
  have source : formulaObserves ((I.comp (Interpretation.identity RP.theory)).translation.formula p) = false :=
    z_formula_quiet _ (a_input_supported _ raw.1)
  have target : formulaObserves (I.translation.formula p) = false :=
    z_formula_quiet _ (b_native_formula_supported I original p
      (b_left_formula_graph op (fun i => .there i) .here kept))
  have read := fundamental_right_unitor_reader I p
  constructor
  · exact read.1.trans (by rw [source, target, ha₁, hb₁]; rfl)
  · exact read.2.trans (by rw [target, source, hb₂, ha₂]; rfl)

/-- Each original left-unitor formula tree uses the same composite child and
plain original identityFormula at the actual retained translated input. -/
private theorem z_leftUnit_formula_checks
    (I : Interpretation RP.theory RP.theory) (original : SHIGURE.SemanticChanges.SetTheory.RepresentativeSupported I proper proper)
    (op : Operation RP.signature) (kept : Declaration.ofOperation op ∈ proper.declarations) :
    treeObserves (leftUnitFormulaTrees I
      (.atom (.graph op (fun i => .there i) .here))).1 = false ∧
    treeObserves (leftUnitFormulaTrees I
      (.atom (.graph op (fun i => .there i) .here))).2 = false := by
  let p : Formula RP.signature (op.arity.output :: op.arity.inputs) :=
    .atom (.graph op (fun i => .there i) .here)
  let v := (Interpretation.identity RP.theory).translation
  let a := I.translation
  have raw := a_compAtomic_graph_supported v a
    (fun other h => a_replacement_refs (Interpretation.identity RP.theory) z_identity_supported other h)
    op (fun i => .there i) .here (a_replacement_refs I original op kept)
  have ca := fundamental_composite_primitive_reader v a op
  have ha₁ : treeObserves (compFormulaTrees v a p).1 = false :=
    ca.1.trans (b_check_of_supported _ raw.1)
  have ha₂ : treeObserves (compFormulaTrees v a p).2 = false :=
    ca.2.trans (b_check_of_supported _ raw.2)
  have input := b_native_formula_supported I original p
    (b_left_formula_graph op (fun i => .there i) .here kept)
  have cb := (fundamental_identity_context_reader I (I.translation.formula p)).1
  have hb₁ : treeObserves (identityFormulaCastTrees (I.translation.formula p)).1 = false :=
    cb.1.trans (b_left_identity_canonical_checkFalse_fst I op input)
  have hb₂ : treeObserves (identityFormulaCastTrees (I.translation.formula p)).2 = false :=
    cb.2.trans (b_left_identity_canonical_checkFalse_snd I op input)
  have source : formulaObserves (((Interpretation.identity RP.theory).comp I).translation.formula p) = false :=
    z_formula_quiet _ (a_input_supported _ raw.1)
  have target : formulaObserves (I.translation.formula p) = false := z_formula_quiet _ input
  have read := fundamental_left_unitor_reader I p
  constructor
  · exact read.1.trans (by rw [source, target, ha₁, hb₁]; rfl)
  · exact read.2.trans (by rw [target, source, hb₂, ha₂]; rfl)

/-- Endpoint retyping of the original operation field keeps the two reversed
right-unitor trees; both stored projections have independently proved support. -/
private theorem z_rightUnit_operation_checks
    (I : Interpretation RP.theory RP.theory) (original : SHIGURE.SemanticChanges.SetTheory.RepresentativeSupported I proper proper)
    (op : Operation RP.signature) (kept : Declaration.ofOperation op ∈ proper.declarations) :
    treeObserves ((rightUnitWitness (P := RP) (Q := RP) I).operation op).1 = false ∧
    treeObserves ((rightUnitWitness (P := RP) (Q := RP) I).operation op).2 = false := by
  have direct := z_rightUnit_formula_checks I original op kept
  have read := fundamental_operation_reader
    (I := I) (K := I.comp (Interpretation.identity RP.theory)) rfl
    (fun formula => treesSymm (rightUnitFormulaTrees I formula)) op
  exact ⟨read.1.trans direct.2, read.2.trans direct.1⟩

/-- The actual left operation field uses the same original reversed trees. -/
private theorem z_leftUnit_operation_checks
    (I : Interpretation RP.theory RP.theory) (original : SHIGURE.SemanticChanges.SetTheory.RepresentativeSupported I proper proper)
    (op : Operation RP.signature) (kept : Declaration.ofOperation op ∈ proper.declarations) :
    treeObserves ((leftUnitWitness (P := RP) (Q := RP) I).operation op).1 = false ∧
    treeObserves ((leftUnitWitness (P := RP) (Q := RP) I).operation op).2 = false := by
  have direct := z_leftUnit_formula_checks I original op kept
  have read := fundamental_operation_reader
    (I := I) (K := (Interpretation.identity RP.theory).comp I) rfl
    (fun formula => treesSymm (leftUnitFormulaTrees I formula)) op
  exact ⟨read.1.trans direct.2, read.2.trans direct.1⟩

/-- Six actual original right operation projections close the exact retained primitives. -/
private theorem z_rightUnit_checks
    (I : Interpretation RP.theory RP.theory) (original : SHIGURE.SemanticChanges.SetTheory.RepresentativeSupported I proper proper) :
    comparisonChecks (rightUnitWitness (P := RP) (Q := RP) I) := by
  have mix := z_rightUnit_operation_checks I original (.total .mix) (by intro h; cases h)
  have zero := z_rightUnit_operation_checks I original (.total .zero) (by intro h; cases h)
  have quantity := z_rightUnit_operation_checks I original (.quantity ()) (by intro h; cases h)
  exact ⟨mix.1, mix.2, zero.1, zero.2, quantity.1, quantity.2⟩

/-- The six original left projections discharge the other six authored input trees. -/
private theorem z_leftUnit_checks
    (I : Interpretation RP.theory RP.theory) (original : SHIGURE.SemanticChanges.SetTheory.RepresentativeSupported I proper proper) :
    comparisonChecks (leftUnitWitness (P := RP) (Q := RP) I) := by
  have mix := z_leftUnit_operation_checks I original (.total .mix) (by intro h; cases h)
  have zero := z_leftUnit_operation_checks I original (.total .zero) (by intro h; cases h)
  have quantity := z_leftUnit_operation_checks I original (.quantity ()) (by intro h; cases h)
  exact ⟨mix.1, mix.2, zero.1, zero.2, quantity.1, quantity.2⟩

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

open CategoryTheory Opposite MvPolynomial DeclarationContext
  PolynomialRealizations SemanticChanges SemanticChanges.SetTheory
  SemanticChanges.CompletionCandidates
open RichFixtureCanonical

/-- Theorem 8.6, context restriction. Insert an intermediate formula mentioning
the omitted observation in a derivation of the rich presentation.

Implementation notes: projecting out the extra disjunction keeps both endpoints
of the original tree fixed. Changing a translated operation would also change
its graph, so a graph check alone could then detect the omission. -/
private def observationCut {Γ : List RP.signature.SortType} {p q : Formula RP.signature Γ}
    (d : Derivation RP.theory p q) : Derivation RP.theory p q :=
  let hidden : Formula RP.signature Γ :=
    .ex (s := .state) (.ex (s := .value)
      (.atom (.graph (.total .observe) (fun i => .there (i.inLeft Γ)) .here)))
  let w : Derivation RP.theory p (p.disj hidden) := Derivation.orLeft (T := RP.theory) (Γ := Γ) p hidden
  (d.andIntro w).cut (Derivation.andLeft (T := RP.theory) (Γ := Γ) q (p.disj hidden))

/-- The reader for Theorem 8.6 detects the internal cut formula for every
input derivation, independently of the support of its two endpoints. -/
private theorem observation_cut_detected {Γ : List RP.signature.SortType}
    {p q : Formula RP.signature Γ} (d : Derivation RP.theory p q) :
    treeObserves (observationCut d) = true := by
  simp only [observationCut, treeObserves_cut, treeObserves_andIntro, formulaObserves,
    Bool.or_true, Bool.true_or]

/-- Theorem 8.6 support example. Keep the identity translation and replace
only the totality tree of the retained operation `mix`. -/
private def identityWithObservationCut : Interpretation RP.theory RP.theory :=
  let I := Interpretation.identity RP.theory
  { I with
    total := fun f => match f with
      | .mix => observationCut (I.total .mix)
      | other => I.total other }

/-- Theorem 8.6 support example. Keep the right unit comparison and insert
the cut only in the backward tree at `mix`. -/
private def rightUnitWithObservationCut :
    ComparisonWitness (P := RP) (Q := RP) (Interpretation.identity RP.theory)
      ((Interpretation.identity RP.theory).comp (Interpretation.identity RP.theory)) :=
  let w := rightUnitWitness (P := RP) (Q := RP) (Interpretation.identity RP.theory)
  { w with
    operation := fun op => match op with
      | .total .mix =>
        let pair := w.operation (.total .mix)
        ⟨pair.1, observationCut pair.2⟩
      | other => w.operation other }

/-- Theorem 8.6, representative support. The identity passes all seven checks.
Its modified totality tree fails the checks and the original support condition
in the same proper context. All support facts are derived from the fixture. -/
theorem representative_checks_detect_observation :
    representativeChecks (Interpretation.identity RP.theory) ∧
    ¬ representativeChecks identityWithObservationCut ∧
    ¬ RepresentativeSupported identityWithObservationCut proper proper := by
  have mix : Declaration.total ActualModelExamples.Total.mix ∈ proper.declarations := by
    intro h; cases h
  have zero : Declaration.total ActualModelExamples.Total.zero ∈ proper.declarations := by
    intro h; cases h
  have qty : Declaration.quantity () ∈ proper.declarations := by intro h; cases h
  have law : Declaration.law () ∈ proper.declarations := by intro h; cases h
  have failed : ¬ RepresentativeSupported identityWithObservationCut proper proper := by
    intro supported
    have read : treeObserves (identityWithObservationCut.total .mix) = true :=
      observation_cut_detected ((Interpretation.identity RP.theory).total .mix)
    exact (supported.total .mix mix ((treeObserves_iff _).mp read)) rfl
  refine ⟨?_, fun h => failed (representativeSupported_of_checks _ h), failed⟩
  exact ⟨z_formula_quiet _ (z_identity_supported.operations (.total .mix) mix),
    z_formula_quiet _ (z_identity_supported.operations (.total .zero) zero),
    z_formula_quiet _ (z_identity_supported.operations (.quantity ()) qty),
    b_check_of_supported _ (z_identity_supported.total .mix mix),
    b_check_of_supported _ (z_identity_supported.total .zero zero),
    b_check_of_supported _ (z_identity_supported.quantity () qty),
    b_check_of_supported _ (z_identity_supported.preserves ⟨(), rfl⟩ law)⟩

/-- Theorem 8.6, comparison support. The right unit passes all six checks.
Changing just one backward tree violates both the checks and the original
support condition, with both representatives fixed and no support input. -/
theorem comparison_checks_detect_observation :
    comparisonChecks (rightUnitWitness (P := RP) (Q := RP) (Interpretation.identity RP.theory)) ∧
    ¬ comparisonChecks rightUnitWithObservationCut ∧
    ¬ ComparisonSupported rightUnitWithObservationCut proper proper := by
  have failed : ¬ ComparisonSupported rightUnitWithObservationCut proper proper := by
    intro supported
    have mix := supported.operation (.total .mix) (by intro h; cases h)
    have read : treeObserves (rightUnitWithObservationCut.operation (.total .mix)).2 = true :=
      observation_cut_detected ((rightUnitWitness (P := RP) (Q := RP)
        (Interpretation.identity RP.theory)).operation (.total .mix)).2
    exact (mix.2 ((treeObserves_iff _).mp read)) rfl
  exact ⟨z_rightUnit_checks _ z_identity_supported,
    fun h => failed (comparisonSupported_of_checks _ h), failed⟩

/-- Exactly one original edge; no reverse edge or identity generator is invented. -/
inductive OneEdge : Bool → Bool → Type
  | step : OneEdge false true

/-- The fixture quiver has exactly the one original nonidentity generator. -/
local instance oneEdgeQuiver : Quiver Bool := ⟨OneEdge⟩

/-- A real finite shape with one authored named reflexive parallel-path equation.
A two-vertex one-edge DAG has no distinct parallel paths; both named roots are the
same original generator, not an extra identity edge. -/
def richShape : FiniteDiagramPresentation.{0} where
  Vertex := Bool
  quiver := oneEdgeQuiver
  vertexFinite := inferInstance
  generatorFinite := by
    let encode : (Σ a : Bool, Σ b : Bool, OneEdge a b) → Unit := fun _ => ()
    apply Finite.of_injective encode
    rintro ⟨a,b,e⟩ ⟨c,d,f⟩ _
    cases e
    cases f
    rfl
  RelationName := Unit
  relationFinite := inferInstance
  source _ := false
  target _ := true
  left _ := Quiver.Hom.toPath OneEdge.step
  right _ := Quiver.Hom.toPath OneEdge.step

/-- Only required-Law names change: from Rich's required-name subtype back to Unit.
Every original inference node is retained by the original existing reindex core. -/
def lowerRichTree {Γ : List ActualModelExamples.signature.SortType}
    {p q : Formula ActualModelExamples.signature Γ}
    (d : Derivation SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.presentation.theory p q) :
    Derivation ActualModelExamples.theory p q :=
  reindexDerivationCore SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.presentation.theory.law ActualModelExamples.theory.law
    Subtype.val (fun _ => rfl) d

/-- The exact rich interpretation on the original equationTheory, not an identity.
Original totality, quantity and Law-preservation trees are reindexed node by node. -/
def richEquationInterpretation :
    Interpretation ActualModelExamples.theory ActualModelExamples.theory where
  onSort := SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.interpretation.onSort
  translation := SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.interpretation.translation
  total f := lowerRichTree (SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.interpretation.total f)
  quantity q := lowerRichTree (SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.interpretation.quantity q)
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves l := lowerRichTree (SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.interpretation.preserves ⟨l,rfl⟩)

/-- The omitted observation is still part of the ORIGINAL full source model,
whose q(q(x)) interpretation gives its eighth power; it is not erased prematurely. -/
def sourceBounds : PrimitiveDegreeBounds ActualModelExamples.signature where
  total
    | .zero => 0
    | .mix => 4
    | .observe => 8
  quantity _ := 4

/-- New finiteSpec; no old quadraticSpec record update appears here. -/
def finiteSpec : PolynomialDiagramSpec ℤ where
  shape := richShape
  signature _ := ActualModelExamples.signature
  sortFinite _ := by
    let encode : ActualModelExamples.SortName → Fin 3 := fun s => match s with
      | .state => 0 | .parameter => 1 | .value => 2
    apply Finite.of_injective encode
    intro a b same
    cases a <;> cases b <;> simp_all [encode, Fin.ext_iff]
  totalFinite _ := by
    let encode : ActualModelExamples.Total → Fin 3 := fun f => match f with
      | .mix => 0 | .zero => 1 | .observe => 2
    apply Finite.of_injective encode
    intro a b same
    cases a <;> cases b <;> simp_all [encode, Fin.ext_iff]
  quantityFinite _ := inferInstanceAs (Finite Unit)
  relationEmpty _ := inferInstance
  partialEmpty _ := inferInstance
  LawName _ := Unit
  lawFinite _ := inferInstance
  equation _ := BoundedPrimitiveBasicExamples.validEquations
  rank _ _ := 1
  degree
    | false => sourceBounds
    | true => BoundedPrimitiveBasicExamples.quadraticBounds
  interpretation _ := richEquationInterpretation
  relationTyping _ := Interpretation.Equivalent.refl _
  sharedSorts _ := Set.range SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.fixedNames.val.onSort
  sharedRanks _ _ _ := rfl
  FixedBlock := Bool
  fixedBlockFinite := inferInstance
  fixedVertex f := f
  fixedSignature _ := SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.fixedSignature
  fixedNames _ := SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.fixedNames
  fixedRank _ _ := 1
  fixedRanks _ _ := rfl
  fixedData _ := SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.fixedNatural 0
  InverseName := Empty
  inverseFinite := inferInstance
  inverseMark i := nomatch i
  Parameter := Unit
  parameterFinite := inferInstance
  parameterVertex _ := true
  parameterSort _ := ActualModelExamples.SortName.state
  EquationName := Unit
  equationFinite := inferInstance
  UnitName := Unit
  unitFinite := inferInstance
  extraEquation _ := X (.inr (.inr ⟨(),(0 : Fin 1)⟩)) - 1
  unitValue _ := X (.inr (.inr ⟨(),(0 : Fin 1)⟩))

/-- The canonical Law tagging recovers the original rich presentation at both vertices.
This should reduce by unfolding definitions; no Law is discarded or replaced. -/
theorem diagramPresentation_same (v : finiteSpec.shape.Vertex) :
    diagramPresentation finiteSpec v = SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.presentation := by
  rfl

/-- The SAME proper context at both original vertices, retaining the nonempty primitive data. -/
def properU (v : finiteSpec.shape.Vertex) :
    DeclarationContext (diagramPresentation finiteSpec v) := by
  change DeclarationContext SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.presentation
  exact SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.properContext

/-- Vertex models are supplied before any syntax quote/wholeRule construction. -/
def targetModel : NaturalModel ℤ ActualModelExamples.theory (fun _ => 1) := ActualModelExamples.model

/-- This actual source is the rich pullback of the independent actual target; its Law is generated. -/
def sourceModel : NaturalModel ℤ ActualModelExamples.theory (fun _ => 1) :=
  targetModel.interpretationPullback richEquationInterpretation

/-- Exact term-weight proof route for the full source, including the still-original observe field.
The retained proper source later drops observe; full source still has degree8 there. -/
theorem sourceModel_bounded : sourceModel.val.HasDegreeBounds sourceBounds := by
  apply NaturalModel.interpretationPullback_hasDegreeBounds_of_termWeight
    richEquationInterpretation targetModel sourceBounds
    BoundedPrimitiveBasicExamples.quadraticBounds
    BoundedPrimitiveBasicExamples.natural_hasQuadraticBounds
  · intro f; cases f <;> decide
  · intro q; cases q; decide

/-- The full independent rank-one carrier family is literally identity in every algebra. -/
def edgeFamily : NaturalLinearStateFamily ℤ richEquationInterpretation.onSort
    (fun _ => 1) (fun _ => 1) :=
  fun _ => { app := fun _ _ _ => LinearMap.id, naturality := fun _ _ _ => rfl }

/-- The same nonidentity interpretation has the actual full preserving state arrow.
Identity STATE maps do not turn the authored INTERPRETATION into an identity edge. -/
def edgeChange : NaturalLinearPrimitiveChange richEquationInterpretation sourceModel targetModel :=
  ⟨edgeFamily, by
    intro K inst alg
    apply (PrimitiveModelMap.preserves_iff_exists_modelHom _).2
    refine ⟨eqToHom (targetModel.interpretationPullback_evaluate richEquationInterpretation K), ?_⟩
    intro s x
    simp only [Model.eqToHom_apply, cast_eq]
    rfl⟩

/-- Both original endpoints, original edge and retained parameter are supplied independently of quote syntax. -/
def naturalData : NaturalDiagramData finiteSpec ℤ where
  models
    | false => sourceModel
    | true => targetModel
  bounds
    | false => sourceModel_bounded
    | true => BoundedPrimitiveBasicExamples.natural_hasQuadraticBounds
  edge e := by
    rcases e with ⟨a,b,e⟩
    cases e
    exact edgeChange
  shared e := by
    rcases e with ⟨a,b,e⟩
    cases e
    intro K inst alg s hs x j
    rfl
  parameters _ _ := 1

/-- The only generating interpretation reads the nested original quantity term. -/
theorem edge_quantity : richEquationInterpretation.translation.operation (.quantity ()) =
    NaturalInterpretationDegreeExamples.twiceQuantity := rfl

/-- A concrete semantic nonidentity witness: q(q(2))=16 whereas identity's q(2)=4. -/
theorem edge_quantity_at_two :
    (richEquationInterpretation.translation.operation (.quantity ())).totalValue
      (targetModel.evaluate ℤ).obj
      (Assignment.cons (fun _ => (2 : ℤ)) Assignment.empty) (0 : Fin 1) = 16 := by
  change ((2 : ℤ)^2)^2 = 16
  norm_num

/-- Explicit authored trees. Nil/edge concatenations use the U-independent core unitors;
there are no paths containing two nonidentity generators in this one-edge DAG. -/
def pathTrees : DiagramPathTrees finiteSpec where
  unit _ := {
    sorts := rfl
    operation _ := ⟨Derivation.refl _,Derivation.refl _⟩
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p }
  composition := by
    intro a b c p q
    cases q with
    | nil =>
      -- Construct directly in the EXPECTED endpoints: the tagged identity and
      -- native identity have the same sort/translation, not identical proof fields.
      exact witnessFromFormulaTrees rfl (fun formula =>
        treesSymm (leftUnitFormulaTrees
          (diagramInterpretation (storedPathInterpretation finiteSpec p)) formula))
    | @cons b c q e =>
      cases e
      cases q with
      | nil =>
        cases p with
        | nil =>
          let I : Interpretation (diagramPresentation finiteSpec false).theory
              (diagramPresentation finiteSpec true).theory :=
            diagramInterpretation (P := finiteSpec) (a := false) (b := true) richEquationInterpretation
          let N : Interpretation (diagramPresentation finiteSpec false).theory
              (diagramPresentation finiteSpec false).theory :=
            diagramInterpretation (P := finiteSpec) (a := false) (b := false)
              (Interpretation.identity (finiteSpec.theory false))
          let all : ∀ {Γ : List (diagramPresentation finiteSpec false).signature.SortType}
              (formula : Formula (diagramPresentation finiteSpec false).signature Γ),
              Trees (diagramPresentation finiteSpec true).theory
                (I.translation.formula formula) ((I.comp N).translation.formula formula) :=
            fun formula => treesSymm (rightUnitFormulaTrees I formula)
          exact witnessFromFormulaTrees
            (P := diagramPresentation finiteSpec false) (Q := diagramPresentation finiteSpec true)
            (I := I) (K := I.comp N) rfl all
        | cons p e => cases e
      | cons q e => cases e
  identification _ :=
    namedReflexiveWitness
      (diagramInterpretation (storedPathInterpretation finiteSpec (richShape.left ())))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges.SetTheory RichFixtureCanonical

/-- The exact canonical Law-tagged rich generator from the new original finiteSpec. -/
private def taggedEdge : Interpretation RP.theory RP.theory :=
  diagramInterpretation (P := finiteSpec) (a := false) (b := true) richEquationInterpretation

/-- The actual nil representative; no alternate identity proof fields are substituted. -/
private def taggedNil (a : Bool) : Interpretation RP.theory RP.theory :=
  diagramInterpretation (P := finiteSpec) (a := a) (b := a)
    (Interpretation.identity (finiteSpec.theory a))


end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
open CategoryTheory PolynomialRealizations DeclarationContext SemanticChanges.SetTheory RichFixtureCanonical

/-- Canonical Law-name lowering and retagging restore every original rich
inference node; no support certificate or semantic implication replaces it. -/
private theorem restoreRichTree (v : Bool) :
    {Γ : List RP.signature.SortType} → {p q : Formula RP.signature Γ} →
    (d : Derivation RP.theory p q) →
      diagramDerivation (P := finiteSpec) v (lowerRichTree d) = d
  | _, _, _, .cut a b => by
    exact congrArg₂ (fun x y => Derivation.cut x y) (restoreRichTree v a) (restoreRichTree v b)
  | _, _, _, .andIntro a b => by
    exact congrArg₂ (fun x y => Derivation.andIntro x y) (restoreRichTree v a) (restoreRichTree v b)
  | _, _, _, .orElim a b => by
    exact congrArg₂ (fun x y => Derivation.orElim x y) (restoreRichTree v a) (restoreRichTree v b)
  | _, _, _, .rename rho a => by
    exact congrArg (fun x => Derivation.rename rho x) (restoreRichTree v a)
  | _, _, _, .existsElim a => by
    exact congrArg (fun x => Derivation.existsElim x) (restoreRichTree v a)
  | _, _, _, .required name => by
    rcases name with ⟨l, role⟩
    cases l
    rfl
  | _, _, _, .graph _ | _, _, _, .refl _ | _, _, _, .truth _ |
    _, _, _, .falsehood _ | _, _, _, .andLeft _ _ | _, _, _, .andRight _ _ |
    _, _, _, .orLeft _ _ | _, _, _, .orRight _ _ | _, _, _, .existsIntro _ _ |
    _, _, _, .eqRefl _ | _, _, _, .eqSubst _ _ _ => rfl

/-- The original full rich representative is recovered literally, including
its totality, quantity and required-Law data; existing completed support is reused. -/
private theorem taggedEdge_eq_original : taggedEdge =
    SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples.interpretation := by
  unfold taggedEdge diagramInterpretation richEquationInterpretation
  congr 1
  · funext f
    exact restoreRichTree true _
  · funext q
    exact restoreRichTree true _
  · funext p
    exact isEmptyElim p
  · funext p
    exact isEmptyElim p
  · funext name
    exact restoreRichTree true _

/-- Reuse the completed original primitive/Law-tree support after literal
node restoration, without recompiling it as a new finite Boolean claim. -/
private theorem taggedEdge_supported : RepresentativeSupported taggedEdge proper proper := by
  rw [taggedEdge_eq_original]
  exact NaturalInterpretationContextExamples.proper_supported

-- Transparent actual support of the ORIGINAL source node after the canonical Law-name map.
/-- This is precisely the existing declaration support of the canonically retagged node. -/
private abbrev ns_derivation (vtx : Bool) {Γ : List RP.signature.SortType} {p q : Formula RP.signature Γ}
    (d : Derivation (finiteSpec.theory vtx) p q) : Set (Declaration RP) :=
  Declaration.derivation (diagramDerivation (P := finiteSpec) vtx d)

section
variable (vtx : Bool)

/-- The original source antecedent is the unchanged antecedent of its retagged node. -/
private theorem ns_input_supported {Γ : List RP.signature.SortType} {p q : Formula RP.signature Γ}
    (d : Derivation (finiteSpec.theory vtx) p q) (hd : ns_derivation vtx d ⊆ proper.declarations) :
    Declaration.formulaSupport p ⊆ proper.declarations :=
  a_input_supported (diagramDerivation (P := finiteSpec) vtx d) hd

/-- The original source conclusion is unchanged by the canonical name map. -/
private theorem ns_output_supported {Γ : List RP.signature.SortType} {p q : Formula RP.signature Γ}
    (d : Derivation (finiteSpec.theory vtx) p q) (hd : ns_derivation vtx d ⊆ proper.declarations) :
    Declaration.formulaSupport q ⊆ proper.declarations :=
  a_output_supported (diagramDerivation (P := finiteSpec) vtx d) hd

/-- The mapped original refl node uses its original written formula. -/
private theorem ns_refl_supported {Γ : List RP.signature.SortType} (p : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) :
    ns_derivation vtx (Derivation.refl (T := finiteSpec.theory vtx) p) ⊆ proper.declarations :=
  a_refl_supported p hp

/-- The mapped original truth node retains its actual antecedent. -/
private theorem ns_truth_supported {Γ : List RP.signature.SortType} (p : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) :
    ns_derivation vtx (Derivation.truth (T := finiteSpec.theory vtx) p) ⊆ proper.declarations :=
  a_truth_supported p hp

/-- The name map keeps both original formulas of the left projection. -/
private theorem ns_andLeft_supported {Γ : List RP.signature.SortType} (p q : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) (hq : Declaration.formulaSupport q ⊆ proper.declarations) :
    ns_derivation vtx (Derivation.andLeft (T := finiteSpec.theory vtx) p q) ⊆ proper.declarations :=
  a_andLeft_supported p q hp hq

/-- The name map keeps both original formulas of the right projection. -/
private theorem ns_andRight_supported {Γ : List RP.signature.SortType} (p q : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) (hq : Declaration.formulaSupport q ⊆ proper.declarations) :
    ns_derivation vtx (Derivation.andRight (T := finiteSpec.theory vtx) p q) ⊆ proper.declarations :=
  a_andRight_supported p q hp hq

/-- The actual source cut maps to the same cut on its original mapped premises. -/
private theorem ns_cut_supported {Γ : List RP.signature.SortType} {p q r : Formula RP.signature Γ}
    (d : Derivation (finiteSpec.theory vtx) p q) (e : Derivation (finiteSpec.theory vtx) q r)
    (hd : ns_derivation vtx d ⊆ proper.declarations) (he : ns_derivation vtx e ⊆ proper.declarations) :
    ns_derivation vtx (.cut d e) ⊆ proper.declarations :=
  a_cut_supported (diagramDerivation (P := finiteSpec) vtx d) (diagramDerivation (P := finiteSpec) vtx e) hd he

/-- Original conjunction introduction preserves both original mapped premises. -/
private theorem ns_andIntro_supported {Γ : List RP.signature.SortType} {p q r : Formula RP.signature Γ}
    (d : Derivation (finiteSpec.theory vtx) r p) (e : Derivation (finiteSpec.theory vtx) r q)
    (hd : ns_derivation vtx d ⊆ proper.declarations) (he : ns_derivation vtx e ⊆ proper.declarations) :
    ns_derivation vtx (.andIntro d e) ⊆ proper.declarations :=
  a_andIntro_supported (diagramDerivation (P := finiteSpec) vtx d) (diagramDerivation (P := finiteSpec) vtx e) hd he

/-- Original source renaming retains its actual positional map. -/
private theorem ns_rename_supported {Γ Δ : List RP.signature.SortType} {p q : Formula RP.signature Γ}
    (rho : Renaming Γ Δ) (d : Derivation (finiteSpec.theory vtx) p q)
    (hd : ns_derivation vtx d ⊆ proper.declarations) : ns_derivation vtx (.rename rho d) ⊆ proper.declarations :=
  a_rename_supported rho (diagramDerivation (P := finiteSpec) vtx d) hd

/-- Original existential elimination maps its same actual premise. -/
private theorem ns_existsElim_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    {body : Formula RP.signature (s :: Γ)} {guard goal : Formula RP.signature Γ}
    (d : Derivation (finiteSpec.theory vtx) ((guard.rename (fun i => .there i)).conj body)
      (goal.rename (fun i => .there i))) (hd : ns_derivation vtx d ⊆ proper.declarations) :
    ns_derivation vtx (.existsElim d) ⊆ proper.declarations :=
  a_existsElim_supported (diagramDerivation (P := finiteSpec) vtx d) hd

/-- Original literal witness introduction is read after canonical tagging. -/
private theorem ns_existsIntro_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    (body : Formula RP.signature (s :: Γ)) (x : Var Γ s)
    (hb : Declaration.formulaSupport body ⊆ proper.declarations) :
    ns_derivation vtx (Derivation.existsIntro (T := finiteSpec.theory vtx) body x) ⊆ proper.declarations :=
  a_existsIntro_supported body x hb

/-- Endpoint transport of an original source node preserves its actual mapped support. -/
private theorem ns_derivation_mp {Γ : List RP.signature.SortType} {p q p' q' : Formula RP.signature Γ}
    (hp : p = p') (hq : q = q')
    (same : Derivation (finiteSpec.theory vtx) p q = Derivation (finiteSpec.theory vtx) p' q')
    (d : Derivation (finiteSpec.theory vtx) p q) :
    ns_derivation vtx (Eq.mp same d) = ns_derivation vtx d := by
  cases hp; cases hq; rfl

/-- Reverse endpoint transport preserves the same canonically mapped original node. -/
private theorem ns_derivation_mpr {Γ : List RP.signature.SortType} {p q p' q' : Formula RP.signature Γ}
    (hp : p = p') (hq : q = q')
    (same : Derivation (finiteSpec.theory vtx) p q = Derivation (finiteSpec.theory vtx) p' q')
    (d : Derivation (finiteSpec.theory vtx) p' q') :
    ns_derivation vtx (Eq.mpr same d) = ns_derivation vtx d := by
  cases hp; cases hq; rfl

/-- Retyping only the source antecedent retains every original mapped node. -/
private theorem ns_derivation_cast_input {Γ : List RP.signature.SortType}
    {p p' q : Formula RP.signature Γ} (same : p = p') (d : Derivation (finiteSpec.theory vtx) p q) :
    ns_derivation vtx (cast (congrArg (fun b => Derivation (finiteSpec.theory vtx) b q) same) d) =
      ns_derivation vtx d := by
  cases same; rfl

/-- Plain existential elimination retains the original child after canonical tagging. -/
private theorem ns_existsElimPlain_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    {body : Formula RP.signature (s :: Γ)} {goal : Formula RP.signature Γ}
    (d : Derivation (finiteSpec.theory vtx) body (goal.rename (fun i => .there i)))
    (hd : ns_derivation vtx d ⊆ proper.declarations) :
    ns_derivation vtx (Derivation.existsElimPlain d) ⊆ proper.declarations := by
  unfold Derivation.existsElimPlain
  apply ns_cut_supported vtx
  · exact ns_andIntro_supported vtx _ _
      (ns_truth_supported vtx _ (a_formula_ex body (ns_input_supported vtx d hd)))
      (ns_refl_supported vtx _ (a_formula_ex body (ns_input_supported vtx d hd)))
  · apply ns_existsElim_supported vtx
    exact ns_cut_supported vtx _ _
      (ns_andRight_supported vtx _ _ (a_formula_truth _) (ns_input_supported vtx d hd)) hd

/-- Original andMono propagates support through its actual mapped structural nodes. -/
private theorem ns_andMono_supported {Γ : List RP.signature.SortType} {p q r z : Formula RP.signature Γ}
    (d : Derivation (finiteSpec.theory vtx) p q) (e : Derivation (finiteSpec.theory vtx) r z)
    (hd : ns_derivation vtx d ⊆ proper.declarations) (he : ns_derivation vtx e ⊆ proper.declarations) :
    ns_derivation vtx (Derivation.andMono d e) ⊆ proper.declarations := by
  unfold Derivation.andMono
  exact ns_andIntro_supported vtx _ _
    (ns_cut_supported vtx _ _ (ns_andLeft_supported vtx p r (ns_input_supported vtx d hd) (ns_input_supported vtx e he)) hd)
    (ns_cut_supported vtx _ _ (ns_andRight_supported vtx p r (ns_input_supported vtx d hd) (ns_input_supported vtx e he)) he)

/-- The old original existsMono writer is supported after tagging its same intro node. -/
private theorem ns_existsMono_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    {p q : Formula RP.signature (s :: Γ)} (d : Derivation (finiteSpec.theory vtx) p q)
    (hd : ns_derivation vtx d ⊆ proper.declarations) :
    ns_derivation vtx (Derivation.existsMono d) ⊆ proper.declarations := by
  let introRule := Derivation.existsIntro (T := finiteSpec.theory vtx)
    (q.rename (Renaming.lift (fun i => Var.there (t := s) i))) Var.here
  have hi : ns_derivation vtx introRule ⊆ proper.declarations :=
    ns_existsIntro_supported vtx _ _ (a_formula_rename q _ (ns_output_supported vtx d hd))
  have hp : (q.rename (Renaming.lift (fun i => Var.there (t := s) i))).rename
      (Renaming.openHead Var.here) = q := by
    rw [Formula.rename_comp, Renaming.openHead_lift_shift, Formula.rename_id]
  have hq : (q.rename (Renaming.lift (fun i => Var.there (t := s) i))).ex =
      q.ex.rename (fun i => Var.there (t := s) i) := (Formula.rename_ex ..).symm
  unfold Derivation.existsMono
  apply ns_existsElimPlain_supported vtx
  apply ns_cut_supported vtx _ _ hd
  simpa only [id_eq, introRule, ns_derivation_mp vtx hp hq, ns_derivation_mpr vtx hp.symm hq.symm] using hi

/-- The old block mono writer retains each actual mapped original existsMono node. -/
private theorem ns_existsManyMono_supported :
    {Γ Λ : List RP.signature.SortType} → {p q : Formula RP.signature (Λ ++ Γ)} →
    (d : Derivation (finiteSpec.theory vtx) p q) → ns_derivation vtx d ⊆ proper.declarations →
    ns_derivation vtx (Derivation.existsManyMono d) ⊆ proper.declarations
  | _, [], _, _, _, hd => hd
  | _, _ :: Λ, _, _, d, hd =>
    ns_existsManyMono_supported (Λ := Λ) (Derivation.existsMono d) (ns_existsMono_supported vtx d hd)

/-- Finite conjunction keeps every actual mapped source premise and its original antecedent. -/
private theorem ns_conjoinIntro_supported {Γ : List RP.signature.SortType} {p : Formula RP.signature Γ}
    (hp : Declaration.formulaSupport p ⊆ proper.declarations) :
    ∀ (Λ : List RP.signature.SortType) (ps : ∀ {s}, Var Λ s → Formula RP.signature Γ)
      (trees : ∀ {s} (i : Var Λ s), Derivation (finiteSpec.theory vtx) p (ps i)),
      (∀ {s} (i : Var Λ s), ns_derivation vtx (trees i) ⊆ proper.declarations) →
      ns_derivation vtx (Derivation.conjoinIntro ps trees) ⊆ proper.declarations := by
  intro Λ
  induction Λ with
  | nil => intro ps trees kept; exact ns_truth_supported vtx p hp
  | cons s Λ ih =>
    intro ps trees kept
    exact ns_andIntro_supported vtx _ _ (kept .here)
      (ih (fun i => ps (.there i)) (fun i => trees (.there i)) (fun i => kept (.there i)))

/-- A paired endpoint-only transport keeps the same first and second trees. -/
private theorem ns_left_pair_mpr_supported {Γ : List RP.signature.SortType}
    {p q p' q' : Formula RP.signature Γ} (hp : p = p') (hq : q = q')
    (same : (Derivation (finiteSpec.theory vtx) p q × Derivation (finiteSpec.theory vtx) q p) =
      (Derivation (finiteSpec.theory vtx) p' q' × Derivation (finiteSpec.theory vtx) q' p'))
    (d : Derivation (finiteSpec.theory vtx) p' q' × Derivation (finiteSpec.theory vtx) q' p')
    (hd : ns_derivation vtx d.1 ⊆ proper.declarations ∧
      ns_derivation vtx d.2 ⊆ proper.declarations) :
    ns_derivation vtx (Eq.mpr same d).1 ⊆ proper.declarations ∧
      ns_derivation vtx (Eq.mpr same d).2 ⊆ proper.declarations := by
  cases hp
  cases hq
  exact hd

/-- The original input-only equality substitution keeps every stored node. -/
private theorem ns_left_derivation_input_subst {Γ : List RP.signature.SortType}
    {p p' q : Formula RP.signature Γ} (same : p = p') (d : Derivation (finiteSpec.theory vtx) p q) :
    ns_derivation vtx
      (Eq.ndrec (motive := fun input : Formula RP.signature Γ => Derivation (finiteSpec.theory vtx) input q) d same) =
      ns_derivation vtx d := by
  cases same
  rfl

/-- The literal original equality-reflexivity node mentions only retained sorts. -/
private theorem ns_left_eqRefl_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    (x : Var Γ s) :
    ns_derivation vtx (Derivation.eqRefl (T := (finiteSpec.theory vtx)) x) ⊆ proper.declarations := by
  change ((Declaration.sorts Γ ∪ ∅) ∪ ∅) ∪ ∅ ⊆ _
  simpa only [Set.union_empty] using a_allSorts Γ

/-- The original eqSubst node keeps the supplied body's actual references. -/
private theorem ns_left_eqSubst_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    (body : Formula RP.signature (s :: Γ)) (x y : Var Γ s)
    (hb : Declaration.formulaSupport body ⊆ proper.declarations) :
    ns_derivation vtx (Derivation.eqSubst (T := (finiteSpec.theory vtx)) body x y) ⊆ proper.declarations := by
  change ((Declaration.sorts Γ ∪ (∅ ∪ Declaration.formula (body.rename (Renaming.openHead x)))) ∪
    Declaration.formula (body.rename (Renaming.openHead y))) ∪ ∅ ⊆ _
  simpa only [Set.empty_union, Set.union_empty] using
    Set.union_subset (a_formula_rename body _ hb)
      (a_formula_symbols _ (a_formula_rename body _ hb))

/-- The old existsManyIntro writer retains its original witness choices.
Its premise is support of its input formula, before any witness substitution. -/
private theorem ns_left_existsManyIntro_supported :
    {Γ : List RP.signature.SortType} → (Λ : List RP.signature.SortType) →
    (witness : Renaming Λ Γ) → (body : Formula RP.signature (Λ ++ Γ)) →
    Declaration.formulaSupport body ⊆ proper.declarations →
    ns_derivation vtx
      (Derivation.existsManyIntro (T := (finiteSpec.theory vtx)) witness body) ⊆ proper.declarations
  | Γ, [], _, body, hb => by
    change ns_derivation vtx
      (Eq.ndrec (motive := fun input : Formula RP.signature Γ => Derivation (finiteSpec.theory vtx) input body)
        (Derivation.refl (T := (finiteSpec.theory vtx)) body) (Formula.rename_id body).symm) ⊆ proper.declarations
    rw [ns_left_derivation_input_subst vtx]
    exact ns_refl_supported vtx body hb
  | Γ, s :: Λ, witness, body, hb => by
    let tail : Renaming Λ Γ := fun i => witness (.there i)
    let head : Var (Λ ++ Γ) s := (witness .here).shift Λ
    let filled := body.rename (Renaming.openHead head)
    have same : filled.rename (Renaming.append tail (fun i => i)) =
        body.rename (Renaming.append witness (fun i => i)) := by
      simp only [filled, Formula.rename_comp]
      congr 1
      funext t i
      cases i with
      | here => exact Renaming.append_shift tail (fun j => j) (witness .here)
      | there i => rw [Renaming.comp_apply, Renaming.openHead_there, Renaming.append_there]
    have child := ns_left_existsManyIntro_supported Λ tail filled (a_formula_rename body _ hb)
    have packed := ns_existsManyMono_supported vtx (Γ := Γ) (Λ := Λ)
      (Derivation.existsIntro (T := (finiteSpec.theory vtx)) body head)
      (ns_existsIntro_supported vtx body head hb)
    have kept := ns_cut_supported vtx _ _ child packed
    simpa only [Derivation.existsManyIntro, ns_derivation_mpr vtx same.symm rfl,
      ns_derivation_mp vtx same rfl, ns_derivation_cast_input vtx] using kept

/-- The old existsManyElim writer keeps the actual supplied body tree.
No newly chosen witness tree or replacement block writer is used. -/
private theorem ns_left_existsManyElim_supported :
    {Γ : List RP.signature.SortType} → (Λ : List RP.signature.SortType) →
    {body : Formula RP.signature (Λ ++ Γ)} → {q : Formula RP.signature Γ} →
    (d : Derivation (finiteSpec.theory vtx) body (q.rename (Var.shift Λ))) →
    ns_derivation vtx d ⊆ proper.declarations →
    ns_derivation vtx (Derivation.existsManyElim d) ⊆ proper.declarations
  | _, [], _, q, d, hd => by
    have same : q.rename (Var.shift ([] : List RP.signature.SortType)) = q := by
      rw [Var.shift_nil, Formula.rename_id]
    simpa only [id_eq, Derivation.existsManyElim, ns_derivation_mp vtx rfl same,
      ns_derivation_mpr vtx rfl same.symm] using hd
  | Γ, s :: Λ, body, q, d, hd => by
    have same : (q.rename (Var.shift Λ)).rename (fun i => Var.there (t := s) i) =
        q.rename (Var.shift (s :: Λ)) := by
      rw [Formula.rename_comp, ← Renaming.shift_cons_comp]
    let child : Derivation (finiteSpec.theory vtx) body
        ((q.rename (Var.shift Λ)).rename (fun i => Var.there (t := s) i)) :=
      Eq.mpr (congrArg (Derivation (finiteSpec.theory vtx) body) same) d
    have hc : ns_derivation vtx child ⊆ proper.declarations := by
      simpa only [child, ns_derivation_mpr vtx rfl same] using hd
    have plain := ns_existsElimPlain_supported vtx child hc
    have result := ns_left_existsManyElim_supported Λ (Derivation.existsElimPlain child) plain
    simpa only [Derivation.existsManyElim, child] using result

/-- Original conjunction projection at one finite position keeps only the supplied formulas. -/
private theorem ns_left_conjoinAt_supported {Γ : List RP.signature.SortType} :
    {Λ : List RP.signature.SortType} →
    (ps : ∀ {s}, Var Λ s → Formula RP.signature Γ) →
    (∀ {s} (i : Var Λ s), Declaration.formulaSupport (ps i) ⊆ proper.declarations) →
    {s : RP.signature.SortType} → (i : Var Λ s) →
    ns_derivation vtx (Derivation.conjoinAt (T := (finiteSpec.theory vtx)) ps i) ⊆ proper.declarations
  | _, _ps, h, _, .here =>
    ns_andLeft_supported vtx _ _ (h .here)
      (a_formula_conjoin _ _ (fun i => h (.there i)))
  | _, ps, h, _, .there i =>
    ns_cut_supported vtx _ _
      (ns_andRight_supported vtx _ _ (h .here)
        (a_formula_conjoin _ _ (fun j => h (.there j))))
      (ns_left_conjoinAt_supported (fun j => ps (.there j)) (fun j => h (.there j)) i)

/-- The exact eqSymm tree is the original cut/andIntro/eqSubst tree. -/
private theorem ns_left_eqSymm_supported {Γ : List RP.signature.SortType} {s : RP.signature.SortType}
    (x y : Var Γ s) :
    ns_derivation vtx (Derivation.eqSymm (T := (finiteSpec.theory vtx)) x y) ⊆ proper.declarations := by
  unfold Derivation.eqSymm
  exact ns_cut_supported vtx _ _
    (ns_andIntro_supported vtx _ _ (ns_refl_supported vtx _ (b_left_formula_eq x y))
      (ns_cut_supported vtx _ _ (ns_truth_supported vtx _ (b_left_formula_eq x y))
        (ns_left_eqRefl_supported vtx x)))
    (ns_left_eqSubst_supported vtx _ x y (b_left_formula_eq _ _))

/-- Equality-tuple symmetry uses the original conjoinIntro, conjoinAt and eqSymm trees. -/
private theorem ns_left_equalArgumentsSymm_supported {Γ Λ : List RP.signature.SortType}
    (left right : Renaming Λ Γ) :
    ns_derivation vtx
      (Derivation.equalArgumentsSymm (T := (finiteSpec.theory vtx)) left right) ⊆ proper.declarations := by
  unfold Derivation.equalArgumentsSymm
  exact ns_conjoinIntro_supported vtx
    (b_left_formula_equalArguments Λ left right) Λ _ _
    (fun i => ns_cut_supported vtx _ _
      (ns_left_conjoinAt_supported vtx _ (fun j => b_left_formula_eq (left j) (right j)) i)
      (ns_left_eqSymm_supported vtx (left i) (right i)))

/-- The original renameAlongEqual writer retains the supplied original body.
Only its owning endpoint equalities are consumed; its recursive tree is unchanged. -/
private theorem ns_left_renameAlongEqual_supported :
    {Γ : List RP.signature.SortType} → {Λ Δ : List RP.signature.SortType} →
    (body : Formula RP.signature (Λ ++ Δ)) →
    (left right : Renaming Λ Γ) → (ambient : Renaming Δ Γ) →
    Declaration.formulaSupport body ⊆ proper.declarations →
    ns_derivation vtx
      (Derivation.renameAlongEqual (T := (finiteSpec.theory vtx)) body left right ambient) ⊆ proper.declarations
  | _, [], _, body, _, _, ambient, hb =>
    ns_andRight_supported vtx _ _ (a_formula_truth _) (a_formula_rename body ambient hb)
  | Γ, s :: Λ, Δ, body, left, right, ambient, hb => by
    let leftTail : Renaming Λ Γ := fun i => left (.there i)
    let rightTail : Renaming Λ Γ := fun i => right (.there i)
    let openBody := body.rename (Renaming.lift (Renaming.append leftTail ambient))
    let middle := body.rename (Renaming.cons (right .here) (Renaming.append leftTail ambient))
    have headInput :
        (Formula.atom (.eq (left .here) (right .here))).conj
          (openBody.rename (Renaming.openHead (left .here))) =
        (Formula.atom (.eq (left .here) (right .here))).conj
          (body.rename (Renaming.append left ambient)) := by
      simp only [openBody, Formula.rename_comp, Renaming.openHead_comp_lift, Renaming.append]
      rfl
    have headOutput : openBody.rename (Renaming.openHead (right .here)) = middle := by
      simp only [openBody, middle, Formula.rename_comp, Renaming.openHead_comp_lift]
    have headSupport := ns_left_eqSubst_supported vtx openBody (left .here) (right .here)
      (a_formula_rename body _ hb)
    have tailSupport := ns_left_renameAlongEqual_supported
      (body.rename (Renaming.moveHead (Γ := Δ) Λ))
      leftTail rightTail (Renaming.cons (right .here) ambient)
      (a_formula_rename body _ hb)
    have tailInput :
        (Formula.equalArguments Λ leftTail rightTail).conj
          ((body.rename (Renaming.moveHead (Γ := Δ) Λ)).rename
            (Renaming.append leftTail (Renaming.cons (right .here) ambient))) =
        (Formula.equalArguments Λ leftTail rightTail).conj middle := by
      simp only [middle, Formula.rename_comp, Renaming.append_moveHead]
    have tailOutput :
        (body.rename (Renaming.moveHead (Γ := Δ) Λ)).rename
          (Renaming.append rightTail (Renaming.cons (right .here) ambient)) =
        body.rename (Renaming.append right ambient) := by
      simp only [Formula.rename_comp, Renaming.append_moveHead, Renaming.append, rightTail]
    unfold Derivation.renameAlongEqual
    apply ns_cut_supported vtx
    · apply ns_andIntro_supported vtx
      · exact ns_cut_supported vtx _ _
          (ns_andLeft_supported vtx _ _
            (b_left_formula_equalArguments (s :: Λ) left right)
            (a_formula_rename body _ hb))
          (ns_andRight_supported vtx _ _
            (b_left_formula_eq (left .here) (right .here))
            (b_left_formula_equalArguments Λ leftTail rightTail))
      · apply ns_cut_supported vtx
        · apply ns_andIntro_supported vtx
          · exact ns_cut_supported vtx _ _
              (ns_andLeft_supported vtx _ _
                (b_left_formula_equalArguments (s :: Λ) left right)
                (a_formula_rename body _ hb))
              (ns_andLeft_supported vtx _ _
                (b_left_formula_eq (left .here) (right .here))
                (b_left_formula_equalArguments Λ leftTail rightTail))
          · exact ns_andRight_supported vtx _ _
              (b_left_formula_equalArguments (s :: Λ) left right)
              (a_formula_rename body _ hb)
        · simpa only [id_eq, ns_derivation_mp vtx headInput headOutput,
            ns_derivation_mpr vtx headInput.symm headOutput.symm] using headSupport
    · simpa only [id_eq, ns_derivation_mp vtx tailInput tailOutput,
        ns_derivation_mpr vtx tailInput.symm tailOutput.symm] using tailSupport

/-- Each projection of the exact original primitiveGraph writer retains its
one original operation and the independently retained sorts. -/
private theorem ns_left_primitiveGraph_supported {Γ : List RP.signature.SortType}
    (op : Operation RP.signature) (inputs : Renaming op.arity.inputs Γ)
    (y : Var Γ op.arity.output) (kept : Declaration.ofOperation op ∈ proper.declarations) :
    ns_derivation vtx (Derivation.primitiveGraph (T := (finiteSpec.theory vtx)) op inputs y).1 ⊆ proper.declarations ∧
    ns_derivation vtx (Derivation.primitiveGraph (T := (finiteSpec.theory vtx)) op inputs y).2 ⊆ proper.declarations := by
  let Λ := op.arity.inputs
  let left : Renaming Λ (Λ ++ Γ) := Var.inLeft Γ
  let right : Renaming Λ (Λ ++ Γ) := fun i => (inputs i).shift Λ
  let lift : Renaming Γ (Λ ++ Γ) := Var.shift Λ
  let graphAtom : Formula RP.signature Γ := .atom (.graph op inputs y)
  let atomOnWitnesses : Formula RP.signature (Λ ++ Γ) := .atom (.graph op left (lift y))
  let body := (Formula.equalArguments Λ right left).conj atomOnWitnesses
  have hg : Declaration.formulaSupport (P := RP) graphAtom ⊆ proper.declarations :=
    b_left_formula_graph op inputs y kept
  have ha : Declaration.formulaSupport (P := RP) atomOnWitnesses ⊆ proper.declarations :=
    b_left_formula_graph op left (lift y) kept
  have hb : Declaration.formulaSupport (P := RP) body ⊆ proper.declarations :=
    a_formula_conj _ _ (b_left_formula_equalArguments Λ right left) ha
  have atomAfterChange : atomOnWitnesses.rename (Renaming.append right lift) =
      graphAtom.rename lift := by
    simp only [atomOnWitnesses, graphAtom, Formula.rename_atom, Atomic.rename_graph, left, right,
      Renaming.append_inLeft, lift, Renaming.append_shift]
  have changedInput :
      (Formula.equalArguments Λ left right).conj
        (atomOnWitnesses.rename (Renaming.append left lift)) =
      (Formula.equalArguments Λ left right).conj atomOnWitnesses := by
    simp only [left, lift, Renaming.append_blocks, Formula.rename_id]
  have changedSupport := ns_left_renameAlongEqual_supported vtx atomOnWitnesses left right lift ha
  -- These local names read the original literal trees, including both original
  -- endpoint transports; the final `original` equality fixes their provenance.
  let rawChange := Derivation.renameAlongEqual (T := (finiteSpec.theory vtx)) (Γ := Λ ++ Γ)
    atomOnWitnesses left right lift
  let d : Derivation (finiteSpec.theory vtx)
      ((Formula.equalArguments Λ left right).conj
        (atomOnWitnesses.rename (Renaming.append left lift))) (graphAtom.rename lift) :=
    Eq.mp (congrArg
      (Derivation (finiteSpec.theory vtx) ((Formula.equalArguments Λ left right).conj
        (atomOnWitnesses.rename (Renaming.append left lift)))) atomAfterChange) rawChange
  have dSupport : ns_derivation vtx d ⊆ proper.declarations := by
    simpa only [id_eq, d, rawChange, ns_derivation_mp vtx rfl atomAfterChange] using changedSupport
  let d' : Derivation (finiteSpec.theory vtx) ((Formula.equalArguments Λ left right).conj atomOnWitnesses)
      (graphAtom.rename lift) := by
    simpa only [left, lift, Renaming.append_blocks, Formula.rename_id] using d
  have d'Support : ns_derivation vtx d' ⊆ proper.declarations := by
    simpa only [id_eq, d', ns_derivation_mp vtx changedInput rfl,
      ns_derivation_mpr vtx changedInput.symm rfl] using dSupport
  let toAtom : Derivation (finiteSpec.theory vtx) body (graphAtom.rename lift) :=
    .cut (Derivation.andMono (T := (finiteSpec.theory vtx))
      (Derivation.equalArgumentsSymm (T := (finiteSpec.theory vtx)) (Γ := Λ ++ Γ) (Λ := Λ) right left)
      (Derivation.refl (T := (finiteSpec.theory vtx)) atomOnWitnesses)) d'
  have toAtomSupport : ns_derivation vtx toAtom ⊆ proper.declarations :=
    ns_cut_supported vtx _ _ (ns_andMono_supported vtx _ _
      (ns_left_equalArgumentsSymm_supported vtx right left) (ns_refl_supported vtx _ ha)) d'Support
  have filledOld {t : RP.signature.SortType} (i : Var Γ t) :
      Renaming.append inputs (fun j => j) (i.shift Λ) = i :=
    Renaming.append_id_shift inputs i
  have filled : body.rename (Renaming.append inputs (fun i => i)) =
      (Formula.equalArguments Λ inputs inputs).conj graphAtom := by
    simp only [body, Formula.rename_conj, Formula.rename_atom, Formula.equalArguments,
      Formula.rename_conjoin, Atomic.rename_eq, Atomic.rename_graph, atomOnWitnesses, graphAtom, right, left, lift,
      filledOld, Renaming.append_inLeft]
  have introSupport := ns_left_existsManyIntro_supported vtx Λ inputs body hb
  let rawIntro := Derivation.existsManyIntro (T := (finiteSpec.theory vtx)) inputs body
  let introBlock : Derivation (finiteSpec.theory vtx)
      ((Formula.equalArguments Λ inputs inputs).conj graphAtom) (Formula.existsMany Λ body) :=
    Eq.mp (congrArg (fun input : Formula RP.signature Γ =>
      Derivation (finiteSpec.theory vtx) input (Formula.existsMany Λ body)) filled) rawIntro
  have introBlockSupport : ns_derivation vtx introBlock ⊆ proper.declarations := by
    simpa only [id_eq, introBlock, rawIntro, ns_derivation_mp vtx filled rfl] using introSupport
  let reflexiveTuple : Derivation (finiteSpec.theory vtx) graphAtom (Formula.equalArguments Λ inputs inputs) :=
    Derivation.conjoinIntro (T := (finiteSpec.theory vtx))
      (fun i => Formula.atom (.eq (inputs i) (inputs i)))
      (fun i => Derivation.cut (T := (finiteSpec.theory vtx)) (Derivation.truth (T := (finiteSpec.theory vtx)) graphAtom)
        (Derivation.eqRefl (T := (finiteSpec.theory vtx)) (inputs i)))
  have reflexiveSupport : ns_derivation vtx reflexiveTuple ⊆ proper.declarations :=
    ns_conjoinIntro_supported vtx hg Λ _ _
      (fun i => ns_cut_supported vtx _ _ (ns_truth_supported vtx graphAtom hg) (ns_left_eqRefl_supported vtx (inputs i)))
  have forwardSupport := ns_left_existsManyElim_supported vtx Λ toAtom toAtomSupport
  have backwardSupport := ns_cut_supported vtx _ introBlock
    (ns_andIntro_supported vtx _ _ reflexiveSupport (ns_refl_supported vtx graphAtom hg))
    introBlockSupport
  have graphSame :
      (Term.app op (fun i => Term.var (inputs i))).graphAt (fun i => i) y =
      Formula.existsMany Λ body := Term.graphAt_app_vars op inputs y
  have original : Derivation.primitiveGraph (T := (finiteSpec.theory vtx)) op inputs y =
      Eq.mpr (congrArg
        (fun p => Derivation (finiteSpec.theory vtx) p graphAtom × Derivation (finiteSpec.theory vtx) graphAtom p) graphSame)
        ⟨Derivation.existsManyElim toAtom, .cut (.andIntro reflexiveTuple (.refl _)) introBlock⟩ := by
    rfl
  rw [original]
  exact ns_left_pair_mpr_supported vtx graphSame rfl _ _ ⟨forwardSupport, backwardSupport⟩

/-- The exact identityGraph is the original primitiveGraph at its original positions. -/
private theorem ns_left_identityGraph_supported (op : Operation RP.signature)
    (kept : Declaration.ofOperation op ∈ proper.declarations) :
    ns_derivation vtx (Translation.identityGraph (finiteSpec.theory vtx) op).1 ⊆ proper.declarations ∧
    ns_derivation vtx (Translation.identityGraph (finiteSpec.theory vtx) op).2 ⊆ proper.declarations :=
  ns_left_primitiveGraph_supported vtx op (fun i => .there (i.mapSorts id)) .here kept

/-- The original atomic identity comparison uses the same renamed identityGraph trees. -/
private theorem ns_left_identityAtomic_supported {Γ : List RP.signature.SortType}
    (a : Atomic RP.signature Γ)
    (ha : Declaration.formulaSupport (P := RP) (Formula.atom a) ⊆ proper.declarations) :
    ns_derivation vtx (Translation.identityAtomic (finiteSpec.theory vtx) a).1 ⊆ proper.declarations ∧
    ns_derivation vtx (Translation.identityAtomic (finiteSpec.theory vtx) a).2 ⊆ proper.declarations := by
  cases a with
  | eq x y =>
    exact ⟨ns_refl_supported vtx _ (b_left_formula_eq _ _), ns_refl_supported vtx _ (b_left_formula_eq _ _)⟩
  | rel r xs => nomatch r
  | domain p xs => nomatch p
  | graph op inputs y =>
    have kept : Declaration.ofOperation op ∈ proper.declarations :=
      (a_formula_symbols _ ha) (Set.mem_singleton _)
    let rho : Renaming (op.arity.output :: op.arity.inputs.map id) (Γ.map id) :=
      Renaming.cons (y.mapSorts id) (inputs.mapSorts id)
    have hs := ns_left_identityGraph_supported vtx op kept
    have forward := ns_rename_supported vtx rho (Translation.identityGraph (finiteSpec.theory vtx) op).1 hs.1
    have backward := ns_rename_supported vtx rho (Translation.identityGraph (finiteSpec.theory vtx) op).2 hs.2
    have inputSame : ((Translation.identity RP.signature).operation op).graph.rename rho =
        (Translation.identity RP.signature).atomic (.graph op inputs y) := rfl
    have outputSame :
        (Formula.atom (.graph op (fun i => .there (i.mapSorts id)) .here)).rename rho =
        (Formula.atom (.graph op inputs y)).rename (fun i => i.mapSorts id) := by
      simp only [rho, Formula.rename_atom, Atomic.rename_graph, Renaming.cons_here,
        Renaming.cons_there, Renaming.mapSorts_apply]
    constructor
    · simpa only [id_eq, Translation.identityAtomic, ns_derivation_mp vtx inputSame outputSame,
        ns_derivation_mpr vtx inputSame.symm outputSame.symm] using forward
    · simpa only [id_eq, Translation.identityAtomic, ns_derivation_mp vtx outputSame inputSame,
        ns_derivation_mpr vtx outputSame.symm inputSame.symm] using backward

/-- An original disjunction injection keeps precisely its two written formulas. -/
private theorem ns_left_orLeft_supported {Γ : List RP.signature.SortType}
    (p q : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations)
    (hq : Declaration.formulaSupport q ⊆ proper.declarations) :
    ns_derivation vtx (Derivation.orLeft (T := (finiteSpec.theory vtx)) p q) ⊆ proper.declarations := by
  change ((Declaration.sorts Γ ∪ Declaration.formula p) ∪
    (Declaration.formula p ∪ Declaration.formula q)) ∪ ∅ ⊆ _
  exact Set.union_subset (Set.union_subset hp
    (Set.union_subset (a_formula_symbols p hp) (a_formula_symbols q hq))) (Set.empty_subset _)

/-- The other original disjunction injection keeps its same written formulas. -/
private theorem ns_left_orRight_supported {Γ : List RP.signature.SortType}
    (p q : Formula RP.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ proper.declarations)
    (hq : Declaration.formulaSupport q ⊆ proper.declarations) :
    ns_derivation vtx (Derivation.orRight (T := (finiteSpec.theory vtx)) p q) ⊆ proper.declarations := by
  change ((Declaration.sorts Γ ∪ Declaration.formula q) ∪
    (Declaration.formula p ∪ Declaration.formula q)) ∪ ∅ ⊆ _
  exact Set.union_subset (Set.union_subset hq
    (Set.union_subset (a_formula_symbols p hp) (a_formula_symbols q hq))) (Set.empty_subset _)

/-- The original disjunction elimination uses both stored branch trees. -/
private theorem ns_left_orElim_supported {Γ : List RP.signature.SortType}
    {c p q r : Formula RP.signature Γ}
    (d : Derivation (finiteSpec.theory vtx) (c.conj p) r) (e : Derivation (finiteSpec.theory vtx) (c.conj q) r)
    (hd : ns_derivation vtx d ⊆ proper.declarations)
    (he : ns_derivation vtx e ⊆ proper.declarations) :
    ns_derivation vtx (Derivation.orElim d e) ⊆ proper.declarations := by
  have dIn := a_formula_symbols _ (ns_input_supported vtx d hd)
  have eIn := a_formula_symbols _ (ns_input_supported vtx e he)
  change (((Declaration.sorts Γ ∪
      (Declaration.formula c ∪ (Declaration.formula p ∪ Declaration.formula q))) ∪ Declaration.formula r) ∪
      (ns_derivation vtx d ∪ ns_derivation vtx e)) ⊆ _
  exact Set.union_subset
    (Set.union_subset
      (Set.union_subset (a_allSorts Γ)
        (Set.union_subset (Set.subset_union_left.trans dIn)
          (Set.union_subset (Set.subset_union_right.trans dIn) (Set.subset_union_right.trans eIn))))
      (a_formula_symbols _ (ns_output_supported vtx d hd)))
    (Set.union_subset hd he)

/-- Original orMono retains the two supplied proof trees through its original cut tree. -/
private theorem ns_left_orMono_supported {Γ : List RP.signature.SortType}
    {p q r z : Formula RP.signature Γ}
    (d : Derivation (finiteSpec.theory vtx) p q) (e : Derivation (finiteSpec.theory vtx) r z)
    (hd : ns_derivation vtx d ⊆ proper.declarations)
    (he : ns_derivation vtx e ⊆ proper.declarations) :
    ns_derivation vtx (Derivation.orMono d e) ⊆ proper.declarations := by
  have hp := ns_input_supported vtx d hd
  have hr := ns_input_supported vtx e he
  have hq := ns_output_supported vtx d hd
  have hz := ns_output_supported vtx e he
  have hpr : Declaration.formulaSupport (P := RP) (p.disj r) ⊆ proper.declarations :=
    a_formulaSupport_of_symbols _ (Set.union_subset (a_formula_symbols _ hp) (a_formula_symbols _ hr))
  unfold Derivation.orMono
  exact ns_cut_supported vtx _ _
    (ns_andIntro_supported vtx _ _ (ns_truth_supported vtx _ hpr) (ns_refl_supported vtx _ hpr))
    (ns_left_orElim_supported vtx _ _
      (ns_cut_supported vtx _ _ (ns_andRight_supported vtx _ _ (a_formula_truth _) hp)
        (ns_cut_supported vtx _ _ hd (ns_left_orLeft_supported vtx q z hq hz)))
      (ns_cut_supported vtx _ _ (ns_andRight_supported vtx _ _ (a_formula_truth _) hr)
        (ns_cut_supported vtx _ _ he (ns_left_orRight_supported vtx q z hq hz))))

/-- Original identityFormula support follows the actual original formula by
structural recursion; no finished proof-support or Boolean-closure premise is supplied. -/
private theorem ns_left_identityFormula_supported :
    {Γ : List RP.signature.SortType} → (p : Formula RP.signature Γ) →
    Declaration.formulaSupport p ⊆ proper.declarations →
    ns_derivation vtx (Translation.identityFormula (finiteSpec.theory vtx) p).1 ⊆ proper.declarations ∧
    ns_derivation vtx (Translation.identityFormula (finiteSpec.theory vtx) p).2 ⊆ proper.declarations
  | _, .atom a, hp => ns_left_identityAtomic_supported vtx a hp
  | _, .truth, hp => ⟨ns_refl_supported vtx _ (a_formula_truth _), ns_refl_supported vtx _ (a_formula_truth _)⟩
  | Γ, .falsehood, _hp => by
    have h : Declaration.formulaSupport (P := RP) (Formula.falsehood : Formula RP.signature (Γ.map id)) ⊆ proper.declarations := by
      apply a_formulaSupport_of_symbols
      rw [Declaration.formula_falsehood]
      exact Set.empty_subset _
    exact ⟨ns_refl_supported vtx _ h, ns_refl_supported vtx _ h⟩
  | _, .conj p q, hpq => by
    have hp := a_formulaSupport_of_symbols p (Set.subset_union_left.trans (a_formula_symbols _ hpq))
    have hq := a_formulaSupport_of_symbols q (Set.subset_union_right.trans (a_formula_symbols _ hpq))
    have ip := ns_left_identityFormula_supported p hp
    have iq := ns_left_identityFormula_supported q hq
    exact ⟨ns_andMono_supported vtx _ _ ip.1 iq.1, ns_andMono_supported vtx _ _ ip.2 iq.2⟩
  | _, .disj p q, hpq => by
    have hp := a_formulaSupport_of_symbols p (Set.subset_union_left.trans (a_formula_symbols _ hpq))
    have hq := a_formulaSupport_of_symbols q (Set.subset_union_right.trans (a_formula_symbols _ hpq))
    have ip := ns_left_identityFormula_supported p hp
    have iq := ns_left_identityFormula_supported q hq
    exact ⟨ns_left_orMono_supported vtx _ _ ip.1 iq.1, ns_left_orMono_supported vtx _ _ ip.2 iq.2⟩
  | Γ, @Formula.ex _ _ s p, hp => by
    have hb := a_formulaSupport_of_symbols p (Set.subset_union_right.trans (a_formula_symbols _ hp))
    have ih := ns_left_identityFormula_supported p hb
    have same : (p.rename (fun i => i.mapSorts id)).ex =
        p.ex.rename (fun i => i.mapSorts id) := by
      rw [Formula.rename_ex]
      congr 1
      congr 1
      funext t i
      cases i <;> rfl
    constructor
    · simpa only [id_eq, Translation.identityFormula, ns_derivation_mp vtx rfl same,
        ns_derivation_mpr vtx rfl same.symm] using
        ns_existsMono_supported vtx (Translation.identityFormula (finiteSpec.theory vtx) p).1 ih.1
    · simpa only [id_eq, Translation.identityFormula, ns_derivation_mp vtx same rfl,
        ns_derivation_mpr vtx same.symm rfl] using
        ns_existsMono_supported vtx (Translation.identityFormula (finiteSpec.theory vtx) p).2 ih.2


/-- The original source totality leaf is preserved by retagging that actual node. -/
private theorem ns_totality_supported (f : RP.signature.Total)
    (kept : Declaration.total f ∈ proper.declarations) :
    ns_derivation vtx (Derivation.graph (T := finiteSpec.theory vtx) (.totality f)) ⊆ proper.declarations :=
  z_totality_supported f kept

/-- The original source marked-totality leaf is preserved by the canonical name map. -/
private theorem ns_quantityTotality_supported (q : RP.signature.Quantity)
    (kept : Declaration.quantity q ∈ proper.declarations) :
    ns_derivation vtx (Derivation.graph (T := finiteSpec.theory vtx) (.quantityTotality q)) ⊆ proper.declarations :=
  z_quantityTotality_supported q kept

/-- The original required leaf maps to its SAME retained original Law name and body. -/
private theorem ns_required_supported (name : RP.theory.LawName)
    (kept : Declaration.law name.val ∈ proper.declarations) :
    ns_derivation vtx (Derivation.required (T := finiteSpec.theory vtx) name.val) ⊆ proper.declarations := by
  rcases name with ⟨l,role⟩
  cases l
  change Declaration.derivation (Derivation.required (T := RP.theory) ⟨(),rfl⟩) ⊆ proper.declarations
  exact z_required_supported ⟨(),rfl⟩ kept

/-- The actual original source identity total field is supported AFTER its
canonical retagging, without a proof-value or interpretation-value equality. -/
private theorem ns_identity_total_supported (f : RP.signature.Total)
    (kept : Declaration.total f ∈ proper.declarations) :
    ns_derivation vtx ((Interpretation.identity (finiteSpec.theory vtx)).total f) ⊆ proper.declarations := by
  change ns_derivation vtx (Derivation.cut _ (Translation.identityDefined (finiteSpec.theory vtx) (.total f)).2) ⊆ _
  apply ns_cut_supported vtx
  · apply ns_rename_supported vtx
    simpa only [id_eq, GraphAxiom.toLaw_totality, ns_derivation_mp vtx rfl rfl,
      ns_derivation_mpr vtx rfl rfl] using ns_totality_supported vtx f kept
  · exact ns_existsMono_supported vtx (Translation.identityGraph (finiteSpec.theory vtx) (.total f)).2
      (ns_left_identityGraph_supported vtx (.total f) kept).2

/-- The original source identity quantity uses its original marked-totality
leaf and original identityDefined nodes after the SAME canonical retagging. -/
private theorem ns_identity_quantity_supported (q : RP.signature.Quantity)
    (kept : Declaration.quantity q ∈ proper.declarations) :
    ns_derivation vtx ((Interpretation.identity (finiteSpec.theory vtx)).quantity q) ⊆ proper.declarations := by
  change ns_derivation vtx (Derivation.cut _ (Translation.identityDefined (finiteSpec.theory vtx) (.quantity q)).2) ⊆ _
  apply ns_cut_supported vtx
  · apply ns_rename_supported vtx
    simpa only [id_eq, GraphAxiom.toLaw_quantityTotality, ns_derivation_mp vtx rfl rfl,
      ns_derivation_mpr vtx rfl rfl] using ns_quantityTotality_supported vtx q kept
  · exact ns_existsMono_supported vtx (Translation.identityGraph (finiteSpec.theory vtx) (.quantity q)).2
      (ns_left_identityGraph_supported vtx (.quantity q) kept).2

/-- Required-Law preservation reads the original source identityFormula nodes,
original renamed required leaf and actual original Law body, all after retagging. -/
private theorem ns_identity_preserves_supported (name : RP.theory.LawName)
    (kept : Declaration.law name.val ∈ proper.declarations) :
    ns_derivation vtx ((Interpretation.identity (finiteSpec.theory vtx)).preserves name.val) ⊆ proper.declarations := by
  have body := z_required_body name kept
  have hp := (Declaration.formulaSupport_input_subset_lawBody (RP.theory.law name)).trans body
  have hq := (Declaration.formulaSupport_conclusion_subset_lawBody (RP.theory.law name)).trans body
  apply ns_cut_supported vtx
  · exact (ns_left_identityFormula_supported vtx _ hp).1
  · apply ns_cut_supported vtx
    · exact ns_rename_supported vtx _ _ (ns_required_supported vtx name kept)
    · exact (ns_left_identityFormula_supported vtx _ hq).2

end

/-- The four retained original nil fields are directly supported on both
sides of this readout equality. No whole-identity value equality is asserted. -/
private theorem n_taggedNil_readouts (a : Bool) :
    treeObserves ((taggedNil a).total .mix) = treeObserves ((Interpretation.identity RP.theory).total .mix) ∧
    treeObserves ((taggedNil a).total .zero) = treeObserves ((Interpretation.identity RP.theory).total .zero) ∧
    treeObserves ((taggedNil a).quantity ()) = treeObserves ((Interpretation.identity RP.theory).quantity ()) ∧
    treeObserves ((taggedNil a).preserves ⟨(),rfl⟩) =
      treeObserves ((Interpretation.identity RP.theory).preserves ⟨(),rfl⟩) := by
  have mixKept : Declaration.total ActualModelExamples.Total.mix ∈ proper.declarations := by intro h; cases h
  have zeroKept : Declaration.total ActualModelExamples.Total.zero ∈ proper.declarations := by intro h; cases h
  have quantityKept : Declaration.quantity () ∈ proper.declarations := by intro h; cases h
  have lawKept : Declaration.law () ∈ proper.declarations := by intro h; cases h
  have mixLeft : treeObserves ((taggedNil a).total .mix) = false :=
    b_check_of_supported _ (ns_identity_total_supported a .mix mixKept)
  have zeroLeft : treeObserves ((taggedNil a).total .zero) = false :=
    b_check_of_supported _ (ns_identity_total_supported a .zero zeroKept)
  have quantityLeft : treeObserves ((taggedNil a).quantity ()) = false :=
    b_check_of_supported _ (ns_identity_quantity_supported a () quantityKept)
  have lawLeft : treeObserves ((taggedNil a).preserves ⟨(),rfl⟩) = false :=
    b_check_of_supported _ (ns_identity_preserves_supported a ⟨(),rfl⟩ lawKept)
  exact ⟨mixLeft.trans (b_check_of_supported _ (z_identity_supported.total .mix mixKept)).symm,
    zeroLeft.trans (b_check_of_supported _ (z_identity_supported.total .zero zeroKept)).symm,
    quantityLeft.trans (b_check_of_supported _ (z_identity_supported.quantity () quantityKept)).symm,
    lawLeft.trans (b_check_of_supported _ (z_identity_supported.preserves ⟨(),rfl⟩ lawKept)).symm⟩

/-- Actual canonically retagged nil fields are supported by the exact original
node readouts; no completed nil support is passed into the fixture as a premise. -/
private theorem taggedNil_supported (a : Bool) : RepresentativeSupported (taggedNil a) proper proper where
  sorts s _ := NaturalInterpretationContextExamples.sort_mem_properContext s
  operations op kept := z_identity_supported.operations op kept
  relations r := nomatch r
  domains p := nomatch p
  total f kept := by
    apply treeSupported_of_check
    cases f with
    | mix =>
      exact ((n_taggedNil_readouts a).1).trans
        (b_check_of_supported _ (z_identity_supported.total .mix kept))
    | zero =>
      exact ((n_taggedNil_readouts a).2.1).trans
        (b_check_of_supported _ (z_identity_supported.total .zero kept))
    | observe =>
      exact False.elim (kept rfl)
  quantity q kept := by
    cases q
    exact treeSupported_of_check _ (((n_taggedNil_readouts a).2.2.1).trans
      (b_check_of_supported _ (z_identity_supported.quantity () kept)))
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves name kept := by
    rcases name with ⟨l, role⟩
    cases l
    exact treeSupported_of_check _ (((n_taggedNil_readouts a).2.2.2).trans
      (b_check_of_supported _ (z_identity_supported.preserves ⟨(), rfl⟩ kept)))

/-- Each of the six actual authored support fields is discharged directly
at its original stored operation trees, before any target root is built. -/
theorem proper_closed :
    (diagramPathChoices finiteSpec pathTrees).Closed
      (fun v => properU (show finiteSpec.shape.Vertex from v)) where
  representative := by
    intro a b p
    cases p with
    | nil => exact taggedNil_supported a
    | cons p e =>
      cases e
      cases p with
      | nil => exact taggedEdge_supported
      | cons p e => cases e
  unit := by
    intro a
    refine { operation := ?_, relation := ?_, partialDomain := ?_ }
    · intro op kept
      have supported := a_refl_supported
        ((taggedNil a).translation.operation op).graph ((taggedNil_supported a).operations op kept)
      exact ⟨supported, supported⟩
    · intro r
      exact isEmptyElim (show RP.signature.Rel from r)
    · intro p
      exact isEmptyElim (show RP.signature.Partial from p)
  composition := by
    intro a b c p q
    refine { operation := ?_, relation := ?_, partialDomain := ?_ }
    · intro op kept
      cases q with
      | nil =>
        cases p with
        | nil =>
          have quiet := z_leftUnit_formula_checks (taggedNil a) (taggedNil_supported a) op kept
          have read := fundamental_operation_reader
            (I := taggedNil a) (K := (taggedNil a).comp (taggedNil a)) rfl
            (fun formula => treesSymm (leftUnitFormulaTrees (taggedNil a) formula)) op
          exact ⟨treeSupported_of_check _ (read.1.trans quiet.2),
            treeSupported_of_check _ (read.2.trans quiet.1)⟩
        | cons p e =>
          cases e
          cases p with
          | nil =>
            have quiet := z_leftUnit_formula_checks taggedEdge taggedEdge_supported op kept
            have read := fundamental_operation_reader
              (I := taggedEdge) (K := (taggedNil true).comp taggedEdge) rfl
              (fun formula => treesSymm (leftUnitFormulaTrees taggedEdge formula)) op
            exact ⟨treeSupported_of_check _ (read.1.trans quiet.2),
              treeSupported_of_check _ (read.2.trans quiet.1)⟩
          | cons p e => cases e
      | cons q e =>
        cases e
        cases q with
        | nil =>
          cases p with
          | nil =>
            have quiet := z_rightUnit_formula_checks taggedEdge taggedEdge_supported op kept
            have read := fundamental_operation_reader
              (I := taggedEdge) (K := taggedEdge.comp (taggedNil false)) rfl
              (fun formula => treesSymm (rightUnitFormulaTrees taggedEdge formula)) op
            exact ⟨treeSupported_of_check _ (read.1.trans quiet.2),
              treeSupported_of_check _ (read.2.trans quiet.1)⟩
          | cons p e => cases e
        | cons q e => cases e
    · intro r
      exact isEmptyElim (show RP.signature.Rel from r)
    · intro p
      exact isEmptyElim (show RP.signature.Partial from p)
  identificationLeft := by intro r; cases r; exact taggedEdge_supported
  identificationRight := by intro r; cases r; exact taggedEdge_supported
  identification := by
    intro r
    cases r
    refine { operation := ?_, relation := ?_, partialDomain := ?_ }
    · intro op kept
      have supported := a_refl_supported
        (taggedEdge.translation.operation op).graph (taggedEdge_supported.operations op kept)
      exact ⟨supported, supported⟩
    · intro r
      exact isEmptyElim (show RP.signature.Rel from r)
    · intro p
      exact isEmptyElim (show RP.signature.Partial from p)

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals.RichProperWholeFixture
