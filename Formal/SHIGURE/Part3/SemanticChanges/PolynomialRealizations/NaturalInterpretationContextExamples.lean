import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationDegreeExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedNaturalModels
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationContextRestriction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationCoherence
import Formal.SHIGURE.Part3.SemanticChanges.SetRepresentativeRestriction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.TotalTermDerivations
import Formal.SHIGURE.Part1.PositiveLogic

/-! # Rich polynomial translations with a retained required Law and fixed data

Proposition 7.9(4) retains the original inference trees when restricting a
translation. The existing three-sort nonlinear model provides the operations
and its independently proved Law. A proper context omits only its observation
operation, retaining the parameter and value carriers, the parameter constant,
the nonlinear state operations, and the original required Law.

## Implementation notes

The primitive presentation names exactly the existing Law. Its natural model
uses the original independent natural structure; only the required-Law name is
retyped to the presentation API. The fixed vocabulary contains both parameter
and value carriers, with its independently prescribed nullary parameter.
-/

noncomputable section

namespace SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples

open CategoryTheory ConstrainedChanges.PolynomialNaturalMaps
open DeclarationContext SemanticChanges.SetTheory

/-- The original model Law is the sole required declaration, with no duplicate or additional Law. -/
def presentation : PrimitivePresentation where
  signature := ActualModelExamples.signature
  laws := ⟨Unit, ActualModelExamples.theory.law, fun _ => .required⟩
  derived _ h := by cases h

/-- The presentation has the same empty relation vocabulary as the existing actual model. -/
instance presentationRelIsEmpty : IsEmpty presentation.theory.signature.Rel :=
  inferInstanceAs (IsEmpty Empty)

/-- The presentation has the same empty partial vocabulary as the existing actual model. -/
instance presentationPartialIsEmpty : IsEmpty presentation.theory.signature.Partial :=
  inferInstanceAs (IsEmpty Empty)

/-- The ambient presentation itself has the original empty relation family. -/
instance presentationSignatureRelIsEmpty : IsEmpty presentation.signature.Rel :=
  inferInstanceAs (IsEmpty Empty)

/-- The ambient presentation itself has the original empty partial family. -/
instance presentationSignaturePartialIsEmpty : IsEmpty presentation.signature.Partial :=
  inferInstanceAs (IsEmpty Empty)

/-- Reuse every existing independent natural operation and its original all-algebra Law proof. -/
def model : NaturalModel ℤ presentation.theory (fun _ => 1) :=
  ⟨ActualModelExamples.model.val, fun S _ _ name => ActualModelExamples.model.property S name.val⟩

/-- Presentation retyping leaves the entire original independent natural structure unchanged. -/
theorem model_val : model.val = ActualModelExamples.model.val := rfl

/-- The original required Law uses mix, zero and quantity, with no observation occurrence. -/
private theorem observe_not_lawBody :
    Declaration.total ActualModelExamples.Total.observe ∉
      Declaration.lawBody (P := presentation) (presentation.laws.statement ()) := by
  simp [presentation, ActualModelExamples.theory, Law.equality, Declaration.lawBody,
    Declaration.sorts, Declaration.formula, Declaration.atomic, Declaration.ofOperation,
    Formula.termEq, Term.graph, Term.graphAt, Formula.existsMany, Formula.conjoin,
    ActualModelExamples.quantityTerm, ActualModelExamples.mixAtZero, ActualModelExamples.zeroTerm,
    Term.argsCons, Term.argsNil, ActualModelExamples.signature, Operation.arity]

/-- This proper context omits only the unused observation primitive and retains the actual required Law. -/
def properContext : DeclarationContext presentation where
  declarations := {d | d ≠ .total .observe}
  closed := by
    intro a kept d used same
    subst d
    cases a with
    | sort s => exact (Set.notMem_empty _ used).elim
    | total f =>
      rcases used with ⟨s, _, impossible⟩
      cases impossible
    | quantity q =>
      rcases used with ⟨s, _, impossible⟩
      cases impossible
    | relation r => nomatch r
    | partialOp p => nomatch p
    | law name =>
      cases name
      have dependencies := Declaration.nonderived_dependencies_of_no_coefficient
        (P := presentation) () (by intro impossible; cases impossible) (by rfl)
      rw [dependencies] at used
      exact observe_not_lawBody used

/-- Every original sort, including the fixed value carrier, remains in the proper context. -/
theorem sort_mem_properContext (s : ActualModelExamples.SortName) :
    Declaration.sort s ∈ properContext.declarations := by
  intro impossible
  cases impossible

/-- The original nontrivial required Law remains selected. -/
theorem law_mem_properContext : Declaration.law () ∈ properContext.declarations := by
  intro impossible
  cases impossible

/-- The omitted observation proves that the selected context is strictly smaller than the full context. -/
theorem properContext_ne_full : properContext ≠ full presentation := by
  intro same
  have kept : Declaration.total ActualModelExamples.Total.observe ∈
      properContext.declarations := by
    rw [same]
    exact Set.mem_univ _
  exact kept rfl

/-- The actual proper context includes into the full primitive presentation. -/
theorem properContext_le_full : properContext ≤ full presentation :=
  fun _ _ => Set.mem_univ _

/-- Local proof data retain the actual derivation and a proof of its original declaration support.
Implementation notes: this is the existing declaration-support condition on a concrete tree;
the closed example constructs both components and supplies no external support certificate. -/
private abbrev Supported {Γ : List presentation.signature.SortType}
    (p q : Formula presentation.signature Γ) :=
  {d : Derivation presentation.theory p q // Declaration.derivation (P := presentation) d ⊆
    properContext.declarations}

/-- Every free-variable context of the example uses one of its three retained carrier sorts. -/
private theorem sorts_supported (Γ : List presentation.signature.SortType) :
    Declaration.sorts (P := presentation) Γ ⊆ properContext.declarations := by
  rintro _ ⟨s, _, rfl⟩
  exact sort_mem_properContext s

/-- Transport the endpoint and its actual-tree support together along the original formula equality. -/
private def supportedTransportRight {Γ : List presentation.signature.SortType}
    {p q q' : Formula presentation.signature Γ} (same : q = q') (d : Supported p q) :
    Supported p q' := by
  cases same
  exact d

/-- Transport an antecedent and the actual-tree support together. -/
private def supportedTransportLeft {Γ : List presentation.signature.SortType}
    {p p' q : Formula presentation.signature Γ} (same : p = p') (d : Supported p q) :
    Supported p' q := by
  cases same
  exact d

/-- Cut combines the two constructed original trees and their actual reference sets. -/
private def supportedCut {Γ : List presentation.signature.SortType}
    {p q r : Formula presentation.signature Γ} (a : Supported p q) (b : Supported q r) :
    Supported p r :=
  ⟨.cut a.val b.val, (Declaration.derivation_cut_subset (P := presentation) a.val b.val).trans
    (Set.union_subset a.property b.property)⟩

/-- Conjunction introduction combines the existing supported proof data. -/
private def supportedAndIntro {Γ : List presentation.signature.SortType}
    {p q r : Formula presentation.signature Γ} (a : Supported r p) (b : Supported r q) :
    Supported r (p.conj q) :=
  ⟨.andIntro a.val b.val, (Declaration.derivation_andIntro_subset (P := presentation) a.val b.val).trans
    (Set.union_subset a.property b.property)⟩

/-- Reindex a constructed original tree without introducing any unretained carrier sort. -/
private def supportedRename {Γ Δ : List presentation.signature.SortType}
    {p q : Formula presentation.signature Γ} (ρ : Renaming Γ Δ) (a : Supported p q) :
    Supported (p.rename (@ρ)) (q.rename (@ρ)) :=
  ⟨Derivation.rename (T := presentation.theory) (@ρ) a.val,
    (Declaration.derivation_rename_subset (P := presentation) (@ρ) a.val).trans
    (Set.union_subset (sorts_supported Δ) a.property)⟩

/-- The actual support of a constructed tree retains its antecedent. -/
private theorem supported_input {Γ : List presentation.signature.SortType}
    {p q : Formula presentation.signature Γ} (a : Supported p q) :
    Declaration.formulaSupport p ⊆ properContext.declarations :=
  (Declaration.formulaSupport_input_subset_lawBody (P := presentation)
    (⟨Γ, p, q⟩ : Law presentation.signature)).trans
      ((Declaration.lawBody_subset_derivationOf (P := presentation) Subtype.val a.val).trans a.property)

/-- The actual support of a constructed tree retains its conclusion. -/
private theorem supported_output {Γ : List presentation.signature.SortType}
    {p q : Formula presentation.signature Γ} (a : Supported p q) :
    Declaration.formulaSupport q ⊆ properContext.declarations :=
  (Declaration.formulaSupport_conclusion_subset_derivation (P := presentation) a.val).trans a.property

/-- Reindexing a retained formula changes only its retained free carrier sorts. -/
private theorem formulaRename_supported {Γ Δ : List presentation.signature.SortType}
    {p : Formula presentation.signature Γ} (ρ : Renaming Γ Δ)
    (hp : Declaration.formulaSupport p ⊆ properContext.declarations) :
    Declaration.formulaSupport (p.rename ρ) ⊆ properContext.declarations := by
  change Declaration.sorts Δ ∪ Declaration.formula (p.rename ρ) ⊆ _
  rw [Declaration.formula_rename]
  exact Set.union_subset (sorts_supported Δ) (Set.subset_union_right.trans hp)

/-- A retained native operation graph mentions its own declaration and the free carrier sorts. -/
private theorem nativeGraph_supported {Γ : List presentation.signature.SortType}
    (op : Operation presentation.signature) (inputs : Renaming op.arity.inputs Γ)
    (y : Var Γ op.arity.output) (kept : Declaration.ofOperation op ∈ properContext.declarations) :
    Declaration.formulaSupport (P := presentation) (.atom (.graph op inputs y)) ⊆
      properContext.declarations := by
  change Declaration.sorts Γ ∪ {Declaration.ofOperation op} ⊆ _
  exact Set.union_subset (sorts_supported Γ) (Set.singleton_subset_iff.mpr kept)

/-- Reflexivity retains exactly the actual formula being used. -/
private def supportedRefl {Γ : List presentation.signature.SortType}
    (p : Formula presentation.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ properContext.declarations) : Supported p p :=
  ⟨(show Derivation presentation.theory p p from
      Derivation.refl (T := presentation.theory) (Γ := Γ) p), by
    change ((Declaration.sorts Γ ∪ Declaration.formula p) ∪ Declaration.formula p) ∪ ∅ ⊆ _
    simpa only [Set.union_empty, Set.union_assoc, Set.union_self] using hp⟩

/-- The truth rule retains its actual antecedent and no additional primitive. -/
private def supportedTruth {Γ : List presentation.signature.SortType}
    (p : Formula presentation.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ properContext.declarations) : Supported p .truth :=
  ⟨(show Derivation presentation.theory p .truth from
      Derivation.truth (T := presentation.theory) (Γ := Γ) p), by
    change ((Declaration.sorts Γ ∪ Declaration.formula p) ∪ ∅) ∪ ∅ ⊆ _
    simpa only [Set.union_empty] using hp⟩

/-- The equality reflexivity tree uses only retained carrier sorts. -/
private def supportedEqRefl {Γ : List presentation.signature.SortType}
    {s : presentation.signature.SortType} (x : Var Γ s) : Supported .truth (.atom (.eq x x)) :=
  ⟨(show Derivation presentation.theory .truth (.atom (.eq x x)) from
      Derivation.eqRefl (T := presentation.theory) (Γ := Γ) x), by
    change ((Declaration.sorts Γ ∪ ∅) ∪ ∅) ∪ ∅ ⊆ _
    simpa only [Set.union_empty] using sorts_supported Γ⟩

/-- Left projection retains the two actual conjuncts and their existing syntax support. -/
private def supportedAndLeft {Γ : List presentation.signature.SortType}
    (p q : Formula presentation.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ properContext.declarations)
    (hq : Declaration.formulaSupport q ⊆ properContext.declarations) : Supported (p.conj q) p :=
  ⟨(show Derivation presentation.theory (p.conj q) p from
      Derivation.andLeft (T := presentation.theory) (Γ := Γ) p q), by
    change ((Declaration.sorts Γ ∪ (Declaration.formula p ∪ Declaration.formula q)) ∪
      Declaration.formula p) ∪ ∅ ⊆ _
    simp only [Set.union_subset_iff, Set.empty_subset, and_true]
    exact ⟨⟨Set.subset_union_left.trans hp,
      ⟨Set.subset_union_right.trans hp, Set.subset_union_right.trans hq⟩⟩,
      Set.subset_union_right.trans hp⟩⟩

/-- Right projection retains the two actual conjuncts and their existing syntax support. -/
private def supportedAndRight {Γ : List presentation.signature.SortType}
    (p q : Formula presentation.signature Γ)
    (hp : Declaration.formulaSupport p ⊆ properContext.declarations)
    (hq : Declaration.formulaSupport q ⊆ properContext.declarations) : Supported (p.conj q) q :=
  ⟨(show Derivation presentation.theory (p.conj q) q from
      Derivation.andRight (T := presentation.theory) (Γ := Γ) p q), by
    change ((Declaration.sorts Γ ∪ (Declaration.formula p ∪ Declaration.formula q)) ∪
      Declaration.formula q) ∪ ∅ ⊆ _
    simp only [Set.union_subset_iff, Set.empty_subset, and_true]
    exact ⟨⟨Set.subset_union_left.trans hp,
      ⟨Set.subset_union_right.trans hp, Set.subset_union_right.trans hq⟩⟩,
      Set.subset_union_right.trans hq⟩⟩

/-- Existential elimination retains the actual child's reference set. -/
private def supportedExistsElim {Γ : List presentation.signature.SortType}
    {s : presentation.signature.SortType} {body : Formula presentation.signature (s :: Γ)}
    {guard goal : Formula presentation.signature Γ}
    (a : Supported ((guard.rename (fun i => Var.there i)).conj body)
      (goal.rename (fun i => Var.there i))) : Supported (guard.conj body.ex) goal :=
  ⟨.existsElim a.val, (Declaration.derivation_existsElim_subset (P := presentation) a.val).trans a.property⟩

/-- Plain existential elimination keeps the actual child's original declarations. -/
private def supportedExistsElimPlain {Γ : List presentation.signature.SortType}
    {s : presentation.signature.SortType} {body : Formula presentation.signature (s :: Γ)}
    {goal : Formula presentation.signature Γ}
    (a : Supported body (goal.rename (fun i => Var.there i))) : Supported body.ex goal :=
  ⟨Derivation.existsElimPlain (T := presentation.theory) a.val,
    (Declaration.derivation_existsElimPlain_subset (P := presentation) a.val).trans a.property⟩

/-- The actual native graph-output rule is supported whenever that primitive is retained. -/
private def nativeOutputSupported (op : Operation presentation.signature)
    (kept : Declaration.ofOperation op ∈ properContext.declarations) : Supported .truth
      (.ex (.atom (.graph op (fun i => Var.there i) .here))) := by
  cases op with
  | total f =>
    refine ⟨Derivation.graph (T := presentation.theory) (.totality f), ?_⟩
    change ((Declaration.sorts (presentation.signature.totalArity f).inputs ∪ ∅) ∪
      ({Declaration.sort (presentation.signature.totalArity f).output} ∪ {Declaration.total f})) ∪ ∅ ⊆ _
    simpa only [Set.union_empty, Set.union_subset_iff, Set.singleton_subset_iff] using
      (show Declaration.sorts (presentation.signature.totalArity f).inputs ⊆ properContext.declarations ∧
        (Declaration.sort (presentation.signature.totalArity f).output ∈ properContext.declarations ∧
          Declaration.total f ∈ properContext.declarations) from
        ⟨sorts_supported _, sort_mem_properContext _, kept⟩)
  | quantity q =>
    refine ⟨Derivation.graph (T := presentation.theory) (.quantityTotality q), ?_⟩
    change ((Declaration.sorts (presentation.signature.quantityArity q).inputs ∪ ∅) ∪
      ({Declaration.sort (presentation.signature.quantityArity q).output} ∪ {Declaration.quantity q})) ∪ ∅ ⊆ _
    simpa only [Set.union_empty, Set.union_subset_iff, Set.singleton_subset_iff] using
      (show Declaration.sorts (presentation.signature.quantityArity q).inputs ⊆ properContext.declarations ∧
        (Declaration.sort (presentation.signature.quantityArity q).output ∈ properContext.declarations ∧
          Declaration.quantity q ∈ properContext.declarations) from
        ⟨sorts_supported _, sort_mem_properContext _, kept⟩)
  | partialOp p => nomatch p

/-- A native application and its actual supported argument-value trees construct a supported application tree. -/
private def supportedApplicationGraph {Γ Δ : List presentation.signature.SortType}
    (op : Operation presentation.signature)
    (args : ∀ {s}, Var op.arity.inputs s → Term presentation.signature Γ s)
    (ambient : Renaming Γ Δ) (values : Renaming op.arity.inputs Δ)
    (guard : Formula presentation.signature Δ)
    (hg : Declaration.formulaSupport guard ⊆ properContext.declarations)
    (atValue : ∀ {s} (i : Var op.arity.inputs s), Supported guard
      ((args i).graphAt ambient (values i)))
    (y : Var Δ op.arity.output) (kept : Declaration.ofOperation op ∈ properContext.declarations) :
    Supported (guard.conj (.atom (.graph op values y))) ((Term.app op args).graphAt ambient y) := by
  let trees : ∀ {s} (i : Var op.arity.inputs s), Derivation presentation.theory guard
      ((args i).graphAt ambient (values i)) := fun i => (atValue i).val
  exact ⟨Derivation.applicationGraphOfValues (T := presentation.theory)
    op args ambient values guard trees y,
    Derivation.applicationGraphOfValues_supported properContext
      op args ambient values guard trees y hg kept (fun i => (atValue i).property)⟩

/-- Graph-to-definedness is constructed with support on its actual instantiated graph. -/
private def supportedGraphAtDefined {Γ Δ : List presentation.signature.SortType}
    {s : presentation.signature.SortType} (t : Term presentation.signature Γ s)
    (ambient : Renaming Γ Δ) (y : Var Δ s)
    (hg : Declaration.formulaSupport (t.graphAt ambient y) ⊆ properContext.declarations) :
    Supported (t.graphAt ambient y) (t.defined.rename ambient) :=
  ⟨Derivation.graphAtDefined (T := presentation.theory) t ambient y,
    Derivation.graphAtDefined_supported properContext t ambient y hg⟩

/-- Introduce exactly the original finite witnesses, with support generated on that same direct tree. -/
private def supportedDirectPack {Γ Δ Λ : List presentation.signature.SortType}
    (values : Renaming Λ Δ) (ambient : Renaming Γ Δ)
    (body : Formula presentation.signature (Λ ++ Γ))
    (hb : Declaration.formulaSupport (body.rename (Renaming.append values ambient)) ⊆
      properContext.declarations) :
    Supported (body.rename (Renaming.append values ambient)) ((Formula.existsMany Λ body).rename ambient) :=
  ⟨Derivation.existsManyIntroAlongDirect (T := presentation.theory) values ambient body,
    Derivation.existsManyIntroAlongDirect_supported properContext values ambient body hb⟩

/-- The original two-input mix term, before applying its nonlinear quantity. -/
def mixTerm : Term ActualModelExamples.signature [.state, .parameter] .state :=
  Term.app (sig := ActualModelExamples.signature) (.total .mix)
    (Term.argsCons (sig := ActualModelExamples.signature)
      (Γ := [ActualModelExamples.SortName.state, .parameter]) (.var .here)
      (Term.argsCons (.var (.there .here)) Term.argsNil))

/-- Applying the quantity after the original mix retains its parameter input and typed positions. -/
def mixThenQuantity : Term ActualModelExamples.signature [.state, .parameter] .state :=
  Term.app (sig := ActualModelExamples.signature) (.quantity ())
    (Term.argsCons (sig := ActualModelExamples.signature)
      (Γ := [ActualModelExamples.SortName.state, .parameter]) mixTerm Term.argsNil)

/-- The observation replacement contains the same original twice-quantity term as the minimal example. -/
def observeThenTwiceQuantity : Term ActualModelExamples.signature [.state] .value :=
  Term.app (sig := ActualModelExamples.signature) (.total .observe)
    (Term.argsCons (sig := ActualModelExamples.signature)
      (Γ := [ActualModelExamples.SortName.state])
      NaturalInterpretationDegreeExamples.twiceQuantity Term.argsNil)

/-- The rich replacement changes mix and quantity while keeping the actual parameter constant. -/
def translation : Translation presentation.signature presentation.signature id where
  operation op := by
    cases op with
    | total f =>
      cases f with
      | mix => exact mixThenQuantity
      | zero => exact (Translation.identity presentation.signature).operation (.total .zero)
      | observe => exact observeThenTwiceQuantity
    | quantity q => exact NaturalInterpretationDegreeExamples.twiceQuantity
    | partialOp p => nomatch p
  relation r := nomatch r
  partialDomain p := nomatch p

/-- The retained quantity uses the original nested term from the kernel-checked minimal example. -/
theorem translation_quantity : translation.operation (.quantity ()) =
    NaturalInterpretationDegreeExamples.twiceQuantity := rfl

/-- The parameter constant's original named replacement is preserved literally. -/
theorem translation_zero : translation.operation (.total .zero) =
    (Translation.identity presentation.signature).operation (.total .zero) := rfl

/-- The right-hand side of the original required Law after applying the actual quantity once. -/
def quantityOfMixAtZero : Term ActualModelExamples.signature [.state] .state :=
  Term.app (sig := ActualModelExamples.signature) (.quantity ())
    (Term.argsCons (sig := ActualModelExamples.signature)
      (Γ := [ActualModelExamples.SortName.state]) ActualModelExamples.mixAtZero Term.argsNil)

/-- The original required Law, followed by syntactic quantity congruence, gives the rich equality. -/
def quantityCongruenceLaw : Derivation presentation.theory .truth
    (Formula.termEq NaturalInterpretationDegreeExamples.twiceQuantity quantityOfMixAtZero) := by
  apply Derivation.quantityTermEqCongr (T := presentation.theory) ()
  intro s i
  cases i with
  | here => exact Derivation.required (T := presentation.theory) ⟨(), rfl⟩
  | there i => nomatch i

/-- Select the only state input at a specified original variable position. -/
private def stateInput {Γ : List ActualModelExamples.signature.SortType}
    (x : Var Γ ActualModelExamples.SortName.state) :
    Renaming [ActualModelExamples.SortName.state] Γ
  | _, .here => x
  | _, .there i => nomatch i

/-- The native quantity graph after variable reindexing still reads the same two original positions. -/
private theorem quantityGraph_rename
    {Γ Δ : List ActualModelExamples.signature.SortType} (ρ : Renaming Γ Δ)
    (a b : Var Γ ActualModelExamples.SortName.state) :
    (Formula.atom (sig := presentation.signature) (.graph (.quantity ()) (stateInput a) b)).rename ρ =
      .atom (.graph (.quantity ()) (stateInput (ρ a)) (ρ b)) := by
  have same :
      (fun {s} (i : Var [ActualModelExamples.SortName.state] s) => ρ (stateInput a i)) =
      @stateInput Δ (ρ a) := by
    funext s i
    cases i with
    | here => rfl
    | there i => nomatch i
  exact congrArg (fun r : Renaming [ActualModelExamples.SortName.state] Δ =>
    Formula.atom (sig := presentation.signature) (.graph (.quantity ()) r (ρ b))) same

/-- The same native quantity-output tree is constructed together with its actual reference proof. -/
private def nativeQuantityOutputSupported {Γ : List presentation.signature.SortType}
    (a : Var Γ ActualModelExamples.SortName.state) : Supported .truth
      (.ex (.atom (.graph (.quantity ()) (stateInput (.there a)) .here))) := by
  have kept : Declaration.ofOperation (P := presentation) (.quantity ()) ∈
      properContext.declarations := by
    intro impossible
    cases impossible
  let positioned := supportedRename (stateInput a) (nativeOutputSupported (.quantity ()) kept)
  have inputsSame :
      (fun {s} (i : Var [ActualModelExamples.SortName.state] s) =>
        Var.there (t := ActualModelExamples.SortName.state) (stateInput a i)) =
      @stateInput (ActualModelExamples.SortName.state :: Γ) (Var.there a) := by
    funext s i
    cases i with
    | here => rfl
    | there i => nomatch i
  have formulaSame :
      (GraphAxiom.hasOutput (sig := presentation.signature) (.quantity ())).rename (stateInput a) =
        .ex (.atom (.graph (.quantity ()) (stateInput (.there a)) .here)) := by
    exact congrArg
      (fun r : Renaming [ActualModelExamples.SortName.state] (ActualModelExamples.SortName.state :: Γ) =>
        Formula.ex (Formula.atom (sig := presentation.signature) (.graph (.quantity ()) r .here))) inputsSame
  exact supportedTransportRight formulaSame positioned

/-- Translate the original finite conjunction while retaining the actual constructed subtrees. -/
private def translatedConjoinSupported {Δ : List presentation.signature.SortType}
    (Λ : List presentation.signature.SortType)
    (ps : ∀ {s}, Var Λ s → Formula presentation.signature Δ)
    (guard : Formula presentation.signature (Δ.map id))
    (hg : Declaration.formulaSupport guard ⊆ properContext.declarations)
    (atValue : ∀ {s} (i : Var Λ s), Supported guard (translation.formula (ps i))) :
    Supported guard (translation.formula (Formula.conjoin Λ ps)) := by
  induction Λ with
  | nil => exact supportedTruth guard hg
  | cons s Λ ih =>
      exact supportedAndIntro (atValue .here)
        (ih (fun i => ps (.there i)) (fun i => atValue (.there i)))

/-- Direct original graph witnesses construct the written translated application and its actual support. -/
private def translationFormulaGraphOfValuesSupported
    {Γ Δ : List presentation.signature.SortType} (op : Operation presentation.signature)
    (args : ∀ {s}, Var op.arity.inputs s → Term presentation.signature Γ s)
    (ambient : Renaming Γ Δ) (values : Renaming op.arity.inputs Δ)
    (guard : Formula presentation.signature (Δ.map id))
    (hg : Declaration.formulaSupport guard ⊆ properContext.declarations)
    (atValue : ∀ {s} (i : Var op.arity.inputs s), Supported guard
      (translation.formula ((args i).graphAt ambient (values i))))
    (y : Var Δ op.arity.output)
    (replacement : Supported guard
      ((translation.operation op).graphAt (values.mapSorts id) (y.mapSorts id))) :
    Supported guard (translation.formula ((Term.app op args).graphAt ambient y)) := by
  let Λ := op.arity.inputs
  let fill : Renaming (Λ ++ Δ) Δ := Renaming.append values (fun i => i)
  let body : Formula presentation.signature (Λ ++ Δ) :=
    (Formula.conjoin Λ fun i => (args i).graphAt
      (Renaming.comp (Var.shift Λ) ambient) (i.inLeft Δ)).conj
        (.atom (.graph op (Var.inLeft Δ) (y.shift Λ)))
  have filledAmbient :
      @Renaming.comp presentation.signature.SortType Γ (Λ ++ Δ) Δ fill
        (Renaming.comp (Var.shift Λ) ambient) = @ambient := by
    funext s i
    exact Renaming.append_id_shift values (ambient i)
  have filled : body.rename fill =
      (Formula.conjoin Λ fun i => (args i).graphAt ambient (values i)).conj
        (.atom (.graph op values y)) := by
    simp only [body, fill, Formula.rename_conj, Formula.rename_conjoin,
      Term.graphAt_rename, filledAmbient,
      Renaming.append_inLeft, Formula.rename_atom, Atomic.rename_graph]
    exact congrArg
      (fun z : Var Δ op.arity.output =>
        (Formula.conjoin Λ fun i => (args i).graphAt ambient (values i)).conj
          (.atom (.graph op values z)))
      (@Renaming.append_id_shift presentation.signature.SortType Δ Λ values op.arity.output y)
  let packFill : Renaming (Λ.map id ++ Δ.map id) (Δ.map id) :=
    Renaming.append (values.mapSorts id) (fun i => i)
  have mapSame :
      (fun {s} (i : Var ((Λ ++ Δ).map id) s) =>
        Renaming.comp packFill (Renaming.mapAppend id Λ) i) =
      (fun {s} (i : Var ((Λ ++ Δ).map id) s) => Renaming.mapSorts id fill i) := by
    apply Renaming.ext_mapSorts id
    intro s i
    have sourceSame :
        (fun {s} (i : Var (Λ ++ Δ) s) =>
          packFill (Renaming.mapAppend id Λ (i.mapSorts id))) =
        (fun {s} (i : Var (Λ ++ Δ) s) => (fill i).mapSorts id) := by
      apply Renaming.ext_append
      · intro s i
        simp only [packFill, fill, Renaming.mapAppend_inLeft,
          Renaming.append_inLeft, Renaming.mapSorts_apply]
      · intro s i
        simp only [packFill, fill, Renaming.mapAppend_shift]
        exact (@Renaming.append_id_shift presentation.signature.SortType (Δ.map id) (Λ.map id)
          (Renaming.mapSorts id values) s (i.mapSorts id)).trans
          (congrArg (fun z : Var Δ s => z.mapSorts id)
            (@Renaming.append_id_shift presentation.signature.SortType Δ Λ values s i)).symm
    have point := congrArg (fun r : Renaming (Λ ++ Δ) (Δ.map id) => @r s i) sourceSame
    simpa only [Renaming.comp_apply, Renaming.mapSorts_apply] using point
  let targetBody := (translation.formula body).rename (Renaming.mapAppend id Λ)
  have targetFilled : targetBody.rename packFill =
      (translation.formula (Formula.conjoin Λ fun i =>
        (args i).graphAt ambient (values i))).conj
          ((translation.operation op).graphAt (values.mapSorts id) (y.mapSorts id)) := by
    dsimp only [targetBody]
    rw [Formula.rename_comp, mapSame, ← translation.formula_rename, filled]
    rw [Translation.formula_conj, Translation.formula_atom, Translation.atomic_graphAt]
  let pair := supportedAndIntro
    (translatedConjoinSupported Λ (fun i => (args i).graphAt ambient (values i)) guard hg atValue)
    replacement
  let filledTree := supportedTransportRight targetFilled.symm pair
  let packed := supportedCut filledTree
    (supportedDirectPack (values.mapSorts id) (fun i => i) targetBody (supported_output filledTree))
  have shiftedSame :
      (fun {s} (i : Var Γ s) => Renaming.comp (Var.shift Λ) ambient i) =
      (fun {s} (i : Var Γ s) => (ambient i).shift Λ) := rfl
  have bodySame : body =
      (Formula.conjoin Λ fun i => (args i).graphAt
        (fun j => (ambient j).shift Λ) (i.inLeft Δ)).conj
          (.atom (.graph op (Var.inLeft Δ) (y.shift Λ))) :=
    congrArg (fun r : Renaming Γ (Λ ++ Δ) =>
      (Formula.conjoin Λ fun i => (args i).graphAt r (i.inLeft Δ)).conj
        (.atom (.graph op (Var.inLeft Δ) (y.shift Λ)))) shiftedSame
  have resultSame :
      (Formula.existsMany (Λ.map id) targetBody).rename (fun i => i) =
        translation.formula ((Term.app op args).graphAt ambient y) := by
    rw [Formula.rename_id, Term.graphAt_app, Translation.formula_existsMany]
    exact congrArg (fun b : Formula presentation.signature (Λ ++ Δ) =>
      Formula.existsMany (Λ.map id)
        ((translation.formula b).rename (Renaming.mapAppend id Λ))) bodySame
  exact supportedTransportRight resultSame packed

/-- The support of a conjunction retains its actual left subformula. -/
private theorem formulaConj_left_supported {Γ : List presentation.signature.SortType}
    {p q : Formula presentation.signature Γ}
    (h : Declaration.formulaSupport (p.conj q) ⊆ properContext.declarations) :
    Declaration.formulaSupport p ⊆ properContext.declarations :=
  Set.union_subset (sorts_supported Γ)
    (fun _ used => h (Or.inr (Or.inl used)))

/-- The support of a conjunction retains its actual right subformula. -/
private theorem formulaConj_right_supported {Γ : List presentation.signature.SortType}
    {p q : Formula presentation.signature Γ}
    (h : Declaration.formulaSupport (p.conj q) ⊆ properContext.declarations) :
    Declaration.formulaSupport q ⊆ properContext.declarations :=
  Set.union_subset (sorts_supported Γ)
    (fun _ used => h (Or.inr (Or.inr used)))

/-- Two retained formulas form a retained conjunction on the original free carriers. -/
private theorem formulaConj_supported {Γ : List presentation.signature.SortType}
    {p q : Formula presentation.signature Γ}
    (hp : Declaration.formulaSupport p ⊆ properContext.declarations)
    (hq : Declaration.formulaSupport q ⊆ properContext.declarations) :
    Declaration.formulaSupport (p.conj q) ⊆ properContext.declarations :=
  Set.union_subset (sorts_supported Γ)
    (Set.union_subset (Set.subset_union_right.trans hp) (Set.subset_union_right.trans hq))

/-- Project an actual finite conjunction while retaining the same supported syntax. -/
private def supportedConjoinAt {Γ : List presentation.signature.SortType}
    (Λ : List presentation.signature.SortType)
    (ps : ∀ {s}, Var Λ s → Formula presentation.signature Γ)
    (h : Declaration.formulaSupport (Formula.conjoin Λ ps) ⊆ properContext.declarations)
    {s : presentation.signature.SortType} (i : Var Λ s) :
    Supported (Formula.conjoin Λ ps) (ps i) := by
  induction Λ with
  | nil => nomatch i
  | cons t Λ ih =>
      have head := formulaConj_left_supported h
      have tail := formulaConj_right_supported h
      cases i with
      | here => exact supportedAndLeft _ _ head tail
      | there i =>
          exact supportedCut (supportedAndRight _ _ head tail)
            (ih (fun i => ps (.there i)) tail i)

/-- The original quantity graph mentions no omitted observation, at any actual variable positions. -/
private theorem originalQuantityGraph_supported {Γ : List presentation.signature.SortType}
    (x y : Var Γ ActualModelExamples.SortName.state) :
    Declaration.formulaSupport (P := presentation)
      (ActualModelExamples.quantityTerm.graphAt (stateInput x) y) ⊆ properContext.declarations := by
  intro d used same
  subst d
  simp [Declaration.formulaSupport, Declaration.sorts, Declaration.formula, Declaration.atomic,
    Declaration.ofOperation, ActualModelExamples.quantityTerm, Term.graphAt, Formula.conjoin,
    Formula.existsMany, Term.argsCons, Term.argsNil, ActualModelExamples.signature, Operation.arity] at used

/-- The original mix-at-zero graph retains its parameter constant and both actual input witnesses. -/
private theorem originalMixAtZeroGraph_supported {Γ : List presentation.signature.SortType}
    (x y : Var Γ ActualModelExamples.SortName.state) :
    Declaration.formulaSupport (P := presentation)
      (ActualModelExamples.mixAtZero.graphAt (stateInput x) y) ⊆ properContext.declarations := by
  intro d used same
  subst d
  simp [Declaration.formulaSupport, Declaration.sorts, Declaration.formula, Declaration.atomic,
    Declaration.ofOperation, ActualModelExamples.mixAtZero, ActualModelExamples.zeroTerm,
    Term.graphAt, Formula.conjoin, Formula.existsMany, Term.argsCons, Term.argsNil,
    ActualModelExamples.signature, Operation.arity] at used

/-- The finite original Law uses two state witnesses followed by its one original state input. -/
private abbrev LawWitnessContext : List presentation.signature.SortType := [.state, .state, .state]

/-- Identity retyping preserves every actual position in the finite original Law context. -/
private theorem lawWitness_mapSorts {s : presentation.signature.SortType}
    (x : Var LawWitnessContext s) : x.mapSorts id = x := by
  have same : (fun {s} (i : Var LawWitnessContext s) => i.mapSorts id) =
      (fun {s} (i : Var LawWitnessContext s) => i) :=
    Renaming.mapSorts_id_eq_castContext (Γ := LawWitnessContext)
  exact congrArg (fun r : Renaming LawWitnessContext LawWitnessContext => r x) same

/-- The original quantity witness directly constructs the written translated quantity graph with actual support. -/
private def translatedQuantityFormulaSupported
    (x a b : Var LawWitnessContext ActualModelExamples.SortName.state) :
    Supported
      ((ActualModelExamples.quantityTerm.graphAt (stateInput x) a).conj
        (.atom (.graph (.quantity ()) (stateInput a) b)))
      (translation.formula (ActualModelExamples.quantityTerm.graphAt (stateInput x) b)) := by
  let old := ActualModelExamples.quantityTerm.graphAt (stateInput x) a
  let native : Formula presentation.signature LawWitnessContext :=
    .atom (.graph (.quantity ()) (stateInput a) b)
  have kept : Declaration.ofOperation (P := presentation) (.quantity ()) ∈
      properContext.declarations := by intro impossible; cases impossible
  have ho := originalQuantityGraph_supported x a
  have hn := nativeGraph_supported (.quantity ()) (stateInput a) b kept
  let guard := old.conj native
  have hg := formulaConj_supported ho hn
  let replacement := supportedApplicationGraph (.quantity ())
    (Term.argsCons (sig := presentation.signature) (Γ := [ActualModelExamples.SortName.state])
      ActualModelExamples.quantityTerm Term.argsNil)
    (stateInput x) (stateInput a) old ho
    (fun {s} i => by cases i with
      | here => exact supportedRefl old ho
      | there i => nomatch i) b kept
  have inputSame :
      (fun {s} (i : Var [ActualModelExamples.SortName.state] s) =>
        Renaming.mapSorts id (stateInput x) i) = @stateInput LawWitnessContext x := by
    funext s i
    cases i with
    | here => exact lawWitness_mapSorts x
    | there i => nomatch i
  have graphSame :
      (translation.operation (.quantity ())).graphAt (Renaming.mapSorts id (stateInput x)) (b.mapSorts id) =
      (Term.app (sig := presentation.signature) (.quantity ())
        (Term.argsCons (sig := presentation.signature) (Γ := [ActualModelExamples.SortName.state])
          ActualModelExamples.quantityTerm Term.argsNil)).graphAt (stateInput x) b := by
    exact congrArg₂
      (fun (r : Renaming [ActualModelExamples.SortName.state] LawWitnessContext)
        (z : Var LawWitnessContext ActualModelExamples.SortName.state) =>
          (translation.operation (.quantity ())).graphAt r z)
      inputSame (lawWitness_mapSorts b)
  let replacement' := supportedTransportRight graphSame.symm replacement
  apply translationFormulaGraphOfValuesSupported (.quantity ())
    (Term.argsCons (sig := presentation.signature) (Γ := [ActualModelExamples.SortName.state])
      (.var .here) Term.argsNil)
    (stateInput x) (stateInput x) guard hg _ b replacement'
  intro s i
  cases i with
  | here =>
      have same : translation.formula
          ((Term.var (sig := presentation.signature) (.here : Var [ActualModelExamples.SortName.state]
            ActualModelExamples.SortName.state)).graphAt (stateInput x) x) =
          .atom (.eq x x) := by
        rw [Term.graphAt_var, Translation.formula_atom, Translation.atomic_eq]
        change (Formula.atom (sig := presentation.signature) (.eq (x.mapSorts id) (x.mapSorts id))) =
          .atom (.eq x x)
        simp only [lawWitness_mapSorts]
      exact supportedTransportRight same.symm
        (supportedCut (supportedTruth guard hg) (supportedEqRefl x))
  | there i => nomatch i

/-- The two actual native graph facts construct the rich mix replacement and its original support. -/
private def mixThenQuantityGraphSupported {Γ : List presentation.signature.SortType}
    (inputs : Renaming [ActualModelExamples.SortName.state, .parameter] Γ)
    (a b : Var Γ ActualModelExamples.SortName.state) :
    Supported
      ((Formula.atom (sig := presentation.signature) (.graph (.total .mix) inputs a)).conj
        (.atom (.graph (.quantity ()) (stateInput a) b)))
      (mixThenQuantity.graphAt inputs b) := by
  have km : Declaration.ofOperation (P := presentation) (.total ActualModelExamples.Total.mix) ∈
      properContext.declarations := by intro impossible; cases impossible
  have kq : Declaration.ofOperation (P := presentation) (.quantity ()) ∈
      properContext.declarations := by intro impossible; cases impossible
  let guard : Formula presentation.signature Γ := .atom (.graph (.total .mix) inputs a)
  have hg := nativeGraph_supported (.total .mix) inputs a km
  let values : ∀ {s} (i : Var [ActualModelExamples.SortName.state, .parameter] s),
      Supported guard ((Term.var i).graphAt inputs (inputs i)) :=
    fun i => supportedCut (supportedTruth guard hg) (supportedEqRefl (inputs i))
  let primitive := supportedApplicationGraph (.total .mix) (fun i => Term.var i)
    inputs inputs guard hg values a km
  let atArgument := supportedCut
    (supportedAndIntro (supportedRefl guard hg) (supportedRefl guard hg)) primitive
  exact supportedApplicationGraph (.quantity ())
    (Term.argsCons (sig := presentation.signature)
      (Γ := [ActualModelExamples.SortName.state, .parameter]) mixTerm Term.argsNil)
    inputs (stateInput a) guard hg
    (fun {s} i => by cases i with
      | here => exact atArgument
      | there i => nomatch i) b kq

/-- Identity retyping leaves all five original mix-and-Law witness positions unchanged. -/
private theorem mixWitness_mapSorts {s : presentation.signature.SortType}
    (x : Var (([ActualModelExamples.SortName.state, .parameter] : List presentation.signature.SortType) ++ LawWitnessContext) s) :
    x.mapSorts id = x := by
  have same :
      (fun {s} (i : Var (([ActualModelExamples.SortName.state, .parameter] : List presentation.signature.SortType) ++ LawWitnessContext) s) =>
        i.mapSorts id) =
      (fun {s} (i : Var (([ActualModelExamples.SortName.state, .parameter] : List presentation.signature.SortType) ++ LawWitnessContext) s) => i) :=
    Renaming.mapSorts_id_eq_castContext
  exact congrArg
    (fun r : Renaming (([ActualModelExamples.SortName.state, .parameter] : List presentation.signature.SortType) ++ LawWitnessContext)
      (([ActualModelExamples.SortName.state, .parameter] : List presentation.signature.SortType) ++ LawWitnessContext) => r x) same

/-- The retained original mix witnesses directly construct the written translated graph and the same tree's support. -/
private def translatedMixAtZeroFormulaSupported
    (x a b : Var LawWitnessContext ActualModelExamples.SortName.state) :
    Supported
      ((ActualModelExamples.mixAtZero.graphAt (stateInput x) a).conj
        (.atom (.graph (.quantity ()) (stateInput a) b)))
      (translation.formula (ActualModelExamples.mixAtZero.graphAt (stateInput x) b)) := by
  let Γ := LawWitnessContext
  let Λ : List presentation.signature.SortType := [.state, .parameter]
  let old : Renaming Γ (Λ ++ Γ) := Var.shift Λ
  let values : Renaming Λ (Λ ++ Γ) := Var.inLeft Γ
  let emptyValues : Renaming ([] : List presentation.signature.SortType) (Λ ++ Γ) := Var.inLeft (Λ ++ Γ)
  let args : ∀ {s}, Var Λ s → Term presentation.signature [ActualModelExamples.SortName.state] s :=
    Term.argsCons (sig := presentation.signature) (Γ := [ActualModelExamples.SortName.state])
      (.var .here) (Term.argsCons ActualModelExamples.zeroTerm Term.argsNil)
  let native : Formula presentation.signature Γ := .atom (.graph (.quantity ()) (stateInput a) b)
  let body : Formula presentation.signature (Λ ++ Γ) :=
    (Formula.conjoin Λ fun i => (args i).graphAt
      (Renaming.comp old (stateInput x)) (values i)).conj
        (.atom (.graph (.total .mix) values (old a)))
  have kb : Declaration.ofOperation (P := presentation) (.quantity ()) ∈
      properContext.declarations := by intro impossible; cases impossible
  have hn := nativeGraph_supported (.quantity ()) (stateInput a) b kb
  have hb : Declaration.formulaSupport body ⊆ properContext.declarations := by
    have htruth : Declaration.formulaSupport (P := presentation)
        (Formula.truth : Formula presentation.signature (Λ ++ Γ)) ⊆ properContext.declarations :=
      Set.union_subset (sorts_supported _) (Set.empty_subset _)
    have hvar : Declaration.formulaSupport (P := presentation)
        ((args .here).graphAt (Renaming.comp old (stateInput x)) (values .here)) ⊆
        properContext.declarations := by
      change Declaration.formulaSupport (P := presentation)
        (.atom (.eq (old x) (values .here))) ⊆ properContext.declarations
      exact Set.union_subset (sorts_supported _) (Set.empty_subset _)
    have hzero : Declaration.formulaSupport (P := presentation)
        ((args (.there .here)).graphAt (Renaming.comp old (stateInput x))
          (values (.there .here))) ⊆ properContext.declarations := by
      change Declaration.formulaSupport (P := presentation)
        ((Formula.truth : Formula presentation.signature (Λ ++ Γ)).conj
          (.atom (.graph (.total .zero) emptyValues (values (.there .here))))) ⊆
            properContext.declarations
      exact formulaConj_supported htruth
        (nativeGraph_supported (.total .zero) emptyValues (values (.there .here))
          (by intro impossible; cases impossible))
    have hmix := nativeGraph_supported (.total .mix) values (old a)
      (by intro impossible; cases impossible)
    exact formulaConj_supported (formulaConj_supported hvar
      (formulaConj_supported hzero htruth)) hmix
  have hshift := formulaRename_supported old hn
  let guard := (native.rename old).conj body
  have hg := formulaConj_supported hshift hb
  let right := supportedAndRight (native.rename old) body hshift hb
  let argGraphs := supportedCut right
    (supportedAndLeft _ _ (formulaConj_left_supported hb) (formulaConj_right_supported hb))
  let nativeMix := supportedCut right
    (supportedAndRight _ _ (formulaConj_left_supported hb) (formulaConj_right_supported hb))
  let atArgument : ∀ {s} (i : Var Λ s), Supported guard
      ((args i).graphAt (Renaming.comp old (stateInput x)) (values i)) :=
    fun i => supportedCut argGraphs
      (supportedConjoinAt Λ _ (formulaConj_left_supported hb) i)
  let atQuantity := supportedTransportRight (quantityGraph_rename old a b)
    (supportedAndLeft (native.rename old) body hshift hb)
  let replacement := supportedCut (supportedAndIntro nativeMix atQuantity)
    (mixThenQuantityGraphSupported values (old a) (old b))
  let zeroNative := supportedCut (atArgument (.there .here))
    (supportedAndRight (Formula.truth : Formula presentation.signature (Λ ++ Γ))
      (.atom (.graph (.total .zero) (emptyValues) (values (.there .here))))
      (Set.union_subset (sorts_supported _) (Set.empty_subset _))
      (nativeGraph_supported (.total .zero) (emptyValues) (values (.there .here))
        (by intro impossible; cases impossible)))
  let zeroReplacement := supportedAndIntro (supportedTruth guard hg) zeroNative
  have zeroInputsSame :
      (fun {s} (i : Var ([] : List presentation.signature.SortType) s) =>
        Renaming.mapSorts id (emptyValues) i) =
      (fun {s} (i : Var ([] : List presentation.signature.SortType) s) => emptyValues i) := by
    funext s i
    nomatch i
  have zeroGraphSame :
      (translation.operation (.total .zero)).graphAt
          (Renaming.mapSorts id (emptyValues)) ((values (.there .here)).mapSorts id) =
      (translation.operation (.total .zero)).graphAt
          (emptyValues) (values (.there .here)) := by
    exact congrArg₂
      (fun (r : Renaming ([] : List presentation.signature.SortType) (Λ ++ Γ))
        (z : Var (Λ ++ Γ) ActualModelExamples.SortName.parameter) =>
          (translation.operation (.total .zero)).graphAt r z)
      zeroInputsSame (mixWitness_mapSorts (values (.there .here)))
  let zeroReplacement' := supportedTransportRight zeroGraphSame.symm zeroReplacement
  have zeroTranslated : Supported guard
      (translation.formula (ActualModelExamples.zeroTerm.graphAt
        (Renaming.comp old (stateInput x)) (values (.there .here)))) := by
    apply translationFormulaGraphOfValuesSupported (.total .zero)
      (Term.argsNil (sig := presentation.signature) (Γ := [ActualModelExamples.SortName.state]))
      (Renaming.comp old (stateInput x)) (emptyValues) guard hg _ _ zeroReplacement'
    intro s i
    nomatch i
  have mixInputsSame :
      (fun {s} (i : Var Λ s) => Renaming.mapSorts id values i) = @values := by
    funext s i
    dsimp only [Λ] at i
    cases i with
    | here => rfl
    | there i =>
        cases i with
        | here => rfl
        | there i => nomatch i
  have mixGraphSame :
      (translation.operation (.total .mix)).graphAt (values.mapSorts id) ((old b).mapSorts id) =
      mixThenQuantity.graphAt values (old b) := by
    exact congrArg₂
      (fun (r : Renaming Λ (Λ ++ Γ)) (z : Var (Λ ++ Γ) ActualModelExamples.SortName.state) =>
        (translation.operation (.total .mix)).graphAt r z)
      mixInputsSame (mixWitness_mapSorts (old b))
  let replacement' := supportedTransportRight mixGraphSame.symm replacement
  have translated : Supported guard
      (translation.formula (ActualModelExamples.mixAtZero.graphAt
        (Renaming.comp old (stateInput x)) (old b))) := by
    apply translationFormulaGraphOfValuesSupported (.total .mix) args
      (Renaming.comp old (stateInput x)) values guard hg _ (old b) replacement'
    intro s i
    cases i with
    | here =>
        have same : translation.formula
            ((args (.here : Var Λ ActualModelExamples.SortName.state)).graphAt
              (Renaming.comp old (stateInput x)) (values .here)) =
            (args (.here : Var Λ ActualModelExamples.SortName.state)).graphAt
              (Renaming.comp old (stateInput x)) (values .here) := by
          change (Formula.atom (sig := presentation.signature)
            (.eq ((old x).mapSorts id) ((values .here).mapSorts id))) =
              .atom (.eq (old x) (values .here))
          rw [mixWitness_mapSorts, mixWitness_mapSorts]
        exact supportedTransportRight same.symm (atArgument .here)
    | there i =>
        cases i with
        | here => exact zeroTranslated
        | there i => nomatch i
  let goal := translation.formula (ActualModelExamples.mixAtZero.graphAt (stateInput x) b)
  have translatedSame : translation.formula (ActualModelExamples.mixAtZero.graphAt
      (Renaming.comp old (stateInput x)) (old b)) = goal.rename old := by
    have oldMap :
        (fun {s} (i : Var Γ s) => Renaming.mapSorts id old i) = @old := by
      funext s i
      dsimp only [Γ, LawWitnessContext] at i
      cases i with
      | here => rfl
      | there i =>
          cases i with
          | here => rfl
          | there i =>
              cases i with
              | here => rfl
              | there i => nomatch i
    calc
      _ = translation.formula ((ActualModelExamples.mixAtZero.graphAt (stateInput x) b).rename old) :=
        congrArg (fun p : Formula presentation.signature (Λ ++ Γ) => translation.formula p)
          (Term.graphAt_rename ActualModelExamples.mixAtZero (stateInput x) b old).symm
      _ = goal.rename (Renaming.mapSorts id old) :=
        translation.formula_rename (ActualModelExamples.mixAtZero.graphAt (stateInput x) b) old
      _ = goal.rename old := congrArg
        (fun r : Renaming Γ (Λ ++ Γ) => goal.rename r) oldMap
  let inside := supportedTransportRight translatedSame translated
  have inner : Supported
      (((native.rename (fun i => Var.there (t := ActualModelExamples.SortName.parameter) i)).rename
        (fun i => Var.there (t := ActualModelExamples.SortName.state) i)).conj body)
      ((goal.rename (fun i => Var.there (t := ActualModelExamples.SortName.parameter) i)).rename
        (fun i => Var.there (t := ActualModelExamples.SortName.state) i)) := by
    simpa only [Formula.rename_comp] using inside
  let eliminated := supportedExistsElim (supportedExistsElim inner)
  have ho := originalMixAtZeroGraph_supported x a
  let reorder := supportedAndIntro
    (supportedAndRight _ _ ho hn) (supportedAndLeft _ _ ho hn)
  exact supportedCut reorder eliminated

/-- The original required-Law constructor carries its retained named leaf and no omitted observation. -/
private def originalRequiredSupported : Supported .truth
    (Formula.termEq ActualModelExamples.quantityTerm ActualModelExamples.mixAtZero) :=
  ⟨Derivation.required (T := presentation.theory) ⟨(), rfl⟩, by
    intro d used same
    subst d
    change Declaration.total ActualModelExamples.Total.observe ∈
      Declaration.lawBody (P := presentation) (presentation.laws.statement ()) ∪
        {Declaration.law ()} at used
    exact used.elim observe_not_lawBody (by intro impossible; cases impossible)⟩

/-- The original required Law and one native quantity value construct the written translated Law with actual tree support. -/
private def translationPreservesSupported : Supported .truth
    (translation.formula (presentation.theory.law ⟨(), rfl⟩).conclusion) := by
  let p := ActualModelExamples.quantityTerm.graph.conj ActualModelExamples.mixAtZero.graph
  let conclusion := translation.formula (Formula.termEq ActualModelExamples.quantityTerm ActualModelExamples.mixAtZero)
  let q := conclusion.rename (fun i => Var.there (t := ActualModelExamples.SortName.state) i)
  have hp : Declaration.formulaSupport p ⊆ properContext.declarations := by
    have h := Set.subset_union_right.trans (supported_output originalRequiredSupported)
    change ({Declaration.sort ActualModelExamples.SortName.state} ∪ Declaration.formula p) ⊆
      properContext.declarations at h
    exact Set.union_subset (sorts_supported _) (Set.subset_union_right.trans h)
  let native : Formula presentation.signature LawWitnessContext :=
    .atom (.graph (.quantity ()) (stateInput (.there .here)) .here)
  have hn := nativeGraph_supported (.quantity ()) (stateInput (Var.there Var.here))
    (Var.here : Var LawWitnessContext ActualModelExamples.SortName.state)
    (by intro impossible; cases impossible)
  have hs := formulaRename_supported (fun i => Var.there (t := ActualModelExamples.SortName.state) i) hp
  have inside : Supported ((p.rename (fun i => Var.there i)).conj native)
      (q.rename (fun i => Var.there i)) := by
    let ρ : Renaming [ActualModelExamples.SortName.state] LawWitnessContext :=
      stateInput (.there (.there .here))
    let guard := (p.rename (fun i => Var.there (t := ActualModelExamples.SortName.state) i)).conj native
    have hg := formulaConj_supported hs hn
    have sameRename :
        (fun {s} (i : Var [ActualModelExamples.SortName.state, .state] s) =>
          Renaming.cons (Var.there Var.here) ρ i) =
        (fun {s} (i : Var [ActualModelExamples.SortName.state, .state] s) =>
          Var.there (t := ActualModelExamples.SortName.state) i) := by
      funext s i
      cases i with
      | here => rfl
      | there i =>
          cases i with
          | here => rfl
          | there i => nomatch i
    have pairSame :
        (ActualModelExamples.quantityTerm.graphAt ρ (.there .here)).conj
          (ActualModelExamples.mixAtZero.graphAt ρ (.there .here)) =
        p.rename (fun i => Var.there (t := ActualModelExamples.SortName.state) i) := by
      rw [Term.graphAt_eq_rename_graph, Term.graphAt_eq_rename_graph]
      exact congrArg (fun r : Renaming [ActualModelExamples.SortName.state, .state]
        LawWitnessContext => p.rename r) sameRename
    let oldPair := supportedTransportRight pairSame.symm
      (supportedAndLeft (p.rename (fun i => Var.there i)) native hs hn)
    have ho := supported_output oldPair
    let leftOld := supportedCut oldPair
      (supportedAndLeft _ _ (formulaConj_left_supported ho) (formulaConj_right_supported ho))
    let rightOld := supportedCut oldPair
      (supportedAndRight _ _ (formulaConj_left_supported ho) (formulaConj_right_supported ho))
    let qty := supportedCut
      (supportedAndIntro leftOld (supportedAndRight _ _ hs hn))
      (translatedQuantityFormulaSupported (.there (.there .here)) (.there .here) .here)
    let mix := supportedCut
      (supportedAndIntro rightOld (supportedAndRight _ _ hs hn))
      (translatedMixAtZeroFormulaSupported (.there (.there .here)) (.there .here) .here)
    let pair := supportedAndIntro qty mix
    let pTranslated := translation.formula p
    let values : Renaming [ActualModelExamples.SortName.state] LawWitnessContext := stateInput .here
    have filledSame : pTranslated.rename (Renaming.append values ρ) =
        (translation.formula (ActualModelExamples.quantityTerm.graphAt ρ .here)).conj
          (translation.formula (ActualModelExamples.mixAtZero.graphAt ρ .here)) := by
      have sourceSame :
          (fun {s} (i : Var [ActualModelExamples.SortName.state, .state] s) =>
            Renaming.mapSorts id
              (Renaming.cons (Var.here : Var LawWitnessContext ActualModelExamples.SortName.state) ρ) i) =
          (fun {s} (i : Var [ActualModelExamples.SortName.state, .state] s) =>
            Renaming.append values ρ i) := by
        funext s i
        cases i with
        | here => rfl
        | there i =>
            cases i with
            | here => rfl
            | there i => nomatch i
      have inputSame : pTranslated.rename (Renaming.append values ρ) =
          translation.formula (p.rename (Renaming.cons (Var.here : Var LawWitnessContext
            ActualModelExamples.SortName.state) ρ)) :=
        ((translation.formula_rename p
          (Renaming.cons (Var.here : Var LawWitnessContext ActualModelExamples.SortName.state) ρ)).trans
          (congrArg (fun r : Renaming [ActualModelExamples.SortName.state, .state] LawWitnessContext =>
            pTranslated.rename r) sourceSame)).symm
      have pairGraphs : p.rename
          (Renaming.cons (Var.here : Var LawWitnessContext ActualModelExamples.SortName.state) ρ) =
          (ActualModelExamples.quantityTerm.graphAt ρ .here).conj
            (ActualModelExamples.mixAtZero.graphAt ρ .here) := by
        rw [Term.graphAt_eq_rename_graph, Term.graphAt_eq_rename_graph]
        rfl
      exact inputSame.trans ((congrArg
        (fun f : Formula presentation.signature LawWitnessContext => translation.formula f)
        pairGraphs).trans (translation.formula_conj _ _))
    let filled := supportedTransportRight filledSame.symm pair
    let close := supportedCut filled
      (supportedDirectPack values ρ pTranslated (supported_output filled))
    have conclusionSame : (Formula.existsMany [ActualModelExamples.SortName.state] pTranslated).rename ρ =
        conclusion.rename ρ := rfl
    let closed := supportedTransportRight conclusionSame close
    have ambientSame :
        (fun {s} (i : Var [ActualModelExamples.SortName.state] s) =>
          Var.there (t := ActualModelExamples.SortName.state)
            (Var.there (t := ActualModelExamples.SortName.state) i)) = @ρ := by
      funext s i
      cases i with
      | here => rfl
      | there i => nomatch i
    have qSame : q.rename (fun i => Var.there i) = conclusion.rename ρ := by
      dsimp only [q]
      rw [Formula.rename_comp]
      exact congrArg (fun r : Renaming [ActualModelExamples.SortName.state] LawWitnessContext =>
        conclusion.rename r) ambientSame
    exact supportedTransportRight qSame.symm closed
  let atInitializer := supportedCut
    (supportedAndIntro (supportedRefl p hp)
      (supportedCut (supportedTruth p hp) (nativeQuantityOutputSupported .here)))
    (supportedExistsElim inside)
  exact supportedCut originalRequiredSupported (supportedExistsElimPlain atInitializer)

/-- Native primitive totality and its actual declaration support are constructed in the same finite tree. -/
private def primitiveTermSupported (op : Operation presentation.signature)
    (kept : Declaration.ofOperation op ∈ properContext.declarations) :
    Supported .truth (Term.app op (fun i => Term.var i)).defined := by
  let t : Term presentation.signature op.arity.inputs op.arity.output := .app op (fun i => .var i)
  let inputs : Renaming op.arity.inputs (op.arity.output :: op.arity.inputs) := fun i => .there i
  let native : Formula presentation.signature (op.arity.output :: op.arity.inputs) :=
    .atom (.graph op inputs .here)
  have hg : Declaration.formulaSupport native ⊆ properContext.declarations :=
    nativeGraph_supported op inputs .here kept
  let atValue : ∀ {s} (i : Var op.arity.inputs s), Supported native
      ((Term.var i).graphAt inputs (inputs i)) :=
    fun i => supportedCut (supportedTruth native hg) (supportedEqRefl (inputs i))
  let app := supportedApplicationGraph op (fun i => Term.var i) inputs inputs native hg atValue .here kept
  let duplicate := supportedAndIntro (supportedRefl native hg) (supportedRefl native hg)
  let graph := supportedCut duplicate app
  let defined := supportedCut graph (supportedGraphAtDefined t inputs .here (supported_output graph))
  exact supportedCut (nativeOutputSupported op kept) (supportedExistsElimPlain defined)

/-- The unary postcomposition tree and its support are generated together from the actual initializer tree. -/
private def postQuantitySupported {Γ : List presentation.signature.SortType}
    (t : Term presentation.signature Γ .state) (total : Supported .truth t.defined) :
    Supported .truth (Term.app (sig := presentation.signature) (.quantity ())
      (Term.argsCons (sig := presentation.signature) (Γ := Γ) t Term.argsNil)).defined := by
  let term : Term presentation.signature Γ .state :=
    .app (.quantity ()) (Term.argsCons (sig := presentation.signature) (Γ := Γ) t Term.argsNil)
  let p := t.graph
  let q := term.defined.rename (fun i => Var.there (t := ActualModelExamples.SortName.state) i)
  let native : Formula presentation.signature (.state :: .state :: Γ) :=
    .atom (.graph (.quantity ()) (stateInput (.there .here)) .here)
  have hp : Declaration.formulaSupport p ⊆ properContext.declarations := by
    have hDefined := supported_output total
    have h := Set.subset_union_right.trans hDefined
    change ({Declaration.sort ActualModelExamples.SortName.state} ∪ Declaration.formula t.graph) ⊆
      properContext.declarations at h
    exact Set.union_subset (sorts_supported _) (Set.subset_union_right.trans h)
  have kept : Declaration.ofOperation (P := presentation) (.quantity ()) ∈
      properContext.declarations := by
    intro impossible
    cases impossible
  have inside : Supported ((p.rename (fun i => Var.there i)).conj native)
      (q.rename (fun i => Var.there i)) := by
    let ρ : Renaming Γ (ActualModelExamples.SortName.state :: .state :: Γ) :=
      fun i => .there (.there i)
    have inputSame :
        (fun {s} (i : Var (ActualModelExamples.SortName.state :: Γ) s) =>
          Renaming.cons (Var.there Var.here) ρ i) =
        (fun {s} (i : Var (ActualModelExamples.SortName.state :: Γ) s) =>
          Var.there (t := ActualModelExamples.SortName.state) i) := by
      funext s i
      cases i <;> rfl
    have graphSame : t.graphAt ρ (.there .here) = p.rename (fun i => Var.there i) := by
      rw [Term.graphAt_eq_rename_graph]
      exact congrArg (fun r : Renaming (ActualModelExamples.SortName.state :: Γ)
        (ActualModelExamples.SortName.state :: .state :: Γ) => p.rename r) inputSame
    have shiftedSupport := formulaRename_supported (fun i => Var.there (t := ActualModelExamples.SortName.state) i) hp
    let atValue := supportedTransportRight graphSame.symm
      (supportedRefl (p.rename (fun i => Var.there i)) shiftedSupport)
    let arguments : ∀ {s} (i : Var [ActualModelExamples.SortName.state] s), Supported
        (p.rename (fun i => Var.there i))
        ((Term.argsCons (sig := presentation.signature) (Γ := Γ) t Term.argsNil i).graphAt
          ρ (stateInput (.there .here) i)) := by
      intro s i
      cases i with
      | here => exact atValue
      | there i => nomatch i
    let graph := supportedApplicationGraph (.quantity ())
      (Term.argsCons (sig := presentation.signature) (Γ := Γ) t Term.argsNil)
      ρ (stateInput (.there .here)) (p.rename (fun i => Var.there i)) shiftedSupport arguments .here kept
    let defined := supportedCut graph (supportedGraphAtDefined term ρ .here (supported_output graph))
    have same : q.rename (fun i => Var.there i) = term.defined.rename ρ := by
      dsimp only [q]
      rw [Formula.rename_comp]
      rfl
    exact supportedTransportRight same.symm defined
  let atInitializer := supportedCut
    (supportedAndIntro (supportedRefl p hp)
      (supportedCut (supportedTruth p hp) (nativeQuantityOutputSupported .here)))
    (supportedExistsElim inside)
  exact supportedCut total (supportedExistsElimPlain atInitializer)

/-- The retained mix and zero totality trees use native graph rules; the omitted observation uses the general tree. -/
def translationTotal (f : presentation.signature.Total) :
    Derivation presentation.theory .truth (translation.operation (.total f)).defined := by
  cases f with
  | mix =>
      exact (postQuantitySupported mixTerm (primitiveTermSupported (.total .mix)
        (by intro impossible; cases impossible))).val
  | zero =>
      exact (primitiveTermSupported (.total .zero) (by intro impossible; cases impossible)).val
  | observe =>
      exact Derivation.totalTermDefined (T := presentation.theory)
        (translation.operation (.total ActualModelExamples.Total.observe))

/-- The twice-quantity totality tree contains just the two original native quantity-output steps. -/
def translationQuantity (q : presentation.signature.Quantity) :
    Derivation presentation.theory .truth (translation.operation (.quantity q)).defined :=
  (postQuantitySupported ActualModelExamples.quantityTerm
    (primitiveTermSupported (.quantity ()) (by intro impossible; cases impossible))).val

/-- The written translated Law stores the same finite original tree whose actual declaration support was generated with it. -/
def translationPreserves : Derivation presentation.theory .truth
    (translation.formula (presentation.theory.law ⟨(), rfl⟩).conclusion) :=
  translationPreservesSupported.val

/-- The actual rich interpretation stores original totality and required-Law derivation trees. -/
def interpretation : Interpretation presentation.theory presentation.theory where
  onSort := id
  translation := translation
  total := translationTotal
  quantity := translationQuantity
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves _name := translationPreserves

/-- Every retained replacement graph uses only the proper context's original declarations. -/
theorem operation_supported (op : Operation presentation.signature)
    (kept : Declaration.ofOperation op ∈ properContext.declarations) :
    Declaration.formulaSupport (P := presentation) (interpretation.translation.operation op).graph ⊆
      properContext.declarations := by
  intro d used same
  subst d
  cases op with
  | total f =>
    cases f with
    | observe => exact kept rfl
    | mix =>
      simp [interpretation, translation, mixThenQuantity, mixTerm,
        presentation, PrimitivePresentation.theory, LawDeclarations.toTheory,
        Declaration.formulaSupport, Declaration.sorts, Declaration.formula, Declaration.atomic,
        Declaration.ofOperation, Term.graph, Term.graphAt, Formula.existsMany, Formula.conjoin,
        Term.argsCons, Term.argsNil, ActualModelExamples.signature, Operation.arity] at used
    | zero =>
      simp [interpretation, translation, Translation.identity,
        presentation, PrimitivePresentation.theory, LawDeclarations.toTheory,
        Declaration.formulaSupport, Declaration.sorts, Declaration.formula, Declaration.atomic,
        Declaration.ofOperation, Term.graph, Term.graphAt, Formula.existsMany, Formula.conjoin,
        ActualModelExamples.signature, Operation.arity] at used
  | quantity q =>
    simp [interpretation, translation, NaturalInterpretationDegreeExamples.twiceQuantity,
      presentation, PrimitivePresentation.theory, LawDeclarations.toTheory,
      ActualModelExamples.quantityTerm,
      Declaration.formulaSupport, Declaration.sorts, Declaration.formula, Declaration.atomic,
      Declaration.ofOperation, Term.graph, Term.graphAt, Formula.existsMany, Formula.conjoin,
      Term.argsCons, Term.argsNil, ActualModelExamples.signature, Operation.arity] at used
  | partialOp p => nomatch p

/-- Each retained total field stores exactly the constructed tree whose original support was proved. -/
theorem total_supported (f : presentation.signature.Total)
    (kept : Declaration.total f ∈ properContext.declarations) :
    Declaration.derivation (P := presentation) (interpretation.total f) ⊆ properContext.declarations := by
  cases f with
  | mix =>
      exact (postQuantitySupported mixTerm (primitiveTermSupported (.total .mix)
        (by intro impossible; cases impossible))).property
  | zero =>
      exact (primitiveTermSupported (.total .zero) (by intro impossible; cases impossible)).property
  | observe => exact False.elim (kept rfl)

/-- The marked-operation field stores the same twice-quantity tree with its proved original references. -/
theorem quantity_supported (q : presentation.signature.Quantity) :
    Declaration.derivation (P := presentation) (interpretation.quantity q) ⊆ properContext.declarations :=
  (postQuantitySupported ActualModelExamples.quantityTerm
    (primitiveTermSupported (.quantity ()) (by intro impossible; cases impossible))).property

/-- The full presentation supports every original tree of the actual rich interpretation. -/
theorem full_supported : RepresentativeSupported interpretation (full presentation) (full presentation) :=
  representativeSupported_full interpretation (full presentation)

/-- A closed negative target retains all native carrier sorts and totals, while omitting quantity and Law. -/
def withoutQuantity : DeclarationContext presentation where
  declarations := {d | match d with | .quantity _ => False | .law _ => False | _ => True}
  closed := by
    intro a kept d used
    cases a with
    | sort s => exact (Set.notMem_empty _ used).elim
    | total f =>
      rcases used with ⟨s, _, rfl⟩
      trivial
    | quantity q => exact False.elim kept
    | law name => exact False.elim kept
    | relation r => nomatch r
    | partialOp p => nomatch p

/-- Removing the actual referenced quantity rejects the same representative at its retained source operation. -/
theorem not_supported_withoutQuantity :
    ¬ RepresentativeSupported interpretation properContext withoutQuantity := by
  intro supported
  have retained : Declaration.ofOperation (P := presentation) (.quantity ()) ∈
      properContext.declarations := by
    intro impossible
    cases impossible
  have referenced : Declaration.quantity () ∈ Declaration.formulaSupport (P := presentation)
      (interpretation.translation.operation (.quantity ())).graph := by
    simp [interpretation, translation, NaturalInterpretationDegreeExamples.twiceQuantity,
      presentation, PrimitivePresentation.theory, LawDeclarations.toTheory,
      ActualModelExamples.quantityTerm,
      Declaration.formulaSupport, Declaration.sorts, Declaration.formula, Declaration.atomic,
      Declaration.ofOperation, Term.graph, Term.graphAt, Formula.existsMany, Formula.conjoin,
      Term.argsCons, Term.argsNil, ActualModelExamples.signature, Operation.arity]
  exact supported.operations (.quantity ()) retained referenced

/-- The original semantic model evaluates the replacement mix to the displayed quartic expression. -/
theorem mixThenQuantity_totalValue (S : Type) [CommRing S] [Algebra ℤ S]
    (xs : Assignment (fun _ : ActualModelExamples.signature.SortType => Fin 1 → S)
      [.state, .parameter]) (j : Fin 1) :
    mixThenQuantity.totalValue (model.evaluate S).obj xs j =
      ((xs .here 0) ^ 2 + xs (.there .here) 0) ^ 2 := rfl

/-- The value-sort observation remains a genuine primitive and reads the nested term's eighth power. -/
theorem observeThenTwiceQuantity_totalValue (S : Type) [CommRing S] [Algebra ℤ S]
    (xs : Assignment (fun _ : ActualModelExamples.signature.SortType => Fin 1 → S) [.state])
    (j : Fin 1) :
    observeThenTwiceQuantity.totalValue (model.evaluate S).obj xs j = (xs .here 0) ^ 8 := by
  change (((xs .here 0) ^ 2) ^ 2) ^ 2 = (xs .here 0) ^ 8
  rw [← pow_mul, ← pow_mul]

/-- The fixed vocabulary retains independent parameter and value sorts and a nullary parameter. -/
def fixedSignature : Signature.{0} where
  SortType := Bool
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[], false⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- No relation occurs in the independently fixed data. -/
instance fixedRelIsEmpty : IsEmpty fixedSignature.Rel := inferInstanceAs (IsEmpty Empty)

/-- No partial operation occurs in the independently fixed data. -/
instance fixedPartialIsEmpty : IsEmpty fixedSignature.Partial := inferInstanceAs (IsEmpty Empty)

/-- The fixed vocabulary contains no quantity declaration. -/
instance fixedQuantityIsEmpty : IsEmpty fixedSignature.Quantity := inferInstanceAs (IsEmpty Empty)

/-- Both fixed carrier sorts and the original zero parameter embed as a closed primitive vocabulary. -/
def fixedNames : Subsignature fixedSignature ActualModelExamples.signature :=
  ⟨{ onSort := fun b => match (b : Bool) with
       | false => .parameter
       | true => .value
     onTotal := fun _ => .zero
     onRel := fun r => nomatch r
     onPartial := fun p => nomatch p
     onQuantity := fun q => nomatch q
     totalArity _ := rfl
     relInputs r := nomatch r
     partialArity p := nomatch p
     quantityArity q := nomatch q },
    ⟨(fun (x y : Bool) h => by cases x <;> cases y <;> first | rfl | cases h),
      (fun x y _ => by cases x; cases y; rfl),
      (fun r _ _ => nomatch r), (fun p _ _ => nomatch p), (fun q _ _ => nomatch q)⟩⟩

/-- Independent fixed data prescribe the parameter constant while keeping both rank-one carriers. -/
def fixedNatural (c : ℤ) : NaturalStructure ℤ fixedSignature (fun _ => 1) where
  total _ :=
    { app := fun S _ _ _ _ => algebraMap ℤ S c
      naturality := fun f _ _ => f.commutes c }
  quantity q := nomatch q

/-- The actual target's full fixed reduct equals the independently specified zero data. -/
theorem model_fixed_reduct : model.val.restrict fixedNames.val = fixedNatural 0 := by
  apply NaturalStructure.ext
  · funext f
    cases f
    apply NaturalMap.ext
    intro S inst alg
    funext x j
    change (0 : S) = algebraMap ℤ S 0
    exact (map_zero _).symm
  · funext q
    exact isEmptyElim q

/-- Both fixed ambient carriers have exactly their independently prescribed rank one. -/
def fixedRanks : ∀ s : fixedSignature.SortType,
    (fun _ : presentation.signature.SortType => 1) (fixedNames.val.onSort s) =
      (fun _ : fixedSignature.SortType => 1) s := fun _ => rfl

/-- The existing generic coefficient predicate accepts the full independently prescribed fixed data. -/
theorem model_fixed_zero :
    FixedPolynomialReduct fixedNames.val fixedRanks model.val (fixedNatural 0) := by
  apply (fixedPolynomialReduct_iff_natural fixedNames.val fixedRanks model.val (fixedNatural 0)).2
  simpa only [NaturalStructure.changeRank_rfl] using model_fixed_reduct

/-- Prescribing the wrong parameter constant fails fixedness even though both carrier ranks agree. -/
theorem model_not_fixed_one :
    ¬ FixedPolynomialReduct fixedNames.val fixedRanks model.val (fixedNatural 1) := by
  intro fixed
  have reduct := (fixedPolynomialReduct_iff_natural fixedNames.val fixedRanks model.val
    (fixedNatural 1)).1 fixed
  have same : fixedNatural 0 = fixedNatural 1 := by
    exact model_fixed_reduct.symm.trans (by
      simpa only [NaturalStructure.changeRank_rfl] using reduct)
  have atConstant := congrArg
    (fun A : NaturalStructure ℤ fixedSignature (fun _ => 1) =>
      (A.total ()).app ℤ (fun _ => 0) ⟨0⟩) same
  change algebraMap ℤ ℤ 0 = algebraMap ℤ ℤ 1 at atConstant
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (by simpa only [map_zero, map_one] using atConstant)

/-- The whole independent model reaches the actual fixed-model category with both fixed carriers. -/
def actualFixedModel (S : Type) [CommRing S] [Algebra ℤ S] :
    FixedModel presentation.theory fixedNames ((fixedNatural 0).toStructure S) :=
  model.toFixedModel fixedNames fixedRanks (fixedNatural 0) model_fixed_zero S

/-- The positive raw matrix family acts independently as the identity on every actual carrier. -/
def identityFamily : NaturalLinearStateFamily ℤ
    (id : ActualModelExamples.SortName → ActualModelExamples.SortName)
    (fun _ => 1) (fun _ => 1) :=
  fun _ =>
    { app := fun _ _ _ => LinearMap.id
      naturality := fun _ _ _ => rfl }

/-- The zero family is an independent noninvertible comparison on the same original sorts. -/
def zeroFamily : NaturalLinearStateFamily ℤ
    (id : ActualModelExamples.SortName → ActualModelExamples.SortName)
    (fun _ => 1) (fun _ => 1) :=
  fun _ =>
    { app := fun _ _ _ => 0
      naturality := fun f _ _ => map_zero f }

/-- The source and target ranks agree exactly on the two independently fixed carrier sorts. -/
def sharedRanks : ∀ s ∈ Set.range fixedNames.val.onSort,
    (fun _ : ActualModelExamples.SortName => 1) (id s) =
      (fun _ : ActualModelExamples.SortName => 1) s := fun _ _ => rfl

/-- The actual identity family meets the shared parameter and value identity conditions on all algebras. -/
theorem identityFamily_fixes :
    fixesSharedSorts (Set.range fixedNames.val.onSort) sharedRanks identityFamily := by
  intro S inst alg s hs x j
  rfl

/-- The noninvertible zero family fails fixedness on the retained parameter carrier itself. -/
theorem zeroFamily_not_fixes :
    ¬ fixesSharedSorts (Set.range fixedNames.val.onSort) sharedRanks zeroFamily := by
  intro fixed
  have atParameter := fixed ℤ .parameter ⟨false, rfl⟩ (fun _ => 1) 0
  exact (by decide : (0 : ℤ) ≠ 1) atParameter

/-- The full selected theory uses the existing natural operations along its actual original-name reduct. -/
def fullSelectedModel : NaturalModel ℤ (Selected.theory (full presentation)) (fun _ => 1) :=
  ⟨model.val.restrict (Selected.names (full presentation)), fun S _ _ name => by
    rcases name with ⟨⟨name, _kept⟩, _role⟩
    cases name
    change (Selected.selectLaw (P := presentation) (U := full presentation)
      (ActualModelExamples.theory.law ()) (Set.subset_univ _)).Holds _
    intro xs _input
    let hΓ : Declaration.sorts (P := presentation) [ActualModelExamples.SortName.state] ⊆
        (full presentation).declarations := Set.subset_univ _
    let hs : Declaration.sort ActualModelExamples.SortName.state ∈
        (full presentation).declarations := Set.mem_univ _
    let ht : Selected.termReferences (P := presentation) ActualModelExamples.quantityTerm ⊆
        (full presentation).declarations := Set.subset_univ _
    let hw : Selected.termReferences (P := presentation) ActualModelExamples.mixAtZero ⊆
        (full presentation).declarations := Set.subset_univ _
    let hg : Declaration.formulaSupport (P := presentation)
        (Formula.termEq ActualModelExamples.quantityTerm ActualModelExamples.mixAtZero) ⊆
        (full presentation).declarations := Set.subset_univ _
    change (Selected.selectFormula (P := presentation) (U := full presentation)
      (Formula.termEq ActualModelExamples.quantityTerm ActualModelExamples.mixAtZero) hg).Holds _ xs
    rw [Selected.selectFormula_termEq ActualModelExamples.quantityTerm ActualModelExamples.mixAtZero
      hΓ hs ht hw hg]
    let left := Selected.selectTerm (P := presentation) (U := full presentation)
      ActualModelExamples.quantityTerm hΓ hs ht
    let right := Selected.selectTerm (P := presentation) (U := full presentation)
      ActualModelExamples.mixAtZero hΓ hs hw
    let B := (model.val.restrict (Selected.names (full presentation))).toStructure S
    have values : left.totalValue B xs = right.totalValue B xs := by
      funext j
      change (xs .here 0) ^ 2 = (xs .here 0) ^ 2 + 0
      exact (add_zero _).symm
    apply (Formula.holds_termEq left right B xs).2
    refine ⟨left.totalValue B xs,
      (left.mem_eval_iff B xs _).2 (Term.evaluates_totalValue B left xs), ?_⟩
    rw [values]
    exact (right.mem_eval_iff B xs _).2 (Term.evaluates_totalValue B right xs)⟩

/-- Every full-selected primitive is literally the natural name reduct of the existing actual model. -/
theorem fullSelectedModel_val :
    fullSelectedModel.val = model.val.restrict (Selected.names (full presentation)) := rfl

/-- The original rich representative, its required Law and all actual inference trees fit the proper contexts. -/
theorem proper_supported : RepresentativeSupported interpretation properContext properContext where
  sorts s _ := sort_mem_properContext s
  operations := operation_supported
  relations r := nomatch r
  domains p := nomatch p
  total := total_supported
  quantity q _ := quantity_supported q
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves _name _ := translationPreservesSupported.property

/-- The actual independent natural model restricted to the proper declaration context. -/
def properSelectedModel : NaturalModel ℤ (Selected.theory properContext) (fun _ => 1) :=
  fullSelectedModel.contextRestrict properContext_le_full

/-- Interpreting and restricting this actual model commute as whole natural models. -/
theorem properSelectedModel_interpretation_square :
    (fullSelectedModel.interpretationPullback full_supported.restrictedInterpretation).contextRestrict
        properContext_le_full =
      properSelectedModel.interpretationPullback proper_supported.restrictedInterpretation :=
  fullSelectedModel.interpretationPullback_contextRestrict proper_supported full_supported
    properContext_le_full properContext_le_full

/-- The same actual whole-model square survives the nonflat integer-to-characteristic-two coefficient map. -/
theorem properSelectedModel_nonflat_square :
    ((fullSelectedModel.baseChange NaturalInterpretationDegreeExamples.reductionRingHom).interpretationPullback full_supported.restrictedInterpretation).contextRestrict
        properContext_le_full =
      ((fullSelectedModel.baseChange NaturalInterpretationDegreeExamples.reductionRingHom).contextRestrict properContext_le_full).interpretationPullback
          proper_supported.restrictedInterpretation :=
  fullSelectedModel.interpretationPullback_contextRestrict_after_baseChange
    proper_supported full_supported properContext_le_full properContext_le_full
    NaturalInterpretationDegreeExamples.reductionRingHom

/-- Both fixed carriers and their original parameter constant are retained by the actual proper selected signature. -/
def properFixedNames : SignatureNames fixedSignature (Selected.signature properContext) where
  onSort s := ⟨fixedNames.val.onSort s, sort_mem_properContext _⟩
  onTotal _ := ⟨.zero, by intro impossible; cases impossible⟩
  onRel r := nomatch r
  onPartial p := nomatch p
  onQuantity q := nomatch q
  totalArity _ := rfl
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- The fixed primitive data use the same literal rank identifications before and after selection. -/
def selectedFixedRanks : ∀ s : fixedSignature.SortType,
    (fun _ : (Selected.signature (full presentation)).SortType => 1)
      ((Selected.namesOfLE properContext_le_full).onSort (properFixedNames.onSort s)) =
        (fun _ : fixedSignature.SortType => 1) s := fun _ => rfl

/-- The actual full-selected model has exactly the independently prescribed constant-zero fixed reduct. -/
theorem fullSelectedModel_fixed_zero :
    FixedPolynomialReduct ((Selected.namesOfLE properContext_le_full).comp properFixedNames)
      selectedFixedRanks fullSelectedModel.val (fixedNatural 0) := by
  apply (fixedPolynomialReduct_iff_natural _ _ _ _).2
  change fullSelectedModel.val.restrict
      ((Selected.namesOfLE properContext_le_full).comp properFixedNames) = fixedNatural 0
  apply NaturalStructure.ext
  · funext f
    cases f
    apply NaturalMap.ext
    intro S inst alg
    funext x j
    change (0 : S) = algebraMap ℤ S 0
    exact (map_zero _).symm
  · funext q
    exact isEmptyElim q

/-- The core context theorem preserves the full independently specified fixed natural data in this proper example. -/
theorem properSelectedModel_fixed_zero :
    FixedPolynomialReduct properFixedNames selectedFixedRanks properSelectedModel.val (fixedNatural 0) :=
  (fullSelectedModel.contextRestrict_fixedPolynomialReduct properContext_le_full
    properFixedNames selectedFixedRanks (fixedNatural 0)).2 fullSelectedModel_fixed_zero

/-- A wrong independent parameter constant still rejects the same proper-context natural model. -/
theorem properSelectedModel_not_fixed_one :
    ¬ FixedPolynomialReduct properFixedNames selectedFixedRanks properSelectedModel.val (fixedNatural 1) := by
  intro fixed
  have natural := (fixedPolynomialReduct_iff_natural properFixedNames selectedFixedRanks
    properSelectedModel.val (fixedNatural 1)).1 fixed
  have zero := (fixedPolynomialReduct_iff_natural properFixedNames selectedFixedRanks
    properSelectedModel.val (fixedNatural 0)).1 properSelectedModel_fixed_zero
  have same := zero.symm.trans natural
  have atConstant := congrArg
    (fun A : NaturalStructure ℤ fixedSignature (fun _ => 1) =>
      (A.total ()).app ℤ (fun _ => 0) ⟨0⟩) same
  change algebraMap ℤ ℤ 0 = algebraMap ℤ ℤ 1 at atConstant
  exact (zero_ne_one : (0 : ℤ) ≠ 1) (by simpa only [map_zero, map_one] using atConstant)

/-- The actual rich interpretation has an independent identity linear family at every full-selected carrier. -/
def fullIdentityFamily : NaturalLinearStateFamily ℤ full_supported.restrictedInterpretation.onSort
    (fun _ => 1) (fun _ => 1) :=
  fun _ => { app := fun _ _ _ => LinearMap.id, naturality := fun _ _ _ => rfl }

/-- Its actual whole pullback comparison is recovered from the independent linear family over every coefficient algebra. -/
def fullIdentityChange : NaturalLinearPrimitiveChange full_supported.restrictedInterpretation
    (fullSelectedModel.interpretationPullback full_supported.restrictedInterpretation) fullSelectedModel :=
  ⟨fullIdentityFamily, by
    intro K inst alg
    apply (SemanticChanges.PrimitiveModelMap.preserves_iff_exists_modelHom _).2
    refine ⟨eqToHom (fullSelectedModel.interpretationPullback_evaluate
      full_supported.restrictedInterpretation K), ?_⟩
    intro s x
    simp only [Model.eqToHom_apply, cast_eq]
    rfl⟩

/-- Restriction constructs the actual mixed model arrow of this proper rich fixture. -/
def properIdentityChange : NaturalLinearPrimitiveChange proper_supported.restrictedInterpretation
    ((fullSelectedModel.interpretationPullback full_supported.restrictedInterpretation).contextRestrict properContext_le_full) properSelectedModel :=
  fullIdentityChange.contextRestrict proper_supported full_supported
    properContext_le_full properContext_le_full

/-- Constructing this whole native arrow before or after proper restriction gives exactly the same arrow. -/
theorem properIdentityChange_whole_native (K : Type) [CommRing K] [Algebra ℤ K] :
    properIdentityChange.toModelHom K =
      fullIdentityChange.contextModelHom proper_supported full_supported
        properContext_le_full properContext_le_full K :=
  fullIdentityChange.contextRestrict_toModelHom proper_supported full_supported
    properContext_le_full properContext_le_full K

/-- The two fixed carrier names supply the shared-sort condition of the actual full-selected mixed arrow. -/
def selectedSharedRanks : ∀ s ∈ Set.range
    ((Selected.namesOfLE properContext_le_full).comp properFixedNames).onSort,
    (fun _ : (Selected.signature (full presentation)).SortType => 1)
      (full_supported.restrictedInterpretation.onSort s) =
      (fun _ : (Selected.signature (full presentation)).SortType => 1) s := fun _ _ => rfl

/-- Both independently fixed carriers are literally fixed by the actual full mixed arrow. -/
theorem fullIdentityChange_fixes :
    fixesSharedSorts (Set.range ((Selected.namesOfLE properContext_le_full).comp properFixedNames).onSort)
      selectedSharedRanks fullIdentityChange.val := by
  intro K inst alg s hs x j
  rfl

/-- Restriction retains the actual shared parameter and value identity maps of the whole mixed arrow. -/
theorem properIdentityChange_fixes :
    fixesSharedSorts
      ((Selected.namesOfLE properContext_le_full).onSort ⁻¹'
        Set.range ((Selected.namesOfLE properContext_le_full).comp properFixedNames).onSort)
      (fun s hs => selectedSharedRanks ((Selected.namesOfLE properContext_le_full).onSort s) hs)
      properIdentityChange.val :=
  restrictSupportedLinearFamily_fixesSharedSorts proper_supported full_supported
    properContext_le_full properContext_le_full fullIdentityChange.val
    (Set.range ((Selected.namesOfLE properContext_le_full).comp properFixedNames).onSort)
    selectedSharedRanks fullIdentityChange_fixes

end SHIGURE.PolynomialRealizations.NaturalInterpretationContextExamples
