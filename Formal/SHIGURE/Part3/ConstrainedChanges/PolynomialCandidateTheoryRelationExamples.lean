import Formal.SHIGURE.Part1.PullbackComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalDiagram

/-! # State equality does not imply equality of fixed translations

The original one-loop diagram imposes the relation `u = id`. The loop sends
the sole primitive to zero. At the candidate whose primitive is zero and
whose state map is the identity, all generated preservation and path
equations hold. The lawful model whose primitive is the identity separates
the two theory arrows.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.TheoryRelationExamples

open CategoryTheory MvPolynomial WrittenDiagram
open SHIGURE.SemanticChanges
open VertexSignatures

private abbrev V : VertexSignatures where
  vertexCount := 1
  carrierCount := 1
  sortOwner _ := .privateAt 0
  rank _ := 1
  primitiveCount := 1
  primitiveOwner _ := .privateAt 0
  arity _ := 1
  input _ _ := 0
  output _ := 0
  degree _ := 1
  kind _ := false
  inputAt _ _ h _ := h
  outputAt _ _ h := h
  sharedInput _ h := h.elim
  sharedOutput _ h := h.elim
  generatorCount := 1
  source _ := 0
  target _ := 0
  onSort _ s := s
  onShared _ _ h := h.elim
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource _ h := h.elim
  fixedTarget _ h := h.elim
  parameterCount := 0

private abbrev g : Fin V.generatorCount := 0
private abbrev s₀ : V.SortAt (V.source g) := ⟨0, rfl⟩
private abbrev f : V.PrimitiveAt (V.source g) := ⟨0, rfl⟩
private abbrev loop : V.Word (0 : Fin 1) (0 : Fin 1) := .snoc g .nil

private abbrev relation : Relation V where
  source := 0
  target := 0
  lhs := loop
  rhs := .nil
  targetSort _ := rfl

private abbrev L : Declarations V ℤ where
  translation i := .written (.zero (V.onSort i.1 (V.sourceOutput i)))
  strict i := i.property.elim
  referenceValue i := i.1.property.elim
  referenceArrow i := i.1.property.elim
  vectorLawCount := 0
  vectorLaw i := i.elim0
  scalarLawCount := 0
  scalarLaw i := i.elim0
  relationCount := 1
  relation _ := relation
  additionalCount := 0
  additional i := i.elim0
  unitCount := 0
  units i := i.elim0

private abbrev c := RingHom.id ℤ
private abbrev input (p : Fin V.signature.primitiveCount) : V.signature.InputCoordinate p :=
  ⟨(0 : Fin 1), (0 : Fin 1)⟩

private def record (identity : Bool) : SyntaxData V.signature ℤ where
  primitive p _ := if identity then X (input p) else 0
  edge _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)
  frame _ := 1
  frameInverse _ := 1
  parameter i := i.elim0

private theorem noFixedSort (s : Fin V.carrierCount) (h : V.signature.fixedSort s) : False :=
  h.elim False.elim False.elim

private theorem noFrame (a : Fin V.signature.fixedCount) : False :=
  ((Finite.equivFin V.FrameIndex).symm a).1.property

private def charts : L.PartIChartTranslation g where
  coordinate s h _ := (noFixedSort s.val h).elim
  vectorOfCoordinates s h := (noFixedSort s.val h).elim

open SHIGURE in
private theorem noLaw {v : Fin V.vertexCount} (n : (L.partILocalTheory v).LawName) : False := by
  rcases n.down with ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ <;> exact i.elim0

open SHIGURE in
private def variablesApplicationDefined {P : Theory} {Γ : List P.signature.SortType}
    (f : P.signature.Total) (ρ : Renaming (P.signature.totalArity f).inputs Γ)
    (args : ∀ {s}, Var (P.signature.totalArity f).inputs s → Term P.signature Γ s)
    (hargs : ∀ {s} (i : Var (P.signature.totalArity f).inputs s), args i = .var (ρ i)) :
    Derivation P .truth (Term.app (.total f) args).defined := by
  let op : Operation P.signature := .total f
  have totality := Derivation.graph (T := P) (.totality f)
  rw [GraphAxiom.toLaw_totality] at totality
  have hasOutput := totality.rename ρ
  rw [Formula.rename_truth, GraphAxiom.hasOutput_eq_ex_graph, Formula.rename_ex,
    Formula.rename_atom, Atomic.rename_graph] at hasOutput
  have graph := (Derivation.primitiveGraph (T := P) op (fun i => .there (ρ i)) .here).2.existsMono
  have truth : Derivation P .truth (Term.app (.total f) (fun i => .var (ρ i))).defined :=
    Derivation.cut hasOutput graph
  have same : (fun {s} (i : Var (P.signature.totalArity f).inputs s) => args i) =
      fun {s} i => .var (ρ i) := by
    funext s i
    exact hargs i
  rw [same]
  exact truth

open SHIGURE in
private def zeroDerivations : L.PartIInterpretationDerivations g charts where
  total := by
    intro p
    cases p with
    | inl b =>
      cases b with
      | vectorZero s =>
        apply variablesApplicationDefined (P := L.partILocalTheory (V.target g)) (f := Sum.inl (.vectorZero (V.onSort g s))) (fun i => i)
        intro _ i
        nomatch i
      | vectorAdd s =>
        apply variablesApplicationDefined (P := L.partILocalTheory (V.target g)) (f := Sum.inl (.vectorAdd (V.onSort g s))) (fun i => i)
        intro _ i
        cases i with
        | here => rfl
        | there i => cases i with
          | here => rfl
          | there i => nomatch i
      | vectorSmul s =>
        apply variablesApplicationDefined (P := L.partILocalTheory (V.target g)) (f := Sum.inl (.vectorSmul (V.onSort g s))) (fun i => i)
        intro _ i
        cases i with
        | here => rfl
        | there i => cases i with
          | here => rfl
          | there i => nomatch i
      | scalarConstant a =>
        apply variablesApplicationDefined (P := L.partILocalTheory (V.target g)) (f := Sum.inl (.scalarConstant a)) (fun i => i)
        intro _ i
        nomatch i
      | scalarParameter i _ => exact i.elim0
      | scalarAdd =>
        apply variablesApplicationDefined (P := L.partILocalTheory (V.target g)) (f := Sum.inl .scalarAdd) (fun i => i)
        intro _ i
        cases i with
        | here => rfl
        | there i => cases i with
          | here => rfl
          | there i => nomatch i
      | scalarMul =>
        apply variablesApplicationDefined (P := L.partILocalTheory (V.target g)) (f := Sum.inl .scalarMul) (fun i => i)
        intro _ i
        cases i with
        | here => rfl
        | there i => cases i with
          | here => rfl
          | there i => nomatch i
      | coordinate s h _ => exact (noFixedSort s.val h).elim
      | vectorOfCoordinates s h => exact (noFixedSort s.val h).elim
    | inr p =>
      apply variablesApplicationDefined (P := L.partILocalTheory (V.target g))
        (f := Sum.inl (.vectorZero (V.onSort g (V.sourceOutput ⟨g,p.val⟩)))) (fun i => nomatch i)
      intro _ i
      nomatch i
  quantity q := Bool.noConfusion q.down.property
  law n := by
    exact (noLaw n).elim

private def interpretation (j : Fin V.generatorCount) :
    SHIGURE.Interpretation (L.partILocalTheory (V.source j)) (L.partILocalTheory (V.target j)) :=
  L.partIInterpretation g charts zeroDerivations

private theorem one_run {m n : ℕ} (hm : m = 1) (hn : n = 1)
    {S : Type} [CommRing S] [Algebra ℤ S] (x : S) :
    (retypeLinear hm hn (NaturalLinearMap.ofMatrix (1 : Matrix (Fin 1) (Fin 1) ℤ))).run
      (fun _ => x) = fun _ => x := by
  subst m n
  change ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (algebraMap ℤ S)).mulVec (fun _ => x) = _
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

private theorem typed_arrow_const (e : V.signature.TypedArrow)
    {S : Type} [CommRing S] [Algebra ℤ S] (x : S) :
    ((record false).evaluate.typedArrow e).run (fun _ => x) = fun _ => x := by
  rcases e with e | a | a
  · exact one_run (V.signature.typedRank_original (V.signature.source e))
      (V.signature.typedRank_original (V.signature.target e)) x
  · exact (noFrame a).elim
  · exact (noFrame a).elim

private theorem path_constant {S : Type} [CommRing S] [Algebra ℤ S]
    {a b : Vertex V.signature} (p : Quiver.Path a b) (x : S) :
    (Paths.lift (arrowModel (record false).evaluate S)).map p (fun _ => x) = fun _ => x := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    cases e with
    | named n =>
      rw [Paths.lift_cons]
      change ((record false).evaluate.typedArrow (V.signature.typedArrowEquiv.symm n)).run
        ((Paths.lift (arrowModel (record false).evaluate S)).map p (fun _ => x)) = _
      rw [ih]
      exact typed_arrow_const _ x

private theorem state_equations : L.Equations c (record false).evaluate := by
  refine ⟨fun i => i.elim0, ?_⟩
  intro r S _ _ x
  let s := r.2
  let p := relation.expand s
  let e : Fin (V.signature.typedShape.rank (V.signature.originalSort s.val)) ≃ Fin 1 :=
    finCongr (V.signature.typedRank_original s.val)
  let j := e.symm (0 : Fin 1)
  have x_const : x (0 : Fin 1) = fun _ => x (0 : Fin 1) j := by
    funext i
    exact congrArg (x (0 : Fin 1)) (e.injective (Subsingleton.elim (e i) (e j)))
  change (record false).evaluate.evalTyped c x (pathTerm (.variable (0 : Fin 1)) p.lhs) =
    (record false).evaluate.evalTyped c x (pathTerm (.variable (0 : Fin 1)) p.rhs)
  rw [eval_pathTerm, eval_pathTerm]
  change (Paths.lift (arrowModel (record false).evaluate S)).map p.lhs (x (0 : Fin 1)) =
    (Paths.lift (arrowModel (record false).evaluate S)).map p.rhs (x (0 : Fin 1))
  rw [x_const]
  exact (path_constant p.lhs _).trans (path_constant p.rhs _).symm

private theorem state_admissible : SemanticAdmissible L.presentation c (record false).evaluate := by
  apply (L.semantic_iff c _).mpr
  refine ⟨⟨?_, state_equations, ?_, fun i => i.property.elim, fun _ _ _ a => (noFrame a).elim,
    fun i => i.1.property.elim, ⟨fun i => i.1.property.elim, fun i => i.property.elim, fun i => (noFrame i.val).elim⟩,
    fun i => i.elim0, NativeTyping.Source.empty_holds c _, fun i => i.elim0,
    ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.2.val.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
  · rw [coefficients_evaluate]
    intro f j ν h
    change coeff ν (0 : MvPolynomial (V.signature.InputCoordinate f) ℤ) = 0
    exact coeff_zero ν
  · intro i S _ _ x
    change ((V.component i.1 (V.sourceOutput i)).natural (record false).evaluate).run
        (fun j => aeval x (0 : MvPolynomial (V.signature.InputCoordinate i.2.val) ℤ)) = 0
    simpa only [map_zero] using ((V.component i.1 (V.sourceOutput i)).natural (record false).evaluate).run.map_zero

open SHIGURE in
private def separatingModel : Model (L.partILocalTheory (V.source g)) :=
  ⟨partIStructure (T := ℤ) c (record true).evaluate, fun n => (noLaw n).elim⟩

open SHIGURE in
private theorem total_structure_heq {σ : Signature} {M N : Structure σ} (e : M = N) (o : σ.Total)
    (x : Assignment M.carrier (σ.totalArity o).inputs)
    (y : Assignment N.carrier (σ.totalArity o).inputs) (xy : HEq x y) :
    HEq (M.total o x) (N.total o y) := by
  cases e
  cases xy
  rfl

open SHIGURE in
private theorem generator_not_identity :
    ¬ (interpretation g).Equivalent (Interpretation.identity (L.partILocalTheory (V.source g))) := by
  intro same
  let u := L.partIInterpretation g charts zeroDerivations
  change u.Equivalent (Interpretation.identity (L.partILocalTheory (V.source g))) at same
  have pullbacks := Interpretation.pullback_eq_of_equivalent same
  let A := (u.pullback.obj separatingModel).obj
  have e : A = separatingModel.obj := by
    change (u.pullback.obj separatingModel).obj = separatingModel.obj
    rw [pullbacks, Interpretation.pullback_identity]
    all_goals rfl
  let o : (L.partILocalTheory (V.source g)).signature.Total := .inr ⟨f, rfl⟩
  let Γ := ((L.partILocalTheory (V.source g)).signature.totalArity o).inputs
  let x : Assignment separatingModel.obj.carrier Γ :=
    Assignment.cons (fun _ => (1 : ℤ)) Assignment.empty
  let h := congrArg (fun M : Structure (L.partILocalTheory (V.source g)).signature =>
    Assignment M.carrier Γ) e.symm
  let y : Assignment A.carrier Γ := cast h x
  have states : A.total o y = separatingModel.obj.total o x :=
    eq_of_heq (total_structure_heq e o y x (cast_heq h x))
  have graph := (A.graph_total_iff o y _).mpr states
  have translated := (u.pullback_graph_iff separatingModel.obj separatingModel.property
    (.total o) y (separatingModel.obj.total o x)).mp graph
  let t := L.partIPrimitiveReplacement g f
  let args := Assignment.mapSorts (X := separatingModel.obj.carrier) (Γ := Γ) u.onSort y
  letI : IsEmpty (L.partILocalTheory (V.source g)).signature.Partial :=
    V.partISignature_isEmptyPartial (V.source g) ℤ
  have value := SHIGURE.Term.evaluates_unique separatingModel.obj t args translated
    (SHIGURE.Term.evaluates_totalValue separatingModel.obj t args)
  have zero : t.totalValue separatingModel.obj args = (0 : Fin 1 → ℤ) :=
    L.partIPrimitiveReplacement_value g f c (record true).evaluate args
  have one : separatingModel.obj.total o x (0 : Fin 1) = 1 := by
    change aeval (fun z : V.signature.InputCoordinate f.val =>
      x (finVar (V.partIPrimitiveInput (V.source g) f) z.1) z.2) (X (input f.val)) = 1
    exact (aeval_X _ _).trans rfl
  exact one_ne_zero (one.symm.trans (congrFun (value.trans zero) (0 : Fin 1)))

/-- Identity interpretations satisfy the same nonempty defining relation. -/
theorem identity_translation_respects :
    RespectsTheoryRelations L.partILocalTheory
      (fun j => SHIGURE.Interpretation.identity (L.partILocalTheory (V.source j))) L.relation := by
  intro i
  exact SHIGURE.Interpretation.comp_id _

/-- The actual coefficient candidate meets every state equation and cannot
give a fixed theory diagram with its independently specified zero translation. -/
theorem state_candidate_fails_theory_relation :
    SemanticAdmissible L.presentation c (record false).evaluate ∧
      ¬ RespectsTheoryRelations L.partILocalTheory interpretation L.relation := by
  refine ⟨state_admissible, fun respects => ?_⟩
  apply generator_not_identity
  exact (SHIGURE.Interpretation.comp_id (interpretation g)).symm.trans (respects (0 : Fin 1))


private abbrev preservingDeclarations : Declarations V ℤ :=
  { L with translation := fun i => .written (.primitive ⟨i.2.val, i.2.property⟩ (fun j => .var j)) }

private def preservingCharts (j : Fin V.generatorCount) :
    preservingDeclarations.PartIChartTranslation j where
  coordinate s h _ := (noFixedSort s.val h).elim
  vectorOfCoordinates s h := (noFixedSort s.val h).elim

open SHIGURE

private abbrev preservingTheory := preservingDeclarations.partILocalTheory (V.source g)

private theorem applications_eq {σ : Signature} {Γ : List σ.SortType} {op : Operation σ}
    {l r : ∀ {s}, Var op.arity.inputs s → SHIGURE.Term σ Γ s}
    (same : ∀ {s} (i : Var op.arity.inputs s), l i = r i) :
    SHIGURE.Term.app op l = SHIGURE.Term.app op r := by
  have args : (fun {s} (i : Var op.arity.inputs s) => l i) = fun {s} i => r i := by
    funext s i
    exact same i
  rw [args]

private theorem preservingSortMap : partISortMap g = (id : preservingTheory.signature.SortType → _) := by
  funext s
  cases s <;> rfl

private theorem preservingTerms (op : Operation preservingTheory.signature) :
    HEq ((preservingDeclarations.partITranslation g (preservingCharts g)).operation op)
      ((SHIGURE.Translation.identity preservingTheory.signature).operation op) := by
  cases op
  case quantity q => exact (Bool.noConfusion q.down.property : False).elim
  case partialOp p => exact p.elim
  case' total p => cases p
  case' total.inl b => cases b
  case total.inl.scalarParameter i _ => exact i.elim0
  case total.inl.coordinate s h j => exact (noFixedSort s.val h).elim
  case total.inl.vectorOfCoordinates s h => exact (noFixedSort s.val h).elim
  all_goals
    apply heq_of_eq
    apply applications_eq
    intro _ i
    cases i <;> first
    | rfl
    | rename_i rest
      cases rest <;> first
      | rfl
      | rename_i tail
        cases tail

private def totalityOfIdentityTerms {P : Theory} {m : P.signature.SortType → P.signature.SortType}
    (sorts : m = id) (tr : SHIGURE.Translation P.signature P.signature m)
    (terms : ∀ op, HEq (tr.operation op) ((SHIGURE.Translation.identity P.signature).operation op))
    (p : P.signature.Total) : Derivation P .truth (tr.operation (.total p)).defined := by
  cases sorts
  rw [eq_of_heq (terms (.total p))]
  exact (Interpretation.identity P).total p

private def preservingDerivations (j : Fin V.generatorCount) :
    preservingDeclarations.PartIInterpretationDerivations j (preservingCharts j) := by
  obtain rfl : j = g := Subsingleton.elim _ _
  refine ⟨totalityOfIdentityTerms (P := preservingTheory) preservingSortMap _ preservingTerms, ?_, ?_⟩
  · intro q
    exact (Bool.noConfusion q.down.property : False).elim
  · intro n
    exact (noLaw (v := V.source g) n).elim

private theorem translationEquivalentOfIdentityTerms {P : Theory}
    {m : P.signature.SortType → P.signature.SortType} (sorts : m = id)
    (tr : SHIGURE.Translation P.signature P.signature m)
    (terms : ∀ op, HEq (tr.operation op) ((SHIGURE.Translation.identity P.signature).operation op))
    (noRel : IsEmpty P.signature.Rel) (noPartial : IsEmpty P.signature.Partial) :
    SHIGURE.Translation.Equivalent (S := P) (T := P) (sorts ▸ tr) (SHIGURE.Translation.identity P.signature) := by
  cases sorts
  refine ⟨?_, fun r => (noRel.false r).elim, fun p => (noPartial.false p).elim⟩
  intro op
  rw [eq_of_heq (terms op)]
  exact Derivation.Equivalent.refl _

private theorem preservingInterpretationIdentity :
    (preservingDeclarations.partIInterpretation g (preservingCharts g) (preservingDerivations g)).Equivalent
      (Interpretation.identity preservingTheory) := by
  refine Interpretation.Equivalent.of_translation preservingSortMap ?_
  exact translationEquivalentOfIdentityTerms preservingSortMap _ preservingTerms
    ⟨fun r => nomatch r⟩ ⟨fun p => nomatch p⟩

private theorem preservingRelation : RespectsTheoryRelations preservingDeclarations.partILocalTheory
    (fun j => preservingDeclarations.partIInterpretation j (preservingCharts j) (preservingDerivations j))
    preservingDeclarations.relation := by
  intro i
  change ((preservingDeclarations.partIInterpretation g (preservingCharts g) (preservingDerivations g)).comp
      (Interpretation.identity preservingTheory)).Equivalent (Interpretation.identity preservingTheory)
  exact (Interpretation.comp_id _).trans preservingInterpretationIdentity

private def preservingDiagram : Declarations.InterpretedDiagram (V := V) (k := ℤ) where
  declarations := preservingDeclarations
  charts := preservingCharts
  derivations := preservingDerivations
  theoryRelations := preservingRelation

private theorem preservingAdmissible :
    SemanticAdmissible preservingDeclarations.presentation c (record false).evaluate := by
  obtain ⟨h, extra⟩ := (L.semantic_iff c _).mp state_admissible
  refine (preservingDeclarations.semantic_iff c _).mpr
    ⟨⟨h.degree, ⟨h.equations.vectors, h.equations.paths⟩, ?_, h.strict, h.frames,
      h.fixedArrows, h.referenceAndShared, h.scalar, h.native, h.fixedPathSquares,
      ⟨fun i => i.elim0, fun i => i.elim0⟩, h.parameters⟩, extra⟩
  intro i S _ _ x
  have zero (p : Fin V.primitiveCount) (j : Fin (V.rank (V.output p)))
      (z : V.signature.InputCoordinate p → S) :
      ((record false).evaluate.primitive p j).run z = 0 :=
    show aeval z (0 : MvPolynomial (V.signature.InputCoordinate p) ℤ) = 0 from map_zero (aeval z)
  simp only [Replacement.value, TargetTerm.value, zero]
  exact ((V.component i.1 (V.sourceOutput i)).natural (record false).evaluate).run.map_zero

private def preservingCandidate : SyntaxObject preservingDeclarations.presentation c :=
  ⟨record false, fun i => i.elim0, (preservingDeclarations.syntax_iff c _ _).mpr
    ⟨(preservingDeclarations.semantic_iff c _).mp preservingAdmissible, fun i => i.elim0⟩⟩

private def preservingExpression :
    SyntaxGroupoid (PolynomialRules.presentation preservingDeclarations.presentation c) :=
  ⟨⟨⟨PolynomialRules.candidateOfWritten preservingDeclarations.presentation c
    (PolynomialRules.writeRecord preservingDeclarations.presentation c preservingCandidate)⟩⟩⟩

/-- The original unary primitive is preserved by the genuine generator interpretation.
The same zero candidate evaluates in its own rule presentation, and its actual
diagram on the original quotient sends the defining loop to the identity theory arrow. -/
theorem actual_candidate_respects_theory_relation :
    RespectsTheoryRelations preservingDeclarations.partILocalTheory
      (fun j => preservingDeclarations.partIInterpretation j (preservingCharts j) (preservingDerivations j))
      preservingDeclarations.relation ∧
    ((PolynomialRules.actualEvaluation preservingDeclarations.presentation c).obj
      preservingExpression).val = (record false).evaluate ∧
    ((preservingDiagram.actualIndexDiagram c preservingExpression ℤ).map
      ((CategoryTheory.Quotient.functor (IndexRel preservingDeclarations.relation)).map loop.indexPath)).1 =
      𝟙 preservingTheory := by
  refine ⟨preservingRelation, ?_, ?_⟩
  · exact congrArg Subtype.val
      (PolynomialRules.eval_written_normal preservingDeclarations.presentation c preservingCandidate)
  · change ((preservingDiagram.actualIndexDiagram c preservingExpression ℤ).map
      ((CategoryTheory.Quotient.functor (IndexRel preservingDiagram.declarations.relation)).map
        loop.indexPath)).1 = 𝟙 preservingTheory
    have same := (Theory.ofInterpretation_eq_iff _ _).mpr (preservingRelation (0 : Fin 1))
    exact (preservingDiagram.actualIndexDiagram_theory c preservingExpression ℤ loop).trans
      (same.trans (Theory.ofInterpretation_id preservingTheory))

end SHIGURE.ConstrainedChanges.PolynomialCandidates.TheoryRelationExamples
