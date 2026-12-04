import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartIStateMaps
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceModels

/-! # A closed genuine interpretation with a required original scalar Law

A loop has one original rank-one carrier, one nullary primitive, and one
retained parameter. The single ordinary scalar Law requires the parameter
to be one. The canonical scalar translations keep the two closed terms.
The fixed interpretation uses the actual required Law of the target
theory, then acts on a closed expression of the original rule system.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.PartIRequiredScalarExamples

open MvPolynomial WrittenDiagram VertexSignatures
open SHIGURE.SemanticChanges

private abbrev V : VertexSignatures where
  vertexCount := 1
  carrierCount := 1
  sortOwner _ := .privateAt 0
  rank _ := 1
  primitiveCount := 1
  primitiveOwner _ := .privateAt 0
  arity _ := 0
  input _ := Fin.elim0
  output _ := 0
  degree _ := 0
  kind _ := false
  inputAt _ _ _ i := i.elim0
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
  parameterCount := 1
  parameterAt _ _ := True

private abbrev g : Fin V.generatorCount := 0
private abbrev s : V.SortAt (V.source g) := ⟨0, rfl⟩
private abbrev c := RingHom.id ℤ

private abbrev ordinary : ScalarLaw V.signature ℤ where
  variableCount := 0
  lawContext := Fin.elim0
  left := .variable (.parameter (0 : Fin 1))
  right := .scalar 1

private abbrev L : Declarations V ℤ where
  translation i := .written (.primitive i.2 (fun a => a.elim0))
  parameterTranslation i := partIApplyBuiltin (.scalarParameter i.2.val trivial) .empty
  strict a := a.property.elim
  referenceValue a := a.1.property.elim
  referenceArrow a := a.1.property.elim
  vectorLawCount := 0
  vectorLaw := Fin.elim0
  scalarLawCount := 1
  scalarLawVertex _ := V.source g
  scalarLaw _ := ordinary
  scalarLawSupported _ := ⟨fun i => i.elim0, trivial, trivial⟩
  relationCount := 0
  relation := Fin.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0

private abbrev P := L.partILocalTheory (V.source g)

private def occurrence : L.ScalarLawAt (V.source g) :=
  ⟨0, rfl⟩

private def name : P.LawName := L.scalarPartILawName _ occurrence

private theorem only_name (n : P.LawName) : n = name := by
  obtain ⟨n⟩ := n
  rcases n with ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | i | ⟨i, _⟩
  · exact i.elim0
  · exact i.elim0
  · exact i.elim0
  · have same : i = occurrence := Subtype.ext (Subsingleton.elim _ _)
    cases same
    rfl
  · exact i.elim0

private theorem noFixedSort (a : Fin V.carrierCount) : ¬ V.signature.fixedSort a := by
  change ¬ (False ∨ False)
  exact fun h => Or.elim h False.elim False.elim

private def charts : L.PartIChartTranslation g where
  coordinate a h _ := (noFixedSort a.val h).elim
  vectorOfCoordinates a h := (noFixedSort a.val h).elim

private def lhs : SHIGURE.Term P.signature [] none :=
  partIApplyBuiltin (.scalarParameter (0 : Fin 1) trivial) .empty

private def rhs : SHIGURE.Term P.signature [] none :=
  partIApplyBuiltin (.scalarConstant (1 : ℤ)) .empty

private theorem written_law : P.law name = SHIGURE.Law.equality lhs rhs := by
  calc
    P.law name = (L.scalarLocalLaw (V.source g) occurrence).partILaw :=
      L.law_scalarPartILawName _ occurrence
    _ = SHIGURE.Law.equality lhs rhs := by
      simp only [Declarations.scalarLocalLaw, ScalarLawCompiler.localLaw, LocalScalarLaw.partILaw,
        ScalarLawCompiler.formulaToLocal, ScalarLawCompiler.probeToLocal, ordinary, TargetScalar.toPartI]
      all_goals
        change SHIGURE.Law.equality
          (partIApplyBuiltin (.scalarParameter (0 : Fin 1) trivial) .empty : SHIGURE.Term P.signature [] none)
          (partIApplyBuiltin (.scalarConstant (1 : ℤ)) .empty) = SHIGURE.Law.equality lhs rhs
        rfl

private theorem lhs_translated : (L.partITranslation g charts).term lhs = lhs := by
  let op : SHIGURE.Operation P.signature := .total (.inl (.scalarParameter 0 trivial))
  change SHIGURE.Term.app op _ = SHIGURE.Term.app op _
  congr 1
  all_goals
    funext t i
    nomatch i

private theorem rhs_translated : (L.partITranslation g charts).term rhs = rhs := by
  let op : SHIGURE.Operation P.signature := .total (.inl (.scalarConstant 1))
  change SHIGURE.Term.app op _ = SHIGURE.Term.app op _
  congr 1
  all_goals
    funext t i
    nomatch i

open SHIGURE in
private noncomputable def required_derivation :
    Derivation P
      ((L.partITranslation g charts).formula (P.law name).input)
      ((L.partITranslation g charts).formula (P.law name).conclusion) := by
  let tr := L.partITranslation g charts
  let sourceDerivation (law : Law P.signature) : Type :=
    Derivation P law.input law.conclusion
  have derivation : Derivation P .truth (Formula.termEq lhs rhs) :=
    Eq.mp (congrArg sourceDerivation written_law) (Derivation.required (T := P) name)
  have equivalent : Derivation.Equivalent P
      (Formula.termEq (tr.term lhs) (tr.term rhs)) (tr.formula (Formula.termEq lhs rhs)) := by
    rw [Formula.termEq_eq_ex, Formula.termEq_eq_ex, Translation.formula_ex, Translation.formula_conj]
    exact (Derivation.Equivalent.conj (tr.graph_equivalent lhs) (tr.graph_equivalent rhs)).ex
  rw [show tr.term lhs = lhs from lhs_translated, show tr.term rhs = rhs from rhs_translated] at equivalent
  let targetDerivation (law : Law P.signature) : Type :=
    Derivation P (tr.formula law.input) (tr.formula law.conclusion)
  have translated : Derivation P .truth (tr.formula (Formula.termEq lhs rhs)) :=
    Derivation.cut derivation (Classical.choice equivalent.forward)
  exact Eq.mpr (congrArg targetDerivation written_law) translated

open SHIGURE in
private def variablesApplicationDefined {U : Theory} {Γ : List U.signature.SortType}
    (f : U.signature.Total) (ρ : Renaming (U.signature.totalArity f).inputs Γ)
    (args : ∀ {a}, Var (U.signature.totalArity f).inputs a → Term U.signature Γ a)
    (hargs : ∀ {a} (i : Var (U.signature.totalArity f).inputs a), args i = .var (ρ i)) :
    Derivation U .truth (Term.app (.total f) args).defined := by
  let op : Operation U.signature := .total f
  have totality := Derivation.graph (T := U) (.totality f)
  rw [GraphAxiom.toLaw_totality] at totality
  have hasOutput := totality.rename ρ
  rw [Formula.rename_truth, GraphAxiom.hasOutput_eq_ex_graph, Formula.rename_ex,
    Formula.rename_atom, Atomic.rename_graph] at hasOutput
  have graph := (Derivation.primitiveGraph (T := U) op (fun i => .there (ρ i)) .here).2.existsMono
  have truth : Derivation U .truth (Term.app (.total f) (fun i => .var (ρ i))).defined :=
    Derivation.cut hasOutput graph
  have same : (fun {a} (i : Var (U.signature.totalArity f).inputs a) => args i) =
      fun {a} i => .var (ρ i) := by
    funext a i
    exact hargs i
  rw [same]
  exact truth

open SHIGURE in
private noncomputable def derivations : L.PartIInterpretationDerivations g charts where
  total := by
    intro p
    cases p with
    | inl b =>
      cases b with
      | vectorZero a =>
        apply variablesApplicationDefined (U := P) (f := Sum.inl (.vectorZero a)) (fun i => i)
        intro _ i
        nomatch i
      | vectorAdd a =>
        apply variablesApplicationDefined (U := P) (f := Sum.inl (.vectorAdd a)) (fun i => i)
        intro _ i
        cases i with
        | here => rfl
        | there i => cases i with
          | here => rfl
          | there i => nomatch i
      | vectorSmul a =>
        apply variablesApplicationDefined (U := P) (f := Sum.inl (.vectorSmul a)) (fun i => i)
        intro _ i
        cases i with
        | here => rfl
        | there i => cases i with
          | here => rfl
          | there i => nomatch i
      | scalarConstant a =>
        apply variablesApplicationDefined (U := P) (f := Sum.inl (.scalarConstant a)) (fun i => i)
        intro _ i
        nomatch i
      | scalarParameter a present =>
        apply variablesApplicationDefined (U := P) (f := Sum.inl (.scalarParameter a present)) (fun i => i)
        intro _ i
        nomatch i
      | scalarAdd =>
        apply variablesApplicationDefined (U := P) (f := Sum.inl .scalarAdd) (fun i => i)
        intro _ i
        cases i with
        | here => rfl
        | there i => cases i with
          | here => rfl
          | there i => nomatch i
      | scalarMul =>
        apply variablesApplicationDefined (U := P) (f := Sum.inl .scalarMul) (fun i => i)
        intro _ i
        cases i with
        | here => rfl
        | there i => cases i with
          | here => rfl
          | there i => nomatch i
      | coordinate a h _ => exact (noFixedSort a.val h).elim
      | vectorOfCoordinates a h => exact (noFixedSort a.val h).elim
    | inr p =>
      apply variablesApplicationDefined (U := P) (f := Sum.inr p) (fun i => i)
      intro _ i
      nomatch i
  quantity q := Bool.noConfusion q.down.property
  law n := by
    have same := only_name n
    subst n
    exact required_derivation

/-- The loop is a genuine Part I interpretation of its nonempty original scalar Law theory. -/
def requiredScalarInterpretation : SHIGURE.Interpretation
    (L.partILocalTheory (V.source g)) (L.partILocalTheory (V.target g)) :=
  L.partIInterpretation g charts derivations

private abbrev interpreted : Declarations.InterpretedDiagram (V := V) (k := ℤ) where
  declarations := L
  charts a := by
    obtain rfl : a = g := Subsingleton.elim _ _
    exact charts
  derivations a := by
    obtain rfl : a = g := Subsingleton.elim _ _
    exact derivations
  theoryRelations := fun i => i.elim0

private def datum : SyntaxData V.signature ℤ where
  primitive _ _ := C 1
  edge _ := (1 : Matrix (Fin 1) (Fin 1) ℤ)
  frame _ := 1
  frameInverse _ := 1
  parameter _ := 1

private def noFrame (a : Fin V.signature.fixedCount) : False :=
  ((Finite.equivFin V.FrameIndex).symm a).1.property

private theorem state_id {T : Type} [CommRing T] [Algebra ℤ T]
    (a : V.SortAt (V.source g)) (x : Fin 1 → T) :
    ((V.component g a).natural datum.evaluate).run x = x := by
  funext j
  rw [ComponentAt.natural, retypeLinear_apply]
  change (((1 : Matrix (Fin 1) (Fin 1) ℤ).map (algebraMap ℤ T)).mulVec x) j = x j
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

private theorem target_square (i : V.PreservationIndex) : V.TargetSquare i (L.translation i) c datum.evaluate := by
  obtain ⟨a, p⟩ := i
  have same : a = g := Subsingleton.elim _ _
  subst a
  intro T _ _ x
  funext j
  let i : V.PreservationIndex := ⟨g, p⟩
  change ((V.component g (V.sourceOutput i)).natural datum.evaluate).run
    (fun j => (datum.evaluate.primitive p.val j).run x) j =
      (datum.evaluate.primitive p.val j).run _
  rw [state_id]
  change aeval x (C (1 : ℤ)) = aeval (_ : V.signature.InputCoordinate p.val → T) (C (1 : ℤ))
  simp only [aeval_C]

private theorem admissible : SemanticAdmissible L.presentation c datum.evaluate := by
  apply (L.semantic_iff c _).mpr
  refine ⟨?_, fun i => i.elim0, fun i => i.elim0⟩
  exact {
    degree := by
      rw [coefficients_evaluate]
      intro p j ν hν
      letI : IsEmpty (V.signature.InputCoordinate p) := ⟨fun i => i.1.elim0⟩
      have zero : ν = 0 := Subsingleton.elim _ _
      simp [zero] at hν
    equations := ⟨fun i => i.elim0, fun i => i.1.elim0⟩
    preservation := target_square
    strict := fun i => i.property.elim
    frames := fun _ _ _ a => (noFrame a).elim
    fixedArrows := fun i => i.1.property.elim
    referenceAndShared := ⟨fun i => i.1.property.elim, fun i => i.property.elim, fun i => i.property.elim⟩
    scalar := fun _ _ _ _ _ => rfl
    native := NativeTyping.Source.empty_holds c _
    fixedPathSquares := fun i => i.elim0
    localLaws := ⟨fun i => i.elim0, fun i => i.elim0⟩
    parameters := fun _ _ _ _ => rfl }

private def array : SyntaxObject L.presentation c :=
  ⟨datum, Fin.elim0, (L.syntax_iff c _ _).mpr
    ⟨(L.semantic_iff c _).mp admissible, fun i => i.elim0⟩⟩

private def candidate : SyntaxGroupoid (PolynomialRules.presentation L.presentation c) :=
  ⟨⟨⟨PolynomialRules.candidateOfWritten L.presentation c
    (PolynomialRules.writeRecord L.presentation c array)⟩⟩⟩

/-- The actual pullback of the closed rule expression satisfies the original
scalar Law by the genuine interpretation and the source LawName. -/
theorem actual_required_scalar_law :
    let M := L.actual_partIGeneratorPullback g charts derivations c candidate ℤ
    (P.law name).Holds M.obj :=
  (L.actual_partIGeneratorPullback g charts derivations c candidate ℤ).property name

/-- The very same closed candidate gives a nonzero actual Part I state map. -/
theorem actual_required_scalar_state_map :
    (interpreted.actualStateMap g c candidate ℤ).onSort (V.vectorSort (V.source g) s)
      (fun _ : Fin 1 => (1 : ℤ)) (0 : Fin 1) = 1 := by
  have evalRecord : ((PolynomialRules.actualEvaluation L.presentation c).obj candidate).val =
      datum.evaluate :=
    congrArg Subtype.val (PolynomialRules.eval_written_normal L.presentation c array)
  change ((V.component g s).natural ((PolynomialRules.actualEvaluation L.presentation c).obj candidate).val).run
    (S := ℤ) (fun _ => 1) (0 : Fin 1) = 1
  rw [evalRecord, state_id]

private abbrev noAuthoredCharts : LiteralAuthoredCharts L.native where
  declared _ _ := False
  read _ _ _ h := h.1.elim
  assemble _ _ h := h.1.elim

private abbrev originalScalarSource : NamedSource V ℤ where
  geometry := L.namedGeometry (fun i => i.1.property.elim)
  charts := noAuthoredCharts
  replacements := LiteralGeneratorTerms.ofSupported L.translation L.parameterTranslation
    (fun _ => ⟨trivial, fun j => nomatch j⟩)
    (fun _ => ⟨trivial, fun j => nomatch j⟩)
  coordinates := CoordinateConditions.empty _ _
  namedLawCount := 1
  namedLawVertex _ := 0
  namedLaw _ :=
    ⟨0, Fin.elim0, none,
      selectNamedTerm (C := noAuthoredCharts.declared) lhs ⟨trivial, fun i => nomatch i⟩,
      selectNamedTerm (C := noAuthoredCharts.declared) rhs ⟨trivial, fun i => nomatch i⟩⟩

private abbrev originalScalarName :=
  originalScalarSource.originalLawName (V.source g) ⟨0,rfl⟩

/-- The two original required scalar terms are retained as literal named
syntax; their coefficient writing is exactly the original pair. -/
theorem original_required_scalar_terms :
    liftNamedTerm (originalScalarSource.namedLaw (0 : Fin 1)).lhs = lhs ∧
      liftNamedTerm (originalScalarSource.namedLaw (0 : Fin 1)).rhs = rhs :=
  ⟨liftNamedTerm_selectNamedTerm _ _, liftNamedTerm_selectNamedTerm _ _⟩

/-- The migrated occurrence supplies its actual original required derivation,
rather than a coefficient-only side condition. -/
def original_required_scalar_derivation :
    Derivation (originalScalarSource.namedTheory (V.source g))
      ((originalScalarSource.namedTheory (V.source g)).law originalScalarName).input
      ((originalScalarSource.namedTheory (V.source g)).law originalScalarName).conclusion :=
  Derivation.required originalScalarName

end SHIGURE.ConstrainedChanges.PolynomialCandidates.PartIRequiredScalarExamples
