import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCompleteChartPresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRuleNormalization

/-! # A private chart can move along a generator

The candidate matrix is minus one. Negating the readout and the
assembly is precisely the authored translation for this example.
The same metadata without authored chart operations only fixes
comparisons. The local scalar Law then permits the zero state matrix.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.AuthoredChartExamples

open SHIGURE SHIGURE.SemanticChanges WrittenDiagram VertexSignatures

private abbrev V : VertexSignatures where
  vertexCount := 1
  carrierCount := 1
  sortOwner _ := .privateAt 0
  rank _ := 1
  primitiveCount := 0
  primitiveOwner := Fin.elim0
  arity := Fin.elim0
  input p := p.elim0
  output := Fin.elim0
  degree := Fin.elim0
  kind := Fin.elim0
  inputAt _ p := p.elim0
  outputAt _ p := p.elim0
  sharedInput p := p.elim0
  sharedOutput p := p.elim0
  generatorCount := 1
  source _ := 0
  target _ := 0
  onSort _ := id
  onShared _ _ h := h.elim
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource _ h := h.elim
  fixedTarget _ h := h.elim
  parameterCount := 0
  coordinateFixed _ := True

private abbrev g : Fin V.generatorCount := 0
private abbrev c := RingHom.id ℤ

private abbrev localLaw : LocalScalarLaw V ℤ where
  vertex := 0
  inputCount := 0
  input := Fin.elim0
  lhs :=
    let s : V.SortAt 0 := ⟨0, rfl⟩
    .coordinateAt s (V.coordinate_is_fixed _ trivial) (.zero s) (0 : Fin 1)
  rhs := .scalar 0

private abbrev base : Declarations V ℤ where
  translation i := i.2.val.elim0
  strict i := i.val.elim0
  referenceValue a := a.1.property.elim
  referenceArrow a := a.1.property.elim
  vectorLawCount := 0
  vectorLaw := Fin.elim0
  scalarLawCount := 0
  scalarLaw := Fin.elim0
  relationCount := 0
  relation := Fin.elim0
  additionalCount := 0
  additional := Fin.elim0
  unitCount := 0
  units := Fin.elim0
  localScalarLawCount := 1
  localScalarLaw _ := localLaw

private def readTerm (s : V.RetainedChart 0) (j : Fin 1) :
    SHIGURE.Term (V.partISignature 0 ℤ) [V.vectorSort 0 s.val] none :=
  partIApplyBuiltin .scalarMul
    (.cons (partIApplyBuiltin (.scalarConstant (-1 : ℤ)) .empty)
      (.cons (partIApplyBuiltin (.coordinate s.val s.property j) (.cons (.var .here) .empty)) .empty))

private def assembleTerm (s : V.RetainedChart 0) :
    SHIGURE.Term (V.partISignature 0 ℤ) (finContext (fun _ : Fin 1 => (none : V.PartISort 0)))
      (V.vectorSort 0 s.val) :=
  partIApplyBuiltin (.vectorSmul s.val)
    (.cons (partIApplyBuiltin (.scalarConstant (-1 : ℤ)) .empty)
      (.cons (partIApplyBuiltin (.vectorOfCoordinates s.val s.property) (.cons (.var .here) .empty)) .empty))

private def charts (enabled : Bool) : V.AuthoredCharts ℤ where
  declared _ _ := enabled = true
  read _ s j _ := readTerm s j
  assemble _ s _ := assembleTerm s
  read_support := by
    intro a s j authored
    refine ⟨True.intro, ?_⟩
    intro _ i
    cases i with
    | here => exact ⟨True.intro, fun z => nomatch z⟩
    | there i =>
      cases i with
      | here =>
        refine ⟨Or.inr authored, ?_⟩
        intro _ z
        cases z with
        | here => trivial
        | there z => nomatch z
      | there i => nomatch i
  assemble_support := by
    intro a s authored
    refine ⟨True.intro, ?_⟩
    intro _ i
    cases i with
    | here => exact ⟨True.intro, fun z => nomatch z⟩
    | there i =>
      cases i with
      | here =>
        refine ⟨Or.inr authored, ?_⟩
        intro _ z
        cases z with
        | here => trivial
        | there z => nomatch z
      | there i => nomatch i

  read_parameters := by
    intro g s j a
    refine ⟨True.intro, ?_⟩
    intro _ i
    cases i with
    | here => exact ⟨True.intro, fun z => nomatch z⟩
    | there i =>
      cases i with
      | here =>
        refine ⟨True.intro, ?_⟩
        intro _ z
        cases z with
        | here => trivial
        | there z => nomatch z
      | there i => nomatch i
  assemble_parameters := by
    intro g s a
    refine ⟨True.intro, ?_⟩
    intro _ i
    cases i with
    | here => exact ⟨True.intro, fun z => nomatch z⟩
    | there i =>
      cases i with
      | here =>
        refine ⟨True.intro, ?_⟩
        intro _ z
        cases z with
        | here => trivial
        | there z => nomatch z
      | there i => nomatch i

private def complete (enabled : Bool) : Declarations.WithAuthoredCharts V ℤ where
  base := base
  charts := charts enabled

private def datum (b : ℤ) : SyntaxData V.signature ℤ where
  primitive f := f.elim0
  edge _ _ _ := b
  frame _ := 1
  frameInverse _ := 1
  parameter := Fin.elim0

private theorem state_value (b : ℤ) (g : Fin V.generatorCount) (s : V.SortAt (V.source g))
    {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) (j : Fin 1) :
    ((V.component g s).natural (datum b).evaluate).run x j = algebraMap ℤ T b * x 0 := by
  rw [ComponentAt.natural, retypeLinear_apply]
  change (∑ i : Fin 1, algebraMap ℤ T b * x i) = _
  rw [Fin.sum_univ_one]

private theorem base_holds (b : ℤ) : SemanticAdmissible base.presentation c (datum b).evaluate := by
  apply (base.semantic_iff c _).mpr
  refine ⟨?_, fun i => i.elim0, fun i => i.elim0⟩
  exact {
    degree := fun i => i.elim0
    equations := ⟨fun i => i.elim0, fun i => i.1.elim0⟩
    preservation := fun i => i.2.val.elim0
    strict := fun i => i.val.elim0
    frames := fun _ _ _ a => ((Finite.equivFin V.FrameIndex).symm a).1.property.elim
    fixedArrows := fun i => i.1.property.elim
    referenceAndShared := ⟨fun i => i.1.property.elim, fun i => i.property.elim, fun i => i.property.elim⟩
    scalar := fun i => i.elim0
    native := NativeTyping.Source.empty_holds c _
    fixedPathSquares := fun i => i.elim0
    localLaws := ⟨fun i => i.elim0, fun _ T _ _ _ => by
      change (0 : T) = algebraMap ℤ T (c 0)
      simp only [map_zero]⟩ }

private theorem moving_holds : (charts true).Holds c (datum (-1)).evaluate := by
  constructor
  · intro ⟨g, s, j, _⟩ T _ _ x
    change x j = algebraMap ℤ T (-1) * ((V.component g s.val).natural (datum (-1)).evaluate).run x j
    rw [state_value, show j = (0 : Fin 1) from Subsingleton.elim _ _]
    simp only [map_neg, map_one, neg_mul, one_mul, neg_neg]
  · intro ⟨g, s, _⟩ T _ _ x
    funext j
    have onlyCoordinate : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst j
    change ((V.component g s.val).natural (datum (-1)).evaluate).run x (0 : Fin 1) =
      algebraMap ℤ T (-1) * x 0
    exact state_value (-1) g s.val x 0

private theorem collapsed_fails : ¬ (charts true).Holds c (datum 0).evaluate := by
  intro h
  let s : V.RetainedChart (V.source g) := ⟨⟨0, rfl⟩, V.coordinate_is_fixed 0 trivial⟩
  let i : (charts true).ReadIndex := ⟨g, s, 0, ⟨rfl, id⟩⟩
  have square := h.1 i ℤ (fun _ => 1)
  change (1 : ℤ) = algebraMap ℤ ℤ (-1) *
    ((V.component g s.val).natural (datum 0).evaluate).run (fun _ => 1) (0 : Fin 1) at square
  have zeroState : ((V.component g s.val).natural (datum 0).evaluate).run (fun _ => (1 : ℤ)) (0 : Fin 1) = 0 :=
    (state_value (T := ℤ) 0 g s.val (fun _ => 1) (0 : Fin 1)).trans (by rw [map_zero, zero_mul])
  rw [zeroState, mul_zero] at square
  exact one_ne_zero square

private theorem lawOnly_holds : (charts false).Holds c (datum 0).evaluate :=
  ⟨fun i => (Bool.noConfusion i.2.2.property.1 : False).elim,
    fun i => (Bool.noConfusion i.2.property.1 : False).elim⟩

private def semantic (enabled : Bool) (b : ℤ) (h : (charts enabled).Holds c (datum b).evaluate) :
    SemanticObject (complete enabled).presentation c :=
  ⟨(datum b).evaluate, ((complete enabled).semantic_iff c _).mpr
    ⟨(base.semantic_iff c _).mp (base_holds b), h⟩⟩

private def closed (enabled : Bool) (b : ℤ) (h : (charts enabled).Holds c (datum b).evaluate) :
    SyntaxGroupoid (PolynomialRules.presentation (complete enabled).presentation c) :=
  let P := (complete enabled).presentation
  let s := extractObject P c (semantic enabled b h)
  ⟨⟨⟨PolynomialRules.candidateOfWritten P c (PolynomialRules.writeRecord P c s)⟩⟩⟩

private theorem closed_value (enabled : Bool) (b : ℤ) (h : (charts enabled).Holds c (datum b).evaluate) :
    ((PolynomialRules.actualEvaluation (complete enabled).presentation c).obj (closed enabled b h)).val =
      (datum b).evaluate := by
  let P := (complete enabled).presentation
  let s := extractObject P c (semantic enabled b h)
  exact (congrArg Subtype.val (PolynomialRules.eval_written_normal P c s)).trans
    (evaluate_coefficients (datum b).evaluate)

/-- The moving private chart is admitted by the actual complete rule
presentation and evaluates to the specified nonidentity state matrix. -/
theorem authored_private_moving_candidate :
    ∃ x : SyntaxGroupoid (PolynomialRules.presentation (complete true).presentation c),
      ((PolynomialRules.actualEvaluation (complete true).presentation c).obj x).val = (datum (-1)).evaluate :=
  ⟨closed true (-1) moving_holds, closed_value true (-1) moving_holds⟩

/-- No actual candidate with the authored readout has the zero state matrix of this record. -/
theorem authored_private_collapse_rejected :
    ¬ ∃ x : SyntaxGroupoid (PolynomialRules.presentation (complete true).presentation c),
      ((PolynomialRules.actualEvaluation (complete true).presentation c).obj x).val = (datum 0).evaluate := by
  rintro ⟨x, equal⟩
  have checked := ((PolynomialRules.actualEvaluation (complete true).presentation c).obj x).property
  rw [equal] at checked
  exact collapsed_fails (((complete true).semantic_iff c _).mp checked).2

/-- Fixing the chart for a local Law alone does not require a nonzero state. -/
theorem law_only_private_zero_candidate :
    ∃ x : SyntaxGroupoid (PolynomialRules.presentation (complete false).presentation c),
      ((PolynomialRules.actualEvaluation (complete false).presentation c).obj x).val = (datum 0).evaluate :=
  ⟨closed false 0 lawOnly_holds, closed_value false 0 lawOnly_holds⟩

private abbrev parameterVertex (declared : Bool) : VertexSignatures :=
  { V with parameterCount := 1, parameterAt := fun _ _ => declared = true }

private def parameterRead (declared : Bool) (present : declared = true) :
    SHIGURE.Term ((parameterVertex declared).partISignature 0 ℤ)
      [(parameterVertex declared).vectorSort 0 ⟨0, rfl⟩] none :=
  partIApplyBuiltin (.scalarParameter 0 present) .empty

/-- A parameter read is rejected in the original authored translation
signature when the target vertex does not declare that parameter. -/
theorem unretained_parameter_rejected :
    ¬ (parameterVertex false).parameterAt 0 (0 : Fin 1) :=
  fun h => Bool.noConfusion h

/-- The same authored term is accepted when its target declares the parameter. -/
theorem retained_parameter_supported : parametersSupported (parameterRead true rfl) :=
  ⟨rfl, fun i => nomatch i⟩

private abbrev scopedVertex : VertexSignatures where
  vertexCount := 2
  carrierCount := 0
  sortOwner i := i.elim0
  rank i := i.elim0
  primitiveCount := 0
  primitiveOwner i := i.elim0
  arity i := i.elim0
  input i := i.elim0
  output i := i.elim0
  degree i := i.elim0
  kind i := i.elim0
  inputAt _ i := i.elim0
  outputAt _ i := i.elim0
  sharedInput i := i.elim0
  sharedOutput i := i.elim0
  generatorCount := 1
  source _ := 0
  target _ := 1
  onSort _ s := s.val.elim0
  onShared _ s := s.val.elim0
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource _ h := h.elim
  fixedTarget _ h := h.elim
  parameterCount := 1
  parameterAt v _ := v = 0

private def replaceWithTwo : scopedVertex.ParameterTranslation ℤ :=
  fun _ => partIApplyBuiltin (.scalarConstant (2 : ℤ)) .empty

/-- The target really lacks the original source parameter. Its original
translation may instead use a closed target literal, and the generated
row tests exactly that literal on the retained source parameter. -/
theorem source_only_parameter_literal {R : Type} [CommRing R] (c : ℤ →+* R)
    (A : SemanticData scopedVertex.signature R) :
    (¬ scopedVertex.parameterAt (scopedVertex.target 0) 0) ∧
      ((∀ i, (parameterRow replaceWithTwo i).Holds c A) ↔ A.parameter (0 : Fin 1) = c 2) := by
  refine ⟨by decide, ?_⟩
  rw [parameterRows_iff]
  constructor
  · intro h
    have atBase := h ⟨0, ⟨0, rfl⟩⟩ R
    change algebraMap R R (A.parameter (0 : Fin 1)) = algebraMap R R (c 2) at atBase
    simpa only [Algebra.algebraMap_self_apply] using atBase
  · intro h i T _ _
    have same : i.2.val = (0 : Fin 1) := Subsingleton.elim _ _
    change algebraMap R T (A.parameter i.2.val) = algebraMap R T (c 2)
    rw [same, h]

end SHIGURE.ConstrainedChanges.PolynomialCandidates.AuthoredChartExamples
