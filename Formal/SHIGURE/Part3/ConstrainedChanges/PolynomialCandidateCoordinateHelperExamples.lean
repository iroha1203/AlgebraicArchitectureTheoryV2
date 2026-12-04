import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoordinateNotation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartExampleDerivations

/-! # Coordinate notation and the original generator term -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.CoordinateHelperExamples

open SHIGURE SHIGURE.SemanticChanges WrittenDiagram VertexSignatures MvPolynomial ChartExampleDerivations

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
  generatorCount := 2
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
private abbrev s : V.SortAt 0 := ⟨0, rfl⟩
private abbrev hs : V.signature.fixedSort s.val := V.coordinate_is_fixed _ trivial
private abbrev c := RingHom.id ℤ

private def original (i : V.PreservationIndex) : V.Replacement ℤ i :=
  .original (.letBind (.var .here) (.var .here))

private def coordinateNotation (i : V.PreservationIndex) : V.Replacement ℤ i :=
  .written (.fixedAt s hs (fun j => .coordinateAt s hs (.var (0 : Fin 1)) j))

/-- The written coordinate round trip denotes the original strict identity
binding on every test algebra, for arbitrary candidate data and arguments. -/
theorem coordinate_helper_original_value (i : V.PreservationIndex)
    {R T : Type} [CommRing R] [CommRing T] [Algebra R T] (c : ℤ →+* R)
    (A : SemanticData V.signature R)
    (x : ∀ a, Fin (V.rank (V.onSort i.1 (V.sourceInput i a)).val) → T) :
    (original i).value c A x = (coordinateNotation i).value c A x := rfl

private abbrev base : Declarations V ℤ where
  translation i :=
    if i.1 = g then original i else .written (.zero _)
  strict i := i.property.elim
  referenceValue i := i.1.property.elim
  referenceArrow i := i.1.property.elim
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

private def authored : V.AuthoredCharts ℤ where
  declared _ _ := False
  read _ _ _ h := h.1.elim
  assemble _ _ h := h.1.elim
  read_support _ _ _ h := h.1.elim
  assemble_support _ _ h := h.1.elim
  read_parameters _ _ _ h := h.1.elim
  assemble_parameters _ _ h := h.1.elim

private def complete : Declarations.WithAuthoredCharts V ℤ where
  base := base
  charts := authored

private def singleInput (f : Fin V.primitiveCount) : V.signature.InputCoordinate f :=
  ⟨(0 : Fin 1), (0 : Fin 1)⟩

private def datum : SyntaxData V.signature ℤ where
  primitive f _ := X (singleInput f)
  edge i _ _ := if ((Finite.equivFin V.StateIndex).symm i).1 = g then 1 else 0
  frame _ := 1
  frameInverse _ := 1
  parameter := Fin.elim0

private theorem state_value (a : Fin V.generatorCount) (s : V.SortAt (V.source a))
    {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) (j : Fin 1) :
    ((V.component a s).natural datum.evaluate).run x j = if a = g then x j else 0 := by
  rw [ComponentAt.natural, retypeLinear_apply]
  change (∑ l : Fin 1, algebraMap ℤ T (if ((Finite.equivFin V.StateIndex).symm (V.state ⟨a,s⟩)).1 = g then 1 else 0) * x l) = _
  rw [VertexSignatures.state, Equiv.symm_apply_apply, Fin.sum_univ_one]
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  by_cases h : a = g <;> simp [h]

private theorem target_square (i : V.PreservationIndex) : V.TargetSquare i (base.translation i) c datum.evaluate := by
  intro T _ _ x
  funext j
  by_cases h : i.1 = g
  · change ((V.component i.1 (V.sourceOutput i)).natural datum.evaluate).run
        (fun _ => aeval x (X (singleInput i.2.val))) j =
      (base.translation i).value c datum.evaluate _ j
    have translation : base.translation i = original i := if_pos h
    rw [translation, coordinate_helper_original_value]
    let input : Fin 1 → T := fun l => x ⟨(0 : Fin 1), l⟩
    let output : Fin 1 → T := fun _ =>
      aeval x (X (singleInput i.2.val) : MvPolynomial (V.signature.InputCoordinate i.2.val) ℤ)
    change ((V.component i.1 (V.sourceOutput i)).natural datum.evaluate).run output j =
      ((V.component i.1 (V.sourceInput i (0 : Fin 1))).natural datum.evaluate).run input j
    rw [state_value i.1 (V.sourceOutput i) output j,
      state_value i.1 (V.sourceInput i (0 : Fin 1)) input j]
    simp only [if_pos h, output, input, aeval_X]
    exact congrArg (fun l : Fin 1 => x ⟨(0 : Fin 1), l⟩) (Subsingleton.elim _ _)
  · have translation : base.translation i = .written (.zero _) := if_neg h
    rw [translation]
    change ((V.component i.1 (V.sourceOutput i)).natural datum.evaluate).run _ j = 0
    rw [state_value, if_neg h]

private def noFrame (i : Fin V.signature.fixedCount) : False :=
  ((Finite.equivFin V.FrameIndex).symm i).1.property

private theorem base_holds : SemanticAdmissible base.presentation c datum.evaluate := by
  apply (base.semantic_iff c _).mpr
  refine ⟨?_, fun i => i.elim0, fun i => i.elim0⟩
  exact {
    degree := by
      classical
      rw [coefficients_evaluate]
      intro f j ν hν
      change coeff ν (X (singleInput f) : MvPolynomial _ ℤ) = 0
      rw [coeff_X']
      apply if_neg
      intro h
      subst ν
      change 1 < (Finsupp.single (singleInput f) 1).sum (fun _ n => n) at hν
      simp [Finsupp.sum_single_index] at hν
    equations := ⟨fun i => i.elim0, fun i => i.1.elim0⟩
    preservation := target_square
    strict := fun i => i.property.elim
    frames := fun _ _ _ a => (noFrame a).elim
    fixedArrows := fun i => i.1.property.elim
    referenceAndShared :=
      ⟨fun i => i.1.property.elim, fun i => i.property.elim, fun i => (noFrame i.val).elim⟩
    scalar := fun i => i.elim0
    native := NativeTyping.Source.empty_holds c _
    fixedPathSquares := fun i => i.elim0
    localLaws := ⟨fun i => i.elim0, fun i => i.elim0⟩ }


/-- The completed polynomial presentation admits the coordinate-helper
translation on the first generator and the zero state on the second. -/
theorem coordinate_helper_zero_edge_admissible :
    SemanticAdmissible complete.presentation c datum.evaluate :=
  (complete.semantic_iff c _).mpr
    ⟨(base.semantic_iff c _).mp base_holds, fun i => i.2.2.property.1.elim,
      fun i => i.2.property.1.elim⟩

/-- The second generator has the zero state map on every input. -/
theorem coordinate_helper_following_state_zero (x : Fin 1 → ℤ) :
    ((V.component 1 s).natural datum.evaluate).run x = 0 := by
  funext j
  change ((V.component 1 s).natural datum.evaluate).run x j = (0 : ℤ)
  rw [state_value, if_neg (by decide)]

private abbrev notationBase : Declarations V ℤ :=
  { base with translation := fun i =>
      if i.1 = g then coordinateNotation i else .written (.zero _) }

private abbrev notationComplete : Declarations.WithAuthoredCharts V ℤ :=
  { complete with base := notationBase }

/-- Eliminating the coordinate round trip gives the very same coefficients
for the original preservation rows. -/
theorem coordinate_helper_preservation_rows :
    V.preservationRow base.translation = V.preservationRow notationBase.translation := by
  funext r
  obtain ⟨i, j⟩ := r
  by_cases h : i.1 = g
  · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    simp only [preservationRow, if_pos h]; rfl
  · simp only [preservationRow, if_neg h]

/-- The written helper and original binding give the same candidate
presentation, including additional conditions and original chart data. -/
theorem coordinate_helper_same_presentation :
    complete.presentation = notationComplete.presentation := by
  have sameDisplay : complete.base.display = notationComplete.base.display := rfl
  have sameLocal : (complete.base.localLawRow : notationComplete.base.LocalLawRowIndex → _) =
      notationComplete.base.localLawRow := by
    funext i
    rcases i with ⟨i, _⟩ | i <;> exact i.elim0
  have sameRows : V.preservationRow complete.base.translation =
      V.preservationRow notationComplete.base.translation := coordinate_helper_preservation_rows
  unfold Declarations.WithAuthoredCharts.presentation Declarations.presentation
  rw [sameDisplay, sameLocal, sameRows]
  rfl

private def fallback (a : Fin V.generatorCount) : base.PartIChartTranslation a where
  coordinate _ _ _ := partIApplyBuiltin (.scalarConstant (0 : ℤ)) .empty
  vectorOfCoordinates b _ := partIApplyBuiltin (.vectorZero b) .empty

private abbrev P := base.partILocalTheory 0

private theorem noLaw (n : P.LawName) : False := by
  obtain ⟨n⟩ := n
  rcases n with ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩
  all_goals exact i.elim0

private def derivations (a : Fin V.generatorCount) :
    complete.GeneratorDerivations a (fallback a) where
  total := by
    intro op
    cases op with
    | inl b =>
      cases b with
      | vectorZero b =>
        apply totalApplicationDefined (U := P) (f := .inl (.vectorZero b))
        intro _ i
        nomatch i
      | vectorAdd b =>
        apply totalApplicationDefined (U := P) (f := .inl (.vectorAdd b))
        intro _ i
        cases i with
        | here => exact variableDefined _
        | there i =>
          cases i with
          | here => exact variableDefined _
          | there i => nomatch i
      | vectorSmul b =>
        apply totalApplicationDefined (U := P) (f := .inl (.vectorSmul b))
        intro _ i
        cases i with
        | here => exact variableDefined _
        | there i =>
          cases i with
          | here => exact variableDefined _
          | there i => nomatch i
      | scalarConstant b =>
        apply totalApplicationDefined (U := P) (f := .inl (.scalarConstant b))
        intro _ i
        nomatch i
      | scalarParameter i _ => exact i.elim0
      | scalarAdd =>
        apply totalApplicationDefined (U := P) (f := .inl .scalarAdd)
        intro _ i
        cases i with
        | here => exact variableDefined _
        | there i =>
          cases i with
          | here => exact variableDefined _
          | there i => nomatch i
      | scalarMul =>
        apply totalApplicationDefined (U := P) (f := .inl .scalarMul)
        intro _ i
        cases i with
        | here => exact variableDefined _
        | there i =>
          cases i with
          | here => exact variableDefined _
          | there i => nomatch i
      | coordinate b h j =>
        change Derivation P .truth ((complete.canonicalCharts a (fallback a)).coordinate b h j).defined
        simp only [Declarations.WithAuthoredCharts.canonicalCharts,
          dif_neg (show ¬ (V.sortOwner b.val).Shared from fun h => h.elim),
          dif_neg (show ¬ complete.charts.declared.authored (.inl ⟨⟨b, h⟩, j⟩) from fun d => d.1.elim), fallback]
        apply totalApplicationDefined (U := P) (f := .inl (.scalarConstant (0 : ℤ)))
        intro _ i
        nomatch i
      | vectorOfCoordinates b h =>
        change Derivation P .truth ((complete.canonicalCharts a (fallback a)).vectorOfCoordinates b h).defined
        simp only [Declarations.WithAuthoredCharts.canonicalCharts,
          dif_neg (show ¬ (V.sortOwner b.val).Shared from fun h => h.elim),
          dif_neg (show ¬ complete.charts.declared.authored (.inr ⟨b, h⟩) from fun d => d.1.elim), fallback]
        apply totalApplicationDefined (U := P) (f := .inl (.vectorZero b))
        intro _ i
        nomatch i
    | inr p =>
      change Derivation P .truth (base.partIPrimitiveReplacement a p.val).defined
      apply base.partIPrimitiveReplacement_defined
      by_cases h : a = g
      · simpa only [base, if_pos h, original, Replacement.toPartI] using
          boundVariableDefined (U := P) (Var.here : Var [V.vectorSort 0 s] (V.vectorSort 0 s))
      · simp only [if_neg h, Replacement.toPartI, TargetTerm.toPartI]
        apply totalApplicationDefined (U := P) (f := .inl (.vectorZero (V.onSort a (V.sourceOutput ⟨a,p.val⟩))))
        intro _ i
        nomatch i
  quantity q := Bool.noConfusion q.down.property
  law n := (noLaw n).elim

private def diagram : complete.Interpreted where
  parameter_support i := i.2.val.elim0
  primitive_support i := by
    change authored.declared.supports (base.translation i).toPartI
    by_cases h : i.1 = g
    · simp only [if_pos h, original, Replacement.toPartI]
      exact ⟨trivial, trivial⟩
    · simp only [if_neg h, Replacement.toPartI, TargetTerm.toPartI]
      exact ⟨trivial, fun j => nomatch j⟩
  lawCharts := fallback
  derivations := derivations
  theoryRelations i := i.elim0

private def semantic : SemanticObject complete.presentation c :=
  ⟨datum.evaluate, coordinate_helper_zero_edge_admissible⟩

private def expression : SyntaxGroupoid (PolynomialRules.presentation complete.presentation c) :=
  let written := extractObject complete.presentation c semantic
  ⟨⟨⟨PolynomialRules.candidateOfWritten complete.presentation c
    (PolynomialRules.writeRecord complete.presentation c written)⟩⟩⟩

private theorem expression_value :
    ((PolynomialRules.actualEvaluation complete.presentation c).obj expression).val = datum.evaluate :=
  (congrArg Subtype.val (PolynomialRules.eval_written_normal complete.presentation c
    (extractObject complete.presentation c semantic))).trans (evaluate_coefficients datum.evaluate)

private abbrev two : V.Word 0 0 := .snoc 1 (.snoc g .nil)

/-- The same actual rule candidate has an original state map along the word
consisting of the coordinate helper edge followed by the zero edge. -/
theorem coordinate_helper_original_word (x : Fin 1 → ℤ) :
    cast (congrArg (V.partICarrier 0 ℤ) (diagram.wordSort two s))
      ((diagram.actualWordStateMap c expression ℤ two).onSort (V.vectorSort 0 s) x) =
      (0 : Fin 1 → ℤ) := by
  have value := diagram.actualWordStateMap_apply c expression ℤ two s x
  change _ = ((V.component 1 s).natural ((PolynomialRules.actualEvaluation complete.presentation c).obj
    expression).val).run _ at value
  refine value.trans ?_
  rw [expression_value]
  exact coordinate_helper_following_state_zero _

end SHIGURE.ConstrainedChanges.PolynomialCandidates.CoordinateHelperExamples
