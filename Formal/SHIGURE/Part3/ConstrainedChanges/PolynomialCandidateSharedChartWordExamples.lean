import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalWordPreservation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartExampleDerivations

/-! # A two-letter original word preserves the actual shared-chart primitive -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.SharedChartWordExamples

open SHIGURE SHIGURE.SemanticChanges MvPolynomial WrittenDiagram VertexSignatures ChartExampleDerivations

private abbrev V : VertexSignatures where
  vertexCount := 1
  carrierCount := 1
  sortOwner _ := .shared (fun _ => True) ⟨0, trivial⟩
  rank _ := 1
  primitiveCount := 1
  primitiveOwner _ := .privateAt 0
  arity _ := 1
  input _ _ := 0
  output _ := 0
  degree _ := 1
  kind _ := false
  inputAt _ _ _ _ := trivial
  outputAt _ _ _ := trivial
  sharedInput _ h := h.elim
  sharedOutput _ h := h.elim
  generatorCount := 1
  source _ := 0
  target _ := 0
  onSort _ := id
  onShared _ _ _ := rfl
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource _ h := h.elim
  fixedTarget _ h := h.elim
  parameterCount := 0

private abbrev g : Fin V.generatorCount := 0
private abbrev s : V.SortAt 0 := ⟨0, trivial⟩
private abbrev hs : V.signature.fixedSort s.val := V.shared_is_fixed _ trivial
private abbrev c := RingHom.id ℤ

private abbrev base : Declarations V ℤ where
  translation _ := .written (.fixed s trivial (fun j => .coordinate s trivial (.var (0 : Fin 1)) j))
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

private abbrev P := base.partILocalTheory 0

/-- The old interface could redirect a shared chart readout to zero. -/
private def oldCharts : base.PartIChartTranslation g where
  coordinate _ _ _ := partIApplyBuiltin (.scalarConstant (0 : ℤ)) .empty
  vectorOfCoordinates s _ := partIApplyBuiltin (.vectorZero s) .empty

private theorem noLaw (n : P.LawName) : False := by
  obtain ⟨n⟩ := n
  rcases n with ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩
  all_goals exact i.elim0

private def derivations : complete.GeneratorDerivations g oldCharts where
  total := by
    intro op
    cases op with
    | inl b =>
      cases b with
      | vectorZero a =>
        apply totalApplicationDefined (U := P) (f := .inl (.vectorZero a))
        intro _ i
        nomatch i
      | vectorAdd a =>
        apply totalApplicationDefined (U := P) (f := .inl (.vectorAdd a))
        intro _ i
        cases i with
        | here => exact variableDefined _
        | there i =>
          cases i with
          | here => exact variableDefined _
          | there i => nomatch i
      | vectorSmul a =>
        apply totalApplicationDefined (U := P) (f := .inl (.vectorSmul a))
        intro _ i
        cases i with
        | here => exact variableDefined _
        | there i =>
          cases i with
          | here => exact variableDefined _
          | there i => nomatch i
      | scalarConstant a =>
        apply totalApplicationDefined (U := P) (f := .inl (.scalarConstant a))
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
      | coordinate a h j =>
        change Derivation P .truth ((complete.canonicalCharts g oldCharts).coordinate a h j).defined
        simp only [Declarations.WithAuthoredCharts.canonicalCharts,
          dif_pos (show (V.sortOwner a.val).Shared from trivial)]
        apply totalApplicationDefined (U := P) (f := .inl (.coordinate a h j))
        intro _ i
        cases i with
        | here => exact variableDefined _
        | there i => nomatch i
      | vectorOfCoordinates a h =>
        change Derivation P .truth ((complete.canonicalCharts g oldCharts).vectorOfCoordinates a h).defined
        simp only [Declarations.WithAuthoredCharts.canonicalCharts,
          dif_pos (show (V.sortOwner a.val).Shared from trivial)]
        apply totalApplicationDefined (U := P) (f := .inl (.vectorOfCoordinates a h))
        intro _ i
        cases i with
        | here => exact variableDefined _
        | there i => nomatch i
    | inr f =>
      apply totalApplicationDefined (U := P) (f := .inl (.vectorOfCoordinates s hs))
      intro _ i
      cases i with
      | here =>
        apply totalApplicationDefined (U := P) (f := .inl (.coordinate s hs (0 : Fin 1)))
        intro _ i
        cases i with
        | here => exact variableDefined _
        | there i => nomatch i
      | there i => nomatch i
  quantity q := Bool.noConfusion q.down.property
  law n := (noLaw n).elim

private def diagram : complete.Interpreted where
  parameter_support i := i.2.val.elim0
  primitive_support i := by
    refine ⟨Or.inl trivial, ?_⟩
    intro _ j
    cases j with
    | here =>
      refine ⟨Or.inl trivial, ?_⟩
      intro _ z
      cases z with
      | here => trivial
      | there z => nomatch z
    | there j => nomatch j
  lawCharts a := by
    obtain rfl : a = g := Subsingleton.elim _ _
    exact oldCharts
  derivations a := by
    obtain rfl : a = g := Subsingleton.elim _ _
    exact derivations
  theoryRelations i := i.elim0

private def singleInput (f : Fin V.primitiveCount) : V.signature.InputCoordinate f :=
  ⟨(0 : Fin 1), (0 : Fin 1)⟩

private def datum : SyntaxData V.signature ℤ where
  primitive f _ := X (singleInput f)
  edge _ _ _ := 1
  frame _ := 1
  frameInverse _ := 1
  parameter := Fin.elim0

private theorem state_id (a : Fin V.generatorCount) (s : V.SortAt (V.source a))
    {T : Type} [CommRing T] [Algebra ℤ T] (x : Fin 1 → T) (j : Fin 1) :
    ((V.component a s).natural datum.evaluate).run x j = x j := by
  rw [ComponentAt.natural, retypeLinear_apply]
  change (∑ l : Fin 1, algebraMap ℤ T 1 * x l) = x j
  rw [Fin.sum_univ_one, map_one, one_mul, show j = (0 : Fin 1) from Subsingleton.elim _ _]

private theorem target_square (i : V.PreservationIndex) : V.TargetSquare i (base.translation i) c datum.evaluate := by
  intro T _ _ x
  funext j
  change ((V.component i.1 (V.sourceOutput i)).natural datum.evaluate).run
      (fun _ => aeval x (X (singleInput i.2.val))) j =
    ((V.component i.1 (V.sourceInput i (0 : Fin 1))).natural datum.evaluate).run
      (fun l => x ⟨(0 : Fin 1), l⟩) j
  rw [state_id, state_id, aeval_X]
  exact congrArg (fun l : Fin 1 => x ⟨(0 : Fin 1), l⟩)
    (Subsingleton.elim (α := Fin 1) (0 : Fin 1) j)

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
    referenceAndShared := by
      refine ⟨fun i => i.1.property.elim, ?_, fun i => (noFrame i.val).elim⟩
      intro i T _ _ x j
      change (∑ l : Fin 1, algebraMap ℤ T 1 * x l) = x _
      rw [Fin.sum_univ_one, map_one, one_mul]
      exact congrArg (fun l : Fin 1 => x l) (Subsingleton.elim _ _)
    scalar := fun i => i.elim0
    native := NativeTyping.Source.empty_holds c _
    fixedPathSquares := fun i => i.elim0
    localLaws := ⟨fun i => i.elim0, fun i => i.elim0⟩ }

private def semantic : SemanticObject complete.presentation c :=
  ⟨datum.evaluate, (complete.semantic_iff c _).mpr
    ⟨(base.semantic_iff c _).mp base_holds, fun i => i.2.2.property.1.elim, fun i => i.2.property.1.elim⟩⟩

private def candidate : SyntaxGroupoid (PolynomialRules.presentation complete.presentation c) :=
  let s := extractObject complete.presentation c semantic
  ⟨⟨⟨PolynomialRules.candidateOfWritten complete.presentation c
    (PolynomialRules.writeRecord complete.presentation c s)⟩⟩⟩

private abbrev evaluated := (PolynomialRules.actualEvaluation complete.presentation c).obj candidate

private theorem evaluated_value : evaluated.val = datum.evaluate :=
  (congrArg Subtype.val (PolynomialRules.eval_written_normal complete.presentation c
    (extractObject complete.presentation c semantic))).trans (evaluate_coefficients datum.evaluate)

private def readAtOne
    (t : SHIGURE.Term (V.partISignature 0 ℤ) [V.vectorSort 0 s] none) : ℤ :=
  t.totalValue (partIStructure (v := 0) (T := ℤ) c evaluated.val)
    (.cons (fun _ => (1 : ℤ)) .empty)

/-- A zero readout cannot replace the original shared coordinate in the
canonical interpretation of this exact input. -/
theorem zero_shared_readout_rejected :
    (complete.canonicalCharts g oldCharts).coordinate s hs (0 : Fin 1) ≠ oldCharts.coordinate s hs (0 : Fin 1) := by
  intro equal
  have canonical : (complete.canonicalCharts g oldCharts).coordinate s hs (0 : Fin 1) =
      Declarations.WithAuthoredCharts.sharedRead (k := ℤ) g s trivial (0 : Fin 1) := by
    simp only [Declarations.WithAuthoredCharts.canonicalCharts,
      dif_pos (show (V.sortOwner s.val).Shared from trivial)]
  have value := congrArg readAtOne (canonical.symm.trans equal)
  change (1 : ℤ) = algebraMap ℤ ℤ (c 0) at value
  exact one_ne_zero (value.trans (by simp only [map_zero]))

private abbrev two : V.Word 0 0 := .snoc g (.snoc g .nil)

private abbrev op : {p : V.PrimitiveAt 0 // V.kind p.val = false} := ⟨⟨0, rfl⟩, rfl⟩
private abbrev model := base.partILocalModel c (complete.baseCandidate c evaluated) 0 ℤ
private abbrev input : Assignment model.obj.carrier (V.partIPrimitiveArity 0 op.val).inputs :=
  .cons (fun _ => (1 : ℤ)) .empty

/-- The actual two-letter pullback preserves the original unary primitive
at input one using the actual candidate's composite state map. -/
theorem two_letters_preserve_original_primitive :
    let u := diagram.wordInterpretation two
    let h := diagram.actualWordStateMap c candidate ℤ two
    ((u.pullbackModel model).obj.total (.inr op) (input.map h.onSort)) (0 : Fin 1) = 1 := by
  let h := diagram.actualWordStateMap c candidate ℤ two
  have sourceValue : model.obj.total (.inr op) input = fun _ : Fin 1 => (1 : ℤ) := by
    funext j
    change (evaluated.val.primitive (0 : Fin 1) j).run (S := ℤ) _ = (1 : ℤ)
    rw [evaluated_value]
    change aeval (_ : V.signature.InputCoordinate (0 : Fin 1) → ℤ)
      (X (singleInput (0 : Fin 1)) : MvPolynomial _ ℤ) = (1 : ℤ)
    rw [aeval_X]
    all_goals rfl
  change ((diagram.wordInterpretation two).pullbackModel model).obj.total (.inr op)
    (input.map h.onSort) (0 : Fin 1) = 1
  have comm := h.total_comm (.inr op) input
  change h.onSort (V.vectorSort 0 s) (model.obj.total (.inr op) input) =
    ((diagram.wordInterpretation two).pullbackModel model).obj.total (.inr op) (input.map h.onSort) at comm
  rw [← comm, sourceValue]
  have actual := diagram.actualWordStateMap_apply c candidate ℤ two s (fun _ => (1 : ℤ))
  change h.onSort (V.vectorSort 0 s) (fun _ => (1 : ℤ)) = two.run evaluated.val s (fun _ => (1 : ℤ)) at actual
  rw [actual, evaluated_value]
  change ((V.component g s).natural datum.evaluate).run
    (((V.component g s).natural datum.evaluate).run (fun _ => (1 : ℤ))) (0 : Fin 1) = 1
  rw [state_id, state_id]

end SHIGURE.ConstrainedChanges.PolynomialCandidates.SharedChartWordExamples
