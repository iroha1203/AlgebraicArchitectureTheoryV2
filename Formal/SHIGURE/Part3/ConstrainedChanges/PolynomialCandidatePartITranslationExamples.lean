import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartIStateMaps

/-! # A preservation square does not imply interpretation of the source Law

The source has the equation `f(x) = 0`. The target operation is projection
onto the second coordinate. Projection onto the first coordinate gives a
nonzero state component satisfying the primitive square.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.PartITranslationExamples

open MvPolynomial WrittenDiagram
open VertexSignatures

private abbrev V : VertexSignatures where
  vertexCount := 2
  carrierCount := 2
  sortOwner s := .privateAt s
  rank _ := 2
  primitiveCount := 2
  primitiveOwner p := .privateAt p
  arity _ := 1
  input p _ := p
  output p := p
  degree _ := 1
  kind _ := false
  inputAt _ _ h _ := h
  outputAt _ _ h := h
  sharedInput _ h := h.elim
  sharedOutput _ h := h.elim
  generatorCount := 1
  source _ := 0
  target _ := 1
  onSort _ _ := ⟨1, rfl⟩
  onShared _ _ h := h.elim
  fixedVertex _ := False
  fixedGenerator _ := False
  fixedSource _ h := h.elim
  fixedTarget _ h := h.elim
  parameterCount := 0

private abbrev g : Fin V.generatorCount := 0
private abbrev f : V.PrimitiveAt (V.source g) := ⟨0, rfl⟩
private abbrev f' : V.PrimitiveAt (V.target g) := ⟨1, rfl⟩

private abbrev sourceLaw : LocalVectorLaw V ℤ where
  vertex := 0
  inputCount := 1
  input _ := ⟨0, rfl⟩
  output := ⟨0, rfl⟩
  lhs := .primitive f (fun i => .var i)
  rhs := .zero (⟨0, rfl⟩ : V.SortAt (V.source g))

private abbrev L : Declarations V ℤ where
  translation _ := .written (.primitive f' (fun i => .var i))
  strict p := p.property.elim
  referenceValue a := a.1.property.elim
  referenceArrow a := a.1.property.elim
  vectorLawCount := 0
  vectorLaw i := i.elim0
  scalarLawCount := 0
  scalarLaw i := i.elim0
  relationCount := 0
  relation i := i.elim0
  additionalCount := 0
  additional i := i.elim0
  unitCount := 0
  units i := i.elim0
  localVectorLawCount := 1
  localVectorLaw _ := sourceLaw
  localScalarLawCount := 0
  localScalarLaw i := i.elim0

private abbrev c := RingHom.id ℤ

private def stateValue : Matrix (Fin 2) (Fin 2) ℤ := fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def datum : SyntaxData V.signature ℤ where
  primitive (p : Fin 2) (j : Fin 2) :=
    if p = 1 ∧ j = 1 then X ⟨(0 : Fin 1), (1 : Fin 2)⟩ else 0
  edge _ := stateValue
  frame _ := 1
  frameInverse _ := 1
  parameter i := i.elim0

private theorem state_apply {T : Type} [CommRing T] [Algebra ℤ T]
    (s : V.SortAt (V.source g)) (x : Fin 2 → T) (j : Fin 2) :
    ((V.component g s).natural datum.evaluate).run x j = if j = 0 then x 0 else 0 := by
  change (stateValue.map (algebraMap ℤ T)).mulVec x j = _
  fin_cases j <;> simp [stateValue, Matrix.mulVec, dotProduct]

private theorem source_apply {T : Type} [CommRing T] [Algebra ℤ T]
    (x : V.signature.InputCoordinate f.val → T) (j : Fin 2) :
    (datum.evaluate.primitive f.val j).run x = 0 := by
  change aeval x (if (0 : Fin 2) = 1 ∧ j = 1 then X ⟨(0 : Fin 1), (1 : Fin 2)⟩ else 0) = 0
  simp

private theorem target_apply {T : Type} [CommRing T] [Algebra ℤ T]
    (x : V.signature.InputCoordinate f'.val → T) (j : Fin 2) :
    (datum.evaluate.primitive f'.val j).run x =
      if j = (1 : Fin 2) then x ⟨(0 : Fin 1), (1 : Fin 2)⟩ else 0 := by
  change aeval x (if (1 : Fin 2) = 1 ∧ j = 1 then X ⟨(0 : Fin 1), (1 : Fin 2)⟩ else 0) = _
  by_cases h : j = 1 <;> simp [h]

private theorem all_squares (i : V.PreservationIndex) :
    V.TargetSquare i (L.translation i) c datum.evaluate := by
  obtain ⟨gg, p, hp⟩ := i
  have hg : gg = g := Subsingleton.elim _ _
  subst gg
  change (0 : Fin 2) = p at hp
  subst p
  intro T _ _ x
  let y : V.signature.InputCoordinate f'.val → T :=
    fun z => ((V.component g (V.sourceInput ⟨g,f⟩ z.1)).natural datum.evaluate).run
      (fun a => x ⟨z.1,a⟩) z.2
  have hy : y ⟨(0 : Fin 1), (1 : Fin 2)⟩ = 0 := by
    change ((V.component g (V.sourceInput ⟨g,f⟩ (0 : Fin 1))).natural datum.evaluate).run
      (fun a => x ⟨(0 : Fin 1),a⟩) (1 : Fin 2) = 0
    rw [state_apply]
    simp
  funext j
  change ((V.component g (V.sourceOutput ⟨g,f⟩)).natural datum.evaluate).run
      (fun l => (datum.evaluate.primitive f.val l).run x) j =
    (datum.evaluate.primitive f'.val j).run y
  calc
    _ = (if j = (0 : Fin 2) then (datum.evaluate.primitive f.val (0 : Fin 2)).run x else 0) :=
      state_apply (V.sourceOutput ⟨g,f⟩) (fun l => (datum.evaluate.primitive f.val l).run x) j
    _ = 0 := by rw [source_apply x (0 : Fin 2), ite_self]
    _ = (if j = (1 : Fin 2) then y ⟨(0 : Fin 1), (1 : Fin 2)⟩ else 0) := by rw [hy, ite_self]
    _ = _ := (target_apply y j).symm

/-- The original nonzero state component preserves the two primitive operations
at every test algebra even though the proposed interpretation fails. -/
theorem preservation_square_with_nonzero_state :
    V.TargetSquare ⟨g,f⟩ (L.translation ⟨g,f⟩) c datum.evaluate ∧
      ((V.component g (V.sourceOutput ⟨g,f⟩)).natural datum.evaluate).run
        (S := ℤ) (fun _ => 1) (0 : Fin 2) = 1 := by
  exact ⟨all_squares ⟨g,f⟩, state_apply (V.sourceOutput ⟨g,f⟩) (fun _ => 1) 0⟩

private theorem noFixedSort (s : Fin V.carrierCount) : ¬ V.signature.fixedSort s := by
  change ¬ (False ∨ False)
  exact fun h => Or.elim h False.elim False.elim

private def charts : L.PartIChartTranslation g where
  coordinate s h _ := (noFixedSort s.val h).elim
  vectorOfCoordinates s h := (noFixedSort s.val h).elim

private def target : SHIGURE.Model (L.partILocalTheory (V.target g)) :=
  ⟨partIStructure (T := ℤ) c datum.evaluate, by
    rintro ⟨n⟩
    rcases n with ⟨i, _⟩ | ⟨i, eq⟩ | ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩
    · exact i.elim0
    · exact ((by decide : (0 : Fin 2) ≠ 1) eq).elim
    · exact i.elim0
    · exact i.elim0
    · exact i.elim0⟩

private abbrev op : {p : V.PrimitiveAt (V.source g) // V.kind p.val = false} := ⟨f,rfl⟩
private abbrev sourceSort : V.SortAt (V.source g) := ⟨0, rfl⟩
private abbrev targetSort : V.SortAt (V.target g) := ⟨1, rfl⟩
private abbrev x : Fin 2 → ℤ := fun j => if j = 1 then 1 else 0

private theorem local_law_values (B : SHIGURE.Structure (V.partISignature (V.source g) ℤ))
    (v : B.carrier (V.vectorSort (V.source g) sourceSort)) (law : sourceLaw.partILaw.Holds B) :
    B.total (.inr op) (Assignment.cons v Assignment.empty) =
      B.total (.inl (.vectorZero sourceSort)) Assignment.empty := by
  let args : Assignment B.carrier (V.partIPrimitiveArity (V.source g) f).inputs :=
    Assignment.cons v Assignment.empty
  have equality := (SHIGURE.Law.holds_equality_totalValue_iff
    sourceLaw.lhs.toPartI sourceLaw.rhs.toPartI B).mp law args
  let Γ := V.partIPrimitiveInput (V.source g) f
  let terms : Assignment (SHIGURE.Term (V.partISignature (V.source g) ℤ) (finContext Γ)) (finContext Γ) :=
    finAssignment Γ (fun i => .var (finVar Γ i))
  let values : Assignment B.carrier (finContext Γ) :=
    ⟨fun i => (terms i).totalValue B args⟩
  have lhs : sourceLaw.lhs.toPartI.totalValue B args = B.total (.inr op) args := by
    change B.total (.inr op) values = B.total (.inr op) args
    apply congrArg (B.total (.inr op))
    apply Assignment.ext
    intro t i
    cases i with
    | here => rfl
    | there i => nomatch i
  have rhs : sourceLaw.rhs.toPartI.totalValue B args =
      B.total (.inl (.vectorZero sourceSort)) Assignment.empty :=
    congrArg (B.total (.inl (.vectorZero sourceSort))) (Assignment.eq_empty _)
  exact lhs.symm.trans (equality.trans rhs)

private abbrev targetArg : Assignment (V.partICarrier (V.target g) ℤ)
    [V.vectorSort (V.target g) targetSort] := Assignment.cons x Assignment.empty

private abbrev sourceArg : Assignment
    (fun s => V.partICarrier (V.target g) ℤ (partISortMap g s))
    (V.partIPrimitiveArity (V.source g) f).inputs :=
  Assignment.cons x Assignment.empty

private theorem sourceArg_map :
    sourceArg.mapSorts (partISortMap g) = targetArg := by
  have h := Assignment.mapSorts_cons (X := V.partICarrier (V.target g) ℤ)
    (partISortMap g) (s := V.vectorSort (V.source g) sourceSort) x Assignment.empty
  let tail : Assignment (fun s => V.partICarrier (V.target g) ℤ (partISortMap g s)) [] :=
    Assignment.empty
  let t := tail.mapSorts (partISortMap g)
  have e : t = Assignment.empty := Assignment.eq_empty t
  exact h.trans (congrArg (fun a : Assignment (V.partICarrier (V.target g) ℤ) [] =>
    Assignment.cons (s := V.vectorSort (V.target g) targetSort) x a) e)

private theorem replacement_value_at_x :
    (L.partIPrimitiveReplacement g f).totalValue
      (partIStructure (v := V.target g) (T := ℤ) c datum.evaluate) targetArg = x := by
  have value := L.partIPrimitiveReplacement_value g f c datum.evaluate targetArg
  let Γ := V.partIPrimitiveInput (V.source g) f
  have input : partIInputs (Γ := fun i => V.onSort g (V.sourceInput ⟨g,f⟩ i))
      (cast (congrArg (Assignment (V.partICarrier (V.target g) ℤ))
        (finContext_map (partISortMap g) Γ)) targetArg) = fun _ => x := by
    rw [← sourceArg_map]
    funext i
    have h : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact finContext_map_apply (partISortMap g) Γ sourceArg (0 : Fin 1)
  refine value.trans ?_
  rw [input]
  funext j
  change (datum.evaluate.primitive f'.val j).run (fun z => x z.2) = x j
  rw [target_apply]
  by_cases h : j = (1 : Fin 2) <;> simp [x,h]

private theorem replacement_evaluates_at_x :
    (L.partIPrimitiveReplacement g f).Evaluates
      (partIStructure (v := V.target g) (T := ℤ) c datum.evaluate) targetArg x := by
  let B := partIStructure (v := V.target g) (T := ℤ) c datum.evaluate
  let t := L.partIPrimitiveReplacement g f
  have atValue := SHIGURE.Term.evaluates_totalValue B t targetArg
  exact (congrArg (fun y : Fin 2 → ℤ => t.Evaluates B targetArg y) replacement_value_at_x).mp atValue

/-- The translated operation on the target model fails the source Law at
the second standard basis vector, so no genuine fixed interpretation exists. -/
theorem no_interpretation_for_projection :
    IsEmpty (L.PartIInterpretationDerivations g charts) := by
  refine ⟨fun h => ?_⟩
  let u := L.partIInterpretation g charts h
  let M := u.pullbackModel target
  let args : Assignment M.obj.carrier (V.partIPrimitiveArity (V.source g) f).inputs :=
    Assignment.cons x Assignment.empty
  have law : sourceLaw.partILaw.Holds M.obj :=
    M.property ⟨.inr (.inl ⟨(0 : Fin 1), rfl⟩)⟩
  have eq := local_law_values M.obj x law
  have op_at : M.obj.total (.inr op) args = x := by
    apply (M.obj.graph_total_iff (.inr op) args x).mp
    apply (u.pullback_graph_iff target.obj target.property (.total (.inr op)) args x).mpr
    change (L.partIPrimitiveReplacement g f).Evaluates
      (partIStructure (v := V.target g) (T := ℤ) c datum.evaluate)
      (sourceArg.mapSorts (partISortMap g)) x
    rw [sourceArg_map]
    exact replacement_evaluates_at_x
  let z : Fin 2 → ℤ := 0
  have zero_at : M.obj.total (.inl (.vectorZero sourceSort)) Assignment.empty = z := by
    let a : Assignment M.obj.carrier [] := Assignment.empty
    apply (M.obj.graph_total_iff (.inl (.vectorZero sourceSort)) a z).mp
    apply (u.pullback_graph_iff target.obj target.property (.total (.inl (.vectorZero sourceSort))) a z).mpr
    let a' : Assignment (fun s => V.partICarrier (V.target g) ℤ (partISortMap g s)) [] := Assignment.empty
    change (L.partIBuiltinReplacement g charts (.vectorZero sourceSort)).Evaluates
      (partIStructure (v := V.target g) (T := ℤ) c datum.evaluate) (a'.mapSorts (partISortMap g)) z
    rw [Assignment.eq_empty (a'.mapSorts (partISortMap g))]
    exact (L.partIBuiltinReplacement g charts (.vectorZero sourceSort)).evaluates_totalValue
      (partIStructure (v := V.target g) (T := ℤ) c datum.evaluate) Assignment.empty
  have x0 : x = 0 := op_at.symm.trans (eq.trans zero_at)
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrFun x0 (1 : Fin 2))

/-- The same two primitive declarations and the same fixed replacement,
with the source equation removed. -/
private abbrev Lfree : Declarations V ℤ :=
  { L with
    localVectorLawCount := 0
    localVectorLaw := fun i => i.elim0 }

private def freeCharts : Lfree.PartIChartTranslation g where
  coordinate s h _ := (noFixedSort s.val h).elim
  vectorOfCoordinates s h := (noFixedSort s.val h).elim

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
private def freeDerivations : Lfree.PartIInterpretationDerivations g freeCharts where
  total := by
    intro p
    cases p with
    | inl b =>
      cases b with
      | vectorZero s =>
        apply variablesApplicationDefined (P := Lfree.partILocalTheory (V.target g)) (f := Sum.inl (.vectorZero (V.onSort g s))) (fun i => i)
        intro _ i
        nomatch i
      | vectorAdd s =>
        apply variablesApplicationDefined (P := Lfree.partILocalTheory (V.target g)) (f := Sum.inl (.vectorAdd (V.onSort g s))) (fun i => i)
        intro _ i
        cases i with
        | here => rfl
        | there i => cases i with
          | here => rfl
          | there i => nomatch i
      | vectorSmul s =>
        apply variablesApplicationDefined (P := Lfree.partILocalTheory (V.target g)) (f := Sum.inl (.vectorSmul (V.onSort g s))) (fun i => i)
        intro _ i
        cases i with
        | here => rfl
        | there i => cases i with
          | here => rfl
          | there i => nomatch i
      | scalarConstant a =>
        apply variablesApplicationDefined (P := Lfree.partILocalTheory (V.target g)) (f := Sum.inl (.scalarConstant a)) (fun i => i)
        intro _ i
        nomatch i
      | scalarParameter i _ => exact i.elim0
      | scalarAdd =>
        apply variablesApplicationDefined (P := Lfree.partILocalTheory (V.target g)) (f := Sum.inl .scalarAdd) (fun i => i)
        intro _ i
        cases i with
        | here => rfl
        | there i => cases i with
          | here => rfl
          | there i => nomatch i
      | scalarMul =>
        apply variablesApplicationDefined (P := Lfree.partILocalTheory (V.target g)) (f := Sum.inl .scalarMul) (fun i => i)
        intro _ i
        cases i with
        | here => rfl
        | there i => cases i with
          | here => rfl
          | there i => nomatch i
      | coordinate s h _ => exact (noFixedSort s.val h).elim
      | vectorOfCoordinates s h => exact (noFixedSort s.val h).elim
    | inr p =>
      apply variablesApplicationDefined (P := Lfree.partILocalTheory (V.target g)) (f := Sum.inr (⟨f',rfl⟩ :
        {p : V.PrimitiveAt (V.target g) // V.kind p.val = false})) (fun i => i)
      intro _ i
      cases i with
      | here => rfl
      | there i => nomatch i
  quantity q := Bool.noConfusion q.down.property
  law n := by
    rcases n.down with ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ <;> exact i.elim0

private abbrev interpreted : Declarations.InterpretedDiagram (V := V) (k := ℤ) where
  declarations := Lfree
  charts i := by
    obtain rfl : i = g := Subsingleton.elim _ _
    exact freeCharts
  derivations i := by
    obtain rfl : i = g := Subsingleton.elim _ _
    exact freeDerivations
  theoryRelations := fun i => i.elim0

private theorem free_degree : datum.DegreeBounded := by
  intro p j ν h
  change coeff ν (if p = (1 : Fin 2) ∧ j = (1 : Fin 2) then
    X ⟨(0 : Fin 1), (1 : Fin 2)⟩ else 0) = 0
  split
  · apply coeff_eq_zero_of_totalDegree_lt
    rw [totalDegree_X]
    exact h
  · simp

private theorem free_admissible : SemanticAdmissible Lfree.presentation c datum.evaluate := by
  apply (Lfree.semantic_iff c _).mpr
  refine ⟨?_, fun i => i.elim0, fun i => i.elim0⟩
  exact {
    degree := by rw [coefficients_evaluate]; exact free_degree
    equations := ⟨fun i => i.elim0, fun i => i.1.elim0⟩
    preservation := all_squares
    strict := fun i => i.property.elim
    frames := fun _ _ _ a => ((Finite.equivFin V.FrameIndex).symm a).1.property.elim
    fixedArrows := fun i => i.1.property.elim
    referenceAndShared := ⟨fun i => i.1.property.elim, fun i => i.property.elim, fun i => i.property.elim⟩
    scalar := fun i => i.elim0
    native := NativeTyping.Source.empty_holds c _
    fixedPathSquares := fun i => i.elim0
    localLaws := ⟨fun i => i.elim0, fun i => i.elim0⟩ }

private def freeData : SyntaxObject Lfree.presentation c :=
  ⟨datum, Fin.elim0, (Lfree.syntax_iff c datum Fin.elim0).mpr
    ⟨(Lfree.semantic_iff c _).mp free_admissible, fun i => i.elim0⟩⟩

private def freeCandidate : SyntaxGroupoid (PolynomialRules.presentation Lfree.presentation c) :=
  ⟨⟨⟨PolynomialRules.candidateOfWritten Lfree.presentation c
    (PolynomialRules.writeRecord Lfree.presentation c freeData)⟩⟩⟩

/-- With no source Law to falsify, the actual rule expression admits the
same nonzero state component as a genuine Part I state map. -/
theorem actual_projection_state_map_nonzero :
    (interpreted.actualStateMap g c freeCandidate ℤ).onSort (V.vectorSort (V.source g) sourceSort)
      (fun _ : Fin 2 => (1 : ℤ)) (0 : Fin 2) = 1 := by
  have evalRecord : ((PolynomialRules.actualEvaluation Lfree.presentation c).obj freeCandidate).val =
      datum.evaluate :=
    congrArg Subtype.val (PolynomialRules.eval_written_normal Lfree.presentation c freeData)
  change ((V.component g sourceSort).natural
    ((PolynomialRules.actualEvaluation Lfree.presentation c).obj freeCandidate).val).run
      (S := ℤ) (fun _ => 1) (0 : Fin 2) = 1
  rw [evalRecord]
  exact state_apply sourceSort (fun _ => 1) 0

/-- The actual Part I state map preserves the original unmarked primitive
at a specified input of the generated rule candidate. -/
theorem actual_projection_primitive_square :
    let A := (PolynomialRules.actualEvaluation Lfree.presentation c).obj freeCandidate
    let P := V.partIPrimitiveReduct (V.source g) (Lfree.partILocalModel c A (V.source g) ℤ).obj
    let Q := V.partIPrimitiveReduct (V.source g)
      (Lfree.partIGeneratorPullback g (interpreted.charts g) (interpreted.derivations g) c A ℤ).obj
    let h := interpreted.actualStateMap g c freeCandidate ℤ
    let f : (V.partIPrimitiveSignature (V.source g) ℤ).Total := .inr op
    let args : Assignment P.carrier ((V.partIPrimitiveSignature (V.source g) ℤ).totalArity f).inputs :=
      Assignment.cons (fun _ : Fin 2 => (1 : ℤ)) Assignment.empty
    h.onSort _ (P.total f args) = Q.total f (args.map h.onSort) :=
  (interpreted.actualStateMap g c freeCandidate ℤ).total_comm (.inr op)
    (Assignment.cons (fun _ : Fin 2 => (1 : ℤ)) Assignment.empty)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.PartITranslationExamples
