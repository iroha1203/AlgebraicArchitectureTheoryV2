import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceGeneratorRows
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalChartStates

/-! # Full structure preservation into the actual named pullback -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra R T]
variable {S : NamedSource V k} (I : S.Interpreted)
variable (g : Fin V.generatorCount) (c : k →+* R) (A : SemanticObject I.generator.presentation c)

private abbrev chartCandidate : SemanticObject S.coordinateDisplay.presentation c :=
  S.coordinateCandidate c (I.generator.lawCandidate c A)

private abbrev initialCandidate : SemanticObject S.coordinateDisplay.base.presentation c :=
  S.coordinateDisplay.baseCandidate c (chartCandidate I c A)

private theorem lift_castContext {v : Fin V.vertexCount} {Γ Δ : List (V.PartISort v)} {s : V.PartISort v}
    (same : Γ = Δ) (t : SHIGURE.Term (namedSignature S.charts.declared S.geometry.native v) Γ s) :
    liftNamedTerm (t.castContext same) = (liftNamedTerm t).castContext same := by
  cases same
  rfl

private theorem value_castContext {v : Fin V.vertexCount} {Γ Δ : List (V.PartISort v)} {s : V.PartISort v}
    (same : Γ = Δ) (t : SHIGURE.Term (namedSignature S.charts.declared S.geometry.native v) Γ s)
    (x : Assignment (V.partICarrier v T) Δ) :
    (t.castContext same).totalValue (namedStructure S.charts.declared S.geometry.native c A.val) x =
      t.totalValue (namedStructure S.charts.declared S.geometry.native c A.val)
        (cast (congrArg (Assignment (V.partICarrier v T)) same.symm) x) := by
  cases same
  rfl

private theorem select_value {v : Fin V.vertexCount} {Γ s}
    (t : SHIGURE.Term (V.partISignature v k) Γ s) (support : S.charts.declared.supports t)
    (x : Assignment (V.partICarrier v T) Γ) :
    (selectNamedTerm (N := S.geometry.native) t support).totalValue
        (namedStructure S.charts.declared S.geometry.native c A.val) x =
      t.totalValue (partIStructure c A.val) x := by
  have equal := liftNamedTerm_value c A.val (selectNamedTerm (N := S.geometry.native) t support) x
  rw [liftNamedTerm_selectNamedTerm] at equal
  exact equal.symm

private theorem primitiveValue (p : V.PrimitiveAt (V.source g))
    (x : Assignment (V.partICarrier (V.source g) T) (V.partIPrimitiveArity _ p).inputs) :
    (GeneratorTerms.primitiveReplacement (S := S) g p).totalValue
        (namedStructure S.charts.declared S.geometry.native c A.val)
        ((x.map (partIState g A.val)).mapSorts (partISortMap g)) =
      partIState g A.val (V.partIPrimitiveOutput _ p) (partIPrimitiveValue A.val p x) := by
  have equal := liftNamedTerm_value c A.val (GeneratorTerms.primitiveReplacement (S := S) g p)
    ((x.map (partIState g A.val)).mapSorts (partISortMap g))
  simp only [GeneratorTerms.primitiveReplacement, lift_castContext] at equal
  exact equal.symm.trans (S.coordinateDisplay.base.partIState_value g c (initialCandidate I c A) p x)

private theorem readValue (s : V.SortAt (V.source g)) (fixed : V.signature.fixedSort s.val)
    (j : Fin (V.rank s.val)) (named : S.charts.declared.includes (.inl ⟨⟨s, fixed⟩, j⟩))
    (x : Assignment (V.partICarrier (V.source g) T) [V.vectorSort (V.source g) s]) :
    (GeneratorTerms.readReplacement (S := S) g s fixed j named).totalValue
        (namedStructure S.charts.declared S.geometry.native c A.val)
        ((x.map (partIState g A.val)).mapSorts (partISortMap g)) = x .here j := by
  classical
  by_cases shared : (V.sortOwner s.val).Shared
  · rw [GeneratorTerms.readReplacement, dif_pos shared, select_value]
    exact (S.coordinateDisplay.sharedRead_value g c (chartCandidate I c A) s shared j x).symm
  · have authored := named.resolve_left shared
    rw [GeneratorTerms.readReplacement, dif_neg shared, ← liftNamedTerm_value]
    let term := liftNamedTerm (S.charts.read g ⟨s,fixed⟩ j authored)
    have inputs := S.coordinateDisplay.readAssignment g c (chartCandidate I c A) s x
    have square := (S.coordinateDisplay.chartsHold c (chartCandidate I c A)).1
      ⟨g, ⟨s,fixed⟩, ⟨j,authored⟩⟩ T (x .here)
    exact (congrArg (term.totalValue (partIStructure (T := T) c A.val)) inputs).trans square.symm

private theorem assembleValue (s : V.SortAt (V.source g)) (fixed : V.signature.fixedSort s.val)
    (named : S.charts.declared.includes (.inr ⟨s, fixed⟩))
    (x : Assignment (V.partICarrier (V.source g) T)
      (finContext (fun _ : Fin (V.rank s.val) => (none : V.PartISort (V.source g))))) :
    (GeneratorTerms.assembleReplacement (S := S) g s fixed named).totalValue
        (namedStructure S.charts.declared S.geometry.native c A.val)
        ((x.map (partIState g A.val)).mapSorts (partISortMap g)) =
      ((V.component g s).natural A.val).run (S := T)
        (fun i => (x (finVar (fun _ : Fin (V.rank s.val) => (none : V.PartISort (V.source g))) i) : T)) := by
  classical
  by_cases shared : (V.sortOwner s.val).Shared
  · rw [GeneratorTerms.assembleReplacement, dif_pos shared, select_value]
    exact (S.coordinateDisplay.sharedAssemble_value g c (chartCandidate I c A) s shared x).symm
  · have authored := named.resolve_left shared
    rw [GeneratorTerms.assembleReplacement, dif_neg shared, value_castContext, ← liftNamedTerm_value]
    let term := liftNamedTerm (S.charts.assemble g ⟨s,fixed⟩ authored)
    have inputs := S.coordinateDisplay.assembleAssignment g c (chartCandidate I c A) s x
    have square := (S.coordinateDisplay.chartsHold c (chartCandidate I c A)).2
      ⟨g, ⟨⟨s,fixed⟩, authored⟩⟩ T
      (fun i => x (finVar (fun _ : Fin (V.rank s.val) => (none : V.PartISort (V.source g))) i))
    exact (congrArg (term.totalValue (partIStructure (T := T) c A.val)) inputs).trans square.symm

private theorem builtinValue (b : V.PartIBuiltin (V.source g) k)
    (named : S.charts.declared.includesOperation (Operation.total (Sum.inl b)))
    (x : Assignment (V.partICarrier (V.source g) T) (V.partIBuiltinArity _ b).inputs) :
    (GeneratorTerms.builtinReplacement (S := S) g b named).totalValue
      (namedStructure S.charts.declared S.geometry.native c A.val)
      ((x.map (partIState g A.val)).mapSorts (partISortMap g)) =
    partIState g A.val (V.partIBuiltinArity _ b).output (partIBuiltinValue c A.val b x) := by
  cases b with
  | vectorZero s => exact (map_zero ((V.component g s).natural A.val).run).symm
  | vectorAdd s =>
    let H := ((V.component g s).natural A.val).run (S := T)
    exact (H.map_add (x .here) (x (.there .here))).symm
  | vectorSmul s =>
    let H := ((V.component g s).natural A.val).run (S := T)
    exact (H.map_smul (x .here) (x (.there .here))).symm
  | scalarConstant _ => rfl
  | scalarParameter i present =>
    let e := (x.map (partIState g A.val)).mapSorts (partISortMap g)
    let t := S.replacements.parameter ⟨g,⟨i,present⟩⟩
    change t.totalValue (namedStructure S.charts.declared S.geometry.native c A.val) e =
      algebraMap R T (A.val.parameter i)
    have evaluated := liftNamedTerm_value c A.val t e
    rw [Assignment.eq_empty e] at evaluated ⊢
    exact evaluated.symm.trans
      (((S.coordinateDisplay.base.semantic_iff c A.val).mp (initialCandidate I c A).property).1.parameters
        ⟨g,⟨i,present⟩⟩ T).symm
  | scalarAdd => rfl
  | scalarMul => rfl
  | coordinate s fixed j => exact I.readValue g c A s fixed j named x
  | vectorOfCoordinates s fixed => exact I.assembleValue g c A s fixed named x

private theorem nativeValue (q : V.NativeComponentAt S.geometry.native (V.source g))
    (x : Assignment (V.partICarrier (V.source g) T) q.arity.inputs) :
    ((I.generator.translation g).operation (.quantity (Sum.inr q))).totalValue
      (namedStructure S.charts.declared S.geometry.native c A.val)
      ((x.map (partIState g A.val)).mapSorts (partISortMap g)) =
    nativeComponentValue A.val q x := by
  let Γ := V.partIPrimitiveInput (V.source g) q.primitive
  let sMap := partISortMap g
  let values := x.map (partIState (T := T) g A.val)
  let input : V.signature.InputCoordinate q.primitive.val → T :=
    fun i => x (finVar Γ i.1) i.2
  change ((I.generator.native g q).castContext (finContext_map sMap Γ).symm).totalValue
      (namedStructure S.charts.declared S.geometry.native c A.val)
      (values.mapSorts sMap) = _
  rw [value_castContext]
  have same : cast (congrArg (Assignment (V.partICarrier (V.target g) T)) (finContext_map sMap Γ))
        (values.mapSorts sMap) =
      GeneratorTerms.nativeStateInputs (S := S) ⟨g,q⟩ A.val input := by
    apply (finAssignmentEquiv (fun i => sMap (Γ i))).symm.injective
    funext i
    change (cast (congrArg (Assignment (V.partICarrier (V.target g) T)) (finContext_map sMap Γ))
      (values.mapSorts sMap)) (finVar (fun j => sMap (Γ j)) i) =
      (GeneratorTerms.nativeStateInputs (S := S) ⟨g,q⟩ A.val input)
        (finVar (fun j => sMap (Γ j)) i)
    rw [finContext_map_apply]
    unfold GeneratorTerms.nativeStateInputs
    rw [finAssignment_finVar]
    rfl
  rw [same]
  have native := ((I.generator.semantic_iff c A.val).mp A.property).2 ⟨g,q⟩ T input
  exact native.symm

private def namedOperationValue (A : SemanticData V.signature R) :
    (op : Operation (S.namedTheory (V.source g)).signature) →
    Assignment (V.partICarrier (V.source g) T) op.arity.inputs →
    V.partICarrier (V.source g) T op.arity.output
  | .total f, x => (namedStructure (v := V.source g) (T := T) S.charts.declared S.geometry.native c A).total f x
  | .quantity q, x => (namedStructure (v := V.source g) (T := T) S.charts.declared S.geometry.native c A).quantity q x
  | .partialOp p, _ => p.elim

private theorem replacementValue (op : Operation (S.namedTheory (V.source g)).signature)
    (x : Assignment (V.partICarrier (V.source g) T) op.arity.inputs) :
    ((I.generator.translation g).operation op).totalValue (namedStructure S.charts.declared S.geometry.native c A.val)
      ((x.map (partIState g A.val)).mapSorts (partISortMap g)) =
    partIState g A.val op.arity.output
      (namedOperationValue (S := S) g c A.val op x) := by
  cases op with
  | total f =>
    rcases f with ⟨b | p, named⟩
    · exact I.builtinValue g c A b named x
    · exact I.primitiveValue g c A p.val x
  | quantity q =>
    cases q with
    | inl p => exact I.primitiveValue g c A p.down.val x
    | inr q => exact I.nativeValue g c A q x
  | partialOp p => exact p.elim

/-- The state matrix family is a full structure map to the genuine named
pullback, preserving every named operation and quantity. -/
def generatorStructureMap :
    StructureMap (I.generator.modelAt (T := T) c A (V.source g)).obj
      ((I.generator.interpretation g (I.derivations g)).pullbackModel
        (I.generator.modelAt (T := T) c A (V.target g))).obj := by
  let u := I.generator.interpretation g (I.derivations g)
  let M := I.generator.modelAt (T := T) c A (V.target g)
  let Y := u.pullbackModel M
  refine {
    onSort := partIState g A.val
    total_comm := ?_
    quantity_comm := ?_
    relation_mem := fun r => r.elim
    partial_mem := fun p => p.elim
    partial_comm := fun p => p.elim }
  · intro f x
    refine ((Y.obj.graph_total_iff f _ _).mp ?_).symm
    apply (u.pullback_graph_iff M.obj M.property (.total f) _ _).mpr
    let t := u.translation.operation (.total f)
    have value := I.replacementValue g c A (.total f) x
    exact value ▸ t.evaluates_totalValue M.obj ((x.map (partIState g A.val)).mapSorts (partISortMap g))
  · intro q x
    refine ((Y.obj.graph_quantity_iff q _ _).mp ?_).symm
    apply (u.pullback_graph_iff M.obj M.property (.quantity q) _ _).mpr
    let t := u.translation.operation (.quantity q)
    have value := I.replacementValue g c A (.quantity q) x
    exact value ▸ t.evaluates_totalValue M.obj ((x.map (partIState g A.val)).mapSorts (partISortMap g))

/-- The candidate generator is an actual model morphism into the full
original named pullback. -/
def generatorModelHom :
    I.generator.modelAt (T := T) c A (V.source g) ⟶
      (I.generator.interpretation g (I.derivations g)).pullbackModel
        (I.generator.modelAt (T := T) c A (V.target g)) :=
  ObjectProperty.homMk (I.generatorStructureMap g c A)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource.Interpreted
