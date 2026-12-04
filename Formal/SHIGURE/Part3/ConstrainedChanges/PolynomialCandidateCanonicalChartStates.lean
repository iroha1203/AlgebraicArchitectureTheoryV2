import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalChartTranslation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartIStateMaps
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSupportedStateMaps

/-! # Preservation of original chart operations by the actual generator states -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts

open SHIGURE

variable {V : VertexSignatures} {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra R T]
variable (L : WithAuthoredCharts V k) (g : Fin V.generatorCount) (c : k →+* R)
variable (A : SemanticObject L.presentation c)

local instance targetPartialEmpty : IsEmpty (L.base.partILocalTheory (V.target g)).signature.Partial :=
  ⟨fun p => nomatch p⟩

/-- The actual generated shared state row gives the rank-transported identity. -/
theorem sharedState_apply (s : V.SortAt (V.source g)) (h : (V.sortOwner s.val).Shared)
    (x : Fin (V.rank s.val) → T) (j : Fin (V.rank (V.onSort g s).val)) :
    ((V.component g s).natural A.val).run x j = x (Fin.cast (sharedRank g s h) j) := by
  let state : V.StateIndex := ⟨g, s⟩
  let shared : V.SharedStateIndex := ⟨state, h⟩
  have holds := ((L.semantic_iff c A.val).mp A.property).1.1.referenceAndShared.2.1 shared
  have value := holds T
    (fun i => x (Fin.cast (congrArg V.rank (V.state_source state)) i))
    (Fin.cast (congrArg V.rank (V.state_target state).symm) j)
  rw [ComponentAt.natural, retypeLinear_apply]
  exact value.trans (congrArg x (Fin.ext rfl))

private abbrev scalarArgs (v : Fin V.vertexCount) (s : Fin V.carrierCount) :
    Fin (V.rank s) → V.PartISort v :=
  fun _ => none

/-- Read the transported singleton vector assignment at the exact original chart argument. -/
theorem readAssignment (s : V.SortAt (V.source g))
    (x : Assignment (V.partICarrier (V.source g) T) [V.vectorSort (V.source g) s]) :
    (x.map (partIState g A.val)).mapSorts (partISortMap g) =
      Assignment.cons (((V.component g s).natural A.val).run (x .here)) Assignment.empty := by
  apply Assignment.ext
  intro _ i
  cases i with
  | here => rfl
  | there i => nomatch i

/-- Read the transported coefficient tuple in the original chart argument order. -/
theorem assembleAssignment (s : V.SortAt (V.source g))
    (x : Assignment (V.partICarrier (V.source g) T) (finContext (scalarArgs (V.source g) s.val))) :
    cast (congrArg (Assignment (V.partICarrier (V.target g) T)) (assembleContext_eq g s))
      ((x.map (partIState g A.val)).mapSorts (partISortMap g)) =
        finAssignment (scalarArgs (V.target g) s.val)
          (fun i => x (finVar (scalarArgs (V.source g) s.val) i)) := by
  let Γ := scalarArgs (V.source g) s.val
  let Δ := scalarArgs (V.target g) s.val
  let y := cast (congrArg (Assignment (V.partICarrier (V.target g) T)) (assembleContext_eq g s))
    ((x.map (partIState g A.val)).mapSorts (partISortMap g))
  calc
    y = finAssignment Δ (fun i => y (finVar Δ i)) := (finAssignment_extract Δ y).symm
    _ = finAssignment Δ (fun i => x (finVar Γ i)) := by
      apply congrArg (finAssignment Δ)
      funext i
      exact finContext_map_apply (partISortMap g) Γ (x.map (partIState g A.val)) i

private theorem value_castContext {Γ Δ : List (V.PartISort (V.target g))} {s : V.PartISort (V.target g)}
    (same : Γ = Δ) (t : SHIGURE.Term (V.partISignature (V.target g) k) Γ s)
    (x : Assignment (V.partICarrier (V.target g) T) Δ) :
    (t.castContext same).totalValue (partIStructure c A.val) x =
      t.totalValue (partIStructure c A.val)
        (cast (congrArg (Assignment (V.partICarrier (V.target g) T)) same.symm) x) := by
  cases same
  rfl

/-- A shared named readout is preserved by the identity state on its common carrier. -/
theorem sharedRead_value (s : V.SortAt (V.source g)) (h : (V.sortOwner s.val).Shared)
    (j : Fin (V.rank s.val))
    (x : Assignment (V.partICarrier (V.source g) T) [V.vectorSort (V.source g) s]) :
    x .here j = (sharedRead (k := k) g s h j).totalValue (partIStructure c A.val)
      ((x.map (partIState g A.val)).mapSorts (partISortMap g)) := by
  change x .here j =
    ((V.component g s).natural A.val).run (x .here) (Fin.cast (sharedRank g s h).symm j)
  symm
  exact (L.sharedState_apply g c A s h (x .here) _).trans (congrArg (x .here) (Fin.ext rfl))

/-- Shared named assembly is preserved by the identity state on its common carrier. -/
theorem sharedAssemble_value (s : V.SortAt (V.source g)) (h : (V.sortOwner s.val).Shared)
    (x : Assignment (V.partICarrier (V.source g) T) (finContext (scalarArgs (V.source g) s.val))) :
    ((V.component g s).natural A.val).run
      (fun i => (x (finVar (scalarArgs (V.source g) s.val) i) : T)) =
      (sharedAssemble (k := k) g s h).totalValue (partIStructure c A.val)
        ((x.map (partIState g A.val)).mapSorts (partISortMap g)) := by
  funext j
  rw [L.sharedState_apply g c A s h]
  let Γ := scalarArgs (V.source g) s.val
  let Δ := scalarArgs (V.target g) (V.onSort g s).val
  let args : ∀ i, SHIGURE.Term (V.partISignature (V.target g) k)
      ((finContext Γ).map (partISortMap g)) (Δ i) :=
    fun i => .var ((finVar Γ (Fin.cast (sharedRank g s h) i)).mapSorts (partISortMap g))
  let input : Assignment (V.partICarrier (V.target g) T) ((finContext Γ).map (partISortMap g)) :=
    (x.map (partIState g A.val)).mapSorts (partISortMap g)
  change x (finVar Γ (Fin.cast (sharedRank g s h) j)) =
    (finAssignment Δ args (finVar Δ j)).totalValue (partIStructure c A.val) input
  rw [finAssignment_finVar]
  let i : Var (finContext Γ) (none : V.PartISort (V.source g)) :=
    finVar Γ (Fin.cast (sharedRank g s h) j)
  change x i = input (i.mapSorts (partISortMap g))
  calc
    x i = (x.map (partIState g A.val)) i := rfl
    _ = input (i.mapSorts (partISortMap g)) :=
      (Assignment.mapSorts_apply (X := V.partICarrier (V.target g) T)
        (partISortMap g) (x.map (partIState g A.val)) i).symm

private theorem read_value (lawCharts : L.base.PartIChartTranslation g)
    (s : V.SortAt (V.source g)) (h : V.signature.fixedSort s.val) (j : Fin (V.rank s.val))
    (allowed : L.charts.declared.includes (.inl ⟨⟨s, h⟩, j⟩))
    (x : Assignment (V.partICarrier (V.source g) T) [V.vectorSort (V.source g) s]) :
    x .here j = ((L.canonicalCharts g lawCharts).coordinate s h j).totalValue (partIStructure c A.val)
      ((x.map (partIState g A.val)).mapSorts (partISortMap g)) := by
  classical
  by_cases shared : (V.sortOwner s.val).Shared
  · simpa only [canonicalCharts, dif_pos shared] using L.sharedRead_value g c A s shared j x
  · have authored : L.charts.declared.authored (.inl ⟨⟨s, h⟩, j⟩) := allowed.resolve_left shared
    simp only [canonicalCharts, dif_neg shared, dif_pos authored]
    let term := L.charts.read g ⟨s, h⟩ j authored
    exact ((L.chartsHold c A).1 ⟨g, ⟨s, h⟩, ⟨j, authored⟩⟩ T (x .here)).trans
      (congrArg (term.totalValue (partIStructure c A.val)) (L.readAssignment g c A s x).symm)

private theorem assemble_value (lawCharts : L.base.PartIChartTranslation g)
    (s : V.SortAt (V.source g)) (h : V.signature.fixedSort s.val)
    (allowed : L.charts.declared.includes (.inr ⟨s, h⟩))
    (x : Assignment (V.partICarrier (V.source g) T) (finContext (scalarArgs (V.source g) s.val))) :
    ((V.component g s).natural A.val).run
      (fun i => (x (finVar (scalarArgs (V.source g) s.val) i) : T)) =
      ((L.canonicalCharts g lawCharts).vectorOfCoordinates s h).totalValue (partIStructure c A.val)
        ((x.map (partIState g A.val)).mapSorts (partISortMap g)) := by
  classical
  by_cases shared : (V.sortOwner s.val).Shared
  · simpa only [canonicalCharts, dif_pos shared] using L.sharedAssemble_value g c A s shared x
  · have authored : L.charts.declared.authored (.inr ⟨s, h⟩) := allowed.resolve_left shared
    simp only [canonicalCharts, dif_neg shared, dif_pos authored]
    let term := L.charts.assemble g ⟨s, h⟩ authored
    let input : Assignment (V.partICarrier (V.target g) T)
        ((finContext (scalarArgs (V.source g) s.val)).map (partISortMap g)) :=
      (x.map (partIState g A.val)).mapSorts (partISortMap g)
    have square := (L.chartsHold c A).2 ⟨g, ⟨⟨s, h⟩, authored⟩⟩ T
      (fun i => x (finVar (scalarArgs (V.source g) s.val) i))
    have retyped := congrArg (term.totalValue (partIStructure c A.val))
      (L.assembleAssignment g c A s x).symm
    exact square.trans (retyped.trans
      (L.value_castContext g c A (assembleContext_eq g s).symm term input).symm)

private theorem builtinGraph (lawCharts : L.base.PartIChartTranslation g)
    (p : L.GeneratorDerivations g lawCharts)
    (b : V.PartIBuiltin (V.source g) k)
    (x : Assignment (V.partICarrier (V.source g) T) (V.partIBuiltinArity _ b).inputs)
    (equal : partIState g A.val (V.partIBuiltinArity _ b).output (partIBuiltinValue c A.val b x) =
      (L.base.partIBuiltinReplacement g (L.canonicalCharts g lawCharts) b).totalValue (partIStructure c A.val)
        ((x.map (partIState g A.val)).mapSorts (partISortMap g))) :
    let u := L.generatorInterpretation g lawCharts p
    let M := L.base.partILocalModel c (L.baseCandidate c A) (V.target g) T
    (u.pullbackModel M).obj.Graph (.total (.inl b)) (x.map (partIState g A.val))
      (partIState g A.val (V.partIBuiltinArity _ b).output (partIBuiltinValue c A.val b x)) := by
  let u := L.generatorInterpretation g lawCharts p
  let M := L.base.partILocalModel c (L.baseCandidate c A) (V.target g) T
  apply (u.pullback_graph_iff M.obj M.property (.total (.inl b)) _ _).mpr
  let term := L.base.partIBuiltinReplacement g (L.canonicalCharts g lawCharts) b
  exact equal.symm ▸ term.evaluates_totalValue (partIStructure c A.val)
    ((x.map (partIState g A.val)).mapSorts (partISortMap g))

/-- The actual candidate state preserves each operation in the closed
original translation language under the genuine generator pullback. -/
def generatorStateMap (lawCharts : L.base.PartIChartTranslation g)
    (p : L.GeneratorDerivations g lawCharts) :
    let u := L.generatorInterpretation g lawCharts p
    let M := L.base.partILocalModel c (L.baseCandidate c A) (V.target g) T
    SupportedStateMap L.charts.declared
      (L.base.partILocalModel c (L.baseCandidate c A) (V.source g) T).obj (u.pullbackModel M).obj := by
  let u := L.generatorInterpretation g lawCharts p
  let S := L.base.partILocalModel c (L.baseCandidate c A) (V.source g) T
  let M := L.base.partILocalModel c (L.baseCandidate c A) (V.target g) T
  let B := u.pullbackModel M
  let old := L.base.partIPrimitiveStateMap g c (L.baseCandidate c A) (L.canonicalCharts g lawCharts) p (T := T)
  have linear (b : V.PartILinearBuiltin (V.source g) k)
      (x : Assignment S.obj.carrier (V.partIBuiltinArity _ b.toEnriched).inputs) :
      B.obj.Graph (.total (.inl b.toEnriched)) (x.map (partIState g A.val))
        (partIState g A.val (V.partIBuiltinArity _ b.toEnriched).output (partIBuiltinValue c A.val b.toEnriched x)) := by
    exact (B.obj.graph_total_iff (.inl b.toEnriched) _ _).mpr (old.total_comm (.inl b) x).symm
  refine { onSort := partIState g A.val, graph := ?_ }
  intro op allowed x y preserved
  cases op with
  | total f =>
    have value := (S.obj.graph_total_iff f x y).mp preserved
    subst y
    cases f with
    | inl b =>
      cases b with
      | vectorZero s => exact linear (.vectorZero s) x
      | vectorAdd s => exact linear (.vectorAdd s) x
      | vectorSmul s => exact linear (.vectorSmul s) x
      | scalarConstant a => exact linear (.scalarConstant a) x
      | scalarParameter a present => exact linear (.scalarParameter a present) x
      | scalarAdd => exact linear .scalarAdd x
      | scalarMul => exact linear .scalarMul x
      | coordinate s h j =>
        exact L.builtinGraph g c A lawCharts p (.coordinate s h j) x
          (L.read_value g c A lawCharts s h j allowed x)
      | vectorOfCoordinates s h =>
        exact L.builtinGraph g c A lawCharts p (.vectorOfCoordinates s h) x
          (L.assemble_value g c A lawCharts s h allowed x)
    | inr f =>
      exact (B.obj.graph_total_iff (.inr f) _ _).mpr (old.total_comm (.inr f) x).symm
  | quantity q =>
    have value := (S.obj.graph_quantity_iff q x y).mp preserved
    subst y
    exact (B.obj.graph_quantity_iff q _ _).mpr (old.quantity_comm q x).symm
  | partialOp p => exact p.elim

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts
