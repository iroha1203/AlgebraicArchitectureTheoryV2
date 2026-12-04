import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalChartStates
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartGeneratorSupport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalDiagram
import Formal.SHIGURE.Part1.PullbackComparison

/-! # Actual original state words preserve the composed interpretation

The support condition concerns the fixed typed translation, independently
of the candidate. The generated rows supply a state map on that support.
Pullback of supported maps along a closed interpretation then gives the
original state map for every compound word.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra R T]
variable {L : WithAuthoredCharts V k}

/-- The genuine interpretation data for the same complete original
presentation. Diagram relations are actual Part I mutual derivabilities. -/
structure Interpreted (L : WithAuthoredCharts V k) where
  /-- Each actual parameter replacement uses its target's original chart language. -/
  parameter_support (i : V.ParameterIndex) : L.charts.declared.supports (L.base.parameterTranslation i) := by
    exact i.2.val.elim0
  chart_support : L.charts.Support
  primitive_support (i : V.PreservationIndex) : L.charts.declared.supports (L.base.translation i).toPartI
  lawCharts : ∀ g, L.base.PartIChartTranslation g
  derivations : ∀ g, L.GeneratorDerivations g (lawCharts g)
  theoryRelations : RespectsTheoryRelations L.base.partILocalTheory
    (fun g => L.generatorInterpretation g (lawCharts g) (derivations g)) L.base.relation

namespace Interpreted

variable (I : L.Interpreted) (c : k →+* R) (A : SemanticObject L.presentation c)

/-- Interpret a written word by actual Part I substitution and proof composition. -/
def wordInterpretation {a b : Fin V.vertexCount} (p : V.Word a b) :
    Interpretation (L.base.partILocalTheory a) (L.base.partILocalTheory b) :=
  composeInterpretation L.base.partILocalTheory
    (fun g => L.generatorInterpretation g (I.lawCharts g) (I.derivations g)) p

/-- Every word acts on the same authored operation language. -/
theorem wordClosed {a b : Fin V.vertexCount} (p : V.Word a b) :
    L.charts.declared.Closed (I.wordInterpretation p).translation := by
  induction p with
  | nil => exact L.charts.declared.closed_identity
  | snoc g p ih =>
    exact L.charts.declared.closed_comp _ _ ih (L.generatorClosed g I.chart_support I.parameter_support I.primitive_support (I.lawCharts g) (I.derivations g))

private abbrev vertexModel (v : Fin V.vertexCount) (T : Type u) [CommRing T] [Algebra R T] :
    SHIGURE.Model (L.base.partILocalTheory v) :=
  L.base.partILocalModel c (L.baseCandidate c A) v T

private def retarget {v : Fin V.vertexCount} {X Y Z : SHIGURE.Structure (V.partISignature v k)}
    (same : Y = Z) (f : SupportedStateMap L.charts.declared X Y) : SupportedStateMap L.charts.declared X Z :=
  same ▸ f

private theorem retarget_onSort {v : Fin V.vertexCount} {X Y Z : SHIGURE.Structure (V.partISignature v k)}
    (same : Y = Z) (f : SupportedStateMap L.charts.declared X Y) :
    HEq (retarget same f).onSort f.onSort := by
  cases same
  rfl

private theorem snocTarget {a : Fin V.vertexCount} (g : Fin V.generatorCount)
    (p : V.Word a (V.source g)) :
    let u := I.wordInterpretation p
    let v := L.generatorInterpretation g (I.lawCharts g) (I.derivations g)
    let M := vertexModel c A (V.target g) T
    ((I.wordInterpretation (.snoc g p)).pullbackModel M).obj =
      (u.pullbackModel (v.pullbackModel M)).obj := by
  let u := I.wordInterpretation p
  let v := L.generatorInterpretation g (I.lawCharts g) (I.derivations g)
  let M := vertexModel c A (V.target g) T
  exact congrArg (fun F : SHIGURE.Model (L.base.partILocalTheory (V.target g)) ⥤
    SHIGURE.Model (L.base.partILocalTheory a) => (F.obj M).obj) (Interpretation.pullback_comp v u)

private def snocState {a : Fin V.vertexCount} (g : Fin V.generatorCount)
    (p : V.Word a (V.source g))
    (first : SupportedStateMap L.charts.declared (vertexModel c A a T).obj
      ((I.wordInterpretation p).pullbackModel (vertexModel c A (V.source g) T)).obj) :
    let u := I.wordInterpretation p
    let v := L.generatorInterpretation g (I.lawCharts g) (I.derivations g)
    let M := vertexModel c A (V.target g) T
    SupportedStateMap L.charts.declared (vertexModel c A a T).obj
      (u.pullbackModel (v.pullbackModel M)).obj := by
  let u := I.wordInterpretation p
  let v := L.generatorInterpretation g (I.lawCharts g) (I.derivations g)
  let M := vertexModel c A (V.target g) T
  let second := L.generatorStateMap g c A (I.lawCharts g) (I.derivations g) (T := T)
  let pulled := SupportedStateMap.pullback L.base u (I.wordClosed p)
    (X := vertexModel c A (V.source g) T) (Y := v.pullbackModel M) second
  exact pulled.comp first

/-- The state map of a written word, targeting the pullback along its own
genuine composite interpretation. -/
def wordStateMap {a : Fin V.vertexCount} :
    ∀ {b} (p : V.Word a b), SupportedStateMap L.charts.declared (vertexModel c A a T).obj
      ((I.wordInterpretation p).pullbackModel (vertexModel c A b T)).obj
  | _, .nil => by
    let M := vertexModel c A a T
    have same : ((Interpretation.identity (L.base.partILocalTheory a)).pullbackModel M).obj = M.obj :=
      congrArg (fun F : SHIGURE.Model (L.base.partILocalTheory a) ⥤
        SHIGURE.Model (L.base.partILocalTheory a) => (F.obj M).obj)
        (Interpretation.pullback_identity _)
    exact retarget same.symm (SupportedStateMap.id M.obj)
  | _, .snoc g p =>
    retarget (I.snocTarget c A (T := T) g p).symm (I.snocState c A g p (wordStateMap p))

/-- Compose the matrices on their original successive sorts, keeping the
coefficient component as the identity. -/
def wordCarrierMap {a : Fin V.vertexCount} :
    ∀ {b} (p : V.Word a b) (s : V.PartISort a),
      V.partICarrier a T s → V.partICarrier b T ((I.wordInterpretation p).onSort s)
  | _, .nil, _, x => x
  | _, .snoc g p, s, x =>
    partIState g A.val ((I.wordInterpretation p).onSort s) (wordCarrierMap p s x)

/-- The functions of the supported word map are precisely the actual
successive candidate state maps. -/
theorem wordStateMap_onSort {a b : Fin V.vertexCount} (p : V.Word a b) :
    (I.wordStateMap c A p (T := T)).onSort = I.wordCarrierMap c A p (T := T) := by
  induction p with
  | nil =>
    rw [wordStateMap]
    exact eq_of_heq (retarget_onSort _ _)
  | snoc g p ih =>
    let same := (I.snocTarget c A (T := T) g p).symm
    let middle := I.snocState c A g p (I.wordStateMap c A p (T := T))
    have unchanged : (retarget same middle).onSort = middle.onSort :=
      eq_of_heq (retarget_onSort same middle)
    rw [wordStateMap]
    change (retarget same middle).onSort = _
    refine unchanged.trans ?_
    funext s x
    change partIState g A.val ((I.wordInterpretation p).onSort s)
      ((I.wordStateMap c A p (T := T)).onSort s x) =
        partIState g A.val ((I.wordInterpretation p).onSort s) (I.wordCarrierMap c A p (T := T) s x)
    rw [ih]

/-- The genuine composite uses exactly the original word's sort action. -/
theorem wordSort {a b : Fin V.vertexCount} (p : V.Word a b) (s : V.SortAt a) :
    (I.wordInterpretation p).onSort (V.vectorSort a s) = V.vectorSort b (p.onSort s) := by
  induction p with
  | nil => rfl
  | snoc g p ih => exact congrArg (partISortMap g) ih

private theorem cast_partIState (g : Fin V.generatorCount) {s t : V.PartISort (V.source g)}
    (same : s = t) (x : V.partICarrier (V.source g) T s) :
    cast (congrArg (V.partICarrier (V.target g) T) (congrArg (partISortMap g) same))
      (partIState g A.val s x) =
      partIState g A.val t (cast (congrArg (V.partICarrier (V.source g) T) same) x) := by
  cases same
  rfl

/-- The same carrier function is the original word's matrix evaluation. -/
theorem wordCarrierMap_apply {a b : Fin V.vertexCount} (p : V.Word a b)
    (s : V.SortAt a) (x : Fin (V.rank s.val) → T) :
    cast (congrArg (V.partICarrier b T) (I.wordSort p s))
      (I.wordCarrierMap c A p (V.vectorSort a s) x) = p.run A.val s x := by
  induction p with
  | nil => rfl
  | snoc g p ih =>
    exact (cast_partIState c A g (I.wordSort p s) _).trans
      (congrArg (partIState g A.val (V.vectorSort _ (p.onSort s))) ih)

/-- Restrict the graph-preserving map to the original ordinary and marked
operations. All of these are in the authored operation language. -/
def primitiveWordMap {a b : Fin V.vertexCount} (p : V.Word a b) :
    StructureMap (V.partIPrimitiveReduct a (vertexModel c A a T).obj)
      (V.partIPrimitiveReduct a ((I.wordInterpretation p).pullbackModel (vertexModel c A b T)).obj) := by
  let f := I.wordStateMap c A p (T := T)
  let X := (vertexModel c A a T).obj
  let Y := ((I.wordInterpretation p).pullbackModel (vertexModel c A b T)).obj
  refine {
    onSort := f.onSort
    total_comm := ?_
    relation_mem := fun r => r.elim
    partial_mem := fun r => r.elim
    partial_comm := fun r => r.elim
    quantity_comm := ?_ }
  · intro op x
    cases op with
    | inl b =>
      have allowed : L.charts.declared.includesOperation (.total (.inl b.toEnriched)) := by
        cases b <;> trivial
      exact ((Y.graph_total_iff (.inl b.toEnriched) _ _).mp
        (f.graph (.total (.inl b.toEnriched)) allowed x _ ((X.graph_total_iff (.inl b.toEnriched) _ _).mpr rfl))).symm
    | inr p =>
      exact ((Y.graph_total_iff (.inr p) _ _).mp
        (f.graph (.total (.inr p)) trivial x _ ((X.graph_total_iff (.inr p) _ _).mpr rfl))).symm
  · intro q x
    exact ((Y.graph_quantity_iff q _ _).mp
      (f.graph (.quantity q) trivial x _ ((X.graph_quantity_iff q _ _).mpr rfl))).symm

/-- The actual rule candidate preserves every original primitive and marked
quantity along the actual composite interpretation of the original word. -/
def actualWordStateMap (c : k →+* R)
    (x : SyntaxGroupoid (PolynomialRules.presentation L.presentation c))
    (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b) :
    let A := (PolynomialRules.actualEvaluation L.presentation c).obj x
    StructureMap (V.partIPrimitiveReduct a (vertexModel c A a T).obj)
      (V.partIPrimitiveReduct a ((I.wordInterpretation p).pullbackModel (vertexModel c A b T)).obj) :=
  I.primitiveWordMap c ((PolynomialRules.actualEvaluation L.presentation c).obj x) p

/-- The same exact map acts by the original candidate matrices on each
original vector sort after reading the composite sort correspondence. -/
theorem actualWordStateMap_apply (c : k →+* R)
    (x : SyntaxGroupoid (PolynomialRules.presentation L.presentation c))
    (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b)
    (s : V.SortAt a) (value : Fin (V.rank s.val) → T) :
    let A := (PolynomialRules.actualEvaluation L.presentation c).obj x
    cast (congrArg (V.partICarrier b T) (I.wordSort p s))
      ((I.actualWordStateMap c x T p).onSort (V.vectorSort a s) value) = p.run A.val s value := by
  let A := (PolynomialRules.actualEvaluation L.presentation c).obj x
  change cast (congrArg (V.partICarrier b T) (I.wordSort p s))
    ((I.wordStateMap c A p (T := T)).onSort (V.vectorSort a s) value) = p.run A.val s value
  rw [I.wordStateMap_onSort c A p]
  exact I.wordCarrierMap_apply c A p s value

end Interpreted

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts
