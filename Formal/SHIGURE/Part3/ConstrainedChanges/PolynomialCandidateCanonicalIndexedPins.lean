import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalIndexedMarkedExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalWholePinAction
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalMatchedPins

/-! # Original named module maps on the compared descended diagrams

## Implementation notes

Transport each prescribed marked module map along the actual vertex
identifications. The sort transports follow the original index action,
so the matched module equation is equivalent to the common-shape pin equation.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open PolynomialCandidateNativePins

/-- Transporting a native pin retains its sort after aligning the prescribed vertex theory. -/
theorem pinPosition_transport {X : Scheme.{u}} {K : X.Modules}
    {A B : TotalCategory (sheafPolynomialDiagramSemantics X)} {U : PolynomialTheory.{u}}
    (h : A = B) (theory : A.base = U) (p : Points K A) :
    cast (congrArg SortType theory) p.1 =
      cast (congrArg SortType ((congrArg (fun b => b.base) h).symm.trans theory)) (h ▸ p : Points K B).1 := by
  cases h
  rfl

/-- Transporting an actual native pin through an equality and its inverse returns the same pin. -/
theorem untransport_pin {X : Scheme.{u}} {K : X.Modules}
    {A B : TotalCategory (sheafPolynomialDiagramSemantics X)} (h : A = B) (p : Points K A) :
    (h.symm ▸ (h ▸ p : Points K B) : Points K A) = p := by
  cases h
  rfl

/-- Moving an actual pin along equality of its sort keeps its complete module map. -/
theorem move_sort_pin {X : Scheme.{u}} {K : X.Modules}
    {A : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (p : Points K A) (s : A.base.obj.signature.SortType) (h : p.1 = s) :
    (⟨s, p.2 ≫ eqToHom (congrArg A.fiber.str.carrier h)⟩ : Points K A) = p := by
  cases h
  simp only [eqToHom_refl, Category.comp_id]

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
    {i j : I} (φ : i ⟶ j)
    {T : Over (Spec (.of k))} {C E : FppfCover.{u,u} T.left}
    (D : RawPairwiseGL (P i) T C) (F : RawPairwiseGL (P j) T E)

local notation "shape" => Eq.trans (same i) (Eq.symm (same j))
local notation "a" => originalIndexVertexInterpretation J.theory φ
local notation "ρ" => PolynomialCandidateCommonShape.quiverOfEq shape
local notation "hTarget" =>
  polynomialCandidateTargetRelations_of_commonShape shape F.localDiagram F.originalPointLocalLaws

/-- Retain each translation index, fppf cover and gluing family when typing the named pins of
Definition 8.5. -/
private abbrev indexedObjects := Σ i, Σ L : FppfCover.{u,u} T.left, RawPairwiseGL (P i) T L
/-- Locate the source name of Definition 8.5 on the chart carrying the given source cover and
pairwise matrices. -/
private abbrev sourceObject : indexedObjects (P := P) (T := T) := ⟨i, C, D⟩
/-- Locate the transported name of Definition 8.5 on the target chart with its own cover and
pairwise matrices. -/
private abbrev targetObject : indexedObjects (P := P) (T := T) := ⟨j, E, F⟩

variable (z : (P i).shape.Vertex) (n : ℕ)
    (p : ((originalNamedPins J T).names n (vertexOfEq (same i) z)).obj i)

/-- Use the source shape identification to index both named maps of Definition 8.5 by the same
vertex. -/
private abbrev v := vertexOfEq (same i) z
/-- Fix the free module sheaf of the name's rank as the common domain of the two pin maps in
Definition 8.5. -/
private abbrev K := Marked.freeModuleSheaf T.left n
/-- Read the given rank and name on the source chart before transporting the pin back to the
original diagram of Definition 8.5. -/
private abbrev sourcePin := (originalNamedPins J T).pin (sourceObject D) n (v (same := same) z) p
/-- Apply the index arrow to the name before reading the target pin in the comparison equation of
Definition 8.5. -/
private abbrev targetPin :=
  (originalNamedPins J T).pin (targetObject F) n (v (same := same) z)
    (((originalNamedPins J T).names n (v (same := same) z)).map φ p)

/-- Identify the common vertex with its source descent object to transport the source pin of
Definition 8.5. -/
private abbrev sourceShape :=
  diagramAtShape_vertex (same i) D z
/-- Use the given shape equalities to locate the target pin on the reindexed target diagram of
Definition 8.5. -/
private abbrev targetShape :=
  targetVertex_original (same := same) (i := i) F z

/-- Carry the named source map along the vertex equality to state the comparison equation of
Definition 8.5 on the descended model. -/
private def sourceOriginal :
    Points (K (T := T) n)
      (D.originalDescendedDiagram.obj ((Quotient.functor (P i).shape.NamedRelation).obj z)) :=
  sourceShape (same := same) D z ▸ sourcePin J D z n p

/-- Move the translated pin to the target diagram indexed by the source shape for the original
equation of Definition 8.5. -/
private def targetOriginal :
    Points (K (T := T) n)
      ((PolynomialCandidateGlobalHom.targetDiagram F.localDiagram ρ F.originalPointLocalLaws hTarget).obj
        ((Quotient.functor (P i).shape.NamedRelation).obj z)) :=
  targetShape (same := same) F z ▸ targetPin J φ F z n p

/-- Use naturality of pin positions under the index arrow to type the target map at the translated
source sort in Definition 8.5. -/
private theorem targetPinSort :
    (targetOriginal J φ F z n p).1 = (a z).onSort (sourceOriginal J D z n p).1 := by
  have source := pinPosition_transport (sourceShape (same := same) D z)
    (diagramAtShape_vertexTheory (same i) D (v (same := same) z)) (sourcePin J D z n p)
  have target := pinPosition_transport (targetShape (same := same) F z)
    (diagramAtShape_vertexTheory (same j) F (v (same := same) z)) (targetPin J φ F z n p)
  change normalizedPinPosition (sourceObject D) (v (same := same) z) (sourcePin J D z n p) =
    cast (congrArg SortType (originalTheory_atShape (P i) (same i) z).symm)
      (sourceOriginal J D z n p).1 at source
  change normalizedPinPosition (targetObject F) (v (same := same) z) (targetPin J φ F z n p) =
    cast (congrArg SortType (targetTheory_atShape (same := same) (j := j) z).symm)
      (targetOriginal J φ F z n p).1 at target
  have sorted := originalNamedPins_respectsIndex J T (sourceObject D) (targetObject F)
    φ n (v (same := same) z) p
  change Theory.sortMap (J.theory.map φ (v (same := same) z)).hom
      (normalizedPinPosition (sourceObject D) (v (same := same) z) (sourcePin J D z n p)) =
    normalizedPinPosition (targetObject F) (v (same := same) z) (targetPin J φ F z n p) at sorted
  rw [originalIndexVertexInterpretation_onSort, ← source, sorted, target, cast_cast, cast_eq]

/-- The matched module maps use the original indexed name and both of its
actual pin values at the compared vertices. -/
def canonicalIndexedPinPair : RefinedPinPair D F shape a where
  vertex := z
  sort := (sourceOriginal J D z n p).1
  arity := n
  source := (sourceOriginal J D z n p).2
  target := (targetOriginal J φ F z n p).2 ≫
    eqToHom (congrArg (F.globalModel (comparedVertex (same := same) (j := j) z)).str.carrier
      (targetPinSort J φ D F z n p))

local notation "α" => originalIndexVertexTheoryIso J.theory φ
local notation "ha" => originalIndexVertexInterpretation_arrow J.theory φ

/-- The original matched module-map equation holds exactly when the
common-shape native comparison preserves that same indexed mark. -/
theorem canonicalIndexedPinPair_iff
    (W : OriginalWholeAtIndex J.theory φ D F) :
    map (K (T := T) n)
        ((originalIndexedWholeFiberEquiv J.theory φ D F W).val.hom.app
          ((Quotient.functor S.NamedRelation).obj (v (same := same) z)))
        (sourcePin J D z n p) = targetPin J φ F z n p ↔
      originalPinEquation D F shape a α ha (canonicalIndexedPinPair J φ D F z n p) W := by
  let candidate := canonicalIndexedPinPair J φ D F z n p
  have sourceRestored :
      ((sourceShape (same := same) D z).symm ▸
        (⟨candidate.sort, candidate.source⟩ : Points (K (T := T) n) _)) = sourcePin J D z n p :=
    untransport_pin (sourceShape (same := same) D z) (sourcePin J D z n p)
  have targetSort :
      (⟨(a z).onSort candidate.sort, candidate.target⟩ : Points (K (T := T) n) _) =
        targetOriginal J φ F z n p :=
    move_sort_pin (targetOriginal J φ F z n p) _ (targetPinSort J φ D F z n p)
  have targetRestored :
      ((targetShape (same := same) F z).symm ▸
        (⟨(a z).onSort candidate.sort, candidate.target⟩ : Points (K (T := T) n) _)) = targetPin J φ F z n p := by
    rw [targetSort]
    exact untransport_pin (targetShape (same := same) F z) (targetPin J φ F z n p)
  let whole := (originalIndexedWholeFiberEquiv J.theory φ D F W).val
  let atCommon := (Quotient.functor S.NamedRelation).obj (v (same := same) z)
  let atOriginal := (Quotient.functor (P i).shape.NamedRelation).obj z
  have comparison := map_eq_iff_of_vertex_transport (K (T := T) n)
    (sourceShape (same := same) D z) (targetShape (same := same) F z)
    (whole.app atCommon) (W.val.app atOriginal)
    (originalIndexedWholeFiberEquiv_app J.theory φ D F W z)
    (⟨candidate.sort, candidate.source⟩ : Points (K (T := T) n) _)
    (⟨(a z).onSort candidate.sort, candidate.target⟩ : Points (K (T := T) n) _)
  rw [sourceRestored, targetRestored] at comparison
  refine comparison.trans ?_
  let model := F.globalModel (comparedVertex (same := same) (j := j) z)
  let sort := (a z).onSort candidate.sort
  let asPin (g : K (T := T) n ⟶ model.str.carrier sort) : Points (K (T := T) n) (boundedModeObject model) :=
    ⟨sort, g⟩
  have action := originalWholePinAction J.theory φ D F W z candidate.sort (K (T := T) n) candidate.source
  refine (Iff.of_eq (congrArg (fun value => value = asPin candidate.target) action)).trans ?_
  exact ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2, congrArg asPin⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
