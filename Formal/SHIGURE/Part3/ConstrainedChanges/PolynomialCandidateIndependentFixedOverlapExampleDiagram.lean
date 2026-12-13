import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedCharts
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTwoThreeDescentExamples
import Formal.SHIGURE.Part2.Marked.TwoThreeLocalBasis

/-! # Two names for the proper parameter reduct of the original quadratic vertex -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open ActualModelExamples SheafPolynomialQuadraticExamples SheafPolynomialTwoThreeDescentExamples
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL
open PolynomialCandidateComparisonFrames

/-- Two separate fixed names of one and the same original ambient vertex. -/
inductive FixedName
  | positive
  | negative

/-- Both original fixed names exhaust the finite block set. -/
instance : Finite FixedName :=
  Finite.of_injective (fun f : FixedName => match f with
    | .positive => false
    | .negative => true) (by intro a b h; cases a <;> cases b <;> cases h <;> rfl)

/-- Use one original vertex with two named fixed blocks. -/
private abbrev shape : FiniteDiagramPresentation where
  Vertex := Unit
  quiver := ⟨fun _ _ => Empty⟩
  vertexFinite := inferInstance
  generatorFinite := inferInstanceAs (Finite (Σ _ : Unit, Σ _ : Unit, Empty))
  RelationName := Empty
  relationFinite := inferInstance
  source i := nomatch i
  target i := nomatch i
  left i := nomatch i
  right i := nomatch i

/-- Both fixed blocks have the original parameter-only signature. -/
private def fixedSignature : Signature.{0} where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity f := nomatch f
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- Both named blocks land in the same selected original parameter sort. -/
private def fixedNames : Subsignature fixedSignature signature :=
  ⟨{ onSort := fun _ => .parameter
     onTotal := fun f => nomatch f
     onRel := fun r => nomatch r
     onPartial := fun p => nomatch p
     onQuantity := fun q => nomatch q
     totalArity := fun f => nomatch f
     relInputs := fun r => nomatch r
     partialArity := fun p => nomatch p
     quantityArity := fun q => nomatch q },
   ⟨(fun a b _ => Subsingleton.elim (α := Unit) a b),
     (fun f => nomatch f), (fun r => nomatch r), (fun p => nomatch p), (fun q => nomatch q)⟩⟩

/-- The actual ambient vertex is the original bounded nonlinear model. -/
private def ambientDegree : PrimitiveDegreeBounds signature where
  total
    | .mix => 2
    | .zero => 0
    | .observe => 0
  quantity _ := 2

/-- The original three-sort model has both named marks of its one-sort
parameter reduct, whose prescribed source data agree. -/
abbrev spec : PolynomialDiagramSpec ℤ where
  shape := shape
  signature _ := signature
  sortFinite _ := by
    let f : SortName → Fin 3 := fun s => match s with
      | .state => 0
      | .parameter => 1
      | .value => 2
    apply Finite.of_injective f
    intro a b h
    cases a <;> cases b <;> simp_all [f, Fin.ext_iff]
  totalFinite _ := by
    let f : Total → Fin 3 := fun s => match s with
      | .mix => 0
      | .zero => 1
      | .observe => 2
    apply Finite.of_injective f
    intro a b h
    cases a <;> cases b <;> simp_all [f, Fin.ext_iff]
  quantityFinite _ := inferInstanceAs (Finite Unit)
  relationEmpty _ := inferInstance
  partialEmpty _ := inferInstance
  LawName _ := Unit
  lawFinite _ := inferInstance
  equation _ := actualEquations
  rank _ _ := 1
  degree _ := ambientDegree
  interpretation e := nomatch e.2.2
  relationTyping i := nomatch i
  sharedSorts _ := ∅
  sharedRanks e _ _ := nomatch e.2.2
  FixedBlock := FixedName
  fixedBlockFinite := inferInstance
  fixedVertex _ := ()
  fixedSignature _ := fixedSignature
  fixedNames _ := fixedNames
  fixedRank _ _ := 1
  fixedRanks _ _ := rfl
  fixedData _ := ⟨(fun f => nomatch f), (fun q => nomatch q)⟩
  InverseName := Empty
  inverseFinite := inferInstanceAs (Finite Empty)
  inverseMark i := nomatch i
  Parameter := Empty
  parameterFinite := inferInstanceAs (Finite Empty)
  parameterVertex i := nomatch i
  parameterSort i := nomatch i
  EquationName := Empty
  equationFinite := inferInstanceAs (Finite Empty)
  UnitName := Empty
  unitFinite := inferInstanceAs (Finite Empty)
  extraEquation i := nomatch i
  unitValue i := nomatch i

/-- Base for the overlap example of Theorem 8.6. The identity over the integer spectrum lets both
local frames refer to the same integral diagram. -/
abbrev integral : Over (Spec (.of ℤ)) := Over.mk (𝟙 _)

/-- The original integral quadratic carrier frames, before passing to the charts. -/
def baseFrame (s : signature.SortType) :
    Marked.freeModuleSheaf base 1 ≅ globalModel.str.carrier s :=
  Marked.Examples.twoThreeRankOneFreeIso base

/-- A fixed name specifies the full rank-one matrix of its prescribed global mark. -/
def markSign (R : Type) [CommRing R] : FixedName → Matrix.GeneralLinearGroup (Fin 1) R
  | .positive => 1
  | .negative => -1

/-- The named example's fixed-source theory has empty relation vocabulary. -/
theorem diagramFixedRelEmpty (f : spec.FixedBlock) :
    IsEmpty (spec.fixedSignature f).emptyTheory.signature.Rel :=
  inferInstanceAs (IsEmpty Empty)

/-- The named example's fixed-source theory has empty partial vocabulary. -/
theorem diagramFixedPartialEmpty (f : spec.FixedBlock) :
    IsEmpty (spec.fixedSignature f).emptyTheory.signature.Partial :=
  inferInstanceAs (IsEmpty Empty)

attribute [local instance] diagramFixedRelEmpty diagramFixedPartialEmpty

/-- The two names select the two lawful preserving signs into the same original reduct. -/
private def mark (f : spec.FixedBlock) :
    SheafPolynomialEndpointIso ((spec.fixedNames f).val.toInterpretation (T := spec.theory ()))
      (originalFixedSource spec integral f) globalModel where
  onSort s := frameGL (originalFixedFrame (P := spec) (T := integral) f s)
    (baseFrame .parameter) (markSign Γ(base, ⊤) f)
  preserves _ _ :=
    ⟨(fun f => nomatch f), (fun r => nomatch r), (fun p => nomatch p),
      (fun p => nomatch p), (fun q => nomatch q)⟩

/-- This diagram has no shared edge occurrence on the parameter carrier. -/
theorem noShared (v : spec.shape.Vertex) (s : (spec.signature v).SortType) :
    ¬ IsOriginalSharedSort spec v s := by
  rintro (⟨p, _⟩ | ⟨p, _⟩)
  · exact Empty.elim p.1.1.2.2
  · exact Empty.elim p.1.1.2.2

/-- Both genuine original identifications coexist in the same diagram. -/
def diagram : IndependentMarkedDiagram spec integral where
  model _ := globalModel
  edge e := nomatch e.2.2
  fixedMark := mark
  sharedFrame v s h := (noShared v s h).elim
  sharedComm e _ _ := nomatch e.2.2
  parameter p := nomatch p

/-- The recorded original mark on each fixed name is the indicated full GL. -/
theorem diagram_mark_onSort (f : spec.FixedBlock) (s : (spec.fixedSignature f).SortType) :
    (diagram.fixedMark f).onSort s =
      frameGL (originalFixedFrame (P := spec) (T := integral) f s)
        (baseFrame .parameter) (markSign Γ(base, ⊤) f) := rfl

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
